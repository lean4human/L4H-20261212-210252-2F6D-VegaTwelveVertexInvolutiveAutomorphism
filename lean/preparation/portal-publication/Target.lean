import Mathlib

inductive VegaColor where
  | red | blue | green
  deriving DecidableEq

inductive VegaVertex (i : ℕ) where
  | red : Fin i → VegaVertex i
  | blue : Fin i → VegaVertex i
  | green : Fin (i - 1) → VegaVertex i
  | cycleX : VegaColor → VegaVertex i
  | cycleY : VegaColor → VegaVertex i
  | apexX | apexY
  deriving DecidableEq

def VegaForward {i : ℕ} : VegaVertex i → VegaVertex i → Prop
  | .red j, .blue k => j.val ≤ k.val
  | .blue k, .green l => k.val ≤ l.val
  | .green l, .red j => l.val < j.val
  | .red _, .cycleX c | .red _, .cycleY c => c = .red
  | .blue _, .cycleX c | .blue _, .cycleY c => c = .blue
  | .green _, .cycleX c | .green _, .cycleY c => c = .green
  | .cycleX c, .cycleY d => c ≠ d
  | .apexX, .cycleX _ | .apexY, .cycleY _ | .apexX, .apexY => True
  | _, _ => False

def VegaAllowed {i : ℕ} (deleteY deleteRedZero : Bool) : VegaVertex i → Prop
  | .apexY => deleteY = false
  | .red j => deleteRedZero = false ∨ j.val ≠ 0
  | _ => True

def VegaAdj {i : ℕ} (deleteY deleteRedZero : Bool) (u v : VegaVertex i) : Prop :=
  VegaAllowed deleteY deleteRedZero u ∧ VegaAllowed deleteY deleteRedZero v ∧
    (VegaForward u v ∨ VegaForward v u)

def VegaTwelveVertexInvolution : VegaVertex 2 → VegaVertex 2
  | .apexX => .cycleY .green
  | .cycleY .green => .apexX
  | .cycleX .green => .green 0
  | .green _ => .cycleX .green
  | .cycleY .red => .blue 0
  | .blue j => if j.val = 0 then .cycleY .red else .blue j
  | .cycleY .blue => .red 1
  | .red j => if j.val = 1 then .cycleY .blue else .red j
  | v => v

def wishpool_target_prop : Prop :=
  Function.Involutive VegaTwelveVertexInvolution ∧
  VegaTwelveVertexInvolution .apexY = .apexY ∧
  ∀ u v : VegaVertex 2,
    VegaAdj true false (VegaTwelveVertexInvolution u) (VegaTwelveVertexInvolution v) ↔
      VegaAdj true false u v
