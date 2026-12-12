import Target

private theorem vega_cases {P : VegaVertex 2 → Prop}
    (hr0 : P (.red 0)) (hr1 : P (.red 1))
    (hb0 : P (.blue 0)) (hb1 : P (.blue 1))
    (hg0 : P (.green 0))
    (hxr : P (.cycleX .red)) (hxb : P (.cycleX .blue)) (hxg : P (.cycleX .green))
    (hyr : P (.cycleY .red)) (hyb : P (.cycleY .blue)) (hyg : P (.cycleY .green))
    (hx : P .apexX) (hy : P .apexY) (v : VegaVertex 2) : P v := by
  cases v with
  | red j => fin_cases j <;> assumption
  | blue j => fin_cases j <;> assumption
  | green j => fin_cases j; exact hg0
  | cycleX c => cases c <;> assumption
  | cycleY c => cases c <;> assumption
  | apexX => exact hx
  | apexY => exact hy

private theorem vega_involution : Function.Involutive VegaTwelveVertexInvolution := by
  intro v
  induction v using vega_cases <;> rfl

private theorem vega_preserves_edges (u v : VegaVertex 2) :
    VegaAdj true false (VegaTwelveVertexInvolution u) (VegaTwelveVertexInvolution v) ↔
      VegaAdj true false u v := by
  induction u using vega_cases <;> induction v using vega_cases <;>
    simp [VegaAdj, VegaAllowed, VegaForward, VegaTwelveVertexInvolution]

theorem wishpool_solution : wishpool_target_prop :=
  ⟨vega_involution, rfl, vega_preserves_edges⟩
