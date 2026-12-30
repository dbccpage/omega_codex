import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.HyperellipticCurve.ChartUnramified
import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.HyperellipticCurve.ChartBranch

noncomputable section

namespace AbcNumberFields.Torelli.Abel.ChartTransition

open Complex Set Filter Topology OnePoint AbcNumberFields.Torelli.Abel.OddHyperelliptic AbcNumberFields.Torelli.Abel.ChartAway

variable {g : ℕ}

structure IsAlgebraic (e : OpenPartialHomeomorph (Points g) ℂ) (G : ℂ → ℂ → ℂ) : Prop where
  analyticAt_x : ∀ z ∈ e.target, e.symm z ≠ ∞ → AnalyticAt ℂ (fun v => coordX (e.symm v)) z
  analyticAt_y : ∀ z ∈ e.target, e.symm z ≠ ∞ → AnalyticAt ℂ (fun v => coordY (e.symm v)) z
  apply : ∀ P ∈ e.source, P ≠ ∞ → e P = G (coordX P) (coordY P)
  analyticAt_expr : ∀ (X Y : ℂ → ℂ) (w : ℂ), AnalyticAt ℂ X w → AnalyticAt ℂ Y w →
    (∃ h, point (X w) (Y w) h ∈ e.source) → AnalyticAt ℂ (fun v => G (X v) (Y v)) w

theorem analyticAt_transition {e e' : OpenPartialHomeomorph (Points g) ℂ} {G G' : ℂ → ℂ → ℂ}
    (he : IsAlgebraic e G) (he' : IsAlgebraic e' G') {z : ℂ} (hz : z ∈ e.target)
    (hz' : e.symm z ∈ e'.source) (hinf : e.symm z ≠ ∞) : AnalyticAt ℂ (fun v => e' (e.symm v)) z := by
  have hc : ContinuousAt e.symm z := e.continuousAt_symm hz
  have h1 : ∀ᶠ v in 𝓝 z, e.symm v ∈ e'.source := hc.preimage_mem_nhds (e'.open_source.mem_nhds hz')
  have h2 : ∀ᶠ v in 𝓝 z, e.symm v ≠ ∞ := hc.preimage_mem_nhds (isClosed_infty.isOpen_compl.mem_nhds hinf)
  have hexpr : AnalyticAt ℂ (fun v => G' (coordX (e.symm v)) (coordY (e.symm v))) z := by
    refine he'.analyticAt_expr _ _ z (he.analyticAt_x z hz hinf) (he.analyticAt_y z hz hinf) ?_
    induction h : e.symm z using OnePoint.rec with
    | infty => exact absurd h hinf
    | coe p =>
      refine ⟨?_, ?_⟩
      · exact p.2
      · rw [h] at hz'; exact hz'
  refine hexpr.congr ?_
  filter_upwards [h1, h2] with v hv1 hv2
  exact (he'.apply _ hv1 hv2).symm

theorem isAlgebraic_chartAway {c : ℂ} (hc : c ≠ 0) : IsAlgebraic (chartAway g c hc) fun x _ => x where
  analyticAt_x z _ _ := by simp only [coordX_symm]; exact analyticAt_id
  analyticAt_y z hz _ := by simpa [coordY_symm] using analyticAt_branch hc hz
  apply P _ _ := chartAway_apply hc P
  analyticAt_expr X _ _ hX _ _ := hX

theorem isAlgebraic_chartBranch {r : ℂ} (hr : r ^ (2 * g + 1) = 1) :
    IsAlgebraic (ChartBranch.chartBranch g r hr) fun _ y => y where
  analyticAt_x _ hz _ := ChartBranch.analyticAt_coordX_symm hr hz
  analyticAt_y z _ _ := ChartBranch.analyticAt_coordY_symm hr z
  apply P _ _ := ChartBranch.chartBranch_apply hr P
  analyticAt_expr _ _ _ _ hY _ := hY

end AbcNumberFields.Torelli.Abel.ChartTransition
