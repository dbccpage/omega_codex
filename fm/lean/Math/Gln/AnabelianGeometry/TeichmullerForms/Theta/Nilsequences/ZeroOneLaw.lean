import Gln.AnabelianGeometry.TeichmullerForms.Theta.Nilsequences.Integrals
import Gln.AnabelianGeometry.TeichmullerForms.Theta.Nilsequences.Mixtures

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Nil
open Filter Topology Module Siegel ComplexConjugate MeasureTheory
open scoped BigOperators TensorProduct

variable {p : ℕ} [Fact p.Prime] {U X : Type*} [NormedAddCommGroup U] [NormedSpace ℚ_[p] U] [FiniteDimensional ℚ_[p] U]
  {F : X → U → ℂ} {S Z : Set U}

theorem AreMixtures.splits_and_sum_le (hF : AreMixtures p F) : ∃ C, ∀ x, Splits p (IsNil p) (F x) ∧
    ∀ s : Finset (Curvature p U), ∑ ω ∈ s, supNorm (component ω (F x)) ≤ C := by
  obtain ⟨K, hK, hG, h⟩ := hF
  obtain ⟨C, hC⟩ := hG.bounded
  have := isCompact_iff_compactSpace.1 hK
  let _ : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  have hm (y) : Measurable fun G : K => G.1 y := ((continuous_apply y).comp continuous_subtype_val).measurable
  refine ⟨C, fun x => ?_⟩
  obtain ⟨ν, _, h⟩ := exists_integral_of_mem_hull (F := F x) (g := ((↑) : K → U → ℂ)) continuous_subtype_val
    (by simpa using h x 0)
  rw [h]
  exact ⟨hG.splits hm ν, fun s => by simpa using hG.sum_supNorm_le hm ν hC s⟩

theorem AreMixtures.splits (hF : AreMixtures p F) (x : X) : Splits p (IsNil p) (F x) :=
  (hF.splits_and_sum_le.choose_spec x).1

theorem AreMixtures.isAlmostNil (hF : AreMixtures p F) (x : X) : IsAlmostNil p (F x) :=
  ⟨hF.bounded.imp fun _ h => h x, (hF.splits x).imp fun _ => .imp_right Negligible.tendsto⟩

theorem AreMixtures.sum_supNorm_le (hF : AreMixtures p F) :
    ∃ C, ∀ x (s : Finset (Curvature p U)), ∑ ω ∈ s, supNorm (component ω (F x)) ≤ C :=
  hF.splits_and_sum_le.imp fun _ h x => (h x).2

theorem IsMixtureSupport.conull_or_negligible (h : IsMixtureSupport p S) :
    S ∈ conull U ∨ ∃ F, Negligible p F ∧ ∃ c > 0, ∀ y ∈ S, c ≤ ‖F y‖ := by
  obtain ⟨F, hF, ⟨c, hc, h₁⟩, h₀⟩ := h
  obtain ⟨G, hG, hn⟩ := AreMixtures.splits hF ()
  have closed : IsClosed {z : ℂ | c ≤ ‖z‖} := isClosed_le continuous_const continuous_norm
  have both := closed.union (isClosed_singleton (x := 0))
  have mem := (AreMixtures.isAlmostNil hF ()).nilPart_mem both (.of_forall fun y => (em _).imp (h₁ y) (h₀ y))
  rw [hG.nilPart_eq hn.tendsto] at mem
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 hG.isPreconnected _ _ closed isClosed_singleton
    (closure_minimal (Set.range_subset_iff.2 mem) both)
    (by rw [Set.inter_singleton_eq_empty.2 (by simpa), Set.inter_empty])).imp (fun h => ?_) fun h => ?_
  · filter_upwards [Metric.tendsto_nhds.1 hn.tendsto c hc] with y hy
    exact by_contra fun hS => hy.not_ge (by simpa [h₀ y hS] using h (subset_closure ⟨y, rfl⟩))
  · have zero (y) : G y = 0 := h (subset_closure ⟨y, rfl⟩)
    exact ⟨F, by simpa [zero] using hn, c, hc, h₁⟩

theorem IsMixtureSupport.conull_or_null (h : IsMixtureSupport p S) : S ∈ conull U ∨ Sᶜ ∈ conull U :=
  h.conull_or_negligible.imp_right fun ⟨_, hF, c, hc, h⟩ =>
    (Metric.tendsto_nhds.1 hF.tendsto c hc).mono fun y hy hS => hy.not_ge (by simpa using h y hS)

theorem IsMixtureSupport.conull_of_isDiffuse (h : IsMixtureSupport p S) (hZ : IsDiffuse ℚ_[p] Z) (hZS : Z ⊆ S) :
    S ∈ conull U :=
  h.conull_or_negligible.resolve_right fun ⟨_, hF, _, hc, h⟩ =>
    let ⟨y, hy, hle⟩ := hF.exists_norm_le hZ (half_pos hc)
    (half_lt_self hc).not_ge ((h y (hZS hy)).trans hle)

end MainClauses.AnabelianReciprocity.Forms.Theta.Nil
