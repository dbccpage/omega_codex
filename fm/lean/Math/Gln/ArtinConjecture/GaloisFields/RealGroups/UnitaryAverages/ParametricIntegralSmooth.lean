import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.MeasureTheory.Function.LocallyIntegrable
set_option autoImplicit false
set_option linter.unusedSectionVars false
open MeasureTheory Metric Topology Filter Set
open scoped ContDiff

namespace ArtinGaloisProofs.a5x_avg2

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup M] [NormedSpace ℝ M]
  {K : Type} [TopologicalSpace K] [MeasurableSpace K]

noncomputable def parametricIntegral₂ (ν : Measure K) (ι : K → M) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Ψ : E × M → F) : E → F := fun x => ∫ k, Ψ (x, ι k) ∂ν

lemma tube {W : Set (E × M)} (hW : IsOpen W) {S : Set M} (hS : IsCompact S) {x₀ : E}
    (h : ∀ m ∈ S, (x₀, m) ∈ W) : ∃ δ > 0, ∀ x ∈ ball x₀ δ, ∀ m ∈ S, (x, m) ∈ W := by
  have hc : IsCompact (({x₀} : Set E) ×ˢ S) := isCompact_singleton.prod hS
  have hsub : ({x₀} : Set E) ×ˢ S ⊆ W := by
    rintro ⟨a, m⟩ ⟨ha, hm⟩
    rw [Set.mem_singleton_iff] at ha
    subst ha
    exact h m hm
  obtain ⟨δ, hδ, hth⟩ := hc.exists_thickening_subset_open hW hsub
  refine ⟨δ, hδ, fun x hx m hm => hth ?_⟩
  rw [mem_thickening_iff]
  refine ⟨(x₀, m), ⟨rfl, hm⟩, ?_⟩
  rw [Prod.dist_eq, dist_self]
  simpa [max_eq_left dist_nonneg] using hx

lemma integrable_of_cont (hK : CompactSpace K) (hO : OpensMeasurableSpace K) (h2 : SecondCountableTopology K) (ν : Measure K) [IsFiniteMeasure ν] {F : Type} [NormedAddCommGroup F]
    {f : K → F} (hf : Continuous f) : Integrable f ν := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall fun k => hC k trivial)

lemma hasFDerivAt_parametricIntegral (hK : CompactSpace K) (hO : OpensMeasurableSpace K) (h2 : SecondCountableTopology K) (ν : Measure K) [IsFiniteMeasure ν] {ι : K → M} (hι : Continuous ι)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {W : Set (E × M)} (hW : IsOpen W) {Ψ : E × M → F} (hΨ : ContDiffOn ℝ 1 Ψ W)
    {x₀ : E} (hx₀ : ∀ k, (x₀, ι k) ∈ W) :
    HasFDerivAt (parametricIntegral₂ ν ι Ψ)
      (parametricIntegral₂ ν ι (fun p => (fderiv ℝ Ψ p).comp (ContinuousLinearMap.inl ℝ E M)) x₀) x₀ := by
  set Ψ' : E × M → E →L[ℝ] F := fun p => (fderiv ℝ Ψ p).comp (ContinuousLinearMap.inl ℝ E M) with hΨ'def
  have hc' : ContinuousOn Ψ' W :=
    (hΨ.continuousOn_fderiv_of_isOpen hW le_rfl).clm_comp continuousOn_const
  have hS : IsCompact (range ι) := isCompact_range hι
  have hc0 : IsCompact (({x₀} : Set E) ×ˢ range ι) := isCompact_singleton.prod hS
  have hsub0 : ({x₀} : Set E) ×ˢ range ι ⊆ W := by
    rintro ⟨a, m⟩ ⟨ha, ⟨k, rfl⟩⟩
    rw [Set.mem_singleton_iff] at ha
    subst ha
    exact hx₀ k
  obtain ⟨C, hC⟩ := hc0.exists_bound_of_continuousOn (hc'.mono hsub0)
  set W' : Set (E × M) := W ∩ Ψ' ⁻¹' {y | ‖y‖ < C + 1}
  have hW' : IsOpen W' := hc'.isOpen_inter_preimage hW (isOpen_lt continuous_norm continuous_const)
  obtain ⟨δ, hδ, hT⟩ := tube hW' hS (x₀ := x₀) (by
    rintro m ⟨k, rfl⟩
    exact ⟨hx₀ k, lt_of_le_of_lt (hC (x₀, ι k) ⟨rfl, k, rfl⟩) (lt_add_one C)⟩)
  have hmem : ∀ x ∈ ball x₀ δ, ∀ k, (x, ι k) ∈ W' := fun x hx k => hT x hx (ι k) ⟨k, rfl⟩
  have hcontF : ∀ x ∈ ball x₀ δ, Continuous fun k => Ψ (x, ι k) := fun x hx =>
    hΨ.continuousOn.comp_continuous (continuous_const.prodMk hι) fun k => (hmem x hx k).1
  have hcontF' : Continuous fun k => Ψ' (x₀, ι k) :=
    hc'.comp_continuous (continuous_const.prodMk hι) fun k => hx₀ k
  have hx₀b : x₀ ∈ ball x₀ δ := mem_ball_self hδ
  show HasFDerivAt (fun x => ∫ k, Ψ (x, ι k) ∂ν) (∫ k, Ψ' (x₀, ι k) ∂ν) x₀
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ => C + 1)
    (F := fun x k => Ψ (x, ι k)) (F' := fun x k => Ψ' (x, ι k))
    (ball_mem_nhds x₀ hδ) ?_ (integrable_of_cont hK hO h2 ν (hcontF x₀ hx₀b))
    hcontF'.aestronglyMeasurable ?_ (integrable_const _) ?_
  · exact Filter.mem_of_superset (ball_mem_nhds x₀ hδ) fun x hx => (hcontF x hx).aestronglyMeasurable
  · exact Eventually.of_forall fun k x hx => le_of_lt (hmem x hx k).2
  · refine Eventually.of_forall fun k x hx => ?_
    have hw : (x, ι k) ∈ W := (hmem x hx k).1
    have hd : HasFDerivAt Ψ (fderiv ℝ Ψ (x, ι k)) (x, ι k) :=
      ((hΨ.differentiableOn one_ne_zero _ hw).differentiableAt (hW.mem_nhds hw)).hasFDerivAt
    exact hd.comp x (hasFDerivAt_prodMk_left x (ι k))

lemma contDiffOn_parametricIntegral_nat (hK : CompactSpace K) (hO : OpensMeasurableSpace K) (h2 : SecondCountableTopology K) (ν : Measure K) [IsFiniteMeasure ν] {ι : K → M} (hι : Continuous ι)
    {U : Set E} (hU : IsOpen U) {W : Set (E × M)} (hW : IsOpen W) (hUW : ∀ x ∈ U, ∀ k, (x, ι k) ∈ W) :
    ∀ n : ℕ, ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (Ψ : E × M → F),
      ContDiffOn ℝ ∞ Ψ W → ContDiffOn ℝ n (parametricIntegral₂ ν ι Ψ) U := by
  intro n
  induction n with
  | zero =>
    intro F _ _ _ Ψ hΨ
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun x hx => (hasFDerivAt_parametricIntegral hK hO h2 ν hι hW (hΨ.of_le (by simp)) (hUW x hx)).continuousAt.continuousWithinAt
  | succ n ih =>
    intro F _ _ _ Ψ hΨ
    have hΨ' : ContDiffOn ℝ ∞ (fun p => (fderiv ℝ Ψ p).comp (ContinuousLinearMap.inl ℝ E M)) W :=
      (hΨ.fderiv_of_isOpen hW (by simp)).clm_comp contDiffOn_const
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun x hx => (hasFDerivAt_parametricIntegral hK hO h2 ν hι hW (hΨ.of_le (by simp)) (hUW x hx)).differentiableAt.differentiableWithinAt,
      fun h => absurd h (by simp), ?_⟩
    exact (ih (E →L[ℝ] F) _ hΨ').congr fun x hx => (hasFDerivAt_parametricIntegral hK hO h2 ν hι hW (hΨ.of_le (by simp)) (hUW x hx)).fderiv

lemma contDiffOn_parametricIntegral (hK : CompactSpace K) (hO : OpensMeasurableSpace K) (h2 : SecondCountableTopology K) (ν : Measure K) [IsFiniteMeasure ν] {ι : K → M} (hι : Continuous ι)
    {U : Set E} (hU : IsOpen U) {W : Set (E × M)} (hW : IsOpen W) (hUW : ∀ x ∈ U, ∀ k, (x, ι k) ∈ W)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {Ψ : E × M → F}
    (hΨ : ContDiffOn ℝ ∞ Ψ W) : ContDiffOn ℝ ∞ (parametricIntegral₂ ν ι Ψ) U :=
  contDiffOn_infty.2 fun n => contDiffOn_parametricIntegral_nat hK hO h2 ν hι hU hW hUW n F Ψ hΨ

end ArtinGaloisProofs.a5x_avg2
