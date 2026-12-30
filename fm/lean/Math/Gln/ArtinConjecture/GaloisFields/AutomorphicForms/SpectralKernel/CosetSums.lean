import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeMonomial.FreeActionOrbitIntegrals
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SpectralMeasureLocalStep
section grp
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem exists_reps {U U0 : Subgroup G} (hc : IsCompact (U : Set G)) (ho : IsOpen (U0 : Set G)) (hle : U0 ≤ U) :
    ∃ Q : Finset G, (∀ q ∈ Q, q ∈ U) ∧ (∀ s ∈ U, ∃ q ∈ Q, q⁻¹ * s ∈ U0) ∧
      ∀ q ∈ Q, ∀ q' ∈ Q, q⁻¹ * q' ∈ U0 → q = q' := by
  haveI : CompactSpace U := isCompact_iff_compactSpace.mp hc
  let U1 : Subgroup U := U0.subgroupOf U
  have h1 : IsOpen (U1 : Set U) := ho.preimage continuous_subtype_val
  haveI : Finite (U ⧸ U1) := Subgroup.quotient_finite_of_isOpen U1 h1
  haveI : Fintype (U ⧸ U1) := Fintype.ofFinite _
  refine ⟨Finset.univ.image fun δ : U ⧸ U1 => ((Quotient.out δ : U) : G), ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨δ, -, rfl⟩ := Finset.mem_image.1 hq
    exact (Quotient.out δ).2
  · intro s hs
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ((⟨s, hs⟩ : U) : U ⧸ U1)), ?_⟩
    have e : ((Quotient.out ((⟨s, hs⟩ : U) : U ⧸ U1) : U) : U ⧸ U1) = ((⟨s, hs⟩ : U) : U ⧸ U1) :=
      Quotient.out_eq' _
    have := (QuotientGroup.eq (s := U1)).1 e
    simpa [U1, Subgroup.mem_subgroupOf] using this
  · intro q hq q' hq' e
    obtain ⟨δ, -, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨δ', -, rfl⟩ := Finset.mem_image.1 hq'
    have : ((Quotient.out δ : U) : U ⧸ U1) = ((Quotient.out δ' : U) : U ⧸ U1) :=
      (QuotientGroup.eq (s := U1)).2 (by simpa [U1, Subgroup.mem_subgroupOf] using e)
    have e1 : δ = δ' := by rw [← QuotientGroup.out_eq' δ, ← QuotientGroup.out_eq' δ']; exact this
    rw [e1]

theorem exists_rightCoset_representatives {V : Subgroup G} (ho : IsOpen (V : Set G)) {Ω : Set G} (hc : IsCompact Ω)
    (hΩ : ∀ v ∈ V, ∀ y ∈ Ω, v * y ∈ Ω) :
    ∃ T : Finset G, (∀ t ∈ T, t ∈ Ω) ∧ (∀ y ∈ Ω, ∃ t ∈ T, y * t⁻¹ ∈ V) ∧
      ∀ t ∈ T, ∀ t' ∈ T, t * t'⁻¹ ∈ V → t = t' := by
  obtain ⟨T, h1, h2⟩ := CyclicBaseChange.E.FreeActionSection.reps ho hc
  refine ⟨T.filter (· ∈ Ω), fun t ht => (Finset.mem_filter.1 ht).2, fun y hy => ?_,
    fun t ht t' ht' e => h2 t (Finset.mem_filter.1 ht).1 t' (Finset.mem_filter.1 ht').1 e⟩
  obtain ⟨t, ht, e⟩ := h1 y hy
  refine ⟨t, Finset.mem_filter.2 ⟨ht, ?_⟩, e⟩
  have := hΩ _ (V.inv_mem e) y hy
  simpa using this

theorem sum_rightCosetClass {V : Subgroup G} {Ω : Set G} {T : Finset G} (hT : ∀ t ∈ T, t ∈ Ω)
    (hcov : ∀ y ∈ Ω, ∃ t ∈ T, y * t⁻¹ ∈ V) (hd : ∀ t ∈ T, ∀ t' ∈ T, t * t'⁻¹ ∈ V → t = t')
    (hΩ : ∀ v ∈ V, ∀ y ∈ Ω, v * y ∈ Ω) {M : Type} [AddCommMonoid M] (F : G → M)
    (hF : ∀ v ∈ V, ∀ y, F (v * y) = F y) (s : G) :
    ∑ t ∈ T, (if s * t⁻¹ ∈ V then F t else 0) = if s ∈ Ω then F s else 0 := by
  by_cases hs : s ∈ Ω
  · rw [if_pos hs]
    obtain ⟨t0, ht0, e0⟩ := hcov s hs
    rw [Finset.sum_eq_single t0 (fun t ht n => by
      rw [if_neg]
      intro e
      refine n (hd t ht t0 ht0 ?_)
      have : t * t0⁻¹ = (s * t⁻¹)⁻¹ * (s * t0⁻¹) := by group
      rw [this]; exact V.mul_mem (V.inv_mem e) e0) (fun h => absurd ht0 h), if_pos e0]
    have := hF _ e0 t0
    rw [show s * t0⁻¹ * t0 = s by group] at this
    exact this.symm
  · rw [if_neg hs]
    refine Finset.sum_eq_zero fun t ht => if_neg fun e => hs ?_
    have := hΩ _ e t (hT t ht)
    rwa [show s * t⁻¹ * t = s by group] at this

theorem sum_leftCoset_ite_eq {W : Subgroup G} {Ω : Set G} {Q : Finset G} (hQ : ∀ q ∈ Q, q ∈ Ω)
    (hcov : ∀ y ∈ Ω, ∃ q ∈ Q, q⁻¹ * y ∈ W) (hd : ∀ q ∈ Q, ∀ q' ∈ Q, q⁻¹ * q' ∈ W → q = q')
    (hΩ : ∀ v ∈ W, ∀ y ∈ Ω, y * v ∈ Ω) {M : Type} [AddCommMonoid M] (F : G → M)
    (hF : ∀ v ∈ W, ∀ y, F (y * v) = F y) (s : G) :
    ∑ q ∈ Q, (if q⁻¹ * s ∈ W then F q else 0) = if s ∈ Ω then F s else 0 := by
  by_cases hs : s ∈ Ω
  · rw [if_pos hs]
    obtain ⟨q0, hq0, e0⟩ := hcov s hs
    rw [Finset.sum_eq_single q0 (fun q hq n => by
      rw [if_neg]
      intro e
      refine n (hd q hq q0 hq0 ?_)
      have : q⁻¹ * q0 = (q⁻¹ * s) * (q0⁻¹ * s)⁻¹ := by group
      rw [this]; exact W.mul_mem e (W.inv_mem e0)) (fun h => absurd hq0 h), if_pos e0]
    have := hF _ e0 q0
    rw [show q0 * (q0⁻¹ * s) = s by group] at this
    exact this.symm
  · rw [if_neg hs]
    refine Finset.sum_eq_zero fun q hq => if_neg fun e => hs ?_
    have := hΩ _ e q (hQ q hq)
    rwa [show q * (q⁻¹ * s) = s by group] at this
end grp

section meas
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [T2Space G]

theorem integral_sum_leftCoset_ite (μ : Measure G) [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ] {W : Subgroup G}
    (hW : IsOpen (W : Set G)) (hc : IsCompact (W : Set G)) (Q : Finset G) (f : G → ℂ) :
    ∫ x, ∑ q ∈ Q, (if q⁻¹ * x ∈ W then f q else 0) ∂μ = (μ.real W : ℂ) * ∑ q ∈ Q, f q := by
  let F : G → ℂ := (W : Set G).indicator fun _ => 1
  have eF : ∀ x, F x = if x ∈ W then 1 else 0 := fun x => by
    simp only [F, Set.indicator_apply, SetLike.mem_coe]
  have iF : Integrable F μ := (integrable_indicator_iff hW.measurableSet).2 (continuousOn_const.integrableOn_compact hc)
  have vF : ∫ x, F x ∂μ = (μ.real W : ℂ) := by
    rw [integral_indicator hW.measurableSet]
    simp
  have e : ∀ q, ∫ x, (if q⁻¹ * x ∈ W then f q else 0) ∂μ = (μ.real W : ℂ) * f q := fun q => by
    have : (fun x => if q⁻¹ * x ∈ W then f q else 0) = fun x => F (q⁻¹ * x) * f q := funext fun x => by
      rw [eF]; split_ifs <;> simp
    rw [this, integral_mul_const, integral_mul_left_eq_self (fun x => F x) q⁻¹, vF]
  rw [integral_finsetSum, Finset.mul_sum]
  · exact Finset.sum_congr rfl fun q _ => e q
  · intro q _
    have : (fun x => if q⁻¹ * x ∈ W then f q else 0) = fun x => F (q⁻¹ * x) * f q := funext fun x => by
      rw [eF]; split_ifs <;> simp
    rw [this]
    exact (iF.comp_mul_left q⁻¹).mul_const _
end meas
end ArtinGaloisProofs.SpectralMeasureLocalStep
