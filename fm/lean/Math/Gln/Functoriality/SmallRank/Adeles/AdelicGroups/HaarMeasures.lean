import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.TestFunctionHypotheses
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.LocalHypotheses
section
open NumberField IsDedekindDomain MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
section gen
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [MeasurableSpace H] [BorelSpace H]
theorem normalizedHaar_spec {B K : Set H} (hK : IsCompact K) (h : B ⊆ K) (h' : (interior B).Nonempty) :
    (normalizedHaar H B).IsHaarMeasure ∧ normalizedHaar H B B = 1 := by
  have h0 : (haar : Measure H) B ≠ 0 := (measure_pos_of_nonempty_interior _ h').ne'
  have h1 : (haar : Measure H) B ≠ ⊤ := ((measure_mono h).trans_lt hK.measure_lt_top).ne
  refine Classical.epsilon_spec (p := fun μ : Measure H => μ.IsHaarMeasure ∧ μ B = 1)
    ⟨((haar : Measure H) B)⁻¹ • haar, IsHaarMeasure.smul _ (by simpa) (by simpa), ?_⟩
  simp [ENNReal.inv_mul_cancel h0 h1]
theorem normalizedHaar_spec_of_isCompact_isOpen {B : Set H} (hK : IsCompact B) (ho : IsOpen B) (h : B.Nonempty) :
    (normalizedHaar H B).IsHaarMeasure ∧ normalizedHaar H B B = 1 := normalizedHaar_spec hK le_rfl (by rwa [ho.interior_eq])
instance haarAny_haar : (haarAny H).IsHaarMeasure :=
  Classical.epsilon_spec (p := fun μ : Measure H => μ.IsHaarMeasure) ⟨haar, inferInstance⟩
instance haarN_univ_haar [CompactSpace H] : (normalizedHaar H Set.univ).IsHaarMeasure :=
  (normalizedHaar_spec_of_isCompact_isOpen isCompact_univ isOpen_univ Set.univ_nonempty).1
instance haarN_univ_prob [CompactSpace H] : IsProbabilityMeasure (normalizedHaar H Set.univ) :=
  ⟨(normalizedHaar_spec_of_isCompact_isOpen isCompact_univ isOpen_univ Set.univ_nonempty).2⟩
variable [SecondCountableTopology H]
theorem haar_eq_smul (μ ν : Measure H) [μ.IsHaarMeasure] [ν.IsHaarMeasure] :
    ∃ c : ℝ≥0, c ≠ 0 ∧ μ = c • ν :=
  ⟨_, (haarScalarFactor_pos_of_isHaarMeasure μ ν).ne', isMulLeftInvariant_eq_smul μ ν⟩
theorem haar_unique (μ ν : Measure H) [μ.IsHaarMeasure] [ν.IsHaarMeasure] {B : Set H}
    (h : μ B = ν B) (h0 : ν B ≠ 0) (h1 : ν B ≠ ⊤) : μ = ν := by
  obtain ⟨c, -, rfl⟩ := haar_eq_smul μ ν
  have : (c : ℝ≥0∞) * ν B = 1 * ν B := by simpa using h
  rw [ENNReal.mul_left_inj h0 h1, ENNReal.coe_eq_one] at this
  simp [this]
theorem eq_normalizedHaar_of_measure_eq_one (μ : Measure H) [μ.IsHaarMeasure] {B : Set H} (h : μ B = 1) : μ = normalizedHaar H B := by
  have := Classical.epsilon_spec (p := fun μ : Measure H => μ.IsHaarMeasure ∧ μ B = 1)
    ⟨μ, inferInstance, h⟩
  have _ : (normalizedHaar H B).IsHaarMeasure := this.1
  have e : normalizedHaar H B B = 1 := this.2
  exact haar_unique _ _ (h.trans e.symm) (by simp [e]) (by simp [e])
theorem haar_right_of_set (μ : Measure H) [μ.IsHaarMeasure] {B : Set H} (hB : MeasurableSet B)
    (h0 : μ B ≠ 0) (h1 : μ B ≠ ⊤) {k : H} (hk : μ ((· * k) ⁻¹' B) = μ B) : μ.map (· * k) = μ :=
  haar_unique _ _ (by rw [map_apply (measurable_mul_const k) hB, hk]) h0 h1
theorem haar_right_of_mem (μ : Measure H) [μ.IsHaarMeasure] {K : Subgroup H}
    (hc : IsCompact (K : Set H)) (ho : IsOpen (K : Set H)) {k : H} (hk : k ∈ K) :
    μ.map (· * k) = μ := by
  refine haar_right_of_set μ ho.measurableSet (ho.measure_ne_zero μ ⟨1, K.one_mem⟩)
    hc.measure_lt_top.ne ?_
  congr 1; ext x; exact K.mul_mem_cancel_right hk
instance haar_right_compact [CompactSpace H] (μ : Measure H) [μ.IsHaarMeasure] :
    μ.IsMulRightInvariant :=
  ⟨fun k => haar_right_of_mem μ (K := ⊤) isCompact_univ isOpen_univ (Subgroup.mem_top k)⟩
theorem haar_inv_of_right (μ : Measure H) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] :
    μ.IsInvInvariant := by
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : H)
  have hB : K ∩ K⁻¹ ∈ 𝓝 (1 : H) := inter_mem hK1 (inv_mem_nhds_one H hK1)
  have hU : IsOpen (interior (K ∩ K⁻¹)) := isOpen_interior
  have : μ.inv.IsHaarMeasure := by
    have : IsFiniteMeasureOnCompacts μ.inv := ⟨fun K hK => by
      rw [inv_apply]; exact hK.inv.measure_lt_top⟩
    exact {}
  refine ⟨haar_unique _ _ (B := interior (K ∩ K⁻¹)) ?_
    (hU.measure_ne_zero μ ⟨1, mem_interior_iff_mem_nhds.2 hB⟩)
    ((measure_mono (interior_subset.trans Set.inter_subset_left)).trans_lt hK.measure_lt_top).ne⟩
  rw [inv_apply]; congr 1
  have := (Homeomorph.inv H).preimage_interior (K ∩ K⁻¹)
  simpa [Set.inter_comm] using this
instance haar_inv_compact [CompactSpace H] (μ : Measure H) [μ.IsHaarMeasure] : μ.IsInvInvariant :=
  haar_inv_of_right μ
theorem haar_comap_open (μ : Measure H) [μ.IsHaarMeasure] {K : Subgroup H}
    (ho : IsOpen (K : Set H)) : (μ.comap (Subtype.val : K → H)).IsHaarMeasure :=
  haveI : BorelSpace K := Subtype.borelSpace (K : Set H)
  IsHaarMeasure.comap (mH := inferInstance) μ (f := K.subtype) ho.isOpenEmbedding_subtypeVal
theorem comap_eq_normalizedHaar_univ (μ : Measure H) [μ.IsHaarMeasure] {K : Subgroup H} (ho : IsOpen (K : Set H))
    (hc : IsCompact (K : Set H)) (h : μ K = 1) :
    μ.comap (Subtype.val : K → H) = normalizedHaar K Set.univ := by
  have := haar_comap_open μ ho
  have : CompactSpace K := isCompact_iff_compactSpace.1 hc
  refine eq_normalizedHaar_of_measure_eq_one _ ?_
  refine ((MeasurableEmbedding.subtype_coe ho.measurableSet).comap_apply μ _).trans ?_
  simpa
theorem setIntegral_K {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure H)
    [μ.IsHaarMeasure] {K : Subgroup H} (ho : IsOpen (K : Set H)) (hc : IsCompact (K : Set H))
    (h : μ K = 1) (f : H → E) : ∫ g in K, f g ∂μ = ∫ k : K, f k ∂normalizedHaar K Set.univ := by
  rw [← comap_eq_normalizedHaar_univ μ ho hc h]; exact (integral_subtype_comap ho.measurableSet f).symm
theorem setLIntegral_K (μ : Measure H)
    [μ.IsHaarMeasure] {K : Subgroup H} (ho : IsOpen (K : Set H)) (hc : IsCompact (K : Set H))
    (h : μ K = 1) (f : H → ℝ≥0∞) : ∫⁻ g in K, f g ∂μ = ∫⁻ k : K, f k ∂normalizedHaar K Set.univ := by
  rw [← comap_eq_normalizedHaar_univ μ ho hc h]; exact (lintegral_subtype_comap ho.measurableSet f).symm
theorem haar_prod {H' : Type} [Group H'] [TopologicalSpace H'] [IsTopologicalGroup H']
    [LocallyCompactSpace H'] [MeasurableSpace H'] [BorelSpace H'] [SecondCountableTopology H']
    (μ : Measure (H × H')) [μ.IsHaarMeasure] (ν : Measure H) (ν' : Measure H') [ν.IsHaarMeasure]
    [ν'.IsHaarMeasure] : ∃ c : ℝ≥0, c ≠ 0 ∧ μ = c • ν.prod ν' := haar_eq_smul _ _
theorem haar_prod' {H' : Type} [Group H'] [TopologicalSpace H'] [IsTopologicalGroup H']
    [LocallyCompactSpace H'] [MeasurableSpace H'] [BorelSpace H'] [SecondCountableTopology H']
    (μ : Measure (H × H')) [μ.IsHaarMeasure] (ν : Measure H) [ν.IsHaarMeasure] :
    ∃ ν' : Measure H', ν'.IsHaarMeasure ∧ μ = ν.prod ν' := by
  obtain ⟨c, hc, e⟩ := haar_prod μ ν (haar : Measure H')
  exact ⟨c • haar, IsHaarMeasure.nnreal_smul _ hc, by
    rw [e, ENNReal.smul_def, ENNReal.smul_def, prod_smul_right]⟩
theorem haar_pi {ι : Type} [Fintype ι] {G : ι → Type} [∀ i, Group (G i)]
    [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)] [∀ i, LocallyCompactSpace (G i)]
    [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)] [∀ i, SecondCountableTopology (G i)]
    (μ : Measure (∀ i, G i)) [μ.IsHaarMeasure] (ν : ∀ i, Measure (G i)) [∀ i, (ν i).IsHaarMeasure] :
    ∃ c : ℝ≥0, c ≠ 0 ∧ μ = c • Measure.pi ν := haar_eq_smul _ _
end gen
section add
variable {H : Type} [AddGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H]
  [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
theorem normalizedAddHaar_spec {B K : Set H} (hK : IsCompact K) (h : B ⊆ K) (h' : (interior B).Nonempty) :
    (normalizedAddHaar H B).IsAddHaarMeasure ∧ normalizedAddHaar H B B = 1 := by
  have h0 : (addHaar : Measure H) B ≠ 0 := (measure_pos_of_nonempty_interior _ h').ne'
  have h1 : (addHaar : Measure H) B ≠ ⊤ := ((measure_mono h).trans_lt hK.measure_lt_top).ne
  refine Classical.epsilon_spec (p := fun μ : Measure H => μ.IsAddHaarMeasure ∧ μ B = 1)
    ⟨((addHaar : Measure H) B)⁻¹ • addHaar, IsAddHaarMeasure.smul _ (by simpa) (by simpa), ?_⟩
  simp [ENNReal.inv_mul_cancel h0 h1]
variable [SecondCountableTopology H]
theorem addHaar_eq_smul (μ ν : Measure H) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] :
    ∃ c : ℝ≥0, c ≠ 0 ∧ μ = c • ν :=
  ⟨_, (addHaarScalarFactor_pos_of_isAddHaarMeasure μ ν).ne', isAddLeftInvariant_eq_smul μ ν⟩
theorem addHaar_unique (μ ν : Measure H) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] {B : Set H}
    (h : μ B = ν B) (h0 : ν B ≠ 0) (h1 : ν B ≠ ⊤) : μ = ν := by
  obtain ⟨c, -, rfl⟩ := addHaar_eq_smul μ ν
  have : (c : ℝ≥0∞) * ν B = 1 * ν B := by simpa using h
  rw [ENNReal.mul_left_inj h0 h1, ENNReal.coe_eq_one] at this
  simp [this]
end add
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ι : Type} [Fintype ι] [DecidableEq ι]
example : (normalizedHaar (Kv n v) Set.univ).IsHaarMeasure := inferInstance
example : IsProbabilityMeasure (normalizedHaar (Kv n v) Set.univ) := inferInstance
example : (normalizedHaar (Kv n v) Set.univ).IsMulRightInvariant := inferInstance
example : (normalizedHaar (Kv n v) Set.univ).IsInvInvariant := inferInstance
example : IsProbabilityMeasure (normalizedHaar (IntegralGLSubgroup v ι) Set.univ) := inferInstance
example : IsProbabilityMeasure (normalizedHaar (Kre n) Set.univ) := inferInstance
example : (haarAny (unipotentRadicalSp (n := n) (wtB n) ℝ)).IsHaarMeasure := inferInstance
example : (haarAny (unipotentRadicalSp (n := n) (wtB n) (Fv F v))).IsHaarMeasure := inferInstance
example [IsTotallyReal F] (S0 : Finset (Pl F)) : (haarAny (SAdicSymplecticGroup F S0 n)).IsHaarMeasure := inferInstance
instance haarGL_haar : (normalizedHaar (GL ι (Fv F v)) (IntegralGLSubgroup v ι)).IsHaarMeasure :=
  (normalizedHaar_spec_of_isCompact_isOpen integralGLSubgroup_compact integralGLSubgroup_open ⟨1, one_mem _⟩).1
theorem haarGL_K : normalizedHaar (GL ι (Fv F v)) (IntegralGLSubgroup v ι) (IntegralGLSubgroup v ι) = 1 :=
  (normalizedHaar_spec_of_isCompact_isOpen integralGLSubgroup_compact integralGLSubgroup_open ⟨1, one_mem _⟩).2
instance isHaarMeasure_normalizedHaar_symplectic : (normalizedHaar (Sp n (Fv F v)) (Kv n v)).IsHaarMeasure :=
  (normalizedHaar_spec_of_isCompact_isOpen isCompact_integralSp isOpen_Kv ⟨1, one_mem _⟩).1
theorem haarSymplectic_maximalCompact_eq_one : normalizedHaar (Sp n (Fv F v)) (Kv n v) (Kv n v) = 1 :=
  (normalizedHaar_spec_of_isCompact_isOpen isCompact_integralSp isOpen_Kv ⟨1, one_mem _⟩).2
theorem isOpen_unipotentRadicalGL_integral (wt : ι → ℤ) : IsOpen {u : unipotentRadicalGL wt (Fv F v) | u.1 ∈ IntegralGLSubgroup v ι} :=
  integralGLSubgroup_open.preimage continuous_subtype_val
theorem isCompact_unipotentRadicalGL_integral (wt : ι → ℤ) : IsCompact {u : unipotentRadicalGL wt (Fv F v) | u.1 ∈ IntegralGLSubgroup v ι} :=
  (isClosed_unipotentRadicalGL wt).isClosedEmbedding_subtypeVal.isCompact_preimage integralGLSubgroup_compact
instance haarRadGL_haar (wt : ι → ℤ) :
    (normalizedHaar (unipotentRadicalGL wt (Fv F v)) {u | u.1 ∈ IntegralGLSubgroup v ι}).IsHaarMeasure :=
  (normalizedHaar_spec_of_isCompact_isOpen (isCompact_unipotentRadicalGL_integral wt) (isOpen_unipotentRadicalGL_integral wt) ⟨1, one_mem (IntegralGLSubgroup v ι)⟩).1
theorem haarRadGL_K (wt : ι → ℤ) :
    normalizedHaar (unipotentRadicalGL wt (Fv F v)) {u | u.1 ∈ IntegralGLSubgroup v ι} {u | u.1 ∈ IntegralGLSubgroup v ι} = 1 :=
  (normalizedHaar_spec_of_isCompact_isOpen (isCompact_unipotentRadicalGL_integral wt) (isOpen_unipotentRadicalGL_integral wt) ⟨1, one_mem (IntegralGLSubgroup v ι)⟩).2
instance symBorel : BorelSpace (Sym n (Fv F v)) := ⟨rfl⟩
theorem symmetricVolume_spec : (volU n v).IsAddHaarMeasure ∧ volU n v {b | IsIntegralMatrix₃ v b.1} = 1 :=
  normalizedAddHaar_spec symInt_compact le_rfl (by
    rw [symInt_open.interior_eq]; exact ⟨0, fun i j => by simp⟩)
instance volU_haar : (volU n v).IsAddHaarMeasure := symmetricVolume_spec.1
theorem symmetricVolume_integral_eq_one : volU n v {b | IsIntegralMatrix₃ v b.1} = 1 := symmetricVolume_spec.2
end SymplecticTransfer
end
end
section
open NumberField IsDedekindDomain MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
section isq
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H]
  [BorelSpace H] [SecondCountableTopology H] {Γ U U' : Subgroup H} [LocallyCompactSpace U]
  [LocallyCompactSpace U'] [Countable Γ] {ν ν' : Measure U} {E E' : Set U}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
theorem IsQ.meas_eq (h : IsQ Γ U ν E) (h' : IsQ Γ U ν' E') : ν = ν' := by
  have := h.1; have := h'.1
  obtain ⟨c, hc, e⟩ := haar_eq_smul ν ν'
  have h1 : IsFundamentalDomain (Γ.subgroupOf U) E' ν :=
    h'.2.1.mono (e ▸ smul_absolutelyContinuous)
  exact haar_unique _ _ (B := E') (by rw [← h.2.1.measure_eq h1, h.2.2.1, h'.2.2.1])
    (by simp [h'.2.2.1]) (by simp [h'.2.2.1])
theorem IsQ.integral_eq (h : IsQ Γ U ν E) (h' : IsQ Γ U ν' E') {f : U → X}
    (hf : ∀ γ : U, γ.1 ∈ Γ → ∀ u, f (γ * u) = f u) : ∫ u in E, f u ∂ν = ∫ u in E', f u ∂ν' := by
  have := h.1
  obtain rfl := h.meas_eq h'
  exact h.2.1.setIntegral_eq h'.2.1 fun γ u => hf γ.1 γ.2 u
theorem IsQ.lintegral_eq (h : IsQ Γ U ν E) (h' : IsQ Γ U ν' E') {f : U → ℝ≥0∞}
    (hf : ∀ γ : U, γ.1 ∈ Γ → ∀ u, f (γ * u) = f u) : ∫⁻ u in E, f u ∂ν = ∫⁻ u in E', f u ∂ν' := by
  have := h.1
  obtain rfl := h.meas_eq h'
  exact h.2.1.setLIntegral_eq h'.2.1 f fun γ u => hf γ.1 γ.2 u
theorem IsQ.prob (h : IsQ Γ U ν E) : IsProbabilityMeasure (ν.restrict E) := ⟨by simp [h.2.2.1]⟩
theorem IsQ.integrableOn [T2Space H] (h : IsQ Γ U ν E) {f : U → X} (hf : Continuous f) :
    IntegrableOn f E ν := by
  have := h.1
  obtain ⟨K, hK, hE⟩ := h.2.2.2
  exact (hf.continuousOn.integrableOn_compact hK).mono_set hE
theorem IsQ.transport {Γ' : Subgroup H} (h : IsQ Γ U ν E) (φ : U ≃ₜ U')
    (σ : Γ'.subgroupOf U' ≃ Γ.subgroupOf U) (hφ : ∀ γ u, φ ((σ γ).1 * u) = γ.1 * φ u)
    (hh : (ν.map φ).IsHaarMeasure) : IsQ Γ' U' (ν.map φ) (φ '' E) := by
  obtain ⟨K, hK, hE⟩ := h.2.2.2
  refine ⟨hh, h.2.1.image_of_equiv φ.toEquiv ?_ σ hφ, ?_, φ '' K, hK.image φ.continuous,
    Set.image_mono hE⟩
  · exact (MeasurePreserving.symm φ.toMeasurableEquiv ⟨φ.measurable, rfl⟩).quasiMeasurePreserving
  · rw [φ.measurableEmbedding.map_apply, φ.injective.preimage_image, h.2.2.1]
theorem integral_transport (φ : U ≃ₜ U') (f : U' → X) :
    ∫ u in φ '' E, f u ∂ν.map φ = ∫ u in E, f (φ u) ∂ν := by
  rw [φ.measurableEmbedding.setIntegral_map, φ.injective.preimage_image]
theorem IsQ.isRight (h : IsQ Γ U ν E) : ν.IsMulRightInvariant := by
  have := h.1
  exact ⟨fun u => (h.meas_eq (h.transport (Homeomorph.mulRight u) (Equiv.refl _)
    (fun _ _ => mul_assoc _ _ _) (isHaarMeasure_map_mul_right ν u))).symm⟩
theorem IsQ.integral_mul_right (h : IsQ Γ U ν E) {f : U → X}
    (hf : ∀ γ : U, γ.1 ∈ Γ → ∀ u, f (γ * u) = f u) (x : U) :
    ∫ u in E, f (u * x) ∂ν = ∫ u in E, f u ∂ν := by
  have := h.1
  rw [h.integral_eq (h.transport (Homeomorph.mulRight x) (Equiv.refl _)
    (fun _ _ => mul_assoc _ _ _) (isHaarMeasure_map_mul_right ν x)) hf, integral_transport]; rfl
def conjSubgroupEquiv₂ (g : H) (hU : ∀ u, u ∈ U ↔ g * u * g⁻¹ ∈ U') : U ≃ₜ* U' where
  toFun u := ⟨g * u * g⁻¹, (hU _).1 u.2⟩
  invFun u := ⟨g⁻¹ * u * g, (hU _).2 (by simp [mul_assoc])⟩
  left_inv u := Subtype.ext (by simp [mul_assoc])
  right_inv u := Subtype.ext (by simp [mul_assoc])
  map_mul' u u' := Subtype.ext (by simp [mul_assoc])
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
theorem IsQ.iso {Γ' : Subgroup H} (h : IsQ Γ U ν E) (φ : U ≃ₜ* U')
    (hΓ : ∀ u : U, u.1 ∈ Γ ↔ (φ u).1 ∈ Γ') : IsQ Γ' U' (ν.map φ) (φ '' E) := by
  have := h.1
  refine h.transport φ.toHomeomorph
    ⟨fun γ => ⟨φ.symm γ.1, (hΓ _).2 (by rw [φ.apply_symm_apply]; exact γ.2)⟩, fun γ => ⟨φ γ.1, (hΓ _).1 γ.2⟩,
      fun γ => by simp, fun γ => by simp⟩ (fun γ u => ?_) (φ.isHaarMeasure_map ν)
  change φ (φ.symm γ.1 * u) = γ.1 * φ u
  simp
theorem IsQ.integral_conj {ν' : Measure U'} {E' : Set U'} (h : IsQ Γ U ν E) (h' : IsQ Γ U' ν' E')
    {g : H} (hU : ∀ u, u ∈ U ↔ g * u * g⁻¹ ∈ U') (hΓ : ∀ u ∈ U, u ∈ Γ ↔ g * u * g⁻¹ ∈ Γ)
    {f : H → X} (hf : ∀ γ ∈ Γ, γ ∈ U' → ∀ u ∈ U', f (γ * u) = f u) :
    ∫ u in E, f (g * u.1 * g⁻¹) ∂ν = ∫ u in E', f u.1 ∂ν' := by
  rw [h'.integral_eq (h.iso (conjSubgroupEquiv₂ g hU) fun u => hΓ u.1 u.2) fun γ hγ u => hf _ hγ γ.2 _ u.2]
  exact (integral_transport (conjSubgroupEquiv₂ g hU).toHomeomorph fun u => f u.1).symm
theorem conj_mem_iff {g : H} (hg : g ∈ Γ) (u : H) : u ∈ Γ ↔ g * u * g⁻¹ ∈ Γ := by
  rw [Γ.mul_mem_cancel_right (inv_mem hg), Γ.mul_mem_cancel_left hg]
theorem IsQ.integral_eq_zero (h : IsQ Γ U ν E) {f : U → ℂ}
    (hf : ∀ γ : U, γ.1 ∈ Γ → ∀ u, f (γ * u) = f u) {x : U} {c : ℂ} (hc : c ≠ 1)
    (hx : ∀ u, f (u * x) = c * f u) : ∫ u in E, f u ∂ν = 0 := by
  have h1 := h.integral_mul_right hf x
  simp only [hx, integral_const_mul] at h1
  refine (mul_eq_zero.1 ?_).resolve_left (sub_ne_zero.2 hc)
  rw [sub_mul, h1, one_mul, sub_self]
end isq
section cos
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H]
  [BorelSpace H] (μ : Measure H) [μ.IsHaarMeasure]
theorem exists_coset_reps {J : Subgroup H} (ho : IsOpen (J : Set H)) {B : Set H} (hB : IsCompact B)
    (hJ : ∀ b ∈ B, ∀ j ∈ J, b * j ∈ B) : ∃ T : Finset H, (∀ t ∈ T, t ∈ B) ∧
    (∀ b ∈ B, ∃ t ∈ T, t⁻¹ * b ∈ J) ∧ ∀ t ∈ T, ∀ t' ∈ T, t⁻¹ * t' ∈ J → t = t' := by
  classical
  obtain ⟨T, h1, h2⟩ := cover_cosets ho hB
  refine ⟨T.image fun t => (QuotientGroup.mk t : H ⧸ J).out, ?_, fun b hb => ?_, ?_⟩
  · simp only [Finset.mem_image]; rintro _ ⟨t, ht, rfl⟩
    obtain ⟨j, e⟩ := QuotientGroup.mk_out_eq_mul J t
    rw [e]; exact hJ _ (h1 t ht) _ j.2
  · obtain ⟨t, ht, h⟩ := h2 b hb
    refine ⟨_, Finset.mem_image_of_mem _ ht, ?_⟩
    rw [← QuotientGroup.eq, QuotientGroup.out_eq', QuotientGroup.eq]; exact h
  · simp only [Finset.mem_image]; rintro _ ⟨t, -, rfl⟩ _ ⟨t', -, rfl⟩ h
    rw [← QuotientGroup.eq, QuotientGroup.out_eq', QuotientGroup.out_eq'] at h
    rw [h]
theorem setIntegral_of_reps {J : Subgroup H} (ho : IsOpen (J : Set H)) (hc : μ J ≠ ⊤) {B : Set H}
    (hJ : ∀ b ∈ B, ∀ j ∈ J, b * j ∈ B) {T : Finset H} (h1 : ∀ t ∈ T, t ∈ B)
    (h2 : ∀ b ∈ B, ∃ t ∈ T, t⁻¹ * b ∈ J) (h3 : ∀ t ∈ T, ∀ t' ∈ T, t⁻¹ * t' ∈ J → t = t')
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {f : H → X}
    (hf : ∀ b ∈ B, ∀ j ∈ J, f (b * j) = f b) : ∫ b in B, f b ∂μ = μ.real J • ∑ t ∈ T, f t := by
  have e : B = ⋃ t ∈ T, (fun b => t⁻¹ * b) ⁻¹' J := by
    ext b; simp only [Set.mem_iUnion, Set.mem_preimage]
    exact ⟨fun h => let ⟨t, a, c⟩ := h2 b h; ⟨t, a, c⟩, fun ⟨t, a, c⟩ => by
      simpa using hJ _ (h1 t a) _ c⟩
  have hm : ∀ t : H, MeasurableSet ((fun b => t⁻¹ * b) ⁻¹' J) := fun t =>
    ho.measurableSet.preimage (measurable_const_mul _)
  have hc' : ∀ t ∈ T, Set.EqOn f (fun _ => f t) ((fun b => t⁻¹ * b) ⁻¹' J) := fun t ht b hb => by
    simpa using hf _ (h1 t ht) _ hb
  conv_lhs => rw [e]
  rw [integral_biUnion_finset T (fun t _ => hm t) (fun t ht t' ht' hne => Set.disjoint_left.2
    fun b a a' => hne (h3 t ht t' ht' (by simpa [mul_assoc] using J.mul_mem a (J.inv_mem a'))))
    fun t ht => (integrableOn_const (by rwa [measure_preimage_mul])).congr_fun (hc' t ht).symm (hm t),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [setIntegral_congr_fun (hm t) (hc' t ht), setIntegral_const, Measure.real, measure_preimage_mul]
  rfl
theorem integral_avg [CompactSpace H] [IsProbabilityMeasure μ] {J : Subgroup H}
    (ho : IsOpen (J : Set H)) : ∃ T : Finset H, T.Nonempty ∧ (∀ b, ∃ t ∈ T, t⁻¹ * b ∈ J) ∧
    ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (f : H → X),
    (∀ b, ∀ j ∈ J, f (b * j) = f b) → ∫ b, f b ∂μ = (T.card : ℝ)⁻¹ • ∑ t ∈ T, f t := by
  obtain ⟨T, h1, h2, h3⟩ := exists_coset_reps ho isCompact_univ fun _ _ _ _ => trivial
  have key := @setIntegral_of_reps H _ _ _ _ _ μ _ J ho (measure_ne_top _ _) Set.univ
    (fun _ _ _ _ => trivial) T h1 h2 h3
  have h4 := key (f := fun _ => (1 : ℝ)) fun _ _ _ _ => rfl
  have h5 : μ.real J * T.card = 1 := by simpa using h4.symm
  refine ⟨T, let ⟨t, a, _⟩ := h2 1 trivial; ⟨t, a⟩, fun b => h2 b trivial, fun f hf => ?_⟩
  rw [← eq_inv_of_mul_eq_one_left h5, ← key fun b _ => hf b, restrict_univ]
theorem locConst_right [CompactSpace H] {X : Type*} {f : H → X} (hf : IsLocallyConstant f) :
    ∀ᶠ j in 𝓝 (1 : H), ∀ b, f (b * j) = f b := by
  have := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : H))
    (P := fun j b => f (b * j) = f b) fun b _ => by
      have h1 : ∀ᶠ z : H × H in 𝓝 (1, b), f (z.2 * z.1) = f b :=
        (show ContinuousAt (fun z : H × H => z.2 * z.1) (1, b) by fun_prop).eventually
          (by simpa using hf.eventually_eq b)
      have h2 : ∀ᶠ z : H × H in 𝓝 (1, b), f z.2 = f b :=
        (continuous_snd.tendsto ((1 : H), b)).eventually (hf.eventually_eq b)
      filter_upwards [h1, h2] with z a c using a.trans c.symm
  simpa using this
end cos
end SymplecticTransfer
end
end
