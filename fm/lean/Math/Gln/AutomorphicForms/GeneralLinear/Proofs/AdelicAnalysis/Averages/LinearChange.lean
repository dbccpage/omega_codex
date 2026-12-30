import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Averages.Translation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicAverages
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {ι : Type} [Fintype ι]

def AdelicMatrixOfRational (γ : GL ι k) : Matrix ι ι (Ad k) := γ.val.map (algebraMap k _)

theorem Mg_map_mul (a b : GL ι k) : AdelicMatrixOfRational (a * b) = AdelicMatrixOfRational a * AdelicMatrixOfRational b := by
  simp only [AdelicMatrixOfRational, Units.val_mul, Matrix.map_mul]

theorem Mg_inv_mul_Mg_eq_one (γ : GL ι k) : AdelicMatrixOfRational γ⁻¹ * AdelicMatrixOfRational γ = 1 := by
  rw [← Mg_map_mul, inv_mul_cancel]; simp [AdelicMatrixOfRational]

theorem Mg_mul_Mg_inv_eq_one (γ : GL ι k) : AdelicMatrixOfRational γ * AdelicMatrixOfRational γ⁻¹ = 1 := by
  rw [← Mg_map_mul, mul_inv_cancel]; simp [AdelicMatrixOfRational]

theorem Mg_mulVec_ra (γ : GL ι k) (ξ : ι → k) : AdelicMatrixOfRational γ *ᵥ ra ξ = ra (γ.val *ᵥ ξ) := by
  funext i; exact (RingHom.map_mulVec (algebraMap k (Ad k)) γ.val ξ i).symm

def hL (γ : GL ι k) : (ι → Ad k) ≃ₜ (ι → Ad k) where
  toFun x := AdelicMatrixOfRational γ *ᵥ x
  invFun x := AdelicMatrixOfRational γ⁻¹ *ᵥ x
  left_inv x := by simp only [Matrix.mulVec_mulVec, Mg_inv_mul_Mg_eq_one, Matrix.one_mulVec]
  right_inv x := by simp only [Matrix.mulVec_mulVec, Mg_mul_Mg_inv_eq_one, Matrix.one_mulVec]
  continuous_toFun := Continuous.matrix_mulVec continuous_const continuous_id
  continuous_invFun := Continuous.matrix_mulVec continuous_const continuous_id

def RationalLinearChange (γ : GL ι k) : (ι → Ad k) →+ (ι → Ad k) := (Matrix.mulVecLin (AdelicMatrixOfRational γ)).toAddMonoidHom

theorem haar_map [(muA k).IsAddHaarMeasure] (γ : GL ι k) : (Measure.map (hL γ) (muP k ι)).IsAddHaarMeasure := by
  have : (muP k ι).IsAddHaarMeasure := by unfold muP; infer_instance
  have h := Measure.isAddHaarMeasure_map (muP k ι) (RationalLinearChange γ) (hL γ).continuous (hL γ).surjective
    (hL γ).isClosedEmbedding.tendsto_cocompact
  exact h

theorem fdE (hex : ∀ x : Ad k, ∃! ξ : k, algebraMap k _ ξ + x ∈ D0 k) (γ : GL ι k) (x : ι → Ad k) :
    ∃! ξ : ι → k, ra ξ + x ∈ (fun z => AdelicMatrixOfRational γ⁻¹ *ᵥ z) ⁻¹' DD k ι := by
  obtain ⟨η, hη, hu⟩ := existsUnique_rational_add_mem_fundamentalDomain_pi hex (AdelicMatrixOfRational γ⁻¹ *ᵥ x)
  have key : ∀ ξ : ι → k, AdelicMatrixOfRational γ⁻¹ *ᵥ (ra ξ + x) = ra ((γ⁻¹).val *ᵥ ξ) + AdelicMatrixOfRational γ⁻¹ *ᵥ x := by
    intro ξ; rw [Matrix.mulVec_add, Mg_mulVec_ra]
  refine ⟨γ.val *ᵥ η, ?_, fun ξ hξ => ?_⟩
  · show AdelicMatrixOfRational γ⁻¹ *ᵥ (ra _ + x) ∈ DD k ι
    rw [key, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]; exact hη
  · have h2 := hu _ (by have := hξ; simp only [Set.mem_preimage] at this; rwa [key] at this)
    rw [← h2, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]

theorem map_eq [(muA k).IsAddHaarMeasure] (hex : ∀ x : Ad k, ∃! ξ : k, algebraMap k _ ξ + x ∈ D0 k)
    (hm : MeasurableSet (D0 k)) (h1 : muA k (D0 k) = 1) (γ : GL ι k) :
    Measure.map (hL γ) (muP k ι) = muP k ι := by
  have : (muP k ι).IsAddHaarMeasure := by unfold muP; infer_instance
  have := haar_map (k := k) γ
  have := vaddInvariantMeasure_rational (k := k) (ι := ι)
  have := cG (k := k) (ι := ι)
  set E : Set (ι → Ad k) := (fun z => AdelicMatrixOfRational γ⁻¹ *ᵥ z) ⁻¹' DD k ι with hEdef
  have hEm : MeasurableSet E := (mDD hm).preimage (hL γ).symm.continuous.measurable
  have hE : IsAddFundamentalDomain (RationalPointsSubgroup₂ k ι) E (muP k ι) := isAddFundamentalDomain_of_existsUnique hEm.nullMeasurableSet (fdE hex γ)
  have hD : IsAddFundamentalDomain (RationalPointsSubgroup₂ k ι) (DD k ι) (muP k ι) := isAddFundamentalDomain_of_existsUnique (mDD hm).nullMeasurableSet (existsUnique_rational_add_mem_fundamentalDomain_pi hex)
  have hμE : muP k ι E = 1 := by rw [hE.measure_eq hD, measure_fundamentalDomain_pi_eq_one h1]
  have hpre : (hL γ) ⁻¹' E = DD k ι := by
    ext x; simp only [hEdef, Set.mem_preimage]
    show AdelicMatrixOfRational γ⁻¹ *ᵥ (AdelicMatrixOfRational γ *ᵥ x) ∈ DD k ι ↔ _
    rw [Matrix.mulVec_mulVec, Mg_inv_mul_Mg_eq_one, Matrix.one_mulVec]
  have hνE : Measure.map (hL γ) (muP k ι) E = 1 := by
    rw [Measure.map_apply (hL γ).continuous.measurable hEm, hpre, measure_fundamentalDomain_pi_eq_one h1]
  have hs := Measure.isAddLeftInvariant_eq_smul (Measure.map (hL γ) (muP k ι)) (muP k ι)
  have hc : Measure.addHaarScalarFactor (Measure.map (hL γ) (muP k ι)) (muP k ι) = 1 := by
    have := congrArg (fun m : Measure (ι → Ad k) => m E) hs
    simp only [Measure.smul_apply, hνE, hμE] at this
    have h' := this.symm
    rw [ENNReal.smul_def, smul_eq_mul, mul_one, ENNReal.coe_eq_one] at h'
    exact h'
  rw [hs, hc, one_smul]

theorem average_comp_mulVec_rational [(muA k).IsAddHaarMeasure] (hex : ∀ x : Ad k, ∃! ξ : k, algebraMap k _ ξ + x ∈ D0 k)
    (hm : MeasurableSet (D0 k)) (h1 : muA k (D0 k) = 1) (F : (ι → Ad k) → ℂ) (γ : GL ι k) (hP : Per F) :
    avg (fun x => F (γ.val.map (algebraMap k _) *ᵥ x)) = avg F := by
  have := vaddInvariantMeasure_rational (k := k) (ι := ι)
  have := cG (k := k) (ι := ι)
  set E : Set (ι → Ad k) := (fun z => AdelicMatrixOfRational γ⁻¹ *ᵥ z) ⁻¹' DD k ι with hEdef
  have hEm : MeasurableSet E := (mDD hm).preimage (hL γ).symm.continuous.measurable
  have hE : IsAddFundamentalDomain (RationalPointsSubgroup₂ k ι) E (muP k ι) := isAddFundamentalDomain_of_existsUnique hEm.nullMeasurableSet (fdE hex γ)
  have hD : IsAddFundamentalDomain (RationalPointsSubgroup₂ k ι) (DD k ι) (muP k ι) := isAddFundamentalDomain_of_existsUnique (mDD hm).nullMeasurableSet (existsUnique_rational_add_mem_fundamentalDomain_pi hex)
  have hpre : (hL γ) ⁻¹' E = DD k ι := by
    ext x; simp only [hEdef, Set.mem_preimage]
    show AdelicMatrixOfRational γ⁻¹ *ᵥ (AdelicMatrixOfRational γ *ᵥ x) ∈ DD k ι ↔ _
    rw [Matrix.mulVec_mulVec, Mg_inv_mul_Mg_eq_one, Matrix.one_mulVec]
  have hmp : MeasurePreserving (hL γ) (muP k ι) (muP k ι) := ⟨(hL γ).continuous.measurable, map_eq hex hm h1 γ⟩
  calc ∫ x in DD k ι, F (AdelicMatrixOfRational γ *ᵥ x) ∂muP k ι = ∫ x in (hL γ) ⁻¹' E, F (hL γ x) ∂muP k ι := by rw [hpre]; rfl
    _ = ∫ x in E, F x ∂muP k ι := hmp.setIntegral_preimage_emb (hL γ).measurableEmbedding F E
    _ = _ := hE.setIntegral_eq hD (periodic_vadd_rationalPoints hP)

end GeneralLinearForms.Proofs₂.AdelicAverages
