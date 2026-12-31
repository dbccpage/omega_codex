import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergGL2.Statements
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.MirabolicUnfolding
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.ProductHaarMeasure
import Gln.Functoriality.SmallRank.HarmonicAnalysis.WeilRepresentation.SchwartzSpace
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.FiniteFourierTransform
import Gln.Functoriality.SmallRank.Analysis.IntegralTransforms.LerchSubordination
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.EqualRankStatements
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.EisensteinWhittakerGL2
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG tG ideleToAdele isClosedEmbedding_jG jG_tG_eq_self)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psK finiteAdeleAddChar trI AdelicColumnRadical mem_adelicColumnRadical νV ColumnRadicalFundamentalDomain qV jH rG sA)
open RankinSelbergTheory.Eu (col_one uniT_jG_iff_mem_UA mem_G1_of_mem_UA)
variable {K : Type} [Field K] [NumberField K]
def nM {A : Type} [CommRing A] (x : A) : GL (Fin 2) A :=
  ⟨!![1, x; 0, 1], !![1, -x; 0, 1], by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
theorem unipotentMatrix_add {A : Type} [CommRing A] (x y : A) : nM (x + y) = nM x * nM y := by
  apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [nM, Matrix.mul_apply, Fin.sum_univ_two, add_comm]
theorem map_unipotentMatrix {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : A) :
    GeneralLinearGroup.map f (nM x) = nM (f x) := by
  apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [nM]
theorem uniT_nM {A : Type} [CommRing A] (x : A) : SymplecticTransfer.UniT (nM x) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [nM]
def nA (x : AdeleRingProduct K) : G K 2 := tG (nM x)
theorem jG_nA_eq_nM (x : AdeleRingProduct K) : jG (nA x) = nM x := jG_tG_eq_self _
theorem adelicUnipotent_add₃ (x y : AdeleRingProduct K) : nA (x + y) = nA x * nA y :=
  isClosedEmbedding_jG.injective (by rw [map_mul, jG_nA_eq_nM, jG_nA_eq_nM, jG_nA_eq_nM, unipotentMatrix_add])
theorem continuous_unipotentMatrix₂ : Continuous (nM : AdeleRingProduct K → GL (Fin 2) (AdeleRingProduct K)) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j
    exacts [continuous_const, continuous_id, continuous_const, continuous_const]
  · refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j
    exacts [continuous_const, continuous_neg, continuous_const, continuous_const]
theorem continuous_adelicUnipotent₄ : Continuous (nA : AdeleRingProduct K → G K 2) :=
  isClosedEmbedding_jG.isInducing.continuous_iff.2 (by simpa [Function.comp_def, jG_nA_eq_nM] using continuous_unipotentMatrix₂)
theorem nA_mem_G1 (x : AdeleRingProduct K) : nA x ∈ G1 K (Fin 2) :=
  mem_G1_of_mem_UA (uniT_jG_iff_mem_UA.1 (by rw [jG_nA_eq_nM]; exact uniT_nM x))
def nV (x : AdeleRingProduct K) : AdelicColumnRadical 2 K 1 := ⟨⟨nA x, nA_mem_G1 x⟩, mem_adelicColumnRadical.2 (col_one.2 (by
  show SymplecticTransfer.UniT (jG (nA x)); rw [jG_nA_eq_nM]; exact uniT_nM x))⟩
theorem jH_nV_eq_nM (x : AdeleRingProduct K) : jH (nV x).1 = nM x := jG_nA_eq_nM x
theorem superdiagonal_unipotentElement (x : AdeleRingProduct K) : sA (nV x).1 = x := by
  rw [sA, jH_nV_eq_nM]
  simp [nM, SymplecticTransfer.supA, Fin.sum_univ_two]
def hV : AdeleRingProduct K ≃ₜ AdelicColumnRadical 2 K 1 where
  toFun := nV
  invFun u := (jH u.1).val 0 1
  left_inv x := by simp [jH_nV_eq_nM, nM]
  right_inv u := by
    have h := mem_adelicColumnRadical.1 u.2
    apply Subtype.ext
    apply (LocalHarmonicAnalysis.StrongMultiplicityOne₂.isClosedEmbedding_jH (F := K) (n := 2)).injective
    show jH (nV _).1 = _
    rw [jH_nV_eq_nM]
    have c := col_one.1 h
    apply Units.ext; ext1 i j
    fin_cases i <;> fin_cases j
    · exact (c 0 0 le_rfl).symm
    · rfl
    · exact (c 1 0 (by simp)).symm
    · exact (c 1 1 le_rfl).symm
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk continuous_adelicUnipotent₄ _) _
  continuous_invFun := by
    have : Continuous fun u : G1 K (Fin 2) => (jH u).val := Units.continuous_val.comp LocalHarmonicAnalysis.StrongMultiplicityOne₂.isClosedEmbedding_jH.continuous
    exact (continuous_apply_apply 0 1).comp (this.comp continuous_subtype_val)
theorem hV_add (x y : AdeleRingProduct K) : hV (x + y) = hV x * hV y :=
  Subtype.ext (Subtype.ext (adelicUnipotent_add₃ x y))
variable (K) in
def μA : Measure (AdeleRingProduct K) := (μR K).prod (μF K)
instance : (μA K).IsAddHaarMeasure := by unfold μA; infer_instance
theorem measurableSet_DA : MeasurableSet (AdeleFundamentalDomain K) :=
  (ZSpan.fundamentalDomain_measurableSet _).prod isOpen_integralFiniteAdeles₄.measurableSet
theorem measure_DA_eq_one : μA K (AdeleFundamentalDomain K) = 1 := by
  rw [μA, AdeleFundamentalDomain, Measure.prod_prod, μF_one, μR_one]; simp
theorem exists_isCompact_superset_DA : ∃ T, IsCompact T ∧ AdeleFundamentalDomain K ⊆ T :=
  ⟨_, (ZSpan.fundamentalDomain_isBounded (bR K)).isCompact_closure.prod isCompact_integralFiniteAdeles₄,
    fun x h => ⟨subset_closure h.1, h.2⟩⟩
theorem unipotent_mem_rationalPoints_iff (u : AdelicColumnRadical 2 K 1) : u.1 ∈ Γ1 K (Fin 2) ↔ ∃ q : K, u = hV (φK K q) := by
  rw [mem_Γ1]
  constructor
  · rintro ⟨γ, e⟩
    have c := col_one.1 (mem_adelicColumnRadical.1 u.2)
    have e' : GeneralLinearGroup.map (φK K) γ = jH u.1 := by
      rw [← LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map, e]; rfl
    refine ⟨γ.val 0 1, ?_⟩
    calc u = hV (hV.symm u) := (hV.apply_symm_apply u).symm
      _ = _ := congrArg hV (show (jH u.1).val 0 1 = _ by rw [← e']; rfl)
  · rintro ⟨q, rfl⟩
    refine ⟨nM q, isClosedEmbedding_jG.injective ?_⟩
    rw [LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map, map_unipotentMatrix]
    exact (jG_nA_eq_nM _).symm
theorem map_haar : ((μA K).map hV).IsHaarMeasure := by
  have h1 : ((μA K).map hV).IsMulLeftInvariant := ⟨fun u => by
    obtain ⟨b, rfl⟩ := hV.surjective u
    rw [Measure.map_map (measurable_const_mul _) hV.measurable,
      show (fun v => hV b * v) ∘ hV = hV ∘ (b + ·) from funext fun x => (hV_add b x).symm,
      ← Measure.map_map hV.measurable (measurable_const_add b), map_add_left_eq_self]⟩
  have h2 : IsFiniteMeasureOnCompacts ((μA K).map hV) := MeasureTheory.Measure.IsFiniteMeasureOnCompacts.map _ hV
  have h3 : ((μA K).map hV).IsOpenPosMeasure := hV.continuous.isOpenPosMeasure_map hV.surjective
  exact {}
theorem isQuotient_unipotent_adeleFundamentalDomain : SymplecticTransfer.IsQ (Γ1 K (Fin 2)) (AdelicColumnRadical 2 K 1) ((μA K).map hV) (hV '' AdeleFundamentalDomain K) := by
  have := map_haar (K := K)
  refine ⟨map_haar, IsFundamentalDomain.mk' (hV.measurableEmbedding.measurableSet_image.2 measurableSet_DA).nullMeasurableSet
    fun u => ?_, ?_, ?_⟩
  · obtain ⟨b, rfl⟩ := hV.surjective u
    obtain ⟨q, hq, hu⟩ := existsUnique_add_mem_DA b
    refine ⟨⟨hV (φK K q), Subgroup.mem_subgroupOf.2 ((unipotent_mem_rationalPoints_iff _).2 ⟨q, rfl⟩)⟩, ?_, ?_⟩
    · show hV (φK K q) * hV b ∈ _
      exact ⟨_, hq, hV_add _ _⟩
    · rintro ⟨w, hw⟩ ⟨x, hx, e⟩
      obtain ⟨q', rfl⟩ := (unipotent_mem_rationalPoints_iff _).1 (Subgroup.mem_subgroupOf.1 hw)
      have e' : x = φK K q' + b := hV.injective (e.trans (hV_add _ _).symm)
      subst e'
      exact Subtype.ext (congrArg (fun a => hV (φK K a)) (hu q' hx))
  · rw [hV.measurableEmbedding.map_apply, hV.injective.preimage_image, measure_DA_eq_one]
  · obtain ⟨T, hT, h⟩ := exists_isCompact_superset_DA (K := K)
    exact ⟨hV '' T, hT.image hV.continuous, image_mono h⟩
theorem int_V (f : AdelicColumnRadical 2 K 1 → ℂ) (hf : ∀ γ : AdelicColumnRadical 2 K 1, γ.1 ∈ Γ1 K (Fin 2) → ∀ u, f (γ * u) = f u) :
    ∫ u in ColumnRadicalFundamentalDomain 2 K 1, f u ∂νV 2 K 1 = ∫ x in AdeleFundamentalDomain K, f (hV x) ∂μA K := by
  rw [(qV 1).integral_eq isQuotient_unipotent_adeleFundamentalDomain hf, hV.measurableEmbedding.setIntegral_map, hV.injective.preimage_image]
theorem conj_b (x : AdeleRingProduct K) : conj (χb K false x) = χK K x := by
  have n : ‖χK K x‖ = 1 := LocalHarmonicAnalysis.StrongMultiplicityOne₂.psK.nrm x
  simp only [χb, Bool.false_eq_true, if_false, AddChar.inv_apply']
  rw [← Complex.inv_eq_conj (by simpa using n), inv_inv]
theorem rational_unipotentMatrix_eq_adelicUnipotent (q : K) : rationalToAdelicGL₄ K _ (nM q) = nA (φK K q) :=
  isClosedEmbedding_jG.injective (by rw [LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map, map_unipotentMatrix, jG_nA_eq_nM])
theorem whittakerCoeff_eq_setIntegral_DA {φ : G K 2 → ℂ} (hφ : Au φ) (g : G K 2) :
    PartialWhittakerCoefficient (χb K false) 1 φ g = ∫ x in AdeleFundamentalDomain K, φ (nA x * g) * χK K x ∂μA K := by
  rw [PartialWhittakerCoefficient, int_V (fun u => φ (u.1.1 * g) * conj (χb K false (sA u.1)))]
  · refine integral_congr_ae (.of_forall fun x => ?_)
    show φ (nA x * g) * conj (χb K false (sA (nV x).1)) = _
    rw [superdiagonal_unipotentElement, conj_b]
  · intro γ hγ u
    obtain ⟨q, rfl⟩ := (unipotent_mem_rationalPoints_iff _).1 hγ
    obtain ⟨x, rfl⟩ := hV.surjective u
    rw [← hV_add]
    show φ (nA _ * g) * conj (χb K false (sA (nV _).1)) = φ (nA _ * g) * conj (χb K false (sA (nV _).1))
    rw [superdiagonal_unipotentElement, superdiagonal_unipotentElement, conj_b, conj_b, adelicUnipotent_add₃, mul_assoc, ← rational_unipotentMatrix_eq_adelicUnipotent, hφ.inv, AddChar.map_add_eq_mul,
      LocalHarmonicAnalysis.StrongMultiplicityOne₂.psK.rat, one_mul]
end RankinSelbergTheory.EisensteinWhittakerGL2
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.EisensteinWhittakerGL2
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG tG ideleToAdele isClosedEmbedding_jG jG_tG_eq_self injective_vI continuous_vI)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psK finiteAdeleAddChar trI)
variable {K : Type} [Field K] [NumberField K]
def vU (y : IdeleGroup₃ K) : (AdeleRingProduct K)ˣ := ⟨ideleToAdele y, ideleToAdele y⁻¹, by rw [← map_mul]; simp, by rw [← map_mul]; simp⟩
def diagUnitOne₂ {A : Type} [CommRing A] (u : Aˣ) : GL (Fin 2) A :=
  ⟨!![u.val, 0; 0, 1], !![u⁻¹.val, 0; 0, 1], by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
def dg (y : IdeleGroup₃ K) : G K 2 := tG (diagUnitOne₂ (vU y))
theorem adelicMatrix_ideleDiagonal (y : IdeleGroup₃ K) : jG (dg y) = diagUnitOne₂ (vU y) := jG_tG_eq_self _
theorem val_ideleDiagonal (y : IdeleGroup₃ K) : adelicMatrixHom₂ (dg y) = !![ideleToAdele y, 0; 0, 1] := congrArg Units.val (adelicMatrix_ideleDiagonal y)
theorem vG_nA_eq_upperUnipotent (x : AdeleRingProduct K) : adelicMatrixHom₂ (nA x) = !![1, x; 0, 1] := congrArg Units.val (jG_nA_eq_nM x)
theorem adelicDet_ideleDiagonal (y : IdeleGroup₃ K) : adelicDet (dg y) = y := injective_vI (by
  rw [← LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA, adelicMatrix_ideleDiagonal]; simp [diagUnitOne₂, vU, det_fin_two])
theorem absDet_ideleDiagonal₂ (y : IdeleGroup₃ K) : ad (dg y) = abI y := by rw [ad, adelicDet_ideleDiagonal]
theorem absDet_adelicUnipotent (x : AdeleRingProduct K) : ad (nA x) = 1 := AutomorphicRepresentationsGL.mem_normOneSubgroup.1 (nA_mem_G1 x)
theorem rowAction_adelicUnipotent_mul_ideleDiagonal (a b x : AdeleRingProduct K) (y : IdeleGroup₃ K) : act ![a, b] (nA x * dg y) = ![a * ideleToAdele y, a * x + b] := by
  rw [act_mul]
  ext i : 1
  fin_cases i <;> simp [act, vecMul, dotProduct, vG_nA_eq_upperUnipotent, val_ideleDiagonal, Fin.sum_univ_two, add_mul]
theorem rv2 (a b : K) : rv ![a, b] = ![φK K a, φK K b] := by
  ext i : 1; fin_cases i <;> simp [rv]
def rL : K ⊕ Unit → Fin 2 → K := Sum.elim (fun b => ![1, b]) fun _ => ![0, 1]
theorem rL_ne_aux (j) : rL (K := K) j ≠ 0 := by
  rcases j with b | u
  · exact fun e => one_ne_zero (congrFun e 0)
  · exact fun e => one_ne_zero (congrFun e 1)
theorem bijective_smul_projectiveLine_representative : Function.Bijective fun p : (K ⊕ Unit) × Kˣ =>
    (⟨p.2.val • rL p.1, smul_ne_zero p.2.ne_zero (rL_ne_aux _)⟩ : {ξ : Fin 2 → K // ξ ≠ 0}) := by
  constructor
  · rintro ⟨j, c⟩ ⟨j', c'⟩ e
    have e0 := congrFun (congrArg Subtype.val e) 0
    have e1 := congrFun (congrArg Subtype.val e) 1
    rcases j with b | u <;> rcases j' with b' | u' <;> simp [rL] at e0 e1
    · have := Units.ext e0; subst this
      simp at e1
      rw [e1]
    · exact absurd e0.symm c'.ne_zero
    · have := Units.ext e1; subst this; rfl
  · rintro ⟨ξ, h⟩
    by_cases h0 : ξ 0 = 0
    · have h1 : ξ 1 ≠ 0 := fun e => h (funext fun i => by fin_cases i <;> simp [h0, e])
      refine ⟨(.inr (), Units.mk0 _ h1), Subtype.ext (funext fun i => ?_)⟩
      fin_cases i <;> simp [rL, h0]
    · refine ⟨(.inl (ξ 1 / ξ 0), Units.mk0 _ h0), Subtype.ext (funext fun i => ?_)⟩
      fin_cases i <;> simp [rL, mul_div_cancel₀ _ h0]
def eL : (K ⊕ Unit) × Kˣ ≃ {ξ : Fin 2 → K // ξ ≠ 0} := Equiv.ofBijective _ bijective_smul_projectiveLine_representative
theorem int_scale (f : AdeleRingProduct K → ℂ) (t : IdeleGroup₃ K) : ∫ z, f (ideleToAdele t * z) ∂μA K = (abI t : ℂ)⁻¹ * ∫ z, f z ∂μA K := by
  have mp := measurePreserving_funUnique (μA K) (Fin 1)
  have h := int_act (K := K) (ι := Fin 1) (fun x => f (x 0)) (scA t)
  have e1 : ∀ F : AdeleRingProduct K → ℂ, ∫ x, F (x 0) ∂μV K (Fin 1) = ∫ z, F z ∂μA K := fun F =>
    mp.integral_comp' (g := F)
  simp only [act_scalarIdele, Pi.smul_apply, smul_eq_mul, absDet_scalarIdele, Fintype.card_fin, pow_one] at h
  rwa [e1 (fun z => f (ideleToAdele t * z)), e1] at h
def ideleMulEquiv (t : IdeleGroup₃ K) : AdeleRingProduct K ≃ₜ+ AdeleRingProduct K where
  toFun z := ideleToAdele t * z
  invFun z := ideleToAdele t⁻¹ * z
  left_inv z := by show ideleToAdele t⁻¹ * (ideleToAdele t * z) = z; rw [← mul_assoc, ← map_mul]; simp
  right_inv z := by show ideleToAdele t * (ideleToAdele t⁻¹ * z) = z; rw [← mul_assoc, ← map_mul]; simp
  map_add' := mul_add _
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id
theorem map_scale (t : IdeleGroup₃ K) : (μA K).map (ideleToAdele t * ·) = ENNReal.ofReal (abI t)⁻¹ • μA K := by
  have h := addEquivAddHaarChar_smul_map (μA K) (ideleMulEquiv t)
  set c := addEquivAddHaarChar (ideleMulEquiv t)
  have c0 : c ≠ 0 := (addEquivAddHaarChar_pos _).ne'
  have e : (μA K).map (ideleMulEquiv t) = (c⁻¹ : NNReal) • μA K := by
    conv_rhs => rw [← h]
    rw [smul_smul, inv_mul_cancel₀ c0, one_smul]
  have i1 : ∫ z, (AdeleFundamentalDomain K).indicator (fun _ => (1 : ℂ)) (ideleToAdele t * z) ∂μA K = (abI t : ℂ)⁻¹ * ∫ z, (AdeleFundamentalDomain K).indicator (fun _ => (1 : ℂ)) z ∂μA K :=
    int_scale _ t
  have i2 : ∫ z, (AdeleFundamentalDomain K).indicator (fun _ => (1 : ℂ)) (ideleToAdele t * z) ∂μA K = (c⁻¹ : NNReal) * ∫ z, (AdeleFundamentalDomain K).indicator (fun _ => (1 : ℂ)) z ∂μA K := by
    have := (ideleMulEquiv t).toHomeomorph.measurableEmbedding.integral_map (μ := μA K) ((AdeleFundamentalDomain K).indicator (fun _ => (1 : ℂ)))
    rw [show ⇑(ideleMulEquiv t).toHomeomorph = ⇑(ideleMulEquiv t) from rfl, e, integral_smul_nnreal_measure] at this
    rw [show (fun z => (AdeleFundamentalDomain K).indicator (fun _ => (1 : ℂ)) (ideleToAdele t * z)) = fun z => (AdeleFundamentalDomain K).indicator (fun _ => (1 : ℂ)) (ideleMulEquiv t z) from rfl, ← this]
    rw [NNReal.smul_def, Complex.real_smul]
  have i3 : ∫ z, (AdeleFundamentalDomain K).indicator (fun _ => (1 : ℂ)) z ∂μA K = 1 := by
    rw [integral_indicator measurableSet_DA, setIntegral_const, Measure.real, measure_DA_eq_one]; simp
  rw [i3, mul_one] at i1 i2
  have e2 : ((c⁻¹ : NNReal) : ℝ) = (abI t)⁻¹ := by
    have := i2.symm.trans i1
    rw [← Complex.ofReal_inv] at this
    exact_mod_cast this
  show (μA K).map (ideleMulEquiv t) = _
  rw [e, ← e2, ENNReal.ofReal_coe_nnreal]; rfl
theorem integrable_scale {E : Type*} [NormedAddCommGroup E] {f : AdeleRingProduct K → E} (h : Integrable f (μA K)) (t : IdeleGroup₃ K) :
    Integrable (fun z => f (ideleToAdele t * z)) (μA K) := by
  have e : MeasurableEmbedding (ideleToAdele t * · : AdeleRingProduct K → AdeleRingProduct K) := (ideleMulEquiv t).toHomeomorph.measurableEmbedding
  refine (e.integrable_map_iff (μ := μA K)).1 ?_
  rw [map_scale]
  exact h.smul_measure ENNReal.ofReal_ne_top
theorem int_scaleR {f : AdeleRingProduct K → ℝ} (t : IdeleGroup₃ K) : ∫ z, f (ideleToAdele t * z) ∂μA K = (abI t)⁻¹ * ∫ z, f z ∂μA K := by
  have e : MeasurableEmbedding (ideleToAdele t * · : AdeleRingProduct K → AdeleRingProduct K) := (ideleMulEquiv t).toHomeomorph.measurableEmbedding
  rw [← e.integral_map (μ := μA K) f, map_scale, integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (inv_nonneg.2 (ideleNorm_pos₂ t).le)]
end RankinSelbergTheory.EisensteinWhittakerGL2
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.EisensteinWhittakerGL2
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG tG ideleToAdele isClosedEmbedding_jG jG_tG_eq_self injective_vI continuous_vI)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psK finiteAdeleAddChar trI AdelicColumnRadical νV ColumnRadicalFundamentalDomain qV sA)
variable {K : Type} [Field K] [NumberField K]
@[reducible] def ra1 : AddAction K (AdeleRingProduct K) where
  vadd q x := φK K q + x
  zero_vadd x := by show φK K 0 + x = x; simp
  add_vadd a b x := by show φK K (a + b) + x = φK K a + (φK K b + x); rw [map_add, add_assoc]
attribute [local instance] ra1
local instance : MeasurableConstVAdd K (AdeleRingProduct K) := ⟨fun ξ => measurable_const_add (φK K ξ)⟩
local instance : VAddInvariantMeasure K (AdeleRingProduct K) (μA K) :=
  ⟨fun ξ s _ => measure_preimage_add (μA K) (φK K ξ) s⟩
theorem fdA : IsAddFundamentalDomain K (AdeleFundamentalDomain K) (μA K) :=
  IsAddFundamentalDomain.mk' measurableSet_DA.nullMeasurableSet fun x => existsUnique_add_mem_DA x
theorem integral_adeleFundamentalDomain_character_eq_zero : ∫ x in AdeleFundamentalDomain K, χK K x ∂μA K = 0 := by
  obtain ⟨x₀, h⟩ : ∃ x₀, χK K x₀ ≠ 1 := by
    by_contra c
    exact one_ne_zero (psK.nd 1 fun y => not_not.1 (not_exists.1 c _))
  have hf : ∀ γ : AdelicColumnRadical 2 K 1, γ.1 ∈ Γ1 K (Fin 2) → ∀ u, (fun u : AdelicColumnRadical 2 K 1 => χK K (sA u.1)) (γ * u) = χK K (sA u.1) := by
    intro γ hγ u
    obtain ⟨q, rfl⟩ := (unipotent_mem_rationalPoints_iff _).1 hγ
    obtain ⟨x, rfl⟩ := hV.surjective u
    rw [← hV_add]
    show χK K (sA (nV _).1) = χK K (sA (nV _).1)
    rw [superdiagonal_unipotentElement, superdiagonal_unipotentElement, AddChar.map_add_eq_mul, psK.rat, one_mul]
  have h1 := SymplecticTransfer.IsQ.integral_eq_zero (qV (F := K) (n := 2) 1) (f := fun u => χK K (sA u.1)) (x := hV x₀) (c := χK K x₀) hf h (fun u => by
    obtain ⟨x, rfl⟩ := hV.surjective u
    rw [← hV_add]
    show χK K (sA (nV _).1) = _ * χK K (sA (nV _).1)
    rw [superdiagonal_unipotentElement, superdiagonal_unipotentElement, AddChar.map_add_eq_mul, mul_comm])
  rw [int_V _ hf] at h1
  simpa [show ∀ x, sA (hV (K := K) x).1 = x from superdiagonal_unipotentElement] using h1
theorem setIntegral_DA_tsum_eq_integral {h : AdeleRingProduct K → ℂ} (hi : Integrable h (μA K)) :
    ∫ x in AdeleFundamentalDomain K, ∑' b : K, h (φK K b + x) ∂μA K = ∫ z, h z ∂μA K := by
  have f := fdA (K := K)
  rw [f.integral_eq_tsum'' h hi, integral_tsum]
  · rfl
  · intro b
    exact ((hi.comp_add_left (φK K b)).aestronglyMeasurable).restrict
  · have := f.lintegral_eq_tsum'' (fun z => ‖h z‖ₑ)
    exact (this.symm.trans_ne hi.2.ne)
def PΦ (φ₁ φ₂ : AdeleRingProduct K → ℂ) (x : AdelicRowVector K (Fin 2)) : ℂ := φ₁ (x 0) * φ₂ (x 1)
def AdelicFourierTransform₂ (f : AdeleRingProduct K → ℂ) (b : AdeleRingProduct K) : ℂ := ∫ x, f x * χK K (x * b) ∂μA K
theorem PΦ_smul (φ₁ φ₂ : AdeleRingProduct K → ℂ) (t : AdeleRingProduct K) (a b : AdeleRingProduct K) :
    PΦ φ₁ φ₂ (t • ![a, b]) = φ₁ (t * a) * φ₂ (t * b) := by simp [PΦ]
theorem heckeExponent_one_eq_zero : splitCentreExponent (Hecke.one K) = 0 := by
  refine exp_inj fun t => ?_
  have := hecke_splitCentre_eq_exp (Hecke.one K) t
  simpa [Hecke.one] using this.symm
theorem abc (s : ℂ) : Continuous fun t : IdeleGroup₃ K => (abI t : ℂ) ^ s :=
  (Complex.continuous_ofReal.comp continuous_ideleNorm₃).cpow continuous_const
    fun t => Complex.ofReal_mem_slitPlane.2 (ideleNorm_pos₂ t)
theorem χ_nrm (x : AdeleRingProduct K) : ‖χK K x‖ = 1 := psK.nrm x
section
variable {φ₁ φ₂ : AdeleRingProduct K → ℂ} (hS : RapidDecayWithFourier (PΦ φ₁ φ₂)) (c1 : Continuous φ₁) (c2 : Continuous φ₂)
  (i2 : Integrable φ₂ (μA K)) (n0 : φ₂ 0 ≠ 0) {s : ℂ} (y : IdeleGroup₃ K)
include hS c1 c2 i2 n0
def AdeleIdeleIntegrand (φ₁ φ₂ : AdeleRingProduct K → ℂ) (s : ℂ) (y : IdeleGroup₃ K) (p : AdeleRingProduct K × IdeleGroup₃ K) : ℂ :=
  φ₁ (ideleToAdele p.2 * ideleToAdele y) * φ₂ (ideleToAdele p.2 * p.1) * (abI p.2 : ℂ) ^ (2 * s) * χK K p.1
theorem integrable_adeleIdeleIntegrand (hs : 3 / 2 < s.re) : Integrable (AdeleIdeleIntegrand φ₁ φ₂ s y) ((μA K).prod (νA K)) := by
  have cH : Continuous (AdeleIdeleIntegrand φ₁ φ₂ s y) := by
    unfold AdeleIdeleIntegrand
    have v : Continuous fun p : AdeleRingProduct K × IdeleGroup₃ K => ideleToAdele p.2 := continuous_vI.comp continuous_snd
    exact (((c1.comp (v.mul continuous_const)).mul (c2.comp (v.mul continuous_fst))).mul ((abc _).comp continuous_snd)).mul
      (psK.cont.comp continuous_fst)
  refine (integrable_prod_iff' cH.aestronglyMeasurable).2 ⟨.of_forall fun t => ?_, ?_⟩
  · refine ((integrable_scale i2 t).const_mul (φ₁ (ideleToAdele t * ideleToAdele y) * (abI t : ℂ) ^ (2 * s))).mono
      (cH.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable (.of_forall fun z => le_of_eq ?_)
    simp only [AdeleIdeleIntegrand, norm_mul, χ_nrm, mul_one]; ring
  · have z0 : (splitCentreExponent (Hecke.one K)).re = 0 := by simp [heckeExponent_one_eq_zero]
    have hs' : 1 < (s - 1 / 2).re := by simp; linarith
    have J := (RankinSelbergTheory.D.Eis_sum eL rL (fun p => rfl) hS.1 z0 hs' (nA 0 * dg y)).1 (.inl 0)
    have ej : ∀ t : IdeleGroup₃ K, PΦ φ₁ φ₂ (ideleToAdele t • act (rv (rL (.inl (0 : K)))) (nA 0 * dg y)) * ((Hecke.one K).χ t : ℂ) *
        (abI t : ℂ) ^ ((Fintype.card (Fin 2) : ℂ) * (s - 1 / 2)) = φ₁ (ideleToAdele t * ideleToAdele y) * φ₂ 0 * (abI t : ℂ) ^ (2 * s - 1) := fun t => by
      rw [rL, Sum.elim_inl, rv2, rowAction_adelicUnipotent_mul_ideleDiagonal, PΦ_smul]
      simp [Hecke.one, mul_sub]
    simp only [ej] at J
    have n0' : ‖φ₂ 0‖ ≠ 0 := norm_ne_zero_iff.2 n0
    refine (J.norm.const_mul ((∫ z, ‖φ₂ z‖ ∂μA K) / ‖φ₂ 0‖)).congr (.of_forall fun t => ?_)
    have e1 : ∀ z, ‖AdeleIdeleIntegrand φ₁ φ₂ s y (z, t)‖ = (‖φ₁ (ideleToAdele t * ideleToAdele y)‖ * abI t ^ (2 * s.re)) * ‖φ₂ (ideleToAdele t * z)‖ := fun z => by
      simp only [AdeleIdeleIntegrand, norm_mul, χ_nrm, mul_one, Complex.norm_cpow_eq_rpow_re_of_pos (ideleNorm_pos₂ t)]
      simp; ring
    simp only [e1]
    rw [integral_const_mul, int_scaleR (f := fun z => ‖φ₂ z‖) t]
    simp only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (ideleNorm_pos₂ t)]
    have : (2 * s - 1).re = 2 * s.re - 1 := by simp
    rw [this, Real.rpow_sub_one (ideleNorm_pos₂ t).ne', Real.rpow_mul (ideleNorm_pos₂ t).le]
    field_simp
theorem whittaker_eisenstein_diagonal (hs : 3 / 2 < s.re) :
    PartialWhittakerCoefficient (χb K false) 1 (EisensteinContinuation₄ (PΦ φ₁ φ₂) (Hecke.one K) s) (dg y) =
      (abI y : ℂ) ^ s * ∫ t, φ₁ (ideleToAdele t * ideleToAdele y) * (abI t : ℂ) ^ (2 * s - 1) * AdelicFourierTransform₂ φ₂ (ideleToAdele t⁻¹) ∂νA K := by
  have z0 : (splitCentreExponent (Hecke.one K)).re = 0 := by simp [heckeExponent_one_eq_zero]
  have hs1 : 1 < s.re := by linarith
  set Φ := PΦ φ₁ φ₂ with hΦ
  set ω := Hecke.one K with hω
  set Y : ℂ := (abI y : ℂ) ^ s with hY
  let Fz : AdeleRingProduct K → ℂ := fun z => fs Φ ω s ![ideleToAdele y, z]
  let C0 : ℂ := fs Φ ω s ![0, 1]
  let h : AdeleRingProduct K → ℂ := fun z => Fz z * χK K z
  have hH := integrable_adeleIdeleIntegrand hS c1 c2 i2 n0 y hs
  have eh : ∀ z, h z = ∫ t, AdeleIdeleIntegrand φ₁ φ₂ s y (z, t) ∂νA K := fun z => by
    simp only [h, Fz, fs, AdeleIdeleIntegrand]
    rw [← integral_mul_const]
    refine integral_congr_ae (.of_forall fun t => ?_)
    show Φ _ * _ * _ * _ = _
    rw [hΦ, PΦ_smul]; simp [hω, Hecke.one]
  have hi : Integrable h (μA K) := hH.integral_prod_left.congr (.of_forall fun z => (eh z).symm)
  have hp : ∀ x, EisensteinContinuation₄ Φ ω s (nA x * dg y) * χK K x = Y * C0 * χK K x + Y * ∑' b : K, h (φK K b + x) := fun x => by
    have S := (RankinSelbergTheory.D.Eis_sum eL rL (fun p => rfl) hS.1 z0 hs1 (nA x * dg y)).2.2
    rw [RankinSelbergTheory.D.Eis_eq hS z0 hs1] at S
    have ad1 : ad (nA x * dg y) = abI y := by rw [ad_mul, absDet_adelicUnipotent, absDet_ideleDiagonal₂, one_mul]
    rw [ad1] at S
    have S1 := (S.summable.comp_injective Sum.inl_injective).hasSum
    have S2 := S1.sum (hasSum_unique (f := fun u : Unit => (abI y : ℂ) ^ s * fs Φ ω s (act (rv (rL (.inr u))) (nA x * dg y))))
    have e := S.unique S2
    rw [e]
    have a1 : ∀ b : K, act (rv (rL (.inl b))) (nA x * dg y) = ![ideleToAdele y, φK K b + x] := fun b => by
      rw [rL, Sum.elim_inl, rv2, rowAction_adelicUnipotent_mul_ideleDiagonal]; simp [add_comm]
    have a2 : act (rv (rL (K := K) (.inr default))) (nA x * dg y) = ![0, 1] := by
      rw [rL, Sum.elim_inr, rv2, rowAction_adelicUnipotent_mul_ideleDiagonal]; simp
    simp only [Function.comp_def, a1, a2]
    rw [tsum_mul_left, add_mul, add_comm]
    congr 1
    rw [mul_assoc, ← tsum_mul_right]
    congr 2; funext b
    show _ = Fz _ * χK K _
    rw [AddChar.map_add_eq_mul, psK.rat, one_mul]
  obtain ⟨T, hT, hD⟩ := exists_isCompact_superset_DA (K := K)
  have cE : Continuous fun x : AdeleRingProduct K => EisensteinContinuation₄ Φ ω s (nA x * dg y) * χK K x :=
    ((RankinSelbergTheory.D.continuous_mirabolicEisenstein hS ω s).comp (continuous_adelicUnipotent₄.mul continuous_const)).mul psK.cont
  have I0 : IntegrableOn (fun x : AdeleRingProduct K => EisensteinContinuation₄ Φ ω s (nA x * dg y) * χK K x) (AdeleFundamentalDomain K) (μA K) :=
    (cE.continuousOn.integrableOn_compact hT).mono_set hD
  have I1 : IntegrableOn (fun x : AdeleRingProduct K => Y * C0 * χK K x) (AdeleFundamentalDomain K) (μA K) :=
    ((continuous_const.mul psK.cont).continuousOn.integrableOn_compact hT).mono_set hD
  have I2 : IntegrableOn (fun x : AdeleRingProduct K => Y * ∑' b : K, h (φK K b + x)) (AdeleFundamentalDomain K) (μA K) :=
    (I0.sub I1).congr (.of_forall fun x => by simp [hp])
  rw [whittakerCoeff_eq_setIntegral_DA (RankinSelbergTheory.D.au_Ec hS ω s)]
  simp only [hp]
  rw [integral_add I1 I2, integral_const_mul, integral_const_mul, integral_adeleFundamentalDomain_character_eq_zero, setIntegral_DA_tsum_eq_integral hi, mul_zero, zero_add]
  congr 1
  simp only [eh]
  rw [integral_integral_swap (f := fun z t => AdeleIdeleIntegrand φ₁ φ₂ s y (z, t)) hH]
  refine integral_congr_ae (.of_forall fun t => ?_)
  have e1 := int_scale (fun z => φ₂ z * χK K (z * ideleToAdele t⁻¹)) t
  have e2 : ∀ z : AdeleRingProduct K, ideleToAdele t * z * ideleToAdele t⁻¹ = z := fun z => by
    rw [mul_comm (ideleToAdele t), mul_assoc, ← map_mul]; simp
  simp only [e2] at e1
  show ∫ z, AdeleIdeleIntegrand φ₁ φ₂ s y (z, t) ∂μA K = _
  have e3 : ∀ z, AdeleIdeleIntegrand φ₁ φ₂ s y (z, t) = (φ₁ (ideleToAdele t * ideleToAdele y) * (abI t : ℂ) ^ (2 * s)) * (φ₂ (ideleToAdele t * z) * χK K z) := fun z => by
    simp only [AdeleIdeleIntegrand]; ring
  simp only [e3]
  rw [integral_const_mul, e1, AdelicFourierTransform₂, Complex.cpow_sub _ _ (idelicNorm_ne_zero t), Complex.cpow_one]
  ring
end
end RankinSelbergTheory.EisensteinWhittakerGL2
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.EisensteinWhittakerGL2
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG tG ideleToAdele isClosedEmbedding_jG jG_tG_eq_self injective_vI continuous_vI)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psK finiteAdeleAddChar trI)
variable {K : Type} [Field K] [NumberField K]
def qF (x : ArchimedeanCompletionProduct K) : ℝ := ∑ w, x.1 w ^ 2 + ∑ w, 2 * ‖x.2 w‖ ^ 2
def gR (x : ArchimedeanCompletionProduct K) : ℝ := Real.exp (-(Real.pi * qF x))
variable (K) in
abbrev ArchimedeanCoordinateIndex := Fin 2 × (RP K ⊕ CP K × Bool)
def co (j : ArchimedeanCoordinateIndex K) (x : ArchimedeanRowVector K (Fin 2)) : ℝ := match j with
  | (i, .inl w) => (x i).1 w
  | (i, .inr (w, false)) => Real.sqrt 2 * ((x i).2 w).re
  | (i, .inr (w, true)) => Real.sqrt 2 * ((x i).2 w).im
theorem co_add (j : ArchimedeanCoordinateIndex K) (x y : ArchimedeanRowVector K (Fin 2)) : co j (x + y) = co j x + co j y := by
  obtain ⟨i, w | ⟨w, b⟩⟩ := j
  · rfl
  · cases b <;> simp [co, mul_add]
theorem co_smul (j : ArchimedeanCoordinateIndex K) (c : ℝ) (x : ArchimedeanRowVector K (Fin 2)) : co j (c • x) = c * co j x := by
  obtain ⟨i, w | ⟨w, b⟩⟩ := j
  · rfl
  · cases b <;> simp [co] <;> ring
theorem co_inj {x : ArchimedeanRowVector K (Fin 2)} (h : ∀ j, co j x = 0) : x = 0 := by
  funext i
  have s : Real.sqrt 2 ≠ 0 := by positivity
  refine Prod.ext (funext fun w => h (i, .inl w)) (funext fun w => Complex.ext ?_ ?_)
  · simpa [co, s] using h (i, .inr (w, false))
  · simpa [co, s] using h (i, .inr (w, true))
theorem co_sum (x : ArchimedeanRowVector K (Fin 2)) : ∑ j, co j x ^ 2 = qF (x 0) + qF (x 1) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  have e : ∀ i, ∑ y : RP K ⊕ CP K × Bool, co (i, y) x ^ 2 = qF (x i) := fun i => by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, qF, co, mul_pow, Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
    congr 1
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [e, e]
def eI : ArchimedeanCoordinateIndex K ≃ Fin (Fintype.card (ArchimedeanCoordinateIndex K)) := Fintype.equivFin _
def CoordinateLinearMap₂ : ArchimedeanRowVector K (Fin 2) →ₗ[ℝ] (Fin (Fintype.card (ArchimedeanCoordinateIndex K)) → ℝ) where
  toFun x k := co (eI.symm k) x
  map_add' x y := funext fun k => co_add _ x y
  map_smul' c x := funext fun k => co_smul _ c x
theorem Lc_ker : LinearMap.ker (CoordinateLinearMap₂ (K := K)) = ⊥ := LinearMap.ker_eq_bot'.2 fun x h =>
  co_inj fun j => by simpa [CoordinateLinearMap₂] using congrFun h (eI j)
theorem exists_schwartz_eq_gaussian_mul_gaussian : ∃ a : SchwartzMap (ArchimedeanRowVector K (Fin 2)) ℂ, ∀ x, a x = (gR (x 0) * gR (x 1) : ℝ) := by
  obtain ⟨c, -, hc⟩ := LinearMap.exists_antilipschitzWith _ (Lc_ker (K := K))
  let L := LinearMap.toContinuousLinearMap (CoordinateLinearMap₂ (K := K))
  have hc' : AntilipschitzWith c L := hc
  refine ⟨SchwartzMap.compCLMOfAntilipschitz ℂ L.hasTemperateGrowth (K := c) hc'
    (LocalHarmonicAnalysis.RealWeilRepresentation.gauss _ Real.pi_pos), fun x => ?_⟩
  show (LocalHarmonicAnalysis.RealWeilRepresentation.gauss _ Real.pi_pos) (L x) = _
  rw [LocalHarmonicAnalysis.RealWeilRepresentation.gauss_apply]
  have e : ∑ i, (L x) i * (L x) i = qF (x 0) + qF (x 1) := by
    rw [← co_sum, ← eI.symm.sum_comp (fun j => co j x ^ 2)]
    exact Finset.sum_congr rfl fun k _ => (sq _).symm
  rw [e, gR, gR, ← Real.exp_add, Complex.ofReal_exp]
  congr 2; ring
def scaledIntegralIndicator (δ : (FiniteAdeles₄ K)ˣ) (z : FiniteAdeles₄ K) : ℂ := if δ⁻¹.val * z ∈ IntegralFiniteAdeles₃ K then 1 else 0
theorem isClopen_inv_mul_mem_Ohat (δ : (FiniteAdeles₄ K)ˣ) : IsClopen {z : FiniteAdeles₄ K | δ⁻¹.val * z ∈ IntegralFiniteAdeles₃ K} := by
  have c : Continuous fun z : FiniteAdeles₄ K => δ⁻¹.val * z := continuous_const.mul continuous_id
  exact ⟨(isCompact_integralFiniteAdeles₄.isClosed).preimage c, isOpen_integralFiniteAdeles₄.preimage c⟩
theorem isCompact_inv_mul_mem_Ohat (δ : (FiniteAdeles₄ K)ˣ) : IsCompact {z : FiniteAdeles₄ K | δ⁻¹.val * z ∈ IntegralFiniteAdeles₃ K} := by
  have : {z : FiniteAdeles₄ K | δ⁻¹.val * z ∈ IntegralFiniteAdeles₃ K} = (fun z => δ.val * z) '' (IntegralFiniteAdeles₃ K : Set (FiniteAdeles₄ K)) := by
    ext z; constructor
    · intro h; exact ⟨_, h, by simp⟩
    · rintro ⟨x, hx, rfl⟩; simpa using hx
  rw [this]
  exact isCompact_integralFiniteAdeles₄.image (continuous_const.mul continuous_id)
theorem isLocallyConstant_oD (δ : (FiniteAdeles₄ K)ˣ) : IsLocallyConstant (scaledIntegralIndicator δ) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun z => ?_
  by_cases c : δ⁻¹.val * z ∈ IntegralFiniteAdeles₃ K
  · filter_upwards [(isClopen_inv_mul_mem_Ohat δ).isOpen.mem_nhds c] with w hw
    rw [scaledIntegralIndicator, scaledIntegralIndicator, if_pos (show _ ∈ IntegralFiniteAdeles₃ K from hw), if_pos c]
  · filter_upwards [(isClopen_inv_mul_mem_Ohat δ).compl.isOpen.mem_nhds c] with w hw
    rw [scaledIntegralIndicator, scaledIntegralIndicator, if_neg (show ¬ _ ∈ IntegralFiniteAdeles₃ K from hw), if_neg c]
theorem continuous_oD (δ : (FiniteAdeles₄ K)ˣ) : Continuous (scaledIntegralIndicator δ) := (isLocallyConstant_oD δ).continuous
def φD (δ : (FiniteAdeles₄ K)ˣ) (x : AdeleRingProduct K) : ℂ := gR x.1 * scaledIntegralIndicator δ x.2
theorem continuous_archimedeanGaussian : Continuous (gR : ArchimedeanCompletionProduct K → ℝ) := by
  unfold gR qF
  fun_prop
theorem φD_cont (δ : (FiniteAdeles₄ K)ˣ) : Continuous (φD δ) :=
  (Complex.continuous_ofReal.comp (continuous_archimedeanGaussian.comp continuous_fst)).mul ((continuous_oD δ).comp continuous_snd)
theorem schwartzBruhat_pureProduct_ideleTest (δ δ' : (FiniteAdeles₄ K)ˣ) : RapidDecayWithFourier (PΦ (φD δ) (φD δ')) := by
  obtain ⟨a, ha⟩ := exists_schwartz_eq_gaussian_mul_gaussian (K := K)
  let b : (Fin 2 → FiniteAdeles₄ K) → ℂ := fun y => scaledIntegralIndicator δ (y 0) * scaledIntegralIndicator δ' (y 1)
  have hb : RankinSelbergTheory.D.FiniteSchwartzBruhat b := by
    refine ⟨((isLocallyConstant_oD δ).comp_continuous (continuous_apply 0)).mul ((isLocallyConstant_oD δ').comp_continuous (continuous_apply 1)), ?_⟩
    have cp : IsCompact (univ.pi fun i : Fin 2 => {z : FiniteAdeles₄ K | (![δ, δ'] i)⁻¹.val * z ∈ IntegralFiniteAdeles₃ K}) :=
      isCompact_univ_pi fun i => isCompact_inv_mul_mem_Ohat _
    refine .intro cp fun y hy => ?_
    simp only [Set.mem_pi, mem_univ, true_imp_iff, not_forall] at hy
    obtain ⟨i, hi⟩ := hy
    fin_cases i
    · have h0 : ¬ δ⁻¹.val * y 0 ∈ IntegralFiniteAdeles₃ K := hi
      simp only [b, scaledIntegralIndicator]; rw [if_neg h0]; simp
    · have h0 : ¬ δ'⁻¹.val * y 1 ∈ IntegralFiniteAdeles₃ K := hi
      simp only [b, scaledIntegralIndicator]; rw [if_neg h0]; simp
  convert RankinSelbergTheory.D.sb_of_schwartzBruhat_tensor a hb using 1
  funext x
  simp only [PΦ, φD, pureTensor₃, ha, b, inf, fin]
  push_cast; ring
end RankinSelbergTheory.EisensteinWhittakerGL2
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal RealInnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.EisensteinWhittakerGL2
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG tG ideleToAdele isClosedEmbedding_jG jG_tG_eq_self injective_vI continuous_vI)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psK finiteAdeleAddChar trI)
variable {K : Type} [Field K] [NumberField K]
theorem ftR (b : ℝ) : ∫ x : ℝ, (Real.exp (-(Real.pi * x ^ 2)) : ℂ) * (Circle.exp (2 * Real.pi * (x * b)) : ℂ) =
    (Real.exp (-(Real.pi * b ^ 2)) : ℂ) := by
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := ℝ) (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos)
    (2 * Real.pi * Complex.I) b
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [div_self hπ, Complex.one_cpow, one_mul] at h
  have e2 : (2 * Real.pi * Complex.I) ^ 2 * (‖b‖ : ℂ) ^ 2 / (4 * Real.pi) = ((-(Real.pi * b ^ 2) : ℝ) : ℂ) := by
    have e3 : (‖b‖ : ℂ) ^ 2 = (b : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, Real.norm_eq_abs, sq_abs]; push_cast; rfl
    have e4 : (2 * (Real.pi : ℂ) * Complex.I) ^ 2 = -(4 * Real.pi ^ 2) := by rw [mul_pow, Complex.I_sq]; ring
    rw [e3, e4]; push_cast; field_simp
  rw [e2] at h
  rw [Complex.ofReal_exp, ← h]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have e5 : ((Real.exp (-(Real.pi * x ^ 2)) : ℝ) : ℂ) = Complex.exp ((-(Real.pi * x ^ 2) : ℝ)) := Complex.ofReal_exp _
  simp only [e5, Circle.coe_exp]
  rw [← Complex.exp_add]
  congr 1
  have e6 : (‖x‖ : ℂ) ^ 2 = (x : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.norm_eq_abs, sq_abs]; push_cast; rfl
  simp only [RCLike.inner_apply, conj_trivial, e6]
  push_cast; simp; ring
theorem ftC (b : ℂ) : ∫ x : ℂ, (Real.exp (-(Real.pi * (2 * ‖x‖ ^ 2))) : ℂ) * (Circle.exp (2 * Real.pi * (2 * (x * b).re)) : ℂ) =
    1 / 2 * (Real.exp (-(Real.pi * (2 * ‖b‖ ^ 2))) : ℂ) := by
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := ℂ) (b := (2 * Real.pi : ℂ)) (by simpa using Real.pi_pos)
    (4 * Real.pi * Complex.I) (conj b)
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e0 : (Real.pi : ℂ) / (2 * Real.pi) = 1 / 2 := by field_simp
  have e1 : ((Module.finrank ℝ ℂ : ℂ) / 2) = 1 := by rw [Complex.finrank_real_complex]; norm_num
  rw [e0, e1, Complex.cpow_one] at h
  have e2 : (4 * Real.pi * Complex.I) ^ 2 * (‖(starRingEnd ℂ) b‖ : ℂ) ^ 2 / (4 * (2 * Real.pi)) = ((-(Real.pi * (2 * ‖b‖ ^ 2)) : ℝ) : ℂ) := by
    have e4 : (4 * (Real.pi : ℂ) * Complex.I) ^ 2 = -(16 * Real.pi ^ 2) := by rw [mul_pow, Complex.I_sq]; ring
    rw [RCLike.norm_conj, e4]; push_cast; field_simp; ring
  rw [e2] at h
  rw [Complex.ofReal_exp, ← h]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have e5 : ((Real.exp (-(Real.pi * (2 * ‖x‖ ^ 2))) : ℝ) : ℂ) = Complex.exp ((-(Real.pi * (2 * ‖x‖ ^ 2)) : ℝ)) := Complex.ofReal_exp _
  simp only [e5, Circle.coe_exp]
  rw [← Complex.exp_add]
  congr 1
  have e7 : inner ℝ ((starRingEnd ℂ) b) x = (x * b).re := by
    rw [Complex.inner]; simp [mul_comm]
  rw [e7]
  push_cast; ring
theorem archimedeanGaussian_eq_prod (x : ArchimedeanCompletionProduct K) : gR x = (∏ w, Real.exp (-(Real.pi * x.1 w ^ 2))) * ∏ w, Real.exp (-(Real.pi * (2 * ‖x.2 w‖ ^ 2))) := by
  rw [gR, qF, ← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add, mul_add, Finset.mul_sum, Finset.mul_sum,
    Finset.sum_neg_distrib, Finset.sum_neg_distrib, neg_add]
theorem circleExp_sum_eq_prod {ι : Type} (s : Finset ι) (f : ι → ℝ) : (Circle.exp (∑ i ∈ s, f i) : ℂ) = ∏ i ∈ s, (Circle.exp (f i) : ℂ) := by
  simp only [Circle.coe_exp]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.sum_mul]
theorem circleExp_trace_mul_eq_prod_places (x b : ArchimedeanCompletionProduct K) : (Circle.exp (2 * Real.pi * trI (x * b)) : ℂ) =
    (∏ w, (Circle.exp (2 * Real.pi * (x.1 w * b.1 w)) : ℂ)) * ∏ w, (Circle.exp (2 * Real.pi * (2 * (x.2 w * b.2 w).re)) : ℂ) := by
  rw [← circleExp_sum_eq_prod, ← circleExp_sum_eq_prod, trI, mul_add, Finset.mul_sum, Finset.mul_sum, Circle.exp_add]
  simp
instance volH : (volume : Measure (ArchimedeanCompletionProduct K)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod, volume_pi, volume_pi]
  have h0 : (volume : Measure ℂ).IsAddHaarMeasure := inferInstance
  have h1 : (Measure.pi fun _ : RP K => (volume : Measure ℝ)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  have h2 : (Measure.pi fun _ : CP K => (volume : Measure ℂ)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  infer_instance
theorem μR_eq : ∃ c : NNReal, c ≠ 0 ∧ μR K = c • (volume : Measure (ArchimedeanCompletionProduct K)) :=
  ⟨_, (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne', Measure.isAddLeftInvariant_eq_smul _ _⟩
theorem FG_ex : ∃ c : ℂ, c ≠ 0 ∧ ∀ b : ArchimedeanCompletionProduct K, ∫ x, (gR x : ℂ) * (Circle.exp (2 * Real.pi * trI (x * b)) : ℂ) ∂μR K = c * gR b := by
  obtain ⟨c, c0, e⟩ := μR_eq (K := K)
  refine ⟨(c : ℝ) * (1 / 2) ^ Fintype.card (CP K), ?_, fun b => ?_⟩
  · have : (c : ℂ) ≠ 0 := by exact_mod_cast c0
    exact mul_ne_zero (by exact_mod_cast c0) (by simp)
  rw [e, integral_smul_nnreal_measure, Measure.volume_eq_prod]
  have e1 : ∀ x : ArchimedeanCompletionProduct K, (gR x : ℂ) * (Circle.exp (2 * Real.pi * trI (x * b)) : ℂ) =
      (∏ w, (Real.exp (-(Real.pi * x.1 w ^ 2)) : ℂ) * (Circle.exp (2 * Real.pi * (x.1 w * b.1 w)) : ℂ)) *
      ∏ w, (Real.exp (-(Real.pi * (2 * ‖x.2 w‖ ^ 2))) : ℂ) * (Circle.exp (2 * Real.pi * (2 * (x.2 w * b.2 w).re)) : ℂ) := fun x => by
    rw [archimedeanGaussian_eq_prod, circleExp_trace_mul_eq_prod_places, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    push_cast; ring
  simp only [e1]
  rw [integral_prod_mul (fun u : RP K → ℝ => ∏ w, (Real.exp (-(Real.pi * u w ^ 2)) : ℂ) * (Circle.exp (2 * Real.pi * (u w * b.1 w)) : ℂ))
    (fun u : CP K → ℂ => ∏ w, (Real.exp (-(Real.pi * (2 * ‖u w‖ ^ 2))) : ℂ) * (Circle.exp (2 * Real.pi * (2 * (u w * b.2 w).re)) : ℂ)),
    volume_pi, volume_pi,
    integral_fintype_prod_eq_prod (fun w (a : ℝ) => (Real.exp (-(Real.pi * a ^ 2)) : ℂ) * (Circle.exp (2 * Real.pi * (a * b.1 w)) : ℂ)),
    integral_fintype_prod_eq_prod (fun w (a : ℂ) => (Real.exp (-(Real.pi * (2 * ‖a‖ ^ 2))) : ℂ) * (Circle.exp (2 * Real.pi * (2 * (a * b.2 w).re)) : ℂ))]
  simp only [ftR, ftC]
  rw [Finset.prod_mul_distrib, archimedeanGaussian_eq_prod]
  simp only [Finset.prod_const, Finset.card_univ, NNReal.smul_def, Complex.real_smul]
  push_cast; ring
theorem integrable_archimedeanGaussian : Integrable (fun x : ArchimedeanCompletionProduct K => (gR x : ℂ)) (μR K) := by
  obtain ⟨c, c0, e⟩ := μR_eq (K := K)
  rw [e]
  refine Integrable.smul_measure ?_ ENNReal.coe_ne_top
  rw [Measure.volume_eq_prod]
  have i1 : Integrable (fun u : RP K → ℝ => ∏ w, (Real.exp (-(Real.pi * u w ^ 2)) : ℂ)) := by
    rw [volume_pi]
    refine Integrable.fintype_prod (f := fun w (a : ℝ) => (Real.exp (-(Real.pi * a ^ 2)) : ℂ)) fun w => ?_
    have : Integrable (fun x : ℝ => Real.exp (-(Real.pi * x ^ 2))) := by simpa using integrable_exp_neg_mul_sq Real.pi_pos
    exact this.ofReal
  have i2 : Integrable (fun u : CP K → ℂ => ∏ w, (Real.exp (-(Real.pi * (2 * ‖u w‖ ^ 2))) : ℂ)) := by
    rw [volume_pi]
    refine Integrable.fintype_prod (f := fun w (a : ℂ) => (Real.exp (-(Real.pi * (2 * ‖a‖ ^ 2))) : ℂ)) fun w => ?_
    have := RankinSelbergTheory.RankinSelbergArchimedeanGL2.integrable_gaussian_complex_norm_sq (b := 2 * Real.pi) (by positivity)
    have h2 : Integrable (fun x : ℂ => Real.exp (-(Real.pi * (2 * ‖x‖ ^ 2)))) :=
      this.congr (.of_forall fun x => by simp only; congr 1; ring)
    exact h2.ofReal
  refine (i1.mul_prod i2).congr (.of_forall fun x => ?_)
  simp only [archimedeanGaussian_eq_prod]; push_cast; rfl
end RankinSelbergTheory.EisensteinWhittakerGL2
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.EisensteinWhittakerGL2
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG tG ideleToAdele isClosedEmbedding_jG jG_tG_eq_self injective_vI continuous_vI)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psK finiteAdeleAddChar trI)
variable {K : Type} [Field K] [NumberField K]
theorem ideleIdealIndicator_one (z : FiniteAdeles₄ K) : scaledIntegralIndicator (1 : (FiniteAdeles₄ K)ˣ) z = if z ∈ IntegralFiniteAdeles₃ K then 1 else 0 := by simp [scaledIntegralIndicator]
theorem oD_eq_indicator (δ : (FiniteAdeles₄ K)ˣ) : scaledIntegralIndicator δ = {z : FiniteAdeles₄ K | δ⁻¹.val * z ∈ IntegralFiniteAdeles₃ K}.indicator fun _ => 1 := funext fun z => by
  simp [scaledIntegralIndicator, Set.indicator]
theorem integrable_oD (δ : (FiniteAdeles₄ K)ˣ) : Integrable (scaledIntegralIndicator δ) (μF K) := by
  rw [oD_eq_indicator]
  exact (integrable_indicator_iff (isClopen_inv_mul_mem_Ohat δ).isOpen.measurableSet).2
    (integrableOn_const (isCompact_inv_mul_mem_Ohat δ).measure_lt_top.ne)
def FourierIntegralIndicator (c : FiniteAdeles₄ K) : ℂ := ∫ z, scaledIntegralIndicator 1 z * (finiteAdeleAddChar (z * c) : ℂ) ∂μF K
theorem fourier_integralAdeleIndicator_eq_ite (c : FiniteAdeles₄ K) : FourierIntegralIndicator c = if ∀ x ∈ IntegralFiniteAdeles₃ K, finiteAdeleAddChar (x * c) = 1 then 1 else 0 := by
  split_ifs with h
  · have e : ∀ z, scaledIntegralIndicator 1 z * (finiteAdeleAddChar (z * c) : ℂ) = scaledIntegralIndicator 1 z := fun z => by
      by_cases hz : z ∈ IntegralFiniteAdeles₃ K
      · simp [ideleIdealIndicator_one, hz, h z hz]
      · simp [ideleIdealIndicator_one, hz]
    simp only [FourierIntegralIndicator, e]
    rw [oD_eq_indicator, integral_indicator (isClopen_inv_mul_mem_Ohat _).isOpen.measurableSet, setIntegral_const, Measure.real]
    have : {z : FiniteAdeles₄ K | (1 : (FiniteAdeles₄ K)ˣ)⁻¹.val * z ∈ IntegralFiniteAdeles₃ K} = IntegralFiniteAdeles₃ K := by ext; simp
    rw [this, μF_one]; simp
  · obtain ⟨x₀, hx, hn⟩ : ∃ x₀ ∈ IntegralFiniteAdeles₃ K, finiteAdeleAddChar (x₀ * c) ≠ 1 := by
      by_contra c'
      exact h fun x hx => not_not.1 fun e => c' ⟨x, hx, e⟩
    have e := integral_add_right_eq_self (μ := μF K) (fun z => scaledIntegralIndicator 1 z * (finiteAdeleAddChar (z * c) : ℂ)) x₀
    have e2 : ∀ z, scaledIntegralIndicator 1 (z + x₀) * (finiteAdeleAddChar ((z + x₀) * c) : ℂ) = (finiteAdeleAddChar (x₀ * c) : ℂ) * (scaledIntegralIndicator 1 z * (finiteAdeleAddChar (z * c) : ℂ)) := fun z => by
      have : z + x₀ ∈ IntegralFiniteAdeles₃ K ↔ z ∈ IntegralFiniteAdeles₃ K := by
        constructor
        · intro h'; simpa using sub_mem h' hx
        · intro h'; exact add_mem h' hx
      rw [add_mul, AddChar.map_add_eq_mul, ideleIdealIndicator_one, ideleIdealIndicator_one]
      simp only [this]
      push_cast; ring
    simp only [e2, integral_const_mul] at e
    have n : (finiteAdeleAddChar (x₀ * c) : ℂ) ≠ 1 := fun h' => hn (Circle.ext (by simpa using h'))
    refine (mul_eq_zero.1 (?_ : ((finiteAdeleAddChar (x₀ * c) : ℂ) - 1) * FourierIntegralIndicator c = 0)).resolve_left (sub_ne_zero.2 n)
    rw [sub_mul, FourierIntegralIndicator, e, one_mul, sub_self]
theorem exists_FA_eq_mul_gR_mul_ite : ∃ c : ℂ, c ≠ 0 ∧ ∀ b : AdeleRingProduct K, AdelicFourierTransform₂ (φD 1) b = c * gR b.1 * (if ∀ x ∈ IntegralFiniteAdeles₃ K, finiteAdeleAddChar (x * b.2) = 1 then 1 else 0) := by
  obtain ⟨c, c0, h⟩ := FG_ex (K := K)
  refine ⟨c, c0, fun b => ?_⟩
  rw [AdelicFourierTransform₂, μA]
  have e : ∀ x : AdeleRingProduct K, φD 1 x * χK K (x * b) = ((gR x.1 : ℂ) * (Circle.exp (2 * Real.pi * trI (x.1 * b.1)) : ℂ)) *
      (scaledIntegralIndicator 1 x.2 * (finiteAdeleAddChar (x.2 * b.2) : ℂ)) := fun x => by
    show (gR x.1 : ℂ) * scaledIntegralIndicator 1 x.2 * (((Circle.exp (2 * Real.pi * trI (x * b).1) * finiteAdeleAddChar (x * b).2 : Circle)) : ℂ) = _
    rw [Circle.coe_mul]
    show (gR x.1 : ℂ) * scaledIntegralIndicator 1 x.2 * ((Circle.exp (2 * Real.pi * trI (x.1 * b.1)) : ℂ) * (finiteAdeleAddChar (x.2 * b.2) : ℂ)) = _
    ring
  simp only [e]
  rw [integral_prod_mul (fun u : ArchimedeanCompletionProduct K => (gR u : ℂ) * (Circle.exp (2 * Real.pi * trI (u * b.1)) : ℂ))
    (fun z : FiniteAdeles₄ K => scaledIntegralIndicator 1 z * (finiteAdeleAddChar (z * b.2) : ℂ)), h]
  show _ * FourierIntegralIndicator b.2 = _
  rw [fourier_integralAdeleIndicator_eq_ite]
theorem φD_int (δ : (FiniteAdeles₄ K)ˣ) : Integrable (φD δ) (μA K) :=
  integrable_archimedeanGaussian.mul_prod (integrable_oD δ)
theorem φD_zero : φD (1 : (FiniteAdeles₄ K)ˣ) 0 ≠ 0 := by
  simp [φD, gR, qF, scaledIntegralIndicator]
variable (K) in
abbrev ArchimedeanIdele := (RP K → ℝˣ) × (CP K → ℂˣ)
instance (priority := high) measurableSpace_infiniteIdele : MeasurableSpace (ArchimedeanIdele K) := borel _
instance borelSpace_infiniteIdele : BorelSpace (ArchimedeanIdele K) := ⟨rfl⟩
instance (priority := high) measurableSpace_finiteIdele : MeasurableSpace (FiniteAdeles₄ K)ˣ := borel _
instance borelSpace_finiteIdele : BorelSpace (FiniteAdeles₄ K)ˣ := ⟨rfl⟩
variable (K) in
abbrev TT := Multiplicative (RP K ⊕ CP K → ℝ)
instance tMeas : MeasurableSpace (TT K) := borel _
instance tBorel : BorelSpace (TT K) := ⟨rfl⟩
def lgV (t : ArchimedeanIdele K) : RP K ⊕ CP K → ℝ := Sum.elim (fun w => Real.log ‖(t.1 w : ℝ)‖) fun w => Real.log ‖(t.2 w : ℂ)‖
def lgH : ArchimedeanIdele K →* TT K where
  toFun t := Multiplicative.ofAdd (lgV t)
  map_one' := by
    show Multiplicative.ofAdd _ = Multiplicative.ofAdd 0
    congr 1; funext i; rcases i with w | w <;> simp [lgV]
  map_mul' a b := by
    show Multiplicative.ofAdd _ = Multiplicative.ofAdd (lgV a + lgV b)
    congr 1; funext i
    rcases i with w | w
    · simp [lgV, Real.log_mul]
    · simp [lgV, Real.log_mul]
theorem continuous_archimedeanLogVector : Continuous (lgV : ArchimedeanIdele K → _) := by
  refine continuous_pi fun i => ?_
  rcases i with w | w
  · exact Continuous.log (continuous_norm.comp (Units.continuous_val.comp ((continuous_apply w).comp continuous_fst)))
      fun t => by simp
  · exact Continuous.log (continuous_norm.comp (Units.continuous_val.comp ((continuous_apply w).comp continuous_snd)))
      fun t => by simp
theorem continuous_archimedeanLogHom : Continuous (lgH : ArchimedeanIdele K → TT K) := continuous_ofAdd.comp continuous_archimedeanLogVector
theorem surjective_archimedeanLogHom : Function.Surjective (lgH : ArchimedeanIdele K → TT K) := fun x => by
  refine ⟨(fun w => Units.mk0 (Real.exp (Multiplicative.toAdd x (.inl w))) (Real.exp_ne_zero _),
    fun w => Units.mk0 ((Real.exp (Multiplicative.toAdd x (.inr w)) : ℝ) : ℂ) (by simp [Complex.exp_ne_zero])), ?_⟩
  show Multiplicative.ofAdd _ = x
  apply Multiplicative.toAdd.injective
  funext i
  rcases i with w | w <;> simp [lgV, abs_of_pos (Real.exp_pos _)]
theorem isCompact_units_norm_annulus {𝕜 : Type} [NormedField 𝕜] [ProperSpace 𝕜] {a b : ℝ} (ha : 0 < a) :
    IsCompact {u : 𝕜ˣ | a ≤ ‖(u : 𝕜)‖ ∧ ‖(u : 𝕜)‖ ≤ b} := by
  rw [Units.isEmbedding_val₀.isCompact_iff]
  have e : (Units.val '' {u : 𝕜ˣ | a ≤ ‖(u : 𝕜)‖ ∧ ‖(u : 𝕜)‖ ≤ b}) = {x : 𝕜 | a ≤ ‖x‖ ∧ ‖x‖ ≤ b} := by
    ext x; constructor
    · rintro ⟨u, h, rfl⟩; exact h
    · intro h
      have : x ≠ 0 := fun e => by simp [e] at h; linarith
      exact ⟨Units.mk0 x this, h, rfl⟩
  rw [e]
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  · exact (Metric.isBounded_closedBall (x := (0 : 𝕜)) (r := b)).subset fun x h => by simpa using h.2
theorem tendsto_archimedeanLogHom_cocompact : Tendsto (lgH : ArchimedeanIdele K → TT K) (cocompact _) (cocompact _) := by
  refine (hasBasis_cocompact.tendsto_iff hasBasis_cocompact).2 fun C hC => ?_
  obtain ⟨R, hR⟩ := (hC.image continuous_toAdd).isBounded.subset_closedBall 0
  have b : ∀ t, lgH t ∈ C → ∀ i, |lgV t i| ≤ R := fun t h i => by
    have h1 : lgV t ∈ Metric.closedBall (0 : RP K ⊕ CP K → ℝ) R := hR ⟨lgH t, h, rfl⟩
    exact (norm_le_pi_norm (lgV t) i).trans (mem_closedBall_zero_iff.1 h1)
  refine ⟨(univ.pi fun _ : RP K => {u : ℝˣ | Real.exp (-R) ≤ ‖(u : ℝ)‖ ∧ ‖(u : ℝ)‖ ≤ Real.exp R}) ×ˢ
    (univ.pi fun _ : CP K => {u : ℂˣ | Real.exp (-R) ≤ ‖(u : ℂ)‖ ∧ ‖(u : ℂ)‖ ≤ Real.exp R}),
    (isCompact_univ_pi fun _ => isCompact_units_norm_annulus (Real.exp_pos _)).prod (isCompact_univ_pi fun _ => isCompact_units_norm_annulus (Real.exp_pos _)), fun t ht hc => ht ?_⟩
  have bd : ∀ {a : ℝ}, 0 < a → |Real.log a| ≤ R → Real.exp (-R) ≤ a ∧ a ≤ Real.exp R := fun {a} a0 h => by
    obtain ⟨h1, h2⟩ := abs_le.1 h
    exact ⟨(Real.le_log_iff_exp_le a0).1 h1, (Real.log_le_iff_le_exp a0).1 h2⟩
  refine ⟨fun w _ => bd (norm_pos_iff.2 (Units.ne_zero _)) (b t hc (.inl w)), fun w _ => bd (norm_pos_iff.2 (Units.ne_zero _)) (b t hc (.inr w))⟩
variable (K) in
def mT : Measure (TT K) := (volume : Measure (RP K ⊕ CP K → ℝ)).map Multiplicative.ofAdd
def hT : (RP K ⊕ CP K → ℝ) ≃ₜ TT K where
  toEquiv := Multiplicative.ofAdd
  continuous_toFun := continuous_ofAdd
  continuous_invFun := continuous_toAdd
theorem isHaarMeasure_mT : (mT K).IsHaarMeasure := by
  have e : mT K = (volume : Measure (RP K ⊕ CP K → ℝ)).map hT := rfl
  have h1 : (mT K).IsMulLeftInvariant := ⟨fun u => by
    obtain ⟨b, rfl⟩ := hT.surjective u
    rw [e, Measure.map_map (measurable_const_mul _) hT.measurable,
      show (fun v => hT b * v) ∘ hT = hT ∘ (b + ·) from rfl,
      ← Measure.map_map hT.measurable (measurable_const_add b), map_add_left_eq_self]⟩
  have h2 : IsFiniteMeasureOnCompacts (mT K) := MeasureTheory.Measure.IsFiniteMeasureOnCompacts.map _ hT
  have h3 : (mT K).IsOpenPosMeasure := hT.continuous.isOpenPosMeasure_map hT.surjective
  exact {}
theorem integral_comp_archimedeanLogVector (m : Measure (ArchimedeanIdele K)) [m.IsHaarMeasure] : ∃ c : NNReal, c ≠ 0 ∧ ∀ f : (RP K ⊕ CP K → ℝ) → ℂ, Continuous f →
    ∫ t, f (lgV t) ∂m = c * ∫ x, f x := by
  have := isHaarMeasure_mT (K := K)
  have h1 : (m.map lgH).IsHaarMeasure := Measure.isHaarMeasure_map m lgH continuous_archimedeanLogHom surjective_archimedeanLogHom tendsto_archimedeanLogHom_cocompact
  obtain ⟨c, c0, e⟩ := SymplecticTransfer.haar_eq_smul (m.map lgH) (mT K)
  refine ⟨c, c0, fun f hf => ?_⟩
  have e1 : ∫ t, f (lgV t) ∂m = ∫ x, f (Multiplicative.toAdd x) ∂(m.map lgH) :=
    (integral_map (μ := m) (φ := lgH) continuous_archimedeanLogHom.measurable.aemeasurable (f := fun x => f (Multiplicative.toAdd x))
      (hf.comp continuous_toAdd).aestronglyMeasurable).symm
  rw [e1, e, integral_smul_nnreal_measure, mT, show ⇑Multiplicative.ofAdd = ⇑(hT (K := K)) from rfl,
    hT.measurableEmbedding.integral_map, NNReal.smul_def, Complex.real_smul]
  rfl
theorem prodInt {α β : Type} [Group α] [TopologicalSpace α] [IsTopologicalGroup α] [LocallyCompactSpace α]
    [SecondCountableTopology α] [T2Space α] [MeasurableSpace α] [BorelSpace α] [Group β] [TopologicalSpace β]
    [IsTopologicalGroup β] [LocallyCompactSpace β] [SecondCountableTopology β] [T2Space β] [MeasurableSpace β]
    [BorelSpace β] [mX : MeasurableSpace (α × β)] (hX : mX = Prod.instMeasurableSpace)
    (μ : Measure (α × β)) [μ.IsHaarMeasure] (m1 : Measure α) [m1.IsHaarMeasure] (m2 : Measure β) [m2.IsHaarMeasure] :
    ∃ c : NNReal, c ≠ 0 ∧ ∀ (f : α → ℂ) (g : β → ℂ), ∫ p, f p.1 * g p.2 ∂μ = c * ((∫ x, f x ∂m1) * ∫ y, g y ∂m2) := by
  subst hX
  obtain ⟨c, hc, e⟩ := SymplecticTransfer.haar_eq_smul μ (m1.prod m2)
  refine ⟨c, hc, fun f g => ?_⟩
  rw [e, integral_smul_nnreal_measure, integral_prod_mul, NNReal.smul_def, Complex.real_smul]
theorem iaM : (measurableSpace_infiniteAdele : MeasurableSpace (IdeleGroup₃ K)) = (@Prod.instMeasurableSpace (ArchimedeanIdele K) (FiniteAdeles₄ K)ˣ _ _) :=
  (Prod.borelSpace (α := ArchimedeanIdele K) (β := (FiniteAdeles₄ K)ˣ)).measurable_eq.symm
theorem split_ex : ∃ (C : ℂ) (lf : Measure (FiniteAdeles₄ K)ˣ), C ≠ 0 ∧ lf.IsHaarMeasure ∧ lf (IntegralFiniteAdeleUnits K) = 1 ∧
    ∀ (f : (RP K ⊕ CP K → ℝ) → ℂ) (g : (FiniteAdeles₄ K)ˣ → ℂ), Continuous f →
      ∫ t : IdeleGroup₃ K, f (lgV t.1) * g t.2 ∂νA K = C * ((∫ x, f x) * ∫ u, g u ∂lf) := by
  obtain ⟨h1, h2⟩ := SymplecticTransfer.normalizedHaar_spec_of_isCompact_isOpen (H := (FiniteAdeles₄ K)ˣ) isCompact_UO isOpen_integralFiniteAdeleUnits ⟨1, one_mem _⟩
  have := h1
  let m : Measure (ArchimedeanIdele K) := Measure.haar
  obtain ⟨c, c0, e⟩ := prodInt (mX := measurableSpace_infiniteAdele) iaM (νA K) m (SymplecticTransfer.normalizedHaar (FiniteAdeles₄ K)ˣ (IntegralFiniteAdeleUnits K))
  obtain ⟨d, d0, e'⟩ := integral_comp_archimedeanLogVector (K := K) m
  refine ⟨c * d, _, mul_ne_zero (by exact_mod_cast c0) (by exact_mod_cast d0), h1, h2, fun f g hf => ?_⟩
  rw [e (fun t => f (lgV t)) g, e' f hf]; ring
end EisensteinWhittakerGL2
end RankinSelbergTheory
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.EisensteinWhittakerGL2
open AutomorphicRepresentationsGL
open AdelicSymplecticBasics (Fv)
open SymplecticTransfer (qv unif residueCard_pos₃ residueCard_ne_zero₄ one_lt_residueCard₇ norm_unif_zpow)
variable {K : Type} [Field K] [NumberField K]
theorem ev_ne (v : Pl K) (u : (FiniteAdeles₄ K)ˣ) : ev v u.val ≠ 0 := (u.isUnit.map (ev v)).ne_zero
def kv (v : Pl K) (u : (FiniteAdeles₄ K)ˣ) : ℤ := -(SymplecticTransfer.exists_norm_zpow (ev_ne v u)).choose
theorem norm_ev_eq_zpow_neg_kv (v : Pl K) (u : (FiniteAdeles₄ K)ˣ) : ‖ev v u.val‖ = qv v ^ (-kv v u) := by
  rw [kv, neg_neg]; exact (SymplecticTransfer.exists_norm_zpow (ev_ne v u)).choose_spec
theorem q_inj (v : Pl K) {a b : ℤ} (h : qv v ^ a = qv v ^ b) : a = b :=
  zpow_right_injective₀ (residueCard_pos₃ v) (one_lt_residueCard₇ v).ne' h
theorem ideleValuation_eq_of_norm_eq {v : Pl K} {u : (FiniteAdeles₄ K)ˣ} {k : ℤ} (h : ‖ev v u.val‖ = qv v ^ (-k)) : kv v u = k :=
  neg_injective (q_inj v ((norm_ev_eq_zpow_neg_kv v u).symm.trans h))
theorem ideleValuation_mul (v : Pl K) (a b : (FiniteAdeles₄ K)ˣ) : kv v (a * b) = kv v a + kv v b := ideleValuation_eq_of_norm_eq (by
  rw [Units.val_mul, map_mul, norm_mul, norm_ev_eq_zpow_neg_kv, norm_ev_eq_zpow_neg_kv, ← zpow_add₀ (residueCard_ne_zero₄ v)]; congr 1; ring)
theorem ideleValuation_one (v : Pl K) : kv v (1 : (FiniteAdeles₄ K)ˣ) = 0 := ideleValuation_eq_of_norm_eq (by simp)
theorem ideleValuation_inv (v : Pl K) (a : (FiniteAdeles₄ K)ˣ) : kv v a⁻¹ = -kv v a := by
  have := ideleValuation_mul v a a⁻¹
  rw [mul_inv_cancel, ideleValuation_one] at this; omega
theorem mem_unitIdeles_iff_ideleValuation_eq_zero {a : (FiniteAdeles₄ K)ˣ} : a ∈ IntegralFiniteAdeleUnits K ↔ ∀ v, kv v a = 0 := by
  rw [mem_integralFiniteAdeleUnits_iff]
  refine forall_congr' fun v => ⟨fun h => ideleValuation_eq_of_norm_eq (by simp [h]), fun h => by rw [norm_ev_eq_zpow_neg_kv, h]; simp⟩
def gU (T : Finset (Pl K)) (a : ∀ v : Pl K, (Fv K v)ˣ) : (FiniteAdeles₄ K)ˣ :=
  ⟨FiniteAdeles₄.mk' (fun v => if v ∈ T then (a v).val else 1) (T.finite_toSet.eventually_cofinite_notMem.mono fun v hv => by
      simp only [if_neg (show v ∉ T from hv)]; simp),
   FiniteAdeles₄.mk' (fun v => if v ∈ T then (a v)⁻¹.val else 1) (T.finite_toSet.eventually_cofinite_notMem.mono fun v hv => by
      simp only [if_neg (show v ∉ T from hv)]; simp),
   ext_ev fun v => by
     by_cases h : v ∈ T <;> simp [h],
   ext_ev fun v => by
     by_cases h : v ∈ T <;> simp [h]⟩
theorem eval_ideleOfFinset (T : Finset (Pl K)) (a) (v : Pl K) : ev v (gU T a).val = if v ∈ T then (a v).val else 1 := rfl
def pw (T : Finset (Pl K)) (p : T → ℤ) : (FiniteAdeles₄ K)ˣ := gU T fun v => if h : v ∈ T then unif v ^ p ⟨v, h⟩ else 1
theorem kv_pw_eq_dite (T : Finset (Pl K)) (p : T → ℤ) (v : Pl K) : kv v (pw T p) = if h : v ∈ T then p ⟨v, h⟩ else 0 := by
  refine ideleValuation_eq_of_norm_eq ?_
  rw [pw, eval_ideleOfFinset]
  by_cases h : v ∈ T
  · simp only [h, if_true, dif_pos]; rw [norm_unif_zpow]
  · simp [h]
theorem fin_int (lf : Measure (FiniteAdeles₄ K)ˣ) [lf.IsHaarMeasure] (h1 : lf (IntegralFiniteAdeleUnits K) = 1) (T : Finset (Pl K)) (a b : Pl K → ℤ)
    (x : Pl K → ℂ) (g : (FiniteAdeles₄ K)ˣ → ℂ) (hg : ∀ u, g u = if (∀ v ∉ T, kv v u = 0) ∧ ∀ v ∈ T, a v ≤ kv v u ∧ kv v u ≤ b v
      then ∏ v ∈ T, x v ^ kv v u else 0) :
    ∫ u, g u ∂lf = ∏ v ∈ T, ∑ k ∈ Finset.Icc (a v) (b v), x v ^ k := by
  set P := Fintype.piFinset (fun v : T => Finset.Icc (a v) (b v)) with hP
  let C : (T → ℤ) → Set (FiniteAdeles₄ K)ˣ := fun p => (fun u => (pw T p)⁻¹ * u) ⁻¹' (IntegralFiniteAdeleUnits K)
  have mC : ∀ p u, u ∈ C p ↔ (∀ v ∉ T, kv v u = 0) ∧ ∀ v : T, kv v u = p v := fun p u => by
    show (pw T p)⁻¹ * u ∈ IntegralFiniteAdeleUnits K ↔ _
    rw [mem_unitIdeles_iff_ideleValuation_eq_zero]
    simp only [ideleValuation_mul, ideleValuation_inv, kv_pw_eq_dite]
    constructor
    · intro h
      refine ⟨fun v hv => by simpa [hv] using h v, fun v => ?_⟩
      have := h v.1
      rw [dif_pos v.2] at this
      simp only [Subtype.coe_eta] at this
      omega
    · rintro ⟨h, h'⟩ v
      by_cases hv : v ∈ T
      · simp only [hv, dif_pos]; have := h' ⟨v, hv⟩; simp only at this; omega
      · simp [hv, h v hv]
  have hm : ∀ p, MeasurableSet (C p) := fun p => (isOpen_integralFiniteAdeleUnits.preimage (continuous_const.mul continuous_id)).measurableSet
  have hl : ∀ p, lf (C p) = 1 := fun p => by
    show lf ((fun u => (pw T p)⁻¹ * u) ⁻¹' (IntegralFiniteAdeleUnits K)) = 1
    rw [measure_preimage_mul, h1]
  have e : g = fun u => ∑ p ∈ P, (C p).indicator (fun _ => ∏ v : T, x v ^ p v) u := by
    funext u
    rw [hg]
    split_ifs with h
    · let p₀ : T → ℤ := fun v => kv v u
      have m0 : p₀ ∈ P := Fintype.mem_piFinset.2 fun v => Finset.mem_Icc.2 (h.2 v v.2)
      rw [Finset.sum_eq_single p₀, Set.indicator_of_mem ((mC _ _).2 ⟨h.1, fun v => rfl⟩), ← Finset.prod_coe_sort]
      · intro p _ hp
        refine Set.indicator_of_notMem (fun c => hp (funext fun v => ?_)) _
        exact (((mC _ _).1 c).2 v).symm
      · exact fun c => (c m0).elim
    · refine (Finset.sum_eq_zero fun p hp => Set.indicator_of_notMem (fun c => h ?_) _).symm
      obtain ⟨c1, c2⟩ := (mC _ _).1 c
      refine ⟨c1, fun v hv => ?_⟩
      have := Fintype.mem_piFinset.1 hp ⟨v, hv⟩
      rw [c2 ⟨v, hv⟩]
      exact Finset.mem_Icc.1 this
  have ii : ∀ p, Integrable ((C p).indicator fun _ => ∏ v : T, x v ^ p v) lf := fun p =>
    (integrable_indicator_iff (hm p)).2 (integrableOn_const (by simp [hl]))
  rw [e, integral_finsetSum _ fun p _ => ii p]
  simp only [integral_indicator (hm _), setIntegral_const, Measure.real, hl]
  rw [← Finset.prod_coe_sort T fun v => ∑ k ∈ Finset.Icc (a v) (b v), x v ^ k, Finset.prod_univ_sum]
  simp
  rfl
end RankinSelbergTheory.EisensteinWhittakerGL2
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.EisensteinWhittakerGL2
open AutomorphicRepresentationsGL
open AdelicSymplecticBasics (Fv)
open SymplecticTransfer (qv unif residueCard_pos₃ residueCard_ne_zero₄ one_lt_residueCard₇ norm_unif_zpow)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi finiteAdeleAddChar finiteAdelicChar_update psi_triv psi_ne psi_unram)
variable {K : Type} [Field K] [NumberField K]
def PsiTrivialOnBall (v : Pl K) (m : ℕ) : Prop := ∀ x : Fv K v, ‖x‖ ≤ qv v ^ m → psi v x = 1
theorem Sd_mono {v : Pl K} {m m' : ℕ} (h : PsiTrivialOnBall v m') (e : m ≤ m') : PsiTrivialOnBall v m := fun x hx =>
  h x (hx.trans (pow_le_pow_right₀ (one_lt_residueCard₇ v).le e))
theorem Sd_zero (v : Pl K) : PsiTrivialOnBall v 0 := fun x hx => psi_triv v x (by simpa using hx)
theorem Sd_ex (v : Pl K) : ∃ d, PsiTrivialOnBall v d ∧ ¬ PsiTrivialOnBall v (d + 1) := by
  have ne : ∃ m, ¬ PsiTrivialOnBall v m := by
    obtain ⟨x, hx⟩ : ∃ x, psi v x ≠ 1 := by
      by_contra c
      exact psi_ne v (DFunLike.ext _ _ fun x => (not_not.1 (not_exists.1 c x)).trans (AddChar.one_apply x).symm)
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ‖x‖ (one_lt_residueCard₇ v)
    exact ⟨m, fun h => hx (h x hm.le)⟩
  have := Nat.find_spec ne
  have h0 : Nat.find ne ≠ 0 := fun e => this (e ▸ Sd_zero v)
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero h0
  refine ⟨d, not_not.1 (Nat.find_min ne (by omega)), by rw [← Nat.succ_eq_add_one, ← hd]; exact this⟩
def dv (v : Pl K) : ℕ := (Sd_ex v).choose
theorem psiTrivialOnBall_differentExponent (v : Pl K) : PsiTrivialOnBall v (dv v) := (Sd_ex v).choose_spec.1
theorem not_Sd_dv_add_one (v : Pl K) : ¬ PsiTrivialOnBall v (dv v + 1) := (Sd_ex v).choose_spec.2
theorem eventually_dv_eq_zero : ∀ᶠ v : Pl K in cofinite, dv v = 0 := psi_unram.mono fun v h => by
  by_contra c
  obtain ⟨x, hx, h'⟩ := h.2
  exact h' (Sd_mono (psiTrivialOnBall_differentExponent v) (Nat.one_le_iff_ne_zero.2 c) x (by simpa using hx))
def DifferentPlaces : Finset (Pl K) := (eventually_cofinite.1 (eventually_dv_eq_zero (K := K))).toFinset
theorem mem_differentPlaces_iff {v : Pl K} : v ∈ DifferentPlaces ↔ dv v ≠ 0 := by simp [DifferentPlaces]
def δ : (FiniteAdeles₄ K)ˣ := gU DifferentPlaces fun v => unif v ^ (dv v : ℤ)
theorem ideleValuation_differentIdele (v : Pl K) : kv v (δ : (FiniteAdeles₄ K)ˣ) = dv v := by
  refine ideleValuation_eq_of_norm_eq ?_
  rw [δ, eval_ideleOfFinset]
  by_cases h : v ∈ DifferentPlaces
  · simp only [h, if_true]; rw [norm_unif_zpow]
  · have := not_not.1 (mem_differentPlaces_iff.not.1 h); simp [h, this]
theorem update_mem_integralAdeles {v : Pl K} {x : Fv K v} (h : ‖x‖ ≤ 1) : upd v 0 x ∈ IntegralFiniteAdeles₃ K := fun w => by
  by_cases e : w = v
  · subst e; rwa [ev_update_self]
  · rw [ev_update_ne e]; simp
theorem adeleSingle_mul (v : Pl K) (x : Fv K v) (c : FiniteAdeles₄ K) : upd v 0 x * c = upd v 0 (x * ev v c) := ext_ev fun w => by
  by_cases e : w = v
  · subst e; rw [map_mul, ev_update_self, ev_update_self]
  · rw [map_mul, ev_update_ne e, ev_update_ne e]; simp
theorem finiteAdeleCharacter_sum {ι : Type} (S : Finset ι) (f : ι → FiniteAdeles₄ K) : finiteAdeleAddChar (∑ i ∈ S, f i) = ∏ i ∈ S, finiteAdeleAddChar (f i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s h ih => rw [Finset.sum_insert h, Finset.prod_insert h, AddChar.map_add_eq_mul, ih]
theorem perp (c : FiniteAdeles₄ K) : (∀ x ∈ IntegralFiniteAdeles₃ K, finiteAdeleAddChar (x * c) = 1) ↔ ∀ v, ‖ev v c‖ ≤ qv v ^ dv v := by
  constructor
  · intro h v
    by_contra hc
    have hc' : qv v ^ (dv v + 1) ≤ ‖ev v c‖ := by
      have h2 := (SymplecticTransfer.norm_lt_zpow_iff (ev v c) (dv v : ℤ)).not.2 (by rw [zpow_natCast]; exact hc)
      have e3 : qv v ^ ((dv v : ℤ) + 1) = qv v ^ (dv v + 1) := by norm_cast
      rw [← e3]; exact not_lt.1 h2
    have c0 : ev v c ≠ 0 := fun e => by
      rw [e, norm_zero] at hc'
      exact absurd hc' (not_le.2 (pow_pos (residueCard_pos₃ v) _))
    refine not_Sd_dv_add_one v fun z hz => ?_
    have := h (upd v 0 (z / ev v c)) (update_mem_integralAdeles (by
      rw [norm_div, div_le_one (norm_pos_iff.2 c0)]; exact hz.trans hc'))
    rwa [adeleSingle_mul, finiteAdelicChar_update, div_mul_cancel₀ _ c0] at this
  · intro h x hx
    set z := x * c with hz
    have b : ∀ v, ‖ev v z‖ ≤ qv v ^ dv v := fun v => by
      rw [hz, map_mul, norm_mul]
      exact (mul_le_mul (hx v) (h v) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    set S := (eventually_cofinite.1 (ev_int z)).toFinset
    have e : z = ∑ v ∈ S, upd v 0 (ev v z) + (z - ∑ v ∈ S, upd v 0 (ev v z)) := by ring
    have o : z - ∑ v ∈ S, upd v 0 (ev v z) ∈ IntegralFiniteAdeles₃ K := fun w => by
      rw [map_sub, map_sum]
      by_cases hw : w ∈ S
      · rw [Finset.sum_eq_single w (fun v _ hv => by rw [ev_update_ne hv.symm]; simp) (by simp [hw]), ev_update_self]; simp
      · have : ‖ev w z‖ ≤ 1 := by simpa [S] using hw
        rw [Finset.sum_eq_zero (fun v hv => by rw [ev_update_ne (fun e : w = v => hw (e ▸ hv))]; simp), sub_zero]
        exact this
    have p0 : finiteAdeleAddChar (z - ∑ v ∈ S, upd v 0 (ev v z)) = 1 := (LocalHarmonicAnalysis.StrongMultiplicityOne₂.finiteAdeleCharacter_eq_of_norm_sub_le (q := 0) (fun v => by
      rw [map_zero, zero_sub, norm_neg]; exact o v)).trans (by simp)
    have p1 : finiteAdeleAddChar z = finiteAdeleAddChar (∑ v ∈ S, upd v 0 (ev v z) + (z - ∑ v ∈ S, upd v 0 (ev v z))) := congrArg finiteAdeleAddChar e
    rw [p1, AddChar.map_add_eq_mul, p0, mul_one, finiteAdeleCharacter_sum]
    simp only [finiteAdelicChar_update]
    exact Finset.prod_eq_one fun v _ => psiTrivialOnBall_differentExponent v _ (b v)
def ps0 (v : Pl K) : AddChar (Fv K v) Circle := (psi v).mulShift (unif v ^ (-(dv v : ℤ))).val
theorem normalisedLocalCharacter_apply (v : Pl K) (x : Fv K v) : ps0 v x = psi v ((unif v ^ (-(dv v : ℤ))).val * x) := rfl
theorem normalisedLocalCharacter_unramified (v : Pl K) : SymplecticTransfer.Unram v (ps0 v) := by
  refine ⟨fun x hx => psiTrivialOnBall_differentExponent v _ ?_, ?_⟩
  · show ‖(unif v ^ (-(dv v : ℤ))).val * x‖ ≤ _
    rw [norm_mul, norm_unif_zpow, neg_neg, zpow_natCast]
    exact mul_le_of_le_one_right (pow_pos (residueCard_pos₃ v) _).le hx
  · have : ∃ z : Fv K v, ‖z‖ ≤ qv v ^ (dv v + 1) ∧ psi v z ≠ 1 := by
      by_contra c
      exact not_Sd_dv_add_one v fun x hx => not_not.1 fun e => c ⟨x, hx, e⟩
    obtain ⟨z, hz, h⟩ := this
    refine ⟨(unif v ^ (dv v : ℤ)).val * z, ?_, ?_⟩
    · rw [norm_mul, norm_unif_zpow, _root_.zpow_neg, zpow_natCast, inv_mul_le_iff₀ (pow_pos (residueCard_pos₃ v) _), ← pow_succ]
      exact hz
    · rw [normalisedLocalCharacter_apply, ← mul_assoc, ← Units.val_mul, ← _root_.zpow_add]
      simpa using h
theorem nrm_le_one {v : Pl K} {a : (FiniteAdeles₄ K)ˣ} : ‖ev v a.val‖ ≤ 1 ↔ 0 ≤ kv v a := by
  rw [norm_ev_eq_zpow_neg_kv, ← zpow_zero (qv v), zpow_le_zpow_iff_right₀ (one_lt_residueCard₇ v)]; omega
theorem eventually_kv_eq_zero (y : (FiniteAdeles₄ K)ˣ) : ∀ᶠ v : Pl K in cofinite, kv v y = 0 := by
  have := finite_mulSupport_norm_ev y
  refine (this.eventually_cofinite_notMem).mono fun v hv => ideleValuation_eq_of_norm_eq ?_
  simpa using hv
def NonUnitPlaces (y : (FiniteAdeles₄ K)ˣ) : Finset (Pl K) := DifferentPlaces ∪ (eventually_cofinite.1 (eventually_kv_eq_zero y)).toFinset
theorem exponents_eq_zero_of_notMem_nonUnitPlaces {y : (FiniteAdeles₄ K)ˣ} {v : Pl K} (h : v ∉ NonUnitPlaces y) : dv v = 0 ∧ kv v y = 0 := by
  simp only [NonUnitPlaces, Finset.mem_union, not_or, mem_differentPlaces_iff, not_not] at h
  exact ⟨h.1, by simpa using h.2⟩
theorem cpow_prod {ι : Type} (S : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 < f i) (z : ℂ) :
    ((∏ i ∈ S, f i : ℝ) : ℂ) ^ z = ∏ i ∈ S, (f i : ℂ) ^ z := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s h ih =>
    rw [Finset.prod_insert h, Finset.prod_insert h, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (hf a).le (Finset.prod_nonneg fun i _ => (hf i).le), ih]
theorem q_cpow (q : ℝ) (h : 0 < q) (k : ℤ) (z : ℂ) : ((q ^ (-k) : ℝ) : ℂ) ^ z = ((q : ℂ) ^ (-z)) ^ k := by
  have q0 : (q : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (zpow_pos h _).ne'), Complex.cpow_def_of_ne_zero q0,
    ← Complex.exp_int_mul, ← Complex.ofReal_log (zpow_pos h _).le, Real.log_zpow]
  rw [← Complex.ofReal_log h.le]
  congr 1
  push_cast; ring
theorem finiteIdeleNorm_eq_prod_finset {T : Finset (Pl K)} {u : (FiniteAdeles₄ K)ˣ} (h : ∀ v ∉ T, kv v u = 0) : abF u = ∏ v ∈ T, qv v ^ (-kv v u) := by
  rw [abF, finprod_eq_prod_of_mulSupport_subset (s := T)]
  · exact Finset.prod_congr rfl fun v _ => norm_ev_eq_zpow_neg_kv v u
  · intro v hv
    by_contra c
    exact hv (show ‖ev v u.val‖ = 1 by rw [norm_ev_eq_zpow_neg_kv, h v c]; simp)
theorem g_int (lf : Measure (FiniteAdeles₄ K)ˣ) [lf.IsHaarMeasure] (h1 : lf (IntegralFiniteAdeleUnits K) = 1) (y : (FiniteAdeles₄ K)ˣ) (s : ℂ) :
    ∫ u, scaledIntegralIndicator δ (u.val * y.val) * (if ∀ x ∈ IntegralFiniteAdeles₃ K, finiteAdeleAddChar (x * u⁻¹.val) = 1 then 1 else 0) * (abF u : ℂ) ^ (2 * s - 1) ∂lf =
      ∏ v ∈ NonUnitPlaces y, ∑ k ∈ Finset.Icc ((dv v : ℤ) - kv v y) (dv v), ((qv v : ℂ) ^ (-(2 * s - 1))) ^ k := by
  refine fin_int lf h1 _ _ _ _ _ fun u => ?_
  have c1 : scaledIntegralIndicator δ (u.val * y.val) = if ∀ v, (dv v : ℤ) - kv v y ≤ kv v u then 1 else 0 := by
    rw [scaledIntegralIndicator]
    have e : (δ⁻¹ : (FiniteAdeles₄ K)ˣ).val * (u.val * y.val) = ((δ⁻¹ * u * y : (FiniteAdeles₄ K)ˣ)).val := by simp [mul_assoc]
    rw [e]
    refine if_congr ?_ rfl rfl
    rw [mem_integralFiniteAdeles]
    refine forall_congr' fun v => ?_
    rw [nrm_le_one, ideleValuation_mul, ideleValuation_mul, ideleValuation_inv, ideleValuation_differentIdele]
    omega
  have c2 : (∀ x ∈ IntegralFiniteAdeles₃ K, finiteAdeleAddChar (x * u⁻¹.val) = 1) ↔ ∀ v, kv v u ≤ dv v := by
    rw [perp]
    refine forall_congr' fun v => ?_
    rw [norm_ev_eq_zpow_neg_kv, ideleValuation_inv, neg_neg, ← zpow_natCast, zpow_le_zpow_iff_right₀ (one_lt_residueCard₇ v)]
  simp only [c1, c2]
  by_cases A : ∀ v, (dv v : ℤ) - kv v y ≤ kv v u
  · by_cases B : ∀ v, kv v u ≤ dv v
    · have h0 : ∀ v ∉ NonUnitPlaces y, kv v u = 0 := fun v hv => by
        obtain ⟨a, b⟩ := exponents_eq_zero_of_notMem_nonUnitPlaces hv
        have := A v; have := B v; rw [a, b] at *; simp at *; omega
      rw [if_pos A, if_pos B, if_pos ⟨h0, fun v _ => ⟨A v, B v⟩⟩, finiteIdeleNorm_eq_prod_finset h0, one_mul, one_mul, cpow_prod _ _ fun v => zpow_pos (residueCard_pos₃ v) _]
      exact Finset.prod_congr rfl fun v _ => q_cpow _ (residueCard_pos₃ v) _ _
    · have h3 : ¬ ((∀ v ∉ NonUnitPlaces y, kv v u = 0) ∧ ∀ v ∈ NonUnitPlaces y, (dv v : ℤ) - kv v y ≤ kv v u ∧ kv v u ≤ dv v) := fun c => B fun v => by
        by_cases hv : v ∈ NonUnitPlaces y
        · exact (c.2 v hv).2
        · rw [c.1 v hv]; simp
      rw [if_pos A, if_neg B, mul_zero, zero_mul, if_neg h3]
  · have h3 : ¬ ((∀ v ∉ NonUnitPlaces y, kv v u = 0) ∧ ∀ v ∈ NonUnitPlaces y, (dv v : ℤ) - kv v y ≤ kv v u ∧ kv v u ≤ dv v) := fun c => A fun v => by
      by_cases hv : v ∈ NonUnitPlaces y
      · exact (c.2 v hv).1
      · rw [c.1 v hv]; obtain ⟨a, b⟩ := exponents_eq_zero_of_notMem_nonUnitPlaces hv; simp [a, b]
    rw [if_neg A, zero_mul, zero_mul, if_neg h3]
end RankinSelbergTheory.EisensteinWhittakerGL2
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.EisensteinWhittakerGL2
open AutomorphicRepresentationsGL
open AdelicSymplecticBasics (Fv)
open SymplecticTransfer (qv unif residueCard_pos₃ residueCard_ne_zero₄ one_lt_residueCard₇ norm_unif_zpow)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG tG ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi finiteAdeleAddChar)
variable {K : Type} [Field K] [NumberField K]
def hR (s : ℂ) (Y a : ℝ) : ℂ := (Real.exp (-(Real.pi * (Real.exp (2 * a) * Y ^ 2 + Real.exp (-(2 * a))))) : ℝ) * Complex.exp ((2 * s - 1) * a)
def hC (s : ℂ) (Y a : ℝ) : ℂ := (Real.exp (-(2 * Real.pi * (Real.exp (2 * a) * Y ^ 2 + Real.exp (-(2 * a))))) : ℝ) * Complex.exp (2 * (2 * s - 1) * a)
theorem continuous_realIntegrand (s Y) : Continuous (hR s Y) := by unfold hR; fun_prop
theorem hC_cont (s Y) : Continuous (hC s Y) := by unfold hC; fun_prop
def hh (s : ℂ) (y : ArchimedeanIdele K) : (i : RP K ⊕ CP K) → ℝ → ℂ :=
  Sum.elim (fun w => hR s ‖(y.1 w : ℝ)‖) fun w => hC s ‖(y.2 w : ℂ)‖
theorem exp_cpow (L : ℝ) (z : ℂ) : ((Real.exp L : ℝ) : ℂ) ^ z = Complex.exp (L * z) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos L).ne'), ← Complex.ofReal_log (Real.exp_pos L).le, Real.log_exp]
theorem nrm_exp {A : Type} [NormedField A] (u : Aˣ) : Real.exp (Real.log ‖(u : A)‖) = ‖(u : A)‖ :=
  Real.exp_log (norm_pos_iff.2 u.ne_zero)
def LogArchimedeanNorm (t : ArchimedeanIdele K) : ℝ := ∑ w, lgV t (.inl w) + ∑ w, 2 * lgV t (.inr w)
theorem ideleNorm_eq_exp_log_mul_finiteIdeleNorm (t : IdeleGroup₃ K) : abI t = Real.exp (LogArchimedeanNorm t.1) * abF t.2 := by
  rw [abI, LogArchimedeanNorm, Real.exp_add, Real.exp_sum, Real.exp_sum]
  congr 2
  · refine Finset.prod_congr rfl fun w _ => ?_
    show |(t.1.1 w : ℝ)| = Real.exp (Real.log ‖(t.1.1 w : ℝ)‖)
    rw [nrm_exp]; rfl
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [two_mul, Real.exp_add]
    show _ = Real.exp (Real.log ‖_‖) * Real.exp (Real.log ‖_‖)
    rw [nrm_exp, sq]
theorem arch_eq (s : ℂ) (t y : IdeleGroup₃ K) :
    (gR (ideleToAdele t * ideleToAdele y).1 : ℂ) * gR (ideleToAdele t⁻¹).1 * ((Real.exp (LogArchimedeanNorm t.1) : ℝ) : ℂ) ^ (2 * s - 1) = ∏ i, hh s y.1 i (lgV t.1 i) := by
  have r1 : ∀ w : RP K, (Real.exp (-(Real.pi * (ideleToAdele t * ideleToAdele y).1.1 w ^ 2)) : ℂ) * (Real.exp (-(Real.pi * (ideleToAdele t⁻¹).1.1 w ^ 2)) : ℂ) *
      Complex.exp ((lgV t.1 (.inl w) : ℝ) * (2 * s - 1)) = hR s ‖(y.1.1 w : ℝ)‖ (lgV t.1 (.inl w)) := fun w => by
    have e2 : Real.exp (2 * lgV t.1 (.inl w)) = (t.1.1 w : ℝ) ^ 2 := by
      show Real.exp (2 * Real.log ‖(t.1.1 w : ℝ)‖) = _
      rw [two_mul, Real.exp_add, nrm_exp, Real.norm_eq_abs, abs_mul_abs_self, sq]
    have e3 : Real.exp (-(2 * lgV t.1 (.inl w))) = ((t.1.1 w : ℝ)⁻¹) ^ 2 := by rw [Real.exp_neg, e2, inv_pow]
    have a1 : (ideleToAdele t * ideleToAdele y).1.1 w = (t.1.1 w : ℝ) * (y.1.1 w : ℝ) := rfl
    have a2 : (ideleToAdele t⁻¹).1.1 w = (t.1.1 w : ℝ)⁻¹ := Units.val_inv_eq_inv_val (t.1.1 w)
    rw [hR, e2, e3, a1, a2, Real.norm_eq_abs, sq_abs, ← Complex.ofReal_mul, ← Real.exp_add, mul_comm (_ : ℂ) (2 * s - 1)]
    congr 3; ring
  have r2 : ∀ w : CP K, (Real.exp (-(Real.pi * (2 * ‖(ideleToAdele t * ideleToAdele y).1.2 w‖ ^ 2))) : ℂ) * (Real.exp (-(Real.pi * (2 * ‖(ideleToAdele t⁻¹).1.2 w‖ ^ 2))) : ℂ) *
      Complex.exp ((2 * lgV t.1 (.inr w) : ℝ) * (2 * s - 1)) = hC s ‖(y.1.2 w : ℂ)‖ (lgV t.1 (.inr w)) := fun w => by
    have e2 : Real.exp (2 * lgV t.1 (.inr w)) = ‖(t.1.2 w : ℂ)‖ ^ 2 := by
      show Real.exp (2 * Real.log ‖(t.1.2 w : ℂ)‖) = _
      rw [two_mul, Real.exp_add, nrm_exp, sq]
    have e3 : Real.exp (-(2 * lgV t.1 (.inr w))) = (‖(t.1.2 w : ℂ)‖⁻¹) ^ 2 := by rw [Real.exp_neg, e2, inv_pow]
    have a1 : (ideleToAdele t * ideleToAdele y).1.2 w = (t.1.2 w : ℂ) * (y.1.2 w : ℂ) := rfl
    have a2 : (ideleToAdele t⁻¹).1.2 w = (t.1.2 w : ℂ)⁻¹ := Units.val_inv_eq_inv_val (t.1.2 w)
    rw [hC, e2, e3, a1, a2, norm_mul, norm_inv, ← Complex.ofReal_mul, ← Real.exp_add]
    have : ((2 * lgV t.1 (.inr w) : ℝ) : ℂ) * (2 * s - 1) = 2 * (2 * s - 1) * (lgV t.1 (.inr w) : ℝ) := by push_cast; ring
    rw [this]
    congr 3; ring
  have eL : ((LogArchimedeanNorm t.1 : ℝ) : ℂ) * (2 * s - 1) = ∑ w : RP K, ((lgV t.1 (.inl w) : ℝ) : ℂ) * (2 * s - 1) +
      ∑ w : CP K, ((2 * lgV t.1 (.inr w) : ℝ) : ℂ) * (2 * s - 1) := by
    rw [LogArchimedeanNorm, ← Finset.sum_mul, ← Finset.sum_mul, ← add_mul]; push_cast; rfl
  rw [Fintype.prod_sum_type, archimedeanGaussian_eq_prod, archimedeanGaussian_eq_prod, exp_cpow, eL, Complex.exp_add, Complex.exp_sum, Complex.exp_sum]
  simp only [hh, Sum.elim_inl, Sum.elim_inr, ← r1, ← r2, Finset.prod_mul_distrib]
  push_cast; ring
theorem F_eq : ∃ C : ℂ, C ≠ 0 ∧ ∀ (y : IdeleGroup₃ K) (s : ℂ), 3 / 2 < s.re →
    PartialWhittakerCoefficient (χb K false) 1 (EisensteinContinuation₄ (PΦ (φD δ) (φD 1)) (Hecke.one K) s) (dg y) = C * (abI y : ℂ) ^ s *
      ((∏ w, ∫ a, hR s ‖(y.1.1 w : ℝ)‖ a) * ∏ w, ∫ a, hC s ‖(y.1.2 w : ℂ)‖ a) *
      ∏ v ∈ NonUnitPlaces y.2, ∑ k ∈ Finset.Icc ((dv v : ℤ) - kv v y.2) (dv v), ((qv v : ℂ) ^ (-(2 * s - 1))) ^ k := by
  obtain ⟨c, c0, hc⟩ := exists_FA_eq_mul_gR_mul_ite (K := K)
  obtain ⟨C, lf, C0, hf, h1, hs⟩ := split_ex (K := K)
  refine ⟨c * C, mul_ne_zero c0 C0, fun y s h => ?_⟩
  rw [whittaker_eisenstein_diagonal (schwartzBruhat_pureProduct_ideleTest δ 1) (φD_cont _) (φD_cont _) (φD_int 1) φD_zero y h]
  have e : ∀ t : IdeleGroup₃ K, φD δ (ideleToAdele t * ideleToAdele y) * (abI t : ℂ) ^ (2 * s - 1) * AdelicFourierTransform₂ (φD 1) (ideleToAdele t⁻¹) =
      c * ((∏ i, hh s y.1 i (lgV t.1 i)) * (scaledIntegralIndicator δ (t.2.val * y.2.val) * (if ∀ x ∈ IntegralFiniteAdeles₃ K, finiteAdeleAddChar (x * t.2⁻¹.val) = 1 then 1 else 0) *
        (abF t.2 : ℂ) ^ (2 * s - 1))) := fun t => by
    rw [hc, ← arch_eq, ideleNorm_eq_exp_log_mul_finiteIdeleNorm, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (Real.exp_pos _).le (finiteIdeleNorm_pos₂ _).le]
    show (gR (ideleToAdele t * ideleToAdele y).1 : ℂ) * scaledIntegralIndicator δ (t.2.val * y.2.val) * _ * (c * gR (ideleToAdele t⁻¹).1 * (if ∀ x ∈ IntegralFiniteAdeles₃ K, finiteAdeleAddChar (x * t.2⁻¹.val) = 1 then 1 else 0)) = _
    ring
  simp only [e]
  rw [integral_const_mul, hs (fun x => ∏ i, hh s y.1 i (x i))
    (fun u => scaledIntegralIndicator δ (u.val * y.2.val) * (if ∀ x ∈ IntegralFiniteAdeles₃ K, finiteAdeleAddChar (x * u⁻¹.val) = 1 then 1 else 0) * (abF u : ℂ) ^ (2 * s - 1)) ?_,
    g_int lf h1, integral_fintype_prod_volume_eq_prod (hh s y.1), Fintype.prod_sum_type]
  · simp only [hh, Sum.elim_inl, Sum.elim_inr]
    ring
  · refine continuous_finsetProd _ fun i _ => ?_
    rcases i with w | w
    · exact (continuous_realIntegrand _ _).comp (continuous_apply _)
    · exact (hC_cont _ _).comp (continuous_apply _)
end RankinSelbergTheory.EisensteinWhittakerGL2
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.EisensteinWhittakerGL2
open AutomorphicRepresentationsGL
theorem KB_eq_integral_exp (ν : ℂ) (y : ℝ) : ScaledBesselK ν y = ∫ u : ℝ, (Real.exp (-(2 * Real.pi * y * (Real.exp u + Real.exp (-u)))) : ℝ) * Complex.exp (ν * u) := by
  have h := integral_image_eq_integral_abs_deriv_smul (s := univ) (f := Real.exp) (f' := Real.exp) MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn
    (fun r => (Real.exp (-(2 * Real.pi * y * (r + r⁻¹))) : ℂ) * (r : ℂ) ^ (ν - 1))
  rw [image_univ, Real.range_exp, setIntegral_univ] at h
  rw [ScaledBesselK]
  refine (congrArg _ ?_).trans (h.trans (integral_congr_ae (.of_forall fun u => ?_)))
  · rfl
  simp only []
  rw [abs_of_pos (Real.exp_pos u), exp_cpow, ← Real.exp_neg, Complex.real_smul, Complex.ofReal_exp u, mul_left_comm, ← Complex.exp_add]
  congr 2
  ring
theorem hG (c : ℝ) (ν : ℂ) {Y : ℝ} (hY : 0 < Y) :
    ∫ a : ℝ, (Real.exp (-(c * (Real.exp (2 * a) * Y ^ 2 + Real.exp (-(2 * a))))) : ℝ) * Complex.exp (2 * ν * a) =
      1 / 2 * (Y : ℂ) ^ (-ν) * ScaledBesselK ν (c * Y / (2 * Real.pi)) := by
  set L := Real.log Y with hL
  set y := c * Y / (2 * Real.pi) with hy
  let F : ℝ → ℂ := fun u => (Real.exp (-(2 * Real.pi * y * (Real.exp u + Real.exp (-u)))) : ℝ) * Complex.exp (ν * u)
  have e1 : ∀ a : ℝ, (Real.exp (-(c * (Real.exp (2 * a) * Y ^ 2 + Real.exp (-(2 * a))))) : ℝ) * Complex.exp (2 * ν * a) =
      (Y : ℂ) ^ (-ν) * F (2 * a + L) := fun a => by
    have eY : Real.exp L = Y := Real.exp_log hY
    have y2 : 2 * Real.pi * y = c * Y := by rw [hy]; field_simp
    have e2 : (Y : ℂ) ^ (-ν) = Complex.exp (-ν * L) := by
      conv_lhs => rw [← eY]
      rw [exp_cpow]; ring_nf
    have e3 : Real.exp (2 * a + L) = Real.exp (2 * a) * Y := by rw [Real.exp_add, eY]
    have e4 : Real.exp (-(2 * a + L)) = Real.exp (-(2 * a)) * Y⁻¹ := by rw [neg_add, Real.exp_add, Real.exp_neg L, eY]
    simp only [F]
    rw [y2, e2, e3, e4, mul_left_comm, ← Complex.exp_add]
    congr 3
    · field_simp
    · push_cast; ring
  simp only [e1]
  have e5 : ScaledBesselK ν y = ∫ x, F x := KB_eq_integral_exp ν y
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun x => F (x + L)) 2, integral_add_right_eq_self F L, e5,
    abs_of_pos (by norm_num), Complex.real_smul]
  push_cast; ring
theorem integral_hR_eq_KB (s : ℂ) {Y : ℝ} (hY : 0 < Y) : ∫ a, hR s Y a = 1 / 2 * (Y : ℂ) ^ (-(s - 1 / 2)) * ScaledBesselK (s - 1 / 2) (Y / 2) := by
  have := hG Real.pi (s - 1 / 2) hY
  rw [show Real.pi * Y / (2 * Real.pi) = Y / 2 by field_simp] at this
  rw [← this]
  refine integral_congr_ae (.of_forall fun a => ?_)
  simp only [hR]
  congr 2; ring
theorem hC_int (s : ℂ) {Y : ℝ} (hY : 0 < Y) : ∫ a, hC s Y a = 1 / 2 * (Y : ℂ) ^ (-(2 * s - 1)) * ScaledBesselK (2 * s - 1) Y := by
  have := hG (2 * Real.pi) (2 * s - 1) hY
  rw [show 2 * Real.pi * Y / (2 * Real.pi) = Y by field_simp] at this
  rw [← this]
  refine integral_congr_ae (.of_forall fun a => ?_)
  simp only [hC]
theorem E_int {y : ℝ} (hy : 0 < y) (α : ℝ) :
    Integrable fun u : ℝ => Real.exp (-(2 * Real.pi * y * (Real.exp u + Real.exp (-u)))) * Real.exp (α * u) := by
  have h := RankinSelbergTheory.RankinSelbergArchimedeanGL2.int_real (α : ℂ) hy
  have h2 := (integrableOn_image_iff_integrableOn_abs_deriv_smul (s := univ) (f := Real.exp) (f' := Real.exp) MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn
    (fun r => Real.exp (-(2 * Real.pi * y * (r + r⁻¹))) * r ^ ((α : ℂ).re - 1))).1 (by rwa [image_univ, Real.range_exp])
  rw [integrableOn_univ] at h2
  refine h2.congr (.of_forall fun u => ?_)
  simp only [smul_eq_mul, Complex.ofReal_re]
  rw [abs_of_pos (Real.exp_pos u), ← Real.exp_neg, ← Real.exp_mul, mul_left_comm, ← Real.exp_add]
  congr 2; ring
theorem differentiable_KB {y : ℝ} (hy : 0 < y) : Differentiable ℂ fun μ : ℂ => ScaledBesselK μ y := by
  simp only [KB_eq_integral_exp]
  have h := RankinSelbergTheory.holo_int (μ := (volume : Measure ℝ)) (U := univ) (G := fun (μ : ℂ) (u : ℝ) => (Real.exp (-(2 * Real.pi * y * (Real.exp u + Real.exp (-u)))) : ℝ) * Complex.exp (μ * u))
    isOpen_univ (fun u => by fun_prop) (fun μ _ => by
      have : Continuous fun u : ℝ => ((Real.exp (-(2 * Real.pi * y * (Real.exp u + Real.exp (-u)))) : ℝ) : ℂ) * Complex.exp (μ * u) := by fun_prop
      exact this.aestronglyMeasurable) fun μ₀ _ => ?_
  · exact differentiableOn_univ.1 h
  refine ⟨fun u => Real.exp (-(2 * Real.pi * y * (Real.exp u + Real.exp (-u)))) * Real.exp ((μ₀.re - 1) * u) +
    Real.exp (-(2 * Real.pi * y * (Real.exp u + Real.exp (-u)))) * Real.exp ((μ₀.re + 1) * u), (E_int hy _).add (E_int hy _),
    Metric.ball μ₀ 1, Metric.ball_mem_nhds _ one_pos, .of_forall fun u μ hμ => ?_⟩
  have hr : |μ.re - μ₀.re| < 1 := by
    have := Complex.abs_re_le_norm (μ - μ₀)
    have h2 : ‖μ - μ₀‖ < 1 := by simpa [dist_eq_norm] using hμ
    simp only [Complex.sub_re] at this
    linarith
  obtain ⟨h1, h2⟩ := abs_lt.1 hr
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Complex.norm_exp]
  beta_reduce
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rcases le_total 0 u with hu | hu
  · exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) hu)).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
  · exact (Real.exp_le_exp.2 (mul_le_mul_of_nonpos_right (by linarith) hu)).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
end RankinSelbergTheory.EisensteinWhittakerGL2
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.EisensteinWhittakerGL2
open AutomorphicRepresentationsGL
open AdelicSymplecticBasics (Fv)
open SymplecticTransfer (qv unif residueCard_pos₃ residueCard_ne_zero₄ one_lt_residueCard₇ norm_unif_zpow)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psK psi finiteAdeleAddChar)
variable {K : Type} [Field K] [NumberField K]
theorem continuousOn_Ec_prod {Φ : AdelicRowVector K (Fin 2) → ℂ} (hS : RapidDecayWithFourier Φ) :
    ContinuousOn (fun p : ℂ × G K 2 => EisensteinContinuation₄ Φ (Hecke.one K) p.1 p.2) (({0, 1}ᶜ : Set ℂ) ×ˢ univ) := by
  have n0 : (nd K (Fin 2) : ℂ) ≠ 0 := by exact_mod_cast (archimedeanDimension_pos (K := K) (ι := Fin 2)).ne'
  have c1 : Continuous fun p : ℂ × G K 2 => E1 Φ (Hecke.one K) p.1 p.2 := RankinSelbergTheory.D.E1_cont' hS.1 _
  have c2 : Continuous fun p : ℂ × G K 2 => E1 (FT Φ) (hinv (Hecke.one K)) (1 - p.1) (iT p.2) := by
    have a := RankinSelbergTheory.D.E1_cont' hS.2 (hinv (Hecke.one K))
    have i : Continuous (iT : G K 2 → G K 2) := continuous_adelicInvTranspose
    have b : Continuous fun p : ℂ × G K 2 => ((1 - p.1, iT p.2) : ℂ × G K 2) :=
      (continuous_const.sub continuous_fst).prodMk (i.comp continuous_snd)
    have c := a.comp b
    simp only [Function.comp_def] at c
    exact c
  have c3 : Continuous fun p : ℂ × G K 2 => Complex.exp (-splitCentreExponent (Hecke.one K) * tG p.2) * dl (Hecke.one K) :=
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_logNormDet.comp continuous_snd)))).mul continuous_const
  have c4 : ContinuousOn (fun p : ℂ × G K 2 => FT Φ 0 / ((nd K (Fin 2) : ℂ) * (p.1 - 1) + splitCentreExponent (Hecke.one K)) -
      Φ 0 / ((nd K (Fin 2) : ℂ) * p.1 + splitCentreExponent (Hecke.one K))) (({0, 1}ᶜ : Set ℂ) ×ˢ univ) := by
    refine ContinuousOn.sub (continuousOn_const.div (by fun_prop) fun p hp => ?_) (continuousOn_const.div (by fun_prop) fun p hp => ?_)
    · have : p.1 ≠ 1 := fun e => hp.1 (by simp [e])
      simpa [heckeExponent_one_eq_zero, n0, sub_eq_zero] using this
    · have : p.1 ≠ 0 := fun e => hp.1 (by simp [e])
      simpa [heckeExponent_one_eq_zero, n0] using this
  have e : (fun p : ℂ × G K 2 => EisensteinContinuation₄ Φ (Hecke.one K) p.1 p.2) = fun p => E1 Φ (Hecke.one K) p.1 p.2 + E1 (FT Φ) (hinv (Hecke.one K)) (1 - p.1) (iT p.2) +
      Complex.exp (-splitCentreExponent (Hecke.one K) * tG p.2) * dl (Hecke.one K) * (FT Φ 0 / ((nd K (Fin 2) : ℂ) * (p.1 - 1) + splitCentreExponent (Hecke.one K)) -
      Φ 0 / ((nd K (Fin 2) : ℂ) * p.1 + splitCentreExponent (Hecke.one K))) := by
    funext p; simp only [EisensteinContinuation₄]
  rw [e]
  exact ContinuousOn.add (c1.continuousOn.add c2.continuousOn) (c3.continuousOn.mul c4)
theorem holo_W {Φ : AdelicRowVector K (Fin 2) → ℂ} (hS : RapidDecayWithFourier Φ) (g : G K 2) :
    DifferentiableOn ℂ (fun s => PartialWhittakerCoefficient (χb K false) 1 (EisensteinContinuation₄ Φ (Hecke.one K) s) g) ({0, 1}ᶜ : Set ℂ) := by
  have n0 : (nd K (Fin 2) : ℂ) ≠ 0 := by exact_mod_cast (archimedeanDimension_pos (K := K) (ι := Fin 2)).ne'
  have hU : IsOpen ({0, 1}ᶜ : Set ℂ) := (Set.toFinite _).isClosed.isOpen_compl
  simp only [whittakerCoeff_eq_setIntegral_DA (RankinSelbergTheory.D.au_Ec hS _ _)]
  obtain ⟨T, hT, hD⟩ := exists_isCompact_superset_DA (K := K)
  have cN : Continuous fun x : AdeleRingProduct K => nA x * g := continuous_adelicUnipotent₄.mul continuous_const
  refine RankinSelbergTheory.holo_int (μ := (μA K).restrict (AdeleFundamentalDomain K)) hU (fun x => ?_) (fun s _ => ?_) fun s₀ h₀ => ?_
  · refine DifferentiableOn.mul_const ?_ _
    refine (RankinSelbergTheory.D.differentiableOn_Ec hS _ _).mono fun s hs => ⟨?_, ?_⟩
    · have : s ≠ 1 := fun e => hs (by simp [e])
      simpa [heckeExponent_one_eq_zero, n0, sub_eq_zero] using this
    · have : s ≠ 0 := fun e => hs (by simp [e])
      simpa [heckeExponent_one_eq_zero, n0] using this
  · exact (((RankinSelbergTheory.D.continuous_mirabolicEisenstein hS _ s).comp cN).mul psK.cont).aestronglyMeasurable
  · obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 hU s₀ h₀
    have hr' : Metric.closedBall s₀ (r / 2) ⊆ ({0, 1}ᶜ : Set ℂ) :=
      (Metric.closedBall_subset_ball (by linarith)).trans hr
    have cp : IsCompact (Metric.closedBall s₀ (r / 2) ×ˢ ((fun x => nA x * g) '' T)) :=
      (isCompact_closedBall _ _).prod (hT.image cN)
    obtain ⟨M, hM⟩ := cp.exists_bound_of_continuousOn ((continuousOn_Ec_prod hS).mono fun p hp => ⟨hr' hp.1, trivial⟩)
    have : IsFiniteMeasure ((μA K).restrict (AdeleFundamentalDomain K)) := ⟨by simp [measure_DA_eq_one]⟩
    refine ⟨fun _ => M, integrable_const _, Metric.closedBall s₀ (r / 2), Metric.closedBall_mem_nhds _ (by linarith), ?_⟩
    refine (ae_restrict_mem measurableSet_DA).mono fun x hx s hs => ?_
    rw [norm_mul, psK.nrm, mul_one]
    exact hM (s, nA x * g) ⟨hs, ⟨x, hD hx, rfl⟩⟩
theorem differentiable_ofReal_cpow {Y : ℝ} (h : 0 < Y) {f : ℂ → ℂ} (hf : Differentiable ℂ f) : Differentiable ℂ fun s => (Y : ℂ) ^ f s := by
  have : (Y : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  simp only [Complex.cpow_def_of_ne_zero this]
  fun_prop
theorem dq {q : ℝ} (h : 0 < q) (k : ℤ) : Differentiable ℂ fun s : ℂ => ((q : ℂ) ^ (-(2 * s - 1))) ^ k := by
  have : (q : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  simp only [Complex.cpow_def_of_ne_zero this, ← Complex.exp_int_mul]
  fun_prop
def ContinuedWhittakerFunction (y : IdeleGroup₃ K) (s : ℂ) : ℂ := (abI y : ℂ) ^ s *
  ((∏ w, (1 / 2 * ((‖(y.1.1 w : ℝ)‖ : ℝ) : ℂ) ^ (-(s - 1 / 2)) * ScaledBesselK (s - 1 / 2) (‖(y.1.1 w : ℝ)‖ / 2))) *
    ∏ w, (1 / 2 * ((‖(y.1.2 w : ℂ)‖ : ℝ) : ℂ) ^ (-(2 * s - 1)) * ScaledBesselK (2 * s - 1) ‖(y.1.2 w : ℂ)‖)) *
  ∏ v ∈ NonUnitPlaces y.2, ∑ k ∈ Finset.Icc ((dv v : ℤ) - kv v y.2) (dv v), ((qv v : ℂ) ^ (-(2 * s - 1))) ^ k
theorem differentiable_RH (y : IdeleGroup₃ K) : Differentiable ℂ (ContinuedWhittakerFunction y) := by
  unfold ContinuedWhittakerFunction
  have p1 : ∀ w : RP K, 0 < ‖(y.1.1 w : ℝ)‖ := fun w => norm_pos_iff.2 (Units.ne_zero _)
  have p2 : ∀ w : CP K, 0 < ‖(y.1.2 w : ℂ)‖ := fun w => norm_pos_iff.2 (Units.ne_zero _)
  refine ((differentiable_ofReal_cpow (ideleNorm_pos₂ y) differentiable_id).mul (Differentiable.mul ?_ ?_)).mul ?_
  · refine Differentiable.fun_finsetProd fun w _ => ?_
    exact ((differentiable_const _).mul (differentiable_ofReal_cpow (p1 w) (by fun_prop))).mul
      ((differentiable_KB (by have := p1 w; positivity)).comp (by fun_prop))
  · refine Differentiable.fun_finsetProd fun w _ => ?_
    exact ((differentiable_const _).mul (differentiable_ofReal_cpow (p2 w) (by fun_prop))).mul ((differentiable_KB (p2 w)).comp (by fun_prop))
  · refine Differentiable.fun_finsetProd fun v _ => ?_
    exact Differentiable.fun_sum fun k _ => dq (residueCard_pos₃ v) k
theorem W_eq : ∃ C : ℂ, C ≠ 0 ∧ ∀ (y : IdeleGroup₃ K) (s : ℂ), s ≠ 0 → s ≠ 1 →
    PartialWhittakerCoefficient (χb K false) 1 (EisensteinContinuation₄ (PΦ (φD δ) (φD 1)) (Hecke.one K) s) (dg y) = C * ContinuedWhittakerFunction y s := by
  obtain ⟨C, C0, h⟩ := F_eq (K := K)
  refine ⟨C, C0, fun y s s0 s1 => ?_⟩
  have hU : IsOpen ({0, 1}ᶜ : Set ℂ) := (Set.toFinite _).isClosed.isOpen_compl
  have hc : IsPreconnected ({0, 1}ᶜ : Set ℂ) := by
    refine (Set.Countable.isPathConnected_compl_of_one_lt_rank ?_ (Set.toFinite _).countable).isConnected.isPreconnected
    rw [Complex.rank_real_complex]; norm_num
  have a1 := (holo_W (schwartzBruhat_pureProduct_ideleTest (K := K) δ 1) (dg y)).analyticOnNhd hU
  have a2 := (((differentiable_RH y).const_mul C).differentiableOn (s := ({0, 1}ᶜ : Set ℂ))).analyticOnNhd hU
  have z₀ : (2 : ℂ) ∈ ({0, 1}ᶜ : Set ℂ) := by simp
  have ev : (fun s => PartialWhittakerCoefficient (χb K false) 1 (EisensteinContinuation₄ (PΦ (φD δ) (φD 1)) (Hecke.one K) s) (dg y)) =ᶠ[𝓝 (2 : ℂ)] fun s => C * ContinuedWhittakerFunction y s := by
    have o : {s : ℂ | 3 / 2 < s.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [o] with s hs
    have p1 : ∀ w : RP K, 0 < ‖(y.1.1 w : ℝ)‖ := fun w => norm_pos_iff.2 (Units.ne_zero _)
    have p2 : ∀ w : CP K, 0 < ‖(y.1.2 w : ℂ)‖ := fun w => norm_pos_iff.2 (Units.ne_zero _)
    rw [h y s hs, ContinuedWhittakerFunction, Finset.prod_congr rfl fun w _ => integral_hR_eq_KB s (p1 w), Finset.prod_congr rfl fun w _ => hC_int s (p2 w)]
    ring
  exact a1.eqOn_of_preconnected_of_eventuallyEq a2 hc z₀ ev (by simp [s0, s1])
end RankinSelbergTheory.EisensteinWhittakerGL2
end
end
