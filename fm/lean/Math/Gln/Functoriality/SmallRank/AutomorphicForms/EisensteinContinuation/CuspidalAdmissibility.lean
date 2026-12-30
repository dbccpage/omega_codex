import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.CasimirOperator
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormSeparation.NormOneProjection
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.CuspidalUnitaryRepresentation
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormSeparation.HeckeOperators
import Gln.Functoriality.SmallRank.AutomorphicForms.GenuineSections.Levels
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.AdelicHeight
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.FiniteDimensionality
import Gln.Functoriality.SmallRank.AutomorphicForms.GenuineSections.FinitenessAndBounds
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EisensteinContinuation.M
open SymplecticTransfer AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  [DecidableEq (InfinitePlace F)]
abbrev ArchimedeanMatrices (F : Type) [Field F] (n : ℕ) := RealMatrixProduct (InfinitePlace F) (Fin n)
def ArchimedeanInvertibleSet (F : Type) [Field F] (n : ℕ) : Set (ArchimedeanMatrices F n) := {a | ∀ w, (of (a w)).det ≠ 0}
def coR (m : Matrix (Fin n) (Fin n) (RR F S0)) : ArchimedeanMatrices F n := fun w i k => (m i k).1 w
def sn (m : Matrix (Fin n) (Fin n) (RR F S0)) := m.map (RingHom.snd _ _)
def mx (S0 : Finset (Pl F)) (a : ArchimedeanMatrices F n) : Matrix (Fin n) (Fin n) (RR F S0) :=
  of fun i k => (fun w => a w i k, (1 : Matrix (Fin n) (Fin n) _) i k)
theorem realCoordinates_mul (x y : Matrix (Fin n) (Fin n) (RR F S0)) : coR (x * y) = mul (coR x) (coR y) := by
  funext w i k; simp [coR, mul, Matrix.mul_apply, Prod.fst_sum]
theorem realCoordinates_one : coR (1 : Matrix (Fin n) (Fin n) (RR F S0)) = one _ _ := by
  funext w i k; simp only [coR, one, Matrix.one_apply]; split_ifs <;> rfl
theorem semilocalMatrixComponent_mul (x y : Matrix (Fin n) (Fin n) (RR F S0)) : sn (x * y) = sn x * sn y := Matrix.map_mul
theorem semilocalMatrixComponent_one : sn (1 : Matrix (Fin n) (Fin n) (RR F S0)) = 1 := Matrix.map_one _ (map_zero _) (map_one _)
theorem realCoordinates_mx (a : ArchimedeanMatrices F n) : coR (mx S0 a) = a := rfl
theorem sn_mx_eq_one (a : ArchimedeanMatrices F n) : sn (mx S0 a) = 1 := rfl
theorem m_ext {x y : Matrix (Fin n) (Fin n) (RR F S0)} (h : coR x = coR y) (h' : sn x = sn y) : x = y :=
  Matrix.ext fun i k => Prod.ext (funext fun w => congrFun (congrFun (congrFun h w) i) k) (congrFun (congrFun h' i) k)
theorem AR_ext_of_apply_eq {a b : ArchimedeanMatrices F n} (h : ∀ w, of (a w) = of (b w)) : a = b := funext h
theorem exists_inverse_mem_UA {a : ArchimedeanMatrices F n} (h : a ∈ ArchimedeanInvertibleSet F n) : ∃ a' ∈ ArchimedeanInvertibleSet F n, mul a a' = one _ _ ∧ mul a' a = one _ _ :=
  ⟨fun w => of.symm (of (a w))⁻¹, fun w => (isUnit_nonsing_inv_det _ (h w).isUnit).ne_zero,
    AR_ext_of_apply_eq fun w => by rw [of_mul, of_one]; exact mul_nonsing_inv _ (h w).isUnit,
    AR_ext_of_apply_eq fun w => by rw [of_mul, of_one]; exact nonsing_inv_mul _ (h w).isUnit⟩
theorem mem_realUnits_of_mul_eq_one {a a' : ArchimedeanMatrices F n} (h : mul a a' = one _ _) : a ∈ ArchimedeanInvertibleSet F n := fun w => by
  have := congrArg det ((of_mul a a' w).symm.trans ((congrArg (fun c : ArchimedeanMatrices F n => of (c w)) h).trans (of_one w)))
  rw [det_mul, det_one] at this
  exact left_ne_zero_of_mul_eq_one this
theorem mul_mem_UA {a b : ArchimedeanMatrices F n} (h : a ∈ ArchimedeanInvertibleSet F n) (h' : b ∈ ArchimedeanInvertibleSet F n) : mul a b ∈ ArchimedeanInvertibleSet F n := fun w => by
  rw [of_mul, det_mul]; exact mul_ne_zero (h w) (h' w)
theorem one_mem_UA : one _ _ ∈ ArchimedeanInvertibleSet F n := mem_realUnits_of_mul_eq_one (one_mul' _)
theorem isOpen_UA : IsOpen (ArchimedeanInvertibleSet F n) := by
  simp only [ArchimedeanInvertibleSet, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun w => isOpen_ne_fun (Continuous.matrix_det (continuous_apply w)) continuous_const
theorem realCoordinates_mem_realUnits (g : GL (Fin n) (RR F S0)) : coR g.val ∈ ArchimedeanInvertibleSet F n :=
  mem_realUnits_of_mul_eq_one (a' := coR (g⁻¹).val) (by rw [← realCoordinates_mul, Units.mul_inv, realCoordinates_one])
open Classical in
def eA (S0 : Finset (Pl F)) (a : ArchimedeanMatrices F n) : GL (Fin n) (RR F S0) := if h : a ∈ ArchimedeanInvertibleSet F n then
  ⟨mx S0 a, mx S0 (exists_inverse_mem_UA h).choose,
    m_ext (by rw [realCoordinates_mul, realCoordinates_one]; exact (exists_inverse_mem_UA h).choose_spec.2.1) (by rw [semilocalMatrixComponent_mul, sn_mx_eq_one, sn_mx_eq_one, semilocalMatrixComponent_one, one_mul]),
    m_ext (by rw [realCoordinates_mul, realCoordinates_one]; exact (exists_inverse_mem_UA h).choose_spec.2.2) (by rw [semilocalMatrixComponent_mul, sn_mx_eq_one, sn_mx_eq_one, semilocalMatrixComponent_one, one_mul])⟩
  else 1
theorem eA_val_eq_mx {a : ArchimedeanMatrices F n} (h : a ∈ ArchimedeanInvertibleSet F n) : (eA S0 a).val = mx S0 a := by rw [eA, dif_pos h]
theorem eA_inv_val_eq_mx_invA {a : ArchimedeanMatrices F n} (h : a ∈ ArchimedeanInvertibleSet F n) : ((eA S0 a)⁻¹).val = mx S0 (matrixAlgebraInverse a) := by
  rw [eA, dif_pos h, matrixAlgebraInverse_eq (exists_inverse_mem_UA h).choose_spec.2.1 (exists_inverse_mem_UA h).choose_spec.2.2]; rfl
theorem realCoordinates_eA {a : ArchimedeanMatrices F n} (h : a ∈ ArchimedeanInvertibleSet F n) : coR (eA S0 a).val = a := by rw [eA_val_eq_mx h, realCoordinates_mx]
theorem sn_eA_eq_one (a : ArchimedeanMatrices F n) : sn (eA S0 a).val = 1 := by
  by_cases h : a ∈ ArchimedeanInvertibleSet F n
  · rw [eA_val_eq_mx h, sn_mx_eq_one]
  · rw [eA, dif_neg h]; exact semilocalMatrixComponent_one
theorem eA_coR_eq_of_sn_eq_one {g : GL (Fin n) (RR F S0)} (h : sn g.val = 1) : eA S0 (coR g.val) = g :=
  Units.ext (m_ext (realCoordinates_eA (realCoordinates_mem_realUnits g)) (by rw [sn_eA_eq_one, h]))
theorem realCoordinates_eA_realCoordinates (g : GL (Fin n) (RR F S0)) : coR (eA S0 (coR g.val)).val = coR g.val := realCoordinates_eA (realCoordinates_mem_realUnits g)
theorem eA_one_eq_one : eA S0 (one _ _ : ArchimedeanMatrices F n) = 1 := by rw [← realCoordinates_one (S0 := S0)]; exact eA_coR_eq_of_sn_eq_one (g := 1) semilocalMatrixComponent_one
theorem archimedeanEmbedding_mul₄ {a b : ArchimedeanMatrices F n} (h : a ∈ ArchimedeanInvertibleSet F n) (h' : b ∈ ArchimedeanInvertibleSet F n) : eA S0 (mul a b) = eA S0 a * eA S0 b :=
  Units.ext (m_ext (by rw [Units.val_mul, realCoordinates_mul, realCoordinates_eA h, realCoordinates_eA h', realCoordinates_eA (mul_mem_UA h h')])
    (by rw [Units.val_mul, semilocalMatrixComponent_mul, sn_eA_eq_one, sn_eA_eq_one, sn_eA_eq_one, one_mul]))
theorem continuous_mx₂ : Continuous (mx S0 : ArchimedeanMatrices F n → _) :=
  continuous_matrix fun i k => (continuous_pi fun w => by fun_prop).prodMk continuous_const
theorem continuous_realCoordinates : Continuous (coR : Matrix (Fin n) (Fin n) (RR F S0) → _) := by unfold coR; fun_prop
theorem continuousAt_eA_one : ContinuousAt (eA S0 : ArchimedeanMatrices F n → _) (one _ _) := by
  refine Units.isInducing_embedProduct.continuousAt_iff.2 ?_
  refine ContinuousAt.congr (f := fun a => (mx S0 a, MulOpposite.op (mx S0 (matrixAlgebraInverse a))))
    (continuous_mx₂.continuousAt.prodMk (MulOpposite.continuous_op.continuousAt.comp
      (continuous_mx₂.continuousAt.comp contDiffAt_matrixAlgebraInverse_one.continuousAt))) ?_
  filter_upwards [isOpen_UA.mem_nhds one_mem_UA] with a ha
  simp only [Function.comp, Units.embedProduct_apply, eA_val_eq_mx ha, eA_inv_val_eq_mx_invA ha]
variable [NeZero n]
def iR : GL (Fin n) (RR F S0) →* NormOneAdelicGL F S0 n := E2.pjH.comp (MonoidHom.inl _ _)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {π : NormOneAdelicGL F S0 n →* (H →L[ℂ] H)}
theorem ctx (iso : ∀ g x, ‖π g x‖ = ‖x‖)
    (irr : ∀ Z : Submodule ℂ H, IsClosed (Z : Set H) → (∀ g, ∀ x ∈ Z, π g x ∈ Z) → Z = ⊥ ∨ Z = ⊤) :
    Ctx π (ArchimedeanInvertibleSet F n) fun a => iR (eA S0 a) := by
  refine ⟨iso, irr, isOpen_UA, one_mem_UA, fun a ha b hb => ⟨mul_mem_UA ha hb, by rw [archimedeanEmbedding_mul₄ ha hb, map_mul]⟩,
    fun a => exists_inverse_mem_UA, fun g => ⟨coR (g.1.1⁻¹).val, coR g.1.1.val, by rw [← realCoordinates_mul, Units.inv_mul, realCoordinates_one],
      fun a ha => ?_⟩⟩
  have e : eA S0 (mul (mul (coR (g.1.1⁻¹).val) a) (coR g.1.1.val)) = g.1.1⁻¹ * eA S0 a * g.1.1 := by
    rw [← eA_coR_eq_of_sn_eq_one (g := g.1.1⁻¹ * eA S0 a * g.1.1) (by
      rw [Units.val_mul, Units.val_mul, semilocalMatrixComponent_mul, semilocalMatrixComponent_mul, sn_eA_eq_one, mul_one, ← semilocalMatrixComponent_mul, Units.inv_mul, semilocalMatrixComponent_one]),
      Units.val_mul, Units.val_mul, realCoordinates_mul, realCoordinates_mul, realCoordinates_eA ha]
  rw [e]
  conv_lhs => rw [← E2.normOneProjection_coe g, ← E2.normOneProjection_inv]
  show pj _ * pj (eA S0 a, 1) * pj _ = pj (_, 1)
  rw [← E2.normOneProjection_mul, ← E2.normOneProjection_mul]
  congr 1
  exact Prod.ext rfl (by simp)
theorem smoothVector_integral_testFunction [CompleteSpace H] (c : Ctx π (ArchimedeanInvertibleSet F n) fun a => iR (eA S0 a)) {η : GL (Fin n) (RR F S0) → ℂ}
    (hη : Test η) (μ : Measure (GL (Fin n) (RR F S0))) [μ.IsHaarMeasure] {u : H}
    (hu : Continuous fun h => π (iR h) u) :
    IsTwiceDifferentiableVector π (fun a => iR (eA S0 a)) (∫ h, η h • π (iR h) u ∂μ) := by
  obtain ⟨hc, hs, ⟨η₁, η₂, h1, e⟩, -⟩ := hη
  by_cases h0 : ∃ h0, η h0 ≠ 0
  · obtain ⟨h0, hh⟩ := h0
    have n1 : η₁ (coR h0.val) ≠ 0 := left_ne_zero_of_mul (e h0 ▸ hh)
    have cv : Continuous fun h : GL (Fin n) (RR F S0) => coR h.val := continuous_realCoordinates.comp Units.continuous_val
    have key : ∀ h : GL (Fin n) (RR F S0), η₂ (fun v i j => (h.val i j).2 v) =
        η (eA S0 (coR h0.val) * ((eA S0 (coR h.val))⁻¹ * h)) / η₁ (coR h0.val) := fun h => by
      have a1 : coR (eA S0 (coR h0.val) * ((eA S0 (coR h.val))⁻¹ * h)).val = coR h0.val := by
        have a0 : mul (coR ((eA S0 (coR h.val))⁻¹).val) (coR h.val) = one _ _ :=
          (congrArg _ (realCoordinates_eA_realCoordinates h).symm).trans (by rw [← realCoordinates_mul, Units.inv_mul, realCoordinates_one])
        rw [Units.val_mul, Units.val_mul, realCoordinates_mul, realCoordinates_mul, realCoordinates_eA_realCoordinates, a0, mul_one']
      have a2 : sn (eA S0 (coR h0.val) * ((eA S0 (coR h.val))⁻¹ * h)).val = sn h.val := by
        rw [Units.val_mul, Units.val_mul, semilocalMatrixComponent_mul, semilocalMatrixComponent_mul, sn_eA_eq_one, one_mul, eA_inv_val_eq_mx_invA (realCoordinates_mem_realUnits h), sn_mx_eq_one, one_mul]
      rw [e, eq_div_iff n1, mul_comm]
      exact congrArg₂ (· * ·) (congrArg η₁ a1.symm) (congrArg η₂ (funext fun v => funext fun i => funext fun j =>
        (congrFun (congrFun (congrFun a2 i) j) v).symm))
    have ce : Continuous fun h : GL (Fin n) (RR F S0) => eA S0 (coR h.val) := by
      refine Units.continuous_iff.2 ⟨?_, ?_⟩
      · exact (continuous_mx₂.comp cv).congr fun h => (eA_val_eq_mx (realCoordinates_mem_realUnits h)).symm
      · refine (continuous_mx₂.comp (continuous_realCoordinates.comp Units.continuous_coe_inv)).congr fun h => ?_
        rw [eA_inv_val_eq_mx_invA (realCoordinates_mem_realUnits h), matrixAlgebraInverse_eq (a' := coR (h⁻¹).val) (by rw [← realCoordinates_mul, Units.mul_inv, realCoordinates_one])
          (by rw [← realCoordinates_mul, Units.inv_mul, realCoordinates_one])]; rfl
    refine garding_vector_contDiff_two c hu hs (η₁ := η₁) (h1.of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)))
      (η₂ := fun h => η₂ fun v i j => (h.val i j).2 v) ?_ cv e continuousAt_eA_one (fun _ _ => rfl) fun a ha h => ⟨?_, ?_⟩
    · simp only [key]
      exact (hc.comp (continuous_const.mul (ce.inv.mul continuous_id))).div_const _
    · rw [Units.val_mul, realCoordinates_mul, realCoordinates_eA ha]
    · have : sn (eA S0 a * h).val = sn h.val := by rw [Units.val_mul, semilocalMatrixComponent_mul, sn_eA_eq_one, one_mul]
      exact congrArg η₂ (funext fun v => funext fun i => funext fun j => congrFun (congrFun (congrFun this i) j) v)
  · simp only [not_exists, not_not] at h0
    simp only [h0, zero_smul, integral_zero, IsTwiceDifferentiableVector, map_zero]
    exact contDiffAt_const
end EisensteinContinuation.M
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EisensteinContinuation.N
open SymplecticTransfer AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} [NeZero n]
  {l : LeviMeasureData F S0 n} [l.m.μ.IsHaarMeasure] [l.m.μ.IsMulRightInvariant] {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)}
def iR : GL (Fin n) (RR F S0) →* NormOneAdelicGL F S0 n := E2.pjH.comp (MonoidHom.inl _ _)
def iF : FiniteAdelicGL₅ F S0 n →* NormOneAdelicGL F S0 n := E2.pjH.comp (MonoidHom.inr _ _)
theorem continuous_realInclusion : Continuous (iR : GL (Fin n) (RR F S0) → _) := E2.continuous_normOneProjection₂.comp (Continuous.prodMk_left 1)
theorem continuous_finiteInclusion : Continuous (iF : FiniteAdelicGL₅ F S0 n → _) := E2.continuous_normOneProjection₂.comp (Continuous.prodMk_right 1)
theorem finiteInclusion_val {h : FiniteAdelicGL₅ F S0 n} (hh : h ∈ KfL S0 (Fin n) 0) : (iF h : NormOneAdelicGL F S0 n).1 = (1, h) :=
  congrArg Subtype.val (E2.normOneProjection_of_mem (mem_normOneAdelicGL_iff.2 (E4.absDet_eq_one_of_mem_finiteMaximalCompact hh)))
theorem iRF (a : AdelicGL F S0 (Fin n)) : pj a = iR a.1 * iF a.2 := by
  show _ = pj (a.1, 1) * pj (1, a.2)
  rw [← E2.normOneProjection_mul]; simp
theorem realInclusion_mul_finiteInclusion_comm (a : GL (Fin n) (RR F S0)) (b : FiniteAdelicGL₅ F S0 n) : iR a * iF b = iF b * iR a := by
  show pj (a, 1) * pj (1, b) = pj (1, b) * pj (a, 1)
  rw [← E2.normOneProjection_mul, ← E2.normOneProjection_mul]; simp
theorem conv_eq (μ : Measure (GL (Fin n) (RR F S0))) (η) (φ : NormOneAdelicGL F S0 n → ℂ) (g : NormOneAdelicGL F S0 n) :
    WhittakerL2Bounds.conv μ iR η φ g = SymplecticTransfer.conv μ (ex φ) η g.1 := by
  simp only [WhittakerL2Bounds.conv, SymplecticTransfer.conv, ex, E2.normOneProjection_mul, E2.normOneProjection_coe, mul_comm (η _)]; rfl
theorem fs_of {φ : NormOneAdelicGL F S0 n → ℂ} (h : ∀ᶠ k in 𝓝 (1 : FiniteAdelicGL₅ F S0 n), rt (iF k) φ = φ) : FinSmooth (ex φ) :=
  E4.finSmooth_of (h.mono fun k hk => by rw [← E2.extend_rightTranslate_normOneProjection]; exact congrArg ex hk)
abbrev μR (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)) (n : ℕ) :=
  haarAny (GL (Fin n) (RR F S0))
instance : SFinite (μR F S0 n) :=
  have : SigmaCompactSpace (GL (Fin n) (RR F S0)) := sigmaCompactSpace_of_locallyCompact_secondCountable
  have : SigmaFinite (μR F S0 n) := Measure.IsHaarMeasure.sigmaFinite _
  inferInstance
theorem exists_α {U : Set (NormOneAdelicGL F S0 n)} (hU : U ∈ 𝓝 1) : ∃ a : NormOneAdelicGL F S0 n → ℝ, Continuous a ∧
    HasCompactSupport a ∧ (∀ x, 0 ≤ a x) ∧ a 1 ≠ 0 ∧ (∀ x, a x ≠ 0 → x ∈ U) ∧
    ∀ᶠ k in 𝓝 (1 : FiniteAdelicGL₅ F S0 n), ∀ x, a ((iF k)⁻¹ * x) = a x := by
  classical
  rw [nhds_subtype] at hU
  obtain ⟨N, hN, hNU⟩ := hU
  obtain ⟨N1, h1, N2, h2, h12⟩ := mem_nhds_prod_iff.1 hN
  obtain ⟨a, aT, ac, a0, a1, as⟩ := ConstantTermBlocks.SymplecticTransfer.exists_test h1
  obtain ⟨m, hm, hJ⟩ := exists_adelicCongruenceGL_subset_of_nhds_one h2
  have Jo := isOpen_adelicCongruenceGL (S0 := S0) (ι := Fin n) hm
  have Jc : IsClopen (KfL S0 (Fin n) m : Set (FiniteAdelicGL₅ F S0 n)) := ⟨(isCompact_adelicCongruenceGL m).isClosed, Jo⟩
  have cs : HasCompactSupport a := aT.2.1.mono fun g hg => by simpa using hg
  have sp : ∀ x : NormOneAdelicGL F S0 n, a x.1.1 * (KfL S0 (Fin n) m : Set _).indicator 1 x.1.2 ≠ 0 →
      a x.1.1 ≠ 0 ∧ x.1.2 ∈ KfL S0 (Fin n) m := fun x hx =>
    ⟨left_ne_zero_of_mul hx, Set.mem_of_indicator_ne_zero (right_ne_zero_of_mul hx)⟩
  refine ⟨fun x => a x.1.1 * (KfL S0 (Fin n) m : Set _).indicator 1 x.1.2,
    (ac.comp (continuous_fst.comp continuous_subtype_val)).mul ((Jc.continuous_indicator
      (f := fun _ => (1 : ℝ)) continuous_const).comp (continuous_snd.comp continuous_subtype_val)),
    HasCompactSupport.intro (isClosed_normOneAdelicGL.isClosedEmbedding_subtypeVal.isCompact_preimage
      (cs.prod (isCompact_adelicCongruenceGL m))) fun x hx => not_not.1 fun h => hx ⟨subset_tsupport _ (sp x h).1, (sp x h).2⟩,
    fun x => mul_nonneg (a0 _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _),
    by simpa [Set.indicator_of_mem (KfL S0 (Fin n) m).one_mem] using a1,
    fun x hx => hNU (h12 ⟨as _ (sp x hx).1, hJ _ (sp x hx).2⟩), ?_⟩
  filter_upwards [Jo.mem_nhds (one_mem _)] with k hk x
  have hk' : k⁻¹ ∈ KfL S0 (Fin n) m := inv_mem hk
  rw [← map_inv, Subgroup.coe_mul, finiteInclusion_val (antitone_adelicCongruenceGL zero_le hk')]
  simp only [Prod.fst_mul, Prod.snd_mul, one_mul, Set.indicator, SetLike.mem_coe,
    Subgroup.mul_mem_cancel_left _ hk', Pi.one_apply]
variable (hρ : l.Cusp ρ)
abbrev π (g : NormOneAdelicGL F S0 n) : HS hρ.1 →L[ℂ] HS hρ.1 := π0 hρ.1 g
theorem bdd_ev (hb : InBddL l) {α : NormOneAdelicGL F S0 n → ℂ} (hα : Continuous α) (hs : HasCompactSupport α)
    (aJ : ∀ᶠ k in 𝓝 (1 : FiniteAdelicGL₅ F S0 n), ∀ x, α ((iF k)⁻¹ * x) = α x) {η} (hη : Test η) (v : HS hρ.1) :
    ∃ B, ∀ g, ‖WhittakerL2Bounds.conv (μR F S0 n) iR η (fun g => ev hρ.1 hα hs g v) g‖ ≤ B := by
  obtain ⟨m, -⟩ := ev_mem hρ.1 l.m.fd E2.Γ1_fin hα hs v
  have fs : FinSmooth (ex fun g => ev hρ.1 hα hs g v) := fs_of (aJ.mono fun k hk => funext fun g =>
    ev_lev hρ.1 l.m.fd E2.Γ1_fin hα hs hk v g)
  obtain ⟨C, hC⟩ := (hb (μR F S0 n) inferInstance ρ hρ _ m).1 fs _ hη
  exact ⟨C, fun g => by rw [conv_eq]; exact hC _⟩
theorem finiteDimensional_of_eventually_norm_sub_le (hF : M.StFd) (hs : InSpecL l) (hb : InBddL l) (V : Submodule ℂ (HS hρ.1))
    (hV : ∀ᶠ x in 𝓝 (1 : NormOneAdelicGL F S0 n), ∀ v ∈ V, ‖π hρ x v - v‖ ≤ 1 / 4 * ‖v‖) : FiniteDimensional ℂ V := by
  have hV' : ∀ᶠ x in 𝓝 (1 : GL (Fin n) (RR F S0)), ∀ v ∈ V, ‖π hρ (iR x) v - v‖ ≤ 1 / 4 * ‖v‖ :=
    (continuous_realInclusion.tendsto' 1 1 (map_one _)).eventually hV
  obtain ⟨a, ac, as, a0, a1, aU, aJ⟩ := exists_α hV
  obtain ⟨e, eT, ec, e0, e1, eU⟩ := ConstantTermBlocks.SymplecticTransfer.exists_test hV'
  have es : HasCompactSupport e := eT.2.1.mono fun g hg h => hg (Complex.ofReal_eq_zero.1 h)
  have ac' : Continuous fun x => (a x : ℂ) := Complex.continuous_ofReal.comp ac
  have as' : HasCompactSupport fun x => (a x : ℂ) := as.comp_left (g := fun t : ℝ => (t : ℂ)) rfl
  exact fd_gen hρ.1 l.m.fd E2.Γ1_fin hF hs.2.1 V (μR F S0 n) (j := iR) continuous_realInclusion ac as a0 a1 aU ec es e0 e1 eU ac' as'
    (bdd_ev hρ hb ac' as' (aJ.mono fun k hk x => congrArg _ (hk x)) eT)
end EisensteinContinuation.N
end
end
section
open MeasureTheory Filter Topology Pointwise
open scoped ENNReal InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EisensteinContinuation.N
open SymplecticTransfer WhittakerL2Bounds
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
  {𝒩 : Set (Subgroup H)} {σ : Submodule ℂ (H → ℂ)}
variable {K : Subgroup H} (hσ : ClosedInv Γ 𝒩 μ D σ) (hD : IsFundamentalDomain Γ D μ) (T : Submodule ℂ (K → ℂ))
variable (σ) in
def CompactTypeSubmodule₂ : Submodule ℂ σ where
  carrier := {φ | ∀ a, (fun κ : K => φ.1 (a * κ.1)) ∈ T}
  zero_mem' _ := T.zero_mem
  add_mem' h h' a := T.add_mem (h a) (h' a)
  smul_mem' c _ h a := T.smul_mem c (h a)
include hD in
theorem expand [FiniteDimensional ℂ T] : ∃ (m : ℕ) (p : Fin m → CompactTypeSubmodule₂ σ T × H)
    (ψ : Fin m → σ →ₗ[ℂ] σ) (C : ℝ), (∀ i φ, ‖jH hσ (ψ i φ)‖ ≤ C * ‖jH hσ φ‖) ∧
    ∀ φ ∈ CompactTypeSubmodule₂ σ T, ∀ κ : K, rtL hσ κ.1 φ = ∑ i, (p i).1.1.1 ((p i).2 * κ.1) • ψ i φ := by
  let g : CompactTypeSubmodule₂ σ T × H → K → ℂ := fun p κ => p.1.1.1 (p.2 * κ.1)
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range g)) :=
    Submodule.finiteDimensional_of_le (S₂ := T) (Submodule.span_le.2 (by rintro _ ⟨p, rfl⟩; exact p.1.2 p.2))
  obtain ⟨m, t, c, hc⟩ := E4.exists_lagrange_dual_expansion g
  refine ⟨m, t, fun i => ∑ x ∈ (c i).support, c i x • rtL hσ x.1, ∑ i, ∑ x ∈ (c i).support, ‖c i x‖,
    fun i φ => ?_, fun φ hφ κ => Subtype.ext (funext fun a => ?_)⟩
  · rw [LinearMap.sum_apply, map_sum]
    refine (norm_sum_le _ _).trans ?_
    simp only [LinearMap.smul_apply, map_smul, norm_smul, norm_hilbertEmbedding_rightTranslate hσ hD, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun i => ∑ x ∈ (c i).support, ‖c i x‖)
      (fun _ _ => by positivity) (Finset.mem_univ i)) (norm_nonneg _)
  · have := congrFun (hc _ (Submodule.subset_span ⟨(⟨φ, hφ⟩, a), rfl⟩)) κ
    refine this.trans ?_
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_sum, Submodule.coe_smul,
      LinearMap.sum_apply, LinearMap.smul_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
include hD in
theorem K_bd [FiniteDimensional ℂ T] : ∃ (m : ℕ) (p : Fin m → CompactTypeSubmodule₂ σ T × H) (C : ℝ), 0 ≤ C ∧
    ∀ φ ∈ CompactTypeSubmodule₂ σ T, ∀ κ ∈ K, ‖π0 hσ κ (jH hσ φ) - jH hσ φ‖ ≤
      (∑ i, ‖(p i).1.1.1 ((p i).2 * κ) - (p i).1.1.1 (p i).2‖) * C * ‖jH hσ φ‖ := by
  obtain ⟨m, p, ψ, C, hC, he⟩ := expand hσ hD T
  refine ⟨m, p, |C|, abs_nonneg _, fun φ hφ κ hκ => ?_⟩
  have e1 := he φ hφ 1
  have e0 : rtL hσ (1 : K).1 φ = φ := Subtype.ext (funext fun x => congrArg φ.1 (mul_one x))
  rw [e0] at e1
  rw [π0_j hσ hD, he φ hφ ⟨κ, hκ⟩]
  nth_rewrite 2 [e1]
  rw [← map_sub, ← Finset.sum_sub_distrib, map_sum, mul_assoc, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_sub, map_smul, map_smul, ← sub_smul, norm_smul]
  simp only [OneMemClass.coe_one, mul_one]
  exact mul_le_mul_of_nonneg_left ((hC i φ).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)))
    (norm_nonneg _)
variable (K) in
def CompactTranslateSpan₂ (φ : σ) : Submodule ℂ σ := Submodule.span ℂ (Set.range fun κ : K => rtL hσ κ.1 φ)
include hD in
theorem finiteDimensional_UK [FiniteDimensional ℂ T] {φ} (h : φ ∈ CompactTypeSubmodule₂ σ T) : FiniteDimensional ℂ (CompactTranslateSpan₂ K hσ φ) := by
  obtain ⟨m, p, ψ, C, -, he⟩ := expand hσ hD T
  have := FiniteDimensional.span_of_finite ℂ (Set.finite_range fun i => ψ i φ)
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (Set.range fun i => ψ i φ))
    (Submodule.span_le.2 ?_)
  rintro _ ⟨κ, rfl⟩
  dsimp only
  rw [he φ h κ]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
variable (K) in
theorem self_mem_UK (φ : σ) : φ ∈ CompactTranslateSpan₂ K hσ φ :=
  Submodule.subset_span ⟨1, Subtype.ext (funext fun x => congrArg φ.1 (mul_one x))⟩
theorem fd_coord {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {A : Type} [AddCommGroup A] [Module ℂ A]
    [FiniteDimensional ℂ A] (j : A →ₗ[ℂ] E) (hj : Function.Injective j) (f : A →ₗ[ℂ] ℂ) :
    ∃ C, 0 ≤ C ∧ ∀ u, ‖f u‖ ≤ C * ‖j u‖ := by
  let g := LinearMap.toContinuousLinearMap (f ∘ₗ (LinearEquiv.ofInjective j hj).symm.toLinearMap)
  refine ⟨‖g‖, g.opNorm_nonneg, fun u => ?_⟩
  have := g.le_opNorm (LinearEquiv.ofInjective j hj u)
  simpa [g] using this
theorem fd_coord' {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {A : Type} [AddCommGroup A] [Module ℂ A]
    (U : Submodule ℂ A) (hU : FiniteDimensional ℂ U) (j : A →ₗ[ℂ] E) (hj : Function.Injective j) (f : A →ₗ[ℂ] ℂ) :
    ∃ C, 0 ≤ C ∧ ∀ u ∈ U, ‖f u‖ ≤ C * ‖j u‖ :=
  let ⟨C, a, b⟩ := fd_coord (j ∘ₗ U.subtype) (hj.comp U.injective_subtype) (f ∘ₗ U.subtype)
  ⟨C, a, fun u hu => b ⟨u, hu⟩⟩
theorem fd_near' {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {A : Type} [AddCommGroup A] [Module ℂ A]
    (U : Submodule ℂ A) (hU : FiniteDimensional ℂ U) (j : A →ₗ[ℂ] E) (hj : Function.Injective j) {X : Type}
    {L : Filter X} (π : X → E →L[ℂ] E) (hπ : ∀ v (δ : ℝ), 0 < δ → ∀ᶠ x in L, ‖π x v - v‖ ≤ δ) :
    ∀ᶠ x in L, ∀ u ∈ U, ‖π x (j u) - j u‖ ≤ 1 / 2 * ‖j u‖ := by
  set b := Module.finBasis ℂ U
  choose C C0 hC using fun i => fd_coord (j ∘ₗ U.subtype) (hj.comp U.injective_subtype)
    (b.coord i)
  set S := ∑ i, C i
  have S0' : 0 ≤ S := Finset.sum_nonneg fun i _ => C0 i
  filter_upwards [eventually_all.2 fun i => hπ (j (b i).1) (1 / 2 / (S + 1)) (by positivity)]
    with x hx u hu
  have e : j u = ∑ i, b.coord i ⟨u, hu⟩ • j (b i).1 := by
    have := congrArg (j ∘ₗ U.subtype) (b.sum_repr ⟨u, hu⟩)
    rw [map_sum] at this
    simp only [map_smul] at this
    exact this.symm
  have : ‖π x (j u) - j u‖ ≤ ∑ i, C i * ‖j u‖ * (1 / 2 / (S + 1)) := by
    conv_lhs => rw [e, map_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [map_smul, ← smul_sub, norm_smul]
    exact mul_le_mul (hC i ⟨u, hu⟩) (hx i) (norm_nonneg _) (mul_nonneg (C0 i) (norm_nonneg _))
  refine this.trans ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg (j u)]
include hD in
theorem fd_near (U : Submodule ℂ σ) (hU : FiniteDimensional ℂ U) :
    ∀ᶠ x in 𝓝 (1 : H), ∀ u ∈ U, ‖π0 hσ x (jH hσ u) - jH hσ u‖ ≤ 1 / 2 * ‖jH hσ u‖ :=
  fd_near' (A := σ) U hU (jH hσ) (hilbertEmbedding_injective hσ hD) (π0 hσ) (π0_near hσ hD)
theorem RO_eq_integral_smul {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (ν : Measure X) [IsFiniteMeasureOnCompacts ν] [SFinite ν] {j : X → H} {α : X → ℂ} (hj : Continuous j)
    (hα : Continuous α) (hs : HasCompactSupport α) (v) :
    IntegratedRepresentationOperator hσ hD ν hj hα hs v = ∫ x, α x • π0 hσ (j x) v ∂ν := rfl
theorem RO_jH_eq_of_conv_eq_self {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (ν : Measure X) [IsFiniteMeasureOnCompacts ν] [SFinite ν] {j : X → H} {α : X → ℂ} (hj : Continuous j)
    (hα : Continuous α) (hs : HasCompactSupport α) (φ : σ) (h : WhittakerL2Bounds.conv ν j α φ.1 = φ.1) :
    IntegratedRepresentationOperator hσ hD ν hj hα hs (jH hσ φ) = jH hσ φ := by
  obtain ⟨m, e⟩ := integral_smul_rep_jH_eq_jH_conv hσ hD ν hj hα hs φ
  exact e.trans (congrArg _ (Subtype.ext h))
include hD in
theorem nss {J : Type} [Group J] (i : J →* H) (hi : ∀ k, i k ∈ K) (φ : σ)
    (hJ : ∀ k, ∀ u ∈ CompactTranslateSpan₂ K hσ φ, ‖π0 hσ (i k) (jH hσ u) - jH hσ u‖ ≤ 1 / 2 * ‖jH hσ u‖) (k : J) :
    rt (i k) φ.1 = φ.1 := by
  set v := jH hσ φ
  have key : ∀ N : ℕ, ∀ k, ‖π0 hσ (i k) v - v‖ ≤ (2 / 3) ^ N * (2 * ‖v‖) := by
    intro N
    induction N with
    | zero =>
      intro k
      have := π0_norm hσ hD (i k) v
      rw [pow_zero, one_mul]; linarith [norm_sub_le (π0 hσ (i k) v) v]
    | succ N ih =>
      intro k
      have m1 : rtL hσ (i k) φ - φ ∈ CompactTranslateSpan₂ K hσ φ := sub_mem
        (Submodule.subset_span ⟨⟨_, hi k⟩, rfl⟩) (self_mem_UK K hσ φ)
      have h1 := hJ k _ m1
      rw [map_sub, ← π0_j hσ hD] at h1
      have h2 := ih (k * k)
      rw [map_mul, π0_mul hσ hD] at h2
      set w := π0 hσ (i k) v - v with hw
      have e : w + w = (π0 hσ (i k) (π0 hσ (i k) v) - v) - (π0 hσ (i k) w - w) := by
        rw [hw, map_sub]; abel
      have h3 : ‖w + w‖ = 2 * ‖w‖ := by rw [← two_smul ℂ w, norm_smul]; simp
      have h4 := norm_sub_le (π0 hσ (i k) (π0 hσ (i k) v) - v) (π0 hσ (i k) w - w)
      rw [← e, h3] at h4
      rw [pow_succ]; linarith
  have lim : Tendsto (fun N : ℕ => (2 / 3 : ℝ) ^ N * (2 * ‖v‖)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 / 3 : ℝ)) (by norm_num) (by norm_num)).mul_const
      (2 * ‖v‖)
  have z := norm_le_zero_iff.1 (ge_of_tendsto' lim fun N => key N k)
  rw [sub_eq_zero, π0_j hσ hD] at z
  exact congrArg Subtype.val (hilbertEmbedding_injective hσ hD z)
include hD in
theorem pt_bd [FiniteDimensional ℂ T] {φ} (h : φ ∈ CompactTypeSubmodule₂ σ T) (a : H) : ∃ A : ℝ, 0 ≤ A ∧ ∀ κ ∈ K,
    ‖φ.1 (a * κ) - φ.1 a‖ ≤ A * ‖π0 hσ κ (jH hσ φ) - jH hσ φ‖ := by
  obtain ⟨A, A0, hA⟩ := fd_coord' (A := σ) (CompactTranslateSpan₂ K hσ φ) (finiteDimensional_UK hσ hD T h) (jH hσ) (hilbertEmbedding_injective hσ hD)
    (LinearMap.proj a ∘ₗ σ.subtype)
  refine ⟨A, A0, fun κ hκ => ?_⟩
  have := hA (rtL hσ κ φ - φ) (sub_mem (Submodule.subset_span ⟨⟨_, hκ⟩, rfl⟩) (self_mem_UK K hσ _))
  rwa [map_sub (jH hσ), ← π0_j hσ hD] at this
end EisensteinContinuation.N
end
end
section
open MeasureTheory Filter Topology Pointwise
open scoped ENNReal InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EisensteinContinuation.N
open SymplecticTransfer WhittakerL2Bounds
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
  {𝒩 : Set (Subgroup H)} {σ : Submodule ℂ (H → ℂ)}
variable (hσ : ClosedInv Γ 𝒩 μ D σ) (hD : IsFundamentalDomain Γ D μ)
  {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] (ν : Measure X) [IsFiniteMeasureOnCompacts ν] [SFinite ν] [ν.IsMulLeftInvariant]
  {j : X →* H} {α : X → ℂ} (hj : Continuous j) (hα : Continuous α) (hs : HasCompactSupport α)
theorem rep_RO_comm_of_commute {y : H} (hy : ∀ x, j x * y = y * j x) (v) :
    π0 hσ y (IntegratedRepresentationOperator hσ hD ν hj hα hs v) = IntegratedRepresentationOperator hσ hD ν hj hα hs (π0 hσ y v) := by
  rw [RO_eq_integral_smul, RO_eq_integral_smul, ← ContinuousLinearMap.integral_comp_comm _ (integrable_smul_rep_apply hσ hD ν hj hα hs v)]
  simp only [map_smul, ← π0_mul hσ hD, hy]
theorem rep_RO_eq_integral_inv_mul (g v) : π0 hσ (j g) (IntegratedRepresentationOperator hσ hD ν hj hα hs v) = ∫ h, α (g⁻¹ * h) • π0 hσ (j h) v ∂ν := by
  rw [RO_eq_integral_smul, ← ContinuousLinearMap.integral_comp_comm _ (integrable_smul_rep_apply hσ hD ν hj hα hs v),
    ← integral_mul_left_eq_self (fun h => α (g⁻¹ * h) • π0 hσ (j h) v) g]
  simp only [map_smul, ← π0_mul hσ hD, map_mul, inv_mul_cancel_left]
theorem norm_rep_RO_sub_RO_le (g v) : ‖π0 hσ (j g) (IntegratedRepresentationOperator hσ hD ν hj hα hs v) - IntegratedRepresentationOperator hσ hD ν hj hα hs v‖ ≤
    (∫ h, ‖α (g⁻¹ * h) - α h‖ ∂ν) * ‖v‖ := by
  have c2 : Continuous fun h => α (g⁻¹ * h) := hα.comp (continuous_const_mul _)
  have s2 : HasCompactSupport fun h => α (g⁻¹ * h) := hs.comp_homeomorph (Homeomorph.mulLeft g⁻¹)
  rw [rep_RO_eq_integral_inv_mul, RO_eq_integral_smul, ← integral_sub (integrable_smul_rep_apply hσ hD ν hj c2 s2 v) (integrable_smul_rep_apply hσ hD ν hj hα hs v),
    ← integral_mul_const]
  refine norm_integral_le_of_norm_le (((c2.integrable_of_hasCompactSupport s2).sub
    (hα.integrable_of_hasCompactSupport hs)).norm.mul_const _) (.of_forall fun h => ?_)
  rw [← sub_smul, norm_smul, π0_norm hσ hD]
theorem RO_const_invariant_and_fixes_invariants [IsProbabilityMeasure ν] (hs : HasCompactSupport fun _ : X => (1 : ℂ)) :
    (∀ v, ‖IntegratedRepresentationOperator hσ hD ν hj continuous_const hs v‖ ≤ ‖v‖) ∧
    (∀ k v, π0 hσ (j k) (IntegratedRepresentationOperator hσ hD ν hj continuous_const hs v) = IntegratedRepresentationOperator hσ hD ν hj continuous_const hs v) ∧
    ∀ v, (∀ k, π0 hσ (j k) v = v) → IntegratedRepresentationOperator hσ hD ν hj continuous_const hs v = v := by
  refine ⟨fun v => ?_, fun k v => rep_RO_eq_integral_inv_mul hσ hD ν hj continuous_const hs k v, fun v hv => ?_⟩
  · rw [RO_eq_integral_smul]
    refine (norm_integral_le_of_norm_le_const (C := ‖v‖) (.of_forall fun k => ?_)).trans (by simp)
    rw [one_smul, π0_norm hσ hD]
  · rw [RO_eq_integral_smul]; simp [hv]
include hD in
theorem near_of {x y z : H} (e : x = y * z) {v : HS hσ} (h : π0 hσ z v = v) : π0 hσ x v = π0 hσ y v := by
  rw [e, π0_mul hσ hD, h]
include hD in
theorem two_step {x y z : H} (e : x = y * z) {v : HS hσ} {a b : ℝ} (h1 : ‖π0 hσ y v - v‖ ≤ a)
    (h2 : ‖π0 hσ z v - v‖ ≤ b) : ‖π0 hσ x v - v‖ ≤ a + b := by
  have e' : π0 hσ x v - v = π0 hσ y (π0 hσ z v - v) + (π0 hσ y v - v) := by
    rw [map_sub, ← π0_mul hσ hD, ← e]; abel
  rw [e']
  refine (norm_add_le _ _).trans ?_
  rw [π0_norm hσ hD]; linarith
end EisensteinContinuation.N
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EisensteinContinuation.N
open SymplecticTransfer AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} [NeZero n]
  {l : LeviMeasureData F S0 n} [l.m.μ.IsHaarMeasure] [l.m.μ.IsMulRightInvariant] {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)}
open EisensteinContinuation.D
variable (hρ : l.Cusp ρ) (T : Submodule ℂ (LeviMaximalCompact (F := F) S0 n → ℂ))
def πM : NormOneAdelicGL F S0 n →* (HS hρ.1 →L[ℂ] HS hρ.1) where
  toFun := π hρ
  map_one' := ContinuousLinearMap.ext (π0_one hρ.1 l.m.fd)
  map_mul' a b := ContinuousLinearMap.ext (π0_mul hρ.1 l.m.fd a b)
theorem mem_KL {a : AdelicGL F S0 (Fin n)} (h : mA a ∈ AdelicMaximalCompactSp S0 n) : (pj a).1 = a ∧ pj a ∈ LeviMaximalCompact S0 n := by
  have h1 : abDet a = 1 := by
    have := AdelicThetaCover.adelicHeight_mul_of_mem_KA 1 h
    have e1 := AdelicThetaCover.adelicIwasawaHeight_eq_absDet a (one_mem _) (AdelicThetaCover.one_mem_KA (F := F) (S0 := S0) (n := n))
    have e2 := AdelicThetaCover.adelicIwasawaHeight_eq_absDet 1 (one_mem _) (AdelicThetaCover.one_mem_KA (F := F) (S0 := S0) (n := n))
    rw [AdelicThetaCover.adelicSiegelLevi_one, abDet_one] at e2
    simp only [mul_one, one_mul] at this e1 e2
    rw [← e1, this, e2]
  have e : (pj a).1 = a := congrArg Subtype.val (E2.normOneProjection_of_mem (mem_normOneAdelicGL_iff.2 h1))
  refine ⟨e, ?_⟩
  show mA (pj a).1 ∈ AdelicMaximalCompactSp S0 n
  rwa [e]
theorem finiteInclusion_mem_compactSubgroup {h : FiniteAdelicGL₅ F S0 n} (hh : h ∈ KfL S0 (Fin n) 0) : iF h ∈ LeviMaximalCompact S0 n := (mem_KL (a := (1, h)) (by
  rw [E4.mA_one_finite_eq]
  exact ⟨fun _ => one_mem _, fun _ => one_mem _, mem_Kf.2 fun v => by
    rw [spMap_siegelLevi]; exact siegelLevi_mem_Kv_iff.2 (mem_adelicCongruenceGL_zero_iff.1 hh v)⟩)).2
include hρ in
theorem level [FiniteDimensional ℂ T] {φ} (h : φ ∈ CompactTypeSubmodule₂ ρ T) : ∃ m : Pf F S0 → ℕ, (∀ᶠ v in cofinite, m v = 0) ∧
    ∀ k ∈ KfL S0 (Fin n) m, rt (iF k) φ.1 = φ.1 := by
  have := finiteDimensional_UK hρ.1 l.m.fd T h
  obtain ⟨m, hm, hJ⟩ := exists_adelicCongruenceGL_subset_of_nhds_one ((continuous_finiteInclusion.tendsto' 1 1 (map_one _)).eventually
    (fd_near hρ.1 l.m.fd (CompactTranslateSpan₂ (LeviMaximalCompact S0 n) hρ.1 φ) this))
  exact ⟨m, hm, fun k hk => nss hρ.1 l.m.fd (iF.comp (KfL S0 (Fin n) m).subtype)
    (fun k => finiteInclusion_mem_compactSubgroup (antitone_adelicCongruenceGL zero_le k.2)) φ (fun k => hJ k.1 k.2) ⟨k, hk⟩⟩
include hρ in
theorem kFinite_extension_of_finiteDimensional [FiniteDimensional ℂ T] {φ} (h : φ ∈ CompactTypeSubmodule₂ ρ T) : IsSmoothKFiniteGL (ex φ.1) := by
  obtain ⟨m, hm, hJ⟩ := level hρ T h
  have := finiteDimensional_UK hρ.1 l.m.fd T h
  refine ⟨fs_of (Filter.mem_of_superset ((isOpen_adelicCongruenceGL hm).mem_nhds (one_mem _)) hJ),
    Submodule.finiteDimensional_of_le (S₂ := (CompactTranslateSpan₂ (LeviMaximalCompact S0 n) hρ.1 φ).map (E4.exL ∘ₗ ρ.subtype)) (Submodule.span_le.2 ?_)⟩
  rintro _ ⟨k, hk, rfl⟩
  exact ⟨_, Submodule.subset_span ⟨⟨_, (mem_KL (E4.mA_mem_KA_of_mem_maxCompact hk)).2⟩, rfl⟩, E2.extend_rightTranslate_normOneProjection _ _⟩
theorem smoothed (hb : InBddL l) [FiniteDimensional ℂ T] {φ} (h : φ ∈ CompactTypeSubmodule₂ ρ T) : ∃ η, ∃ hη : Test η,
    IntegratedRepresentationOperator hρ.1 l.m.fd (μR F S0 n) continuous_realInclusion hη.1 hη.2.1 (jH hρ.1 φ) = jH hρ.1 φ := by
  obtain ⟨η, hη, e⟩ := (hb (μR F S0 n) inferInstance ρ hρ _ φ.2).2 (kFinite_extension_of_finiteDimensional hρ T h)
  refine ⟨η, hη, RO_jH_eq_of_conv_eq_self hρ.1 l.m.fd (μR F S0 n) continuous_realInclusion hη.1 hη.2.1 φ (funext fun g => ?_)⟩
  rw [conv_eq, e, E2.ex_coe]
end EisensteinContinuation.N
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EisensteinContinuation.N
open SymplecticTransfer AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} [NeZero n]
  {l : LeviMeasureData F S0 n} [l.m.μ.IsHaarMeasure] [l.m.μ.IsMulRightInvariant] {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)}
variable (hρ : l.Cusp ρ)
theorem L1_near {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [LocallyCompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsHaarMeasure] {η : X → ℂ}
    (hc : Continuous η) (hs : HasCompactSupport η) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ g in 𝓝 (1 : X), ∫ h, ‖η (g⁻¹ * h) - η h‖ ∂μ ≤ δ := by
  obtain ⟨K, hK, h1⟩ := exists_compact_mem_nhds (1 : X)
  have hK' := hK.mul hs
  have c := continuous_parametric_integral_of_continuous (μ := μ)
    (f := fun g h : X => ‖η (g⁻¹ * h) - η h‖) (by fun_prop) hK'
  have t := (c.tendsto 1).eventually_le_const (u := δ) (by simpa using hδ)
  filter_upwards [h1, t] with g hg ht
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K * tsupport η) fun h hh => ?_]
  · exact ht
  · have a : η (g⁻¹ * h) = 0 := not_not.1 fun e => hh ⟨g, hg, _, subset_tsupport _ e, by simp⟩
    have b : η h = 0 := not_not.1 fun e => hh ⟨1, mem_of_mem_nhds h1, _, subset_tsupport _ e, by simp⟩
    simp [a, b]
variable {η : GL (Fin n) (RR F S0) → ℂ} (hη : Test η)
abbrev Rη : HS hρ.1 →L[ℂ] HS hρ.1 := IntegratedRepresentationOperator hρ.1 l.m.fd (μR F S0 n) continuous_realInclusion hη.1 hη.2.1
theorem Rη_apply (v) : Rη hρ hη v = ∫ h, η h • π hρ (iR h) v ∂μR F S0 n :=
  RO_eq_integral_smul hρ.1 l.m.fd _ continuous_realInclusion hη.1 hη.2.1 v
theorem Rη_F (k v) : π hρ (iF k) (Rη hρ hη v) = Rη hρ hη (π hρ (iF k) v) :=
  rep_RO_comm_of_commute hρ.1 l.m.fd (μR F S0 n) continuous_realInclusion hη.1 hη.2.1 (fun x => realInclusion_mul_finiteInclusion_comm x k) v
theorem Rη_R (g v) : ‖π hρ (iR g) (Rη hρ hη v) - Rη hρ hη v‖ ≤ (∫ h, ‖η (g⁻¹ * h) - η h‖ ∂μR F S0 n) * ‖v‖ :=
  norm_rep_RO_sub_RO_le hρ.1 l.m.fd (μR F S0 n) continuous_realInclusion hη.1 hη.2.1 g v
theorem exists_e (m : Pf F S0 → ℕ) : ∃ e : HS hρ.1 →L[ℂ] HS hρ.1, M.IsWeakLimitOfCombinations (πM hρ) e ∧ (∀ v, ‖e v‖ ≤ ‖v‖) ∧
    (∀ k ∈ KfL S0 (Fin n) m, ∀ v, π hρ (iF k) (e v) = e v) ∧
    ∀ v, (∀ k ∈ KfL S0 (Fin n) m, π hρ (iF k) v = v) → e v = v := by
  let ν : Measure (KfL (F := F) S0 (Fin n) m) := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure ν := ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩
  have hj : Continuous (iF.comp (KfL (F := F) S0 (Fin n) m).subtype) := continuous_finiteInclusion.comp continuous_subtype_val
  have hs : HasCompactSupport fun _ : KfL (F := F) S0 (Fin n) m => (1 : ℂ) := HasCompactSupport.of_compactSpace _
  have h := RO_const_invariant_and_fixes_invariants hρ.1 l.m.fd ν hj hs
  exact ⟨IntegratedRepresentationOperator hρ.1 l.m.fd ν hj continuous_const hs, M.isWeakLimitOfCombinations_of_integral (integrable_smul_rep_apply hρ.1 l.m.fd ν hj continuous_const hs)
    (RO_eq_integral_smul hρ.1 l.m.fd ν hj continuous_const hs), h.1, fun k hk => h.2.1 ⟨k, hk⟩,
    fun v hv => h.2.2 v fun k => hv k.1 k.2⟩
theorem split (x : NormOneAdelicGL F S0 n) : x = iR x.1.1 * iF x.1.2 := by rw [← iRF, E2.normOneProjection_coe]
theorem fixed_pt {x : NormOneAdelicGL F S0 n} {v w : HS hρ.1} (e1 : Rη hρ hη w = v) (h1 : ‖w‖ ≤ ‖v‖)
    (h2 : π hρ (iF x.1.2) w = w) (hx : ∫ h, ‖η (x.1.1⁻¹ * h) - η h‖ ∂μR F S0 n ≤ 1 / 4) :
    ‖π hρ x v - v‖ ≤ 1 / 4 * ‖v‖ := by
  subst e1
  have e3 := (Rη_F hρ hη x.1.2 w).trans (congrArg (Rη hρ hη) h2)
  have e4 := near_of hρ.1 l.m.fd (split x) e3
  have e5 := (Rη_R hρ hη x.1.1 w).trans (mul_le_mul hx h1 (norm_nonneg _) (by norm_num))
  exact (congrArg (fun t => ‖t - Rη hρ hη w‖) e4).trans_le e5
theorem fixed_fd (hF : M.StFd) (hs : InSpecL l) (hb : InBddL l) {m : Pf F S0 → ℕ} (hm : ∀ᶠ v in cofinite, m v = 0)
    {e : HS hρ.1 →L[ℂ] HS hρ.1} (h1 : ∀ v, ‖e v‖ ≤ ‖v‖) (h2 : ∀ k ∈ KfL S0 (Fin n) m, ∀ v, π hρ (iF k) (e v) = e v)
    (V : Submodule ℂ (HS hρ.1)) (hV : ∀ v ∈ V, (Rη hρ hη).comp e v = v) : FiniteDimensional ℂ V := by
  have c1 : Tendsto (fun x : NormOneAdelicGL F S0 n => x.1.1) (𝓝 1) (𝓝 1) :=
    (continuous_fst.comp continuous_subtype_val).tendsto' 1 1 rfl
  have c2 : Tendsto (fun x : NormOneAdelicGL F S0 n => x.1.2) (𝓝 1) (𝓝 1) :=
    (continuous_snd.comp continuous_subtype_val).tendsto' 1 1 rfl
  have a1 : ∀ᶠ x : NormOneAdelicGL F S0 n in 𝓝 1, ∫ h, ‖η (x.1.1⁻¹ * h) - η h‖ ∂μR F S0 n ≤ 1 / 4 :=
    c1.eventually (L1_near (μR F S0 n) hη.1 hη.2.1 (δ := 1 / 4) (by norm_num))
  have a2 : ∀ᶠ x : NormOneAdelicGL F S0 n in 𝓝 1, x.1.2 ∈ KfL S0 (Fin n) m :=
    c2.eventually ((isOpen_adelicCongruenceGL hm).mem_nhds (one_mem _))
  exact finiteDimensional_of_eventually_norm_sub_le hρ hF hs hb V ((a1.and a2).mono fun x hx v hv => fixed_pt hρ hη
    ((ContinuousLinearMap.comp_apply _ _ _).symm.trans (hV v hv)) (h1 v) (h2 _ hx.2 v) hx.1)
end EisensteinContinuation.N
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EisensteinContinuation.N
open SymplecticTransfer AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} [NeZero n]
  {l : LeviMeasureData F S0 n} [l.m.μ.IsHaarMeasure] [l.m.μ.IsMulRightInvariant] {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)}
open EisensteinContinuation.D
variable (hρ : l.Cusp ρ) (T : Submodule ℂ (LeviMaximalCompact (F := F) S0 n → ℂ)) [DecidableEq (InfinitePlace F)]
abbrev jA (a : M.ArchimedeanMatrices F n) : NormOneAdelicGL F S0 n := M.iR (M.eA S0 a)
theorem ctx : M.Ctx (πM hρ) (M.ArchimedeanInvertibleSet F n) jA :=
  M.ctx (π0_norm hρ.1 l.m.fd) (irr hρ.1 l.m.fd E2.Γ1_fin hρ.2.2)
theorem smoothVector_convolutionOperator {η} (hη : Test η) (u) : M.IsTwiceDifferentiableVector (πM hρ) jA (Rη hρ hη u) :=
  M.smoothVector_integral_testFunction (ctx hρ) hη (μR F S0 n) ((π0_cont hρ.1 l.m.fd u).comp continuous_realInclusion)
theorem smoothVector_hilbertEmbedding_of_mem (hb : InBddL l) [FiniteDimensional ℂ T] {φ} (h : φ ∈ CompactTypeSubmodule₂ ρ T) : M.IsTwiceDifferentiableVector (πM hρ) jA (jH hρ.1 φ) := by
  obtain ⟨η, hη, e⟩ := smoothed hρ T hb h
  exact e ▸ smoothVector_convolutionOperator hρ hη _
theorem map_S {g : GL (Fin n) (RR F S0)} (h : M.sn g.val = 1) (v) : GeneralLinearGroup.map (evS v) g = 1 :=
  Units.ext (Matrix.ext fun i k => by
    have := congrFun (congrFun (congrFun h i) k) v
    refine this.trans ?_
    simp only [Units.val_one, Matrix.one_apply]; split_ifs <;> rfl)
theorem rot_KL (w i k t) : jA (M.rot w i k t) ∈ LeviMaximalCompact (F := F) S0 n := by
  have hU : M.rot w i k t ∈ M.ArchimedeanInvertibleSet F n := fun w' => by
    have := congrArg det (M.rot_orth w i k t w')
    rw [det_mul, det_one] at this
    exact left_ne_zero_of_mul_eq_one this
  refine (mem_KL (E4.mA_mem_KA_of_mem_maxCompact ⟨fun w' => ?_, fun v => ?_⟩)).2
  · rw [M.eA_val_eq_mx hU]; exact M.rot_orth w i k t w'
  · rw [map_S (M.sn_eA_eq_one _)]; exact one_mem _
theorem πM_eq (g) : πM hρ g = π0 hρ.1 g := rfl
theorem πM_n (g v) : ‖πM hρ g v - v‖ = ‖π0 hρ.1 g v - v‖ := by rw [πM_eq]
theorem arith {m : ℕ} {Q : Type} [Fintype Q] {c : Q → Fin m → ℝ} (c0 : ∀ q j, 0 ≤ c q j) (q : Q) {d : Fin m → ℝ}
    {t C N x : ℝ} (t0 : 0 ≤ t) (C0 : 0 ≤ C) (N0 : 0 ≤ N) (ht : ∀ j, d j ≤ c q j * t) (hx : x ≤ (∑ j, d j) * C * N) :
    x ≤ (∑ q, ∑ j, c q j) * C * N * t := by
  have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => ht j
  rw [← Finset.sum_mul] at h1
  have h2 := Finset.single_le_sum (f := fun q => ∑ j, c q j) (fun q _ => Finset.sum_nonneg fun j _ => c0 q j)
    (Finset.mem_univ q)
  calc x ≤ ((∑ q, ∑ j, c q j) * t) * C * N := by
        refine hx.trans ?_; gcongr; exact h1.trans (mul_le_mul_of_nonneg_right h2 t0)
    _ = _ := by ring
theorem exists_norm_derivVector_rotation_le (hb : InBddL l) [FiniteDimensional ℂ T] : ∃ c : ℝ, ∀ φ ∈ CompactTypeSubmodule₂ ρ T, ∀ w i k,
    ‖M.dv (πM hρ) jA (M.ElementaryMatrixAtPlace w i k - M.ElementaryMatrixAtPlace w k i) (jH hρ.1 φ)‖ ≤ c * ‖jH hρ.1 φ‖ := by
  obtain ⟨m, p, C, C0, hC⟩ := K_bd hρ.1 l.m.fd T
  have key : ∀ (q : InfinitePlace F × Fin n × Fin n) (j : Fin m), ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ t in 𝓝 (0 : ℝ),
      ‖(p j).1.1.1 ((p j).2 * jA (M.rot q.1 q.2.1 q.2.2 t)) - (p j).1.1.1 (p j).2‖ ≤ c * |t| := fun q j => by
    obtain ⟨A, A0, hA⟩ := pt_bd hρ.1 l.m.fd T (p j).1.2 (p j).2
    obtain ⟨B, hB⟩ := M.rot_lip (ctx hρ) (smoothVector_hilbertEmbedding_of_mem hρ T hb (p j).1.2) q.1 q.2.1 q.2.2
    exact ⟨A * |B|, by positivity, hB.mono fun t ht => (hA _ (rot_KL _ _ _ t)).trans
      ((mul_le_mul_of_nonneg_left (((πM_n hρ _ _).symm.trans_le ht).trans (mul_le_mul_of_nonneg_right
        (le_abs_self B) (abs_nonneg t))) A0).trans_eq (mul_assoc _ _ _).symm)⟩
  choose c c0 hc using key
  exact ⟨(∑ q, ∑ j, c q j) * C, fun φ hφ w i k => M.norm_derivVector_rotation_le (ctx hρ) (smoothVector_hilbertEmbedding_of_mem hρ T hb hφ) w i k
    ((eventually_all.2 (hc (w, i, k))).mono fun t ht => (πM_n hρ _ _).trans_le
      (arith c0 (w, i, k) (abs_nonneg t) C0 (norm_nonneg _) ht (hC φ hφ _ (rot_KL w i k t))))⟩
theorem isWeakLimitOfCombinations_convolutionOperator {η} (hη : Test η) : M.IsWeakLimitOfCombinations (πM hρ) (Rη hρ hη) :=
  M.isWeakLimitOfCombinations_of_integral (k := iR) (α := η) (ν := μR F S0 n) (integrable_smul_rep_apply hρ.1 l.m.fd _ continuous_realInclusion hη.1 hη.2.1) (Rη_apply hρ hη)
theorem smoothVector_of_convolutionOperator_fixed {η} (hη : Test η) (e : HS hρ.1 →L[ℂ] HS hρ.1) (v) (hv : (Rη hρ hη).comp e v = v) :
    M.IsTwiceDifferentiableVector (πM hρ) jA v :=
  (congrArg (M.IsTwiceDifferentiableVector (πM hρ) jA) ((ContinuousLinearMap.comp_apply _ _ _).symm.trans hv)).mp (smoothVector_convolutionOperator hρ hη (e v))
theorem exists_T (hs : InSpecL l) (hb : InBddL l) [FiniteDimensional ℂ T] {φ₀} (h0 : φ₀ ∈ CompactTypeSubmodule₂ ρ T) (hne : φ₀ ≠ 0) :
    ∃ S : HS hρ.1 →L[ℂ] HS hρ.1, M.IsWeakLimitOfCombinations (πM hρ) S ∧
      (∀ V : Submodule ℂ (HS hρ.1), (∀ v ∈ V, S v = v) → FiniteDimensional ℂ V) ∧ (∃ v, v ≠ 0 ∧ S v = v) ∧
      ∀ v, S v = v → M.IsTwiceDifferentiableVector (πM hρ) jA v :=
  (smoothed hρ T hb h0).elim fun η h => h.elim fun hη eη => (level hρ T h0).elim fun m hm =>
    (exists_e hρ m).elim fun e he => ⟨(Rη hρ hη).comp e, M.IsWeakLimitOfCombinations.comp (ctx hρ) (isWeakLimitOfCombinations_convolutionOperator hρ hη) he.1,
      fixed_fd hρ hη M.stFd hs hb hm.1 he.2.1 he.2.2.1,
      ⟨jH hρ.1 φ₀, fun h => hne (hilbertEmbedding_injective hρ.1 l.m.fd (h.trans (map_zero _).symm)),
        (ContinuousLinearMap.comp_apply _ _ _).trans ((congrArg (Rη hρ hη) (he.2.2.2 _ fun k hk =>
          (π0_j hρ.1 l.m.fd (iF k) φ₀).trans (congrArg (jH hρ.1) (Subtype.ext (hm.2 k hk))))).trans eη)⟩,
      smoothVector_of_convolutionOperator_fixed hρ hη e⟩
theorem lip (hs : InSpecL l) (hb : InBddL l) [FiniteDimensional ℂ T] {φ₀} (h0 : φ₀ ∈ CompactTypeSubmodule₂ ρ T) (hne : φ₀ ≠ 0) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ φ ∈ CompactTypeSubmodule₂ ρ T, ∀ a, ‖a - M.one _ _‖ < δ →
      ‖π hρ (jA a) (jH hρ.1 φ) - jH hρ.1 φ‖ ≤ C * ‖a - M.one _ _‖ * ‖jH hρ.1 φ‖ :=
  (exists_T hρ T hs hb h0 hne).elim fun S hS => (exists_norm_derivVector_rotation_le hρ T hb).elim fun c hc =>
    (M.stLip _ _ _ _ (πM hρ) _ _ (ctx hρ) S hS.1 hS.2.1 hS.2.2.1 hS.2.2.2 c).imp fun C h => h.imp fun δ h =>
      ⟨h.1, fun φ hφ a ha => (πM_n hρ _ _).symm.trans_le (h.2 _ (smoothVector_hilbertEmbedding_of_mem hρ T hb hφ) (hc φ hφ) a ha)⟩
theorem near_K : ∃ κ : NormOneAdelicGL F S0 n → NormOneAdelicGL F S0 n, Tendsto κ (𝓝 1) (𝓝 1) ∧ (∀ x, x = jA (M.coR x.1.1.val) * κ x) ∧
    ∀ᶠ x in 𝓝 1, κ x ∈ LeviMaximalCompact S0 n := by
  have c1 : Continuous fun x : NormOneAdelicGL F S0 n => x.1.1 := continuous_fst.comp continuous_subtype_val
  have c2 : Continuous fun x : NormOneAdelicGL F S0 n => x.1.2 := continuous_snd.comp continuous_subtype_val
  refine ⟨fun x => (jA (M.coR x.1.1.val))⁻¹ * x, ?_, fun x => by simp, ?_⟩
  · have t1 : Tendsto (fun x : NormOneAdelicGL F S0 n => M.coR x.1.1.val) (𝓝 1) (𝓝 (M.one _ _)) :=
      (M.continuous_realCoordinates.comp (Units.continuous_val.comp c1)).tendsto' 1 _ M.realCoordinates_one
    have t2 := (continuous_realInclusion.tendsto _).comp ((M.continuousAt_eA_one (S0 := S0)).tendsto.comp t1)
    rw [M.eA_one_eq_one, map_one] at t2
    have t3 := t2.inv.mul tendsto_id
    rw [inv_one, one_mul] at t3
    exact t3
  · have cs : ∀ v : S0, Continuous fun x : NormOneAdelicGL F S0 n => GeneralLinearGroup.map (evS v) x.1.1 := fun v =>
      (glMap_cont ((continuous_apply v).comp continuous_snd)).comp c1
    filter_upwards [eventually_all.2 fun v : S0 => (cs v).continuousAt.preimage_mem_nhds
      (integralGLSubgroup_open.mem_nhds (by simp)), c2.continuousAt.preimage_mem_nhds ((isOpen_adelicCongruenceGL (m := 0)
        (.of_forall fun _ => rfl)).mem_nhds (one_mem _))] with x h1 h2
    set s := (M.eA S0 (M.coR x.1.1.val))⁻¹ * x.1.1 with hs
    have e : (jA (M.coR x.1.1.val))⁻¹ * x = iR s * iF x.1.2 := by
      rw [hs, map_mul, map_inv, mul_assoc, ← split x]; rfl
    rw [e]
    refine mul_mem (mem_KL (E4.mA_mem_KA_of_mem_maxCompact ⟨fun w => ?_, fun v => ?_⟩)).2 (finiteInclusion_mem_compactSubgroup h2)
    · have : M.coR s.val = M.one _ _ := by
        rw [hs, Units.val_mul, M.realCoordinates_mul, ← M.realCoordinates_eA_realCoordinates x.1.1, M.realCoordinates_eA_realCoordinates, ← M.realCoordinates_one (S0 := S0),
          ← (M.eA S0 (M.coR x.1.1.val)).inv_mul, M.realCoordinates_mul, M.realCoordinates_eA_realCoordinates]
      have e2 : s.val.map (evR w) = 1 := (congrArg (fun c : M.ArchimedeanMatrices F n => of (c w)) this).trans (M.of_one w)
      rw [e2]; simp
    · rw [hs, map_mul, map_inv, map_S (M.sn_eA_eq_one _), inv_one, one_mul]; exact h1 v
include hρ in
theorem finiteDimensional_VT (hs : InSpecL l) (hb : InBddL l) [FiniteDimensional ℂ T] : FiniteDimensional ℂ (CompactTypeSubmodule₂ ρ T) := by
  by_cases h : CompactTypeSubmodule₂ ρ T = ⊥
  · rw [h]; infer_instance
  obtain ⟨φ₀, h0, hne⟩ := (Submodule.ne_bot_iff _).1 h
  obtain ⟨C, δ, δ0, hC⟩ := lip hρ T hs hb h0 hne
  obtain ⟨m, p, C', C0, hK⟩ := K_bd hρ.1 l.m.fd T
  obtain ⟨κ, k1, k2, k3⟩ := near_K (F := F) (S0 := S0) (n := n)
  have := finiteDimensional_of_eventually_norm_sub_le hρ M.stFd hs hb ((CompactTypeSubmodule₂ ρ T).map (jH hρ.1)) (by
    have t1 : Tendsto (fun x : NormOneAdelicGL F S0 n => ‖M.coR x.1.1.val - M.one _ _‖) (𝓝 1) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.1 ((M.continuous_realCoordinates.comp (Units.continuous_val.comp
        (continuous_fst.comp continuous_subtype_val))).tendsto' 1 _ M.realCoordinates_one)
    have t2 : Tendsto (fun x => (∑ i, ‖(p i).1.1.1 ((p i).2 * κ x) - (p i).1.1.1 (p i).2‖) * C') (𝓝 1) (𝓝 0) := by
      have c : Continuous fun y => (∑ i, ‖(p i).1.1.1 ((p i).2 * y) - (p i).1.1.1 (p i).2‖) * C' :=
        (continuous_finsetSum _ fun i _ => (((hρ.1.1 (p i).1.1.2).1.comp (continuous_const_mul _)).sub
          continuous_const).norm).mul continuous_const
      exact (c.tendsto' 1 0 (by simp only [mul_one, sub_self, norm_zero, Finset.sum_const_zero, zero_mul])).comp k1
    filter_upwards [k3, t1.eventually_lt_const δ0, t2.eventually_le_const (u := 1 / 8) (by norm_num),
      (t1.const_mul C).eventually_le_const (u := 1 / 8) (by norm_num)] with x a1 a2 a3 a4
    rintro _ ⟨φ, hφ, rfl⟩
    have b1 := (hC φ hφ _ a2).trans (mul_le_mul_of_nonneg_right a4 (norm_nonneg _))
    have b2 := (hK φ hφ _ a1).trans (mul_le_mul_of_nonneg_right a3 (norm_nonneg _))
    exact (two_step hρ.1 l.m.fd (k2 x) b1 b2).trans (by linarith))
  exact (Submodule.equivMapOfInjective _ (hilbertEmbedding_injective hρ.1 l.m.fd) _).symm.finiteDimensional
end EisensteinContinuation.N
namespace EisensteinContinuation.N
open SymplecticTransfer AdelicSymplecticBasics
theorem inAdmL {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
    {l : LeviMeasureData F S0 n} (hn : 1 ≤ n) (hs : InSpecL l) (hb : InBddL l) : EisensteinContinuation.D.InAdmL l := by
  classical
  intro ρ hρ T hT
  have : NeZero n := ⟨by omega⟩
  have := l.m.haar
  have := hs.1
  have := finiteDimensional_VT hρ T hs hb
  exact ⟨(CompactTypeSubmodule₂ ρ T).map ρ.subtype, inferInstance, fun φ h1 h2 => ⟨⟨φ, h1⟩, h2, rfl⟩⟩
end EisensteinContinuation.N
end
end
