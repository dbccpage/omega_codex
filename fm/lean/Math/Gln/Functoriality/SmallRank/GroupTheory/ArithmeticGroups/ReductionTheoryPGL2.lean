import Gln.Functoriality.SmallRank.RealGroups.SymmetricSpaces.GroupActions
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.Defs
import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.TraceOneNormOne
import Gln.Functoriality.SmallRank.Adeles.ReductionTheory.ClassGroupAndUnits
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
section
open NumberField Matrix
open scoped ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields
namespace HermitianFormAction
open ArithmeticGroupCohomology ArithmeticGroupCohomology.CMEmbeddingDeterminant ArithmeticGroupCohomology.HeightRationalInvariance

theorem normalizedHermitianFormAction_posDef_det (g : GL (Fin 2) ℂ) {Q : Matrix (Fin 2) (Fin 2) ℂ} (hQ : Q.PosDef) (hd : Q.det = 1) :
    (normalizedHermitianFormAction g Q).PosDef ∧ (normalizedHermitianFormAction g Q).det = 1 := by
  refine ⟨(posDef_conj hQ g).smul (Complex.zero_lt_real.2 (norm_det_pos g)), ?_⟩
  show (((‖g.val.det‖ : ℝ) : ℂ) • ((g⁻¹).valᴴ * Q * (g⁻¹).val)).det = 1
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul, hd, Matrix.det_conjTranspose, mul_one]
  exact det_cancel g

theorem continuous_normalizedHermitianFormAction : Continuous fun p : GL (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ => normalizedHermitianFormAction p.1 p.2 := by
  unfold normalizedHermitianFormAction
  have hi : Continuous fun p : GL (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ => (p.1⁻¹).val :=
    Units.continuous_coe_inv.comp continuous_fst
  exact (Complex.continuous_ofReal.comp (continuous_norm.comp
    (Units.continuous_val.comp continuous_fst).matrix_det)).smul
    ((hi.matrix_conjTranspose.matrix_mul continuous_snd).matrix_mul hi)

theorem continuous_normalizedHermitianFormAction_comp {X : Type} [TopologicalSpace X] {f : X → GL (Fin 2) ℂ} {g : X → Matrix (Fin 2) (Fin 2) ℂ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => normalizedHermitianFormAction (f x) (g x) := by
  unfold normalizedHermitianFormAction
  have hi : Continuous fun x => ((f x)⁻¹).val := Units.continuous_coe_inv.comp hf
  exact (Complex.continuous_ofReal.comp (continuous_norm.comp (Units.continuous_val.comp hf).matrix_det)).smul
    ((hi.matrix_conjTranspose.matrix_mul hg).matrix_mul hi)

theorem normalizedHermitianFormAction_unitary_one {k : GL (Fin 2) ℂ} (hk : k.val * k.valᴴ = 1) : normalizedHermitianFormAction k 1 = 1 := by
  have hi : (k⁻¹).val = k.valᴴ := left_inv_eq_right_inv k.inv_mul hk
  have h2 : ‖k.val.det‖ ^ 2 = 1 := by
    have h := congrArg Matrix.det hk
    rw [det_mul, det_conjTranspose, det_one] at h
    have e := Complex.mul_conj' k.val.det
    rw [show (starRingEnd ℂ) k.val.det = star k.val.det from rfl, h] at e
    exact_mod_cast e.symm
  have h1 : ‖k.val.det‖ = 1 := by nlinarith [norm_nonneg k.val.det]
  rw [normalizedHermitianFormAction, hi, h1, conjTranspose_conjTranspose, Matrix.mul_one, hk]
  simp

def hermitianFormValue (M : Matrix (Fin 2) (Fin 2) ℂ) (x : Fin 2 → ℂ) : ℝ := (star x ⬝ᵥ (M *ᵥ x)).re

theorem qv_mjP_mulVec (g : GL (Fin 2) ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ) (y : Fin 2 → ℂ) :
    hermitianFormValue (normalizedHermitianFormAction g Q) (g.val *ᵥ y) = ‖g.val.det‖ * hermitianFormValue Q y := by
  unfold hermitianFormValue normalizedHermitianFormAction
  rw [smul_mulVec, dotProduct_smul, quad_conj, smul_eq_mul, Complex.re_ofReal_mul]

theorem qv_smul_eq_norm_sq_mul (Q : Matrix (Fin 2) (Fin 2) ℂ) (a : ℂ) (x : Fin 2 → ℂ) : hermitianFormValue Q (a • x) = ‖a‖ ^ 2 * hermitianFormValue Q x := by
  unfold hermitianFormValue
  rw [mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    show star a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) by rw [mul_comm]; push_cast; exact Complex.mul_conj' a,
    Complex.re_ofReal_mul]

abbrev e0 : Fin 2 → ℂ := ![1, 0]

theorem qv_mjP_e0_of_fixed {g : GL (Fin 2) ℂ} (h1 : g.val *ᵥ e0 = e0) (h2 : ‖g.val.det‖ = 1) (Q : Matrix (Fin 2) (Fin 2) ℂ) :
    hermitianFormValue (normalizedHermitianFormAction g Q) e0 = hermitianFormValue Q e0 := by
  have := qv_mjP_mulVec g Q e0
  rwa [h1, h2, one_mul] at this

def dg (s : ℝ) : GL (Fin 2) ℂ := ⟨!![(Real.exp s : ℂ), 0; 0, 1], !![(Real.exp (-s) : ℂ), 0; 0, 1], by
  ext i j; fin_cases i <;> fin_cases j <;> simp [← Complex.exp_add], by
  ext i j; fin_cases i <;> fin_cases j <;> simp [← Complex.exp_add]⟩

theorem continuous_diagonalMatrix : Continuous dg := by
  refine Units.continuous_iff.2 ⟨continuous_matrix fun i j => ?_, continuous_matrix fun i j => ?_⟩ <;>
    fin_cases i <;> fin_cases j <;> simp [dg] <;> fun_prop

theorem qv_mjP_dg_e0 (s : ℝ) (Q : Matrix (Fin 2) (Fin 2) ℂ) : hermitianFormValue (normalizedHermitianFormAction (dg s) Q) e0 = Real.exp (-s) * hermitianFormValue Q e0 := by
  have e : e0 = (dg s).val *ᵥ (((Real.exp (-s) : ℝ) : ℂ) • e0) := by
    ext i; fin_cases i <;> simp [dg, mulVec, dotProduct, Fin.sum_univ_two, ← Complex.exp_add]
  have hd : ‖(dg s).val.det‖ = Real.exp s := by
    simp [dg, det_fin_two, Complex.norm_real, abs_of_pos (Real.exp_pos s)]
  conv_lhs => rw [e]
  rw [qv_mjP_mulVec, qv_smul_eq_norm_sq_mul, hd, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc, sq,
    ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2; ring
theorem exists_cholesky_factor_of_posDef {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.PosDef) (hd : A.det = 1) : ∃ h : GL (Fin 2) ℂ, normalizedHermitianFormAction h 1 = A := by
  set a := (A 0 0).re with ha
  have a0 : 0 < a := (Complex.pos_iff.1 (hA.diag_pos (i := 0))).1
  have hH : ∀ i j, star (A j i) = A i j := fun i j => by
    have := congrFun (congrFun hA.1 i) j
    rwa [conjTranspose_apply] at this
  have h00 : A 0 0 = (a : ℂ) := by
    have := hH 0 0
    exact (Complex.conj_eq_iff_re.1 this).symm
  set b := A 0 1 with hb
  have h10 : A 1 0 = star b := (hH 1 0).symm
  have h11 : A 1 1 = (1 + star b * b) / (a : ℂ) := by
    have ac : (a : ℂ) ≠ 0 := by exact_mod_cast a0.ne'
    rw [det_fin_two, h00, h10] at hd
    field_simp
    linear_combination hd
  set r := Real.sqrt a with hr
  have r0 : 0 < r := Real.sqrt_pos.2 a0
  have rc : (r : ℂ) ≠ 0 := by exact_mod_cast r0.ne'
  have rr : (r : ℂ) * r = a := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt a0.le]
  refine ⟨⟨!![1 / (r : ℂ), -b / r; 0, r], !![(r : ℂ), b / r; 0, 1 / r], ?_, ?_⟩, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
  · have hdet : ‖(!![1 / (r : ℂ), -b / r; 0, r]).det‖ = 1 := by
      rw [det_fin_two_of]; field_simp; simp [r0.ne']
    show ((‖(!![1 / (r : ℂ), -b / r; 0, r]).det‖ : ℝ) : ℂ) • (!![(r : ℂ), b / r; 0, 1 / r]ᴴ * 1 *
      !![(r : ℂ), b / r; 0, 1 / r]) = A
    rw [hdet]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h00, h10, h11]
    · exact rr
    · rw [← hb]; field_simp
    · field_simp
    · rw [← rr]; field_simp; ring
end HermitianFormAction
end ModularityOverCMFields
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields
namespace HermitianFormAction
open ArithmeticGroupCohomology ArithmeticGroupCohomology.HeightRationalInvariance ArithmeticGroupCohomology.LatticeHeightProductFormula

section fin
variable {E : Type} [Field E] [NumberField E]
theorem finiteAbs_eq_norm (u : Pl E) (x : Fv E u) : (absF u x : ℝ) = ‖x‖ := by
  rw [FinitePlace.norm_def]; rfl
theorem nrm_le_one {u : Pl E} {x : Fv E u} (h : Valued.v x ≤ 1) : ‖x‖ ≤ 1 := by
  rw [FinitePlace.norm_def]
  exact_mod_cast (WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal u)).2 h
theorem int_ev' (a : AutomorphicRepresentationsGL.FiniteAdeles₄ E) : ∀ᶠ u in Filter.cofinite, ‖AutomorphicRepresentationsGL.ev u a‖ ≤ 1 := by
  filter_upwards [a.2] with u hu
  exact nrm_le_one hu
theorem unit_ev' (a b : AutomorphicRepresentationsGL.FiniteAdeles₄ E) (hab : a * b = 1) : ∀ᶠ u in Filter.cofinite, ‖AutomorphicRepresentationsGL.ev u a‖ = 1 := by
  filter_upwards [int_ev' a, int_ev' b] with u h1 h2
  have e : ‖AutomorphicRepresentationsGL.ev u a‖ * ‖AutomorphicRepresentationsGL.ev u b‖ = 1 := by rw [← norm_mul, ← map_mul, hab, map_one, norm_one]
  nlinarith [norm_nonneg (AutomorphicRepresentationsGL.ev u a), norm_nonneg (AutomorphicRepresentationsGL.ev u b)]
theorem finite_mulSupport_finiteAbs_of_unit (a b : AutomorphicRepresentationsGL.FiniteAdeles₄ E) (hab : a * b = 1) :
    (Function.mulSupport fun u : Pl E => (absF u (AutomorphicRepresentationsGL.ev u a) : ℝ)).Finite := by
  refine Filter.eventually_cofinite.1 ?_
  filter_upwards [unit_ev' a b hab] with u hu
  rw [finiteAbs_eq_norm, hu]
theorem finprod_mul' (a a' b b' : AutomorphicRepresentationsGL.FiniteAdeles₄ E) (ha : a * a' = 1) (hb : b * b' = 1) :
    ∏ᶠ u : Pl E, (absF u (AutomorphicRepresentationsGL.ev u (a * b)) : ℝ) =
      (∏ᶠ u : Pl E, (absF u (AutomorphicRepresentationsGL.ev u a) : ℝ)) * ∏ᶠ u : Pl E, (absF u (AutomorphicRepresentationsGL.ev u b) : ℝ) := by
  rw [← finprod_mul_distrib (finite_mulSupport_finiteAbs_of_unit a a' ha) (finite_mulSupport_finiteAbs_of_unit b b' hb)]
  exact finprod_congr fun u => by rw [finiteAbs_eq_norm, finiteAbs_eq_norm, finiteAbs_eq_norm, map_mul, norm_mul]
end fin

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem mk_lift {A : Type} [CommRing A] (x : ProjGenLinGroup (Fin 2) A) : ProjGenLinGroup.mk (liftToGL x) = x :=
  Quotient.out_eq x
theorem pgl_smul_val_eq_hermitianFormAction (γ : PGq E) (Q : HyperbolicThreeSpaces E) (w : AutomorphicRepresentationsGL.CP E) : (γ • Q).1 w = normalizedHermitianFormAction (atC w (liftToGL γ)) (Q.1 w) := by
  conv_lhs => rw [← mk_lift γ]
  rfl
theorem det_at_complexPlace (w : AutomorphicRepresentationsGL.CP E) (g : GL (Fin 2) E) : (atC w g).val.det = AutomorphicRepresentationsGL.coE w g.val.det :=
  (RingHom.map_det (AutomorphicRepresentationsGL.coE w) g.val).symm
theorem archHeightPGL_smul' (γ : PGq E) (Q : HyperbolicThreeSpaces E) (v : Fin 2 → E) :
    archHeightPGL (γ • Q) ((liftToGL γ).val *ᵥ v) = (∏ w : AutomorphicRepresentationsGL.CP E, ‖AutomorphicRepresentationsGL.coE w (liftToGL γ).val.det‖) * archHeightPGL Q v := by
  unfold archHeightPGL
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  have e : (liftToGL γ).val.map (AutomorphicRepresentationsGL.coE w) = (atC w (liftToGL γ)).val := rfl
  rw [coE_mulVec, e, pgl_smul_val_eq_hermitianFormAction, normalizedHermitianFormAction, smul_mulVec, dotProduct_smul, quad_conj, smul_eq_mul,
    Complex.re_ofReal_mul, det_at_complexPlace]
theorem first_column_ne_zero {A : Type} [Field A] (M : GL (Fin 2) A) : (fun i => M.val i 0) ≠ 0 := by
  intro h
  have e : ((M⁻¹).val * M.val) 0 0 = 1 := by rw [Units.inv_mul, one_apply_eq]
  rw [mul_apply, Fin.sum_univ_two, congrFun h 0, congrFun h 1] at e
  simp at e
theorem lineVector_ne_zero (ℓ : ProjectiveLinePGL E) : projectiveLineVector ℓ ≠ 0 := first_column_ne_zero _
theorem borel00 {b₀ : GL (Fin 2) E} (h1 : b₀.val 1 0 = 0) : b₀.val 0 0 ≠ 0 := by
  intro h0
  have e : ((b₀⁻¹).val * b₀.val) 0 0 = 1 := by rw [Units.inv_mul, one_apply_eq]
  rw [mul_apply, Fin.sum_univ_two, h0, h1] at e
  simp at e
theorem lineVector_smul_eq (γ : PGq E) (ℓ : ProjectiveLinePGL E) :
    ∃ c : E, c ≠ 0 ∧ projectiveLineVector (γ • ℓ) = c • ((liftToGL γ).val *ᵥ projectiveLineVector ℓ) := by
  have h1 : (QuotientGroup.mk (γ * Quotient.out ℓ) : ProjectiveLinePGL E) = QuotientGroup.mk (Quotient.out (γ • ℓ)) := by
    have := MulAction.Quotient.smul_mk (H := borelP E) γ (Quotient.out ℓ)
    rw [QuotientGroup.out_eq', smul_eq_mul] at this
    rw [QuotientGroup.out_eq']
    exact this.symm
  obtain ⟨b₀, ⟨hb1, -⟩, hb⟩ := Subgroup.mem_map.1 (QuotientGroup.eq.1 h1)
  have ho : ProjGenLinGroup.mk (liftToGL γ * liftToGL (Quotient.out ℓ) * b₀) =
      ProjGenLinGroup.mk (liftToGL (Quotient.out (γ • ℓ))) := by
    rw [map_mul, map_mul, mk_lift, mk_lift, mk_lift, hb, mul_inv_cancel_left]
  obtain ⟨u, hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.1 ho
  refine ⟨b₀.val 0 0 * u, mul_ne_zero (borel00 hb1) u.ne_zero, ?_⟩
  funext i
  show (liftToGL (Quotient.out (γ • ℓ))).val i 0 = _
  rw [← hu]
  simp only [Units.val_mul, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, mul_diagonal, Pi.smul_apply,
    smul_eq_mul]
  rw [mul_apply, Fin.sum_univ_two, hb1, mul_zero, add_zero]
  rw [show ((liftToGL γ).val * (liftToGL (Quotient.out ℓ)).val) i 0 = ((liftToGL γ).val *ᵥ projectiveLineVector ℓ) i from rfl]
  ring
theorem liftToGL_rat' (γ : PGq E) (g : PGa E) : ∃ z : (AutomorphicRepresentationsGL.FiniteAdeles₄ E)ˣ, liftToGL (rationalToAdelicPGL E γ * g) =
    GeneralLinearGroup.scalar (Fin 2) z * (GeneralLinearGroup.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (liftToGL γ) * liftToGL g) := by
  have ho : ProjGenLinGroup.mk (GeneralLinearGroup.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (liftToGL γ) * liftToGL g) =
      ProjGenLinGroup.mk (liftToGL (rationalToAdelicPGL E γ * g)) := by
    rw [map_mul, mk_lift, mk_lift, ← ProjGenLinGroup.map_mk, mk_lift]; rfl
  obtain ⟨z, hz⟩ := ProjGenLinGroup.mk_eq_mk_iff.1 ho
  refine ⟨z, ?_⟩
  rw [← hz]
  refine Units.ext ?_
  simp only [Units.val_mul, GeneralLinearGroup.coe_scalar]
  exact (Matrix.scalar_commute (n := Fin 2) (z : AutomorphicRepresentationsGL.FiniteAdeles₄ E) (fun _ => Commute.all _ _) _).eq.symm
theorem det_rat' (γ : GL (Fin 2) E) (g : GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) :
    (GeneralLinearGroup.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) γ * g).val.det =
      algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) γ.val.det * g.val.det := by
  rw [Units.val_mul, det_mul]
  congr 1
  exact (RingHom.map_det _ _).symm
theorem mulVec_ne {A : Type} [Field A] (M : GL (Fin 2) A) {v : Fin 2 → A} (hv : v ≠ 0) : M.val *ᵥ v ≠ 0 := by
  intro h; apply hv
  rw [← one_mulVec v, ← Units.inv_mul M, ← mulVec_mulVec, h, mulVec_zero]
theorem sqrt_prod {x : E} (hx : x ≠ 0) :
    Real.sqrt (∏ᶠ u : Pl E, (absF u (AutomorphicRepresentationsGL.ev u (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x)) : ℝ)) * ∏ w : AutomorphicRepresentationsGL.CP E, ‖AutomorphicRepresentationsGL.coE w x‖ = 1 := by
  have h := prodF E x hx
  rw [Finset.prod_pow] at h
  have e : (∏ᶠ u : Pl E, (absF u (AutomorphicRepresentationsGL.ev u (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x)) : ℝ)) =
      ∏ᶠ u : Pl E, (absF u (algebraMap E (Fv E u) x) : ℝ) := rfl
  rw [e, ← Real.sqrt_sq (Finset.prod_nonneg fun w _ => norm_nonneg (AutomorphicRepresentationsGL.coE w x)), ← Real.sqrt_mul
    (finprod_nonneg fun u => NNReal.coe_nonneg _), h, Real.sqrt_one]
theorem htInv (h : HtP) (γ : PGq E) (ℓ : ProjectiveLinePGL E) (g : PGa E) (Q : HyperbolicThreeSpaces E) :
    htP (γ • ℓ) (rationalToAdelicPGL E γ * g) (γ • Q) = htP ℓ g Q := by
  obtain ⟨c, hc, hv⟩ := lineVector_smul_eq γ ℓ
  obtain ⟨z, hz⟩ := liftToGL_rat' γ g
  have hL : (liftToGL γ).val *ᵥ projectiveLineVector ℓ ≠ 0 := mulVec_ne _ (lineVector_ne_zero ℓ)
  have hd : (liftToGL γ).val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit _)).ne_zero
  unfold htP
  rw [hv, hz, (h E).2.1 _ _ _ c hc, mul_assoc, (h E).2.2.1 _ z _ hL, finiteLatticeHeight_rat, archHeightPGL_smul', det_rat',
    finprod_mul' _ (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) ((liftToGL γ).val.det)⁻¹) _ ((liftToGL g)⁻¹).val.det
      (by rw [← map_mul, mul_inv_cancel₀ hd, map_one]) (by rw [← det_mul, Units.mul_inv, det_one]),
    Real.sqrt_mul (finprod_nonneg fun u => NNReal.coe_nonneg _)]
  have := sqrt_prod hd
  calc _ = (Real.sqrt (∏ᶠ u : Pl E, (absF u (AutomorphicRepresentationsGL.ev u (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (liftToGL γ).val.det)) : ℝ)) *
      ∏ w : AutomorphicRepresentationsGL.CP E, ‖AutomorphicRepresentationsGL.coE w (liftToGL γ).val.det‖) * (archHeightPGL Q (projectiveLineVector ℓ) * finiteLatticeHeight (liftToGL g) (projectiveLineVector ℓ) *
        Real.sqrt (∏ᶠ u : Pl E, (absF u (AutomorphicRepresentationsGL.ev u (liftToGL g).val.det) : ℝ))) := by ring
    _ = _ := by rw [this, one_mul]
end HermitianFormAction
end ModularityOverCMFields
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv toV)
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields
namespace PGLTwoReductionCM
open ArithmeticGroupCohomology AutomorphicRepresentationsGL
theorem fin_reps {G : Type} [Group G] (H K : Subgroup G) (R : Set G) (hR : R.Finite)
    (h : ∀ g, ∃ r ∈ R, ∃ a ∈ H, ∃ k ∈ K, g = a * r * k) :
    Finite (DoubleCoset.Quotient (H : Set G) (K : Set G)) := by
  have := hR.to_subtype
  refine Finite.of_surjective (fun r : R => DoubleCoset.mk H K r.1) fun q => ?_
  obtain ⟨g, rfl⟩ := _root_.Quotient.exists_rep q
  obtain ⟨r, hr, a, ha, k, hk, e⟩ := h g
  exact ⟨⟨r, hr⟩, (CompatibilityTheory.DoubleCoset.eq H K r g).2 ⟨a, ha, k, hk, e⟩⟩
theorem reps {G L : Type} [Group G] [Group L] [TopologicalSpace L] [ContinuousMul L] (φ : G →* L) (K : Subgroup G)
    (W : Subgroup L) (hW : IsOpen (W : Set L)) (hWK : W.comap φ ≤ K) {C : Set L} (hC : IsCompact C) :
    ∃ R : Set G, R.Finite ∧ ∀ c, φ c ∈ C → ∃ r ∈ R, ∃ k ∈ K, c = r * k := by
  classical
  obtain ⟨T, -, hT⟩ := SymplecticTransfer.cover_cosets hW hC
  let r : L → G := fun t => if h : ∃ c, φ c ∈ C ∧ t⁻¹ * φ c ∈ W then h.choose else 1
  refine ⟨r '' T, T.finite_toSet.image r, fun c hc => ?_⟩
  obtain ⟨t, ht, hw⟩ := hT _ hc
  have ex : ∃ c, φ c ∈ C ∧ t⁻¹ * φ c ∈ W := ⟨c, hc, hw⟩
  have e : r t = ex.choose := dif_pos ex
  refine ⟨r t, ⟨t, ht, rfl⟩, (r t)⁻¹ * c, hWK ?_, by group⟩
  have := W.mul_mem (W.inv_mem ex.choose_spec.2) hw
  rw [e]
  show φ (ex.choose⁻¹ * c) ∈ W
  convert this using 1
  rw [map_mul, map_inv]; group
variable {E : Type} [Field E] [NumberField E]
def Bd (d : E) (x : FiniteAdeles₄ E) : Prop := algebraMap E (FiniteAdeles₄ E) d * x ∈ IntegralFiniteAdeles₃ E
theorem Bd.mul {d d' : E} {x y : FiniteAdeles₄ E} (h : Bd d x) (h' : Bd d' y) : Bd (d * d') (x * y) := by
  have := (IntegralFiniteAdeles₃ E).mul_mem h h'
  unfold Bd; rw [map_mul]; convert this using 1; ring
theorem Bd.add {d : E} {x y : FiniteAdeles₄ E} (h : Bd d x) (h' : Bd d y) : Bd d (x + y) := by
  have := (IntegralFiniteAdeles₃ E).add_mem h h'
  unfold Bd; rwa [mul_add]
theorem Bd.neg {d : E} {x : FiniteAdeles₄ E} (h : Bd d x) : Bd d (-x) := by
  have := (IntegralFiniteAdeles₃ E).neg_mem h
  unfold Bd; rwa [mul_neg]
theorem Bd_zero (d : E) : Bd d (0 : FiniteAdeles₄ E) := by unfold Bd; rw [mul_zero]; exact zero_mem _
theorem Bd_one {x : FiniteAdeles₄ E} (h : x ∈ IntegralFiniteAdeles₃ E) : Bd 1 x := by unfold Bd; rwa [map_one, one_mul]
theorem alg_O (z : 𝓞 E) : algebraMap E (FiniteAdeles₄ E) (z : E) ∈ IntegralFiniteAdeles₃ E := mem_integralFiniteAdeles.2 fun v => by
  have : ev v (algebraMap E (FiniteAdeles₄ E) (z : E)) = toV v (z : E) := rfl
  rw [this]
  exact SymplecticTransfer.norm_toCompletion_integer_le_one z
theorem Bd.scale {d : E} {x : FiniteAdeles₄ E} (z : 𝓞 E) (h : Bd d x) : Bd (z * d) x := by
  have := (IntegralFiniteAdeles₃ E).mul_mem (alg_O z) h
  unfold Bd; rw [map_mul, mul_assoc]; exact this
theorem Bd_sum {ι : Type} (s : Finset ι) {d : E} {f : ι → FiniteAdeles₄ E} (h : ∀ i ∈ s, Bd d (f i)) : Bd d (∑ i ∈ s, f i) := by
  unfold Bd; rw [Finset.mul_sum]; exact sum_mem h
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem boundedDenominator_matrix_mul {d d' : E} {M N : Matrix ι ι (FiniteAdeles₄ E)} (h : ∀ i j, Bd d (M i j)) (h' : ∀ i j, Bd d' (N i j)) (i j : ι) :
    Bd (d * d') ((M * N) i j) := by
  rw [mul_apply]; exact Bd_sum _ fun k _ => (h i k).mul (h' k j)
variable (E ι) in
def BoundedDenominatorMatrices (d : E) : Set (GL ι (FiniteAdeles₄ E)) := {g | (∀ i j, Bd d (g.val i j)) ∧ ∀ i j, Bd d ((g⁻¹).val i j)}
theorem mul_mem_CB_mul {d d' : E} {g h : GL ι (FiniteAdeles₄ E)} (hg : g ∈ BoundedDenominatorMatrices E ι d) (hh : h ∈ BoundedDenominatorMatrices E ι d') : g * h ∈ BoundedDenominatorMatrices E ι (d * d') :=
  ⟨fun i j => by rw [Units.val_mul]; exact boundedDenominator_matrix_mul hg.1 hh.1 i j, fun i j => by
    rw [_root_.mul_inv_rev, Units.val_mul, mul_comm d]; exact boundedDenominator_matrix_mul hh.2 hg.2 i j⟩
theorem inv_ent (v : Pl E) (g : GL ι (FiniteAdeles₄ E)) (i j : ι) : ((AutomorphicRepresentationsGL.Loc.cp v g)⁻¹).val i j = ev v ((g⁻¹).val i j) := by
  rw [← map_inv]; rfl
theorem mem_boundedDenominatorMatrices_one {k : GL ι (FiniteAdeles₄ E)} (h : k ∈ AutomorphicRepresentationsGL.Loc.Kf E ι) : k ∈ BoundedDenominatorMatrices E ι 1 := by
  have := fun v => SymplecticTransfer.mem_integralGLSubgroup.1 (AutomorphicRepresentationsGL.Loc.mem_Kf.1 h v)
  exact ⟨fun i j => Bd_one (mem_integralFiniteAdeles.2 fun v => (this v).1 i j), fun i j => Bd_one (mem_integralFiniteAdeles.2 fun v => by
    rw [← inv_ent]; exact (this v).2 i j)⟩
theorem isCompact_CB₂ {d : E} (hd : d ≠ 0) : IsCompact (BoundedDenominatorMatrices E ι d) := by
  have u : algebraMap E (FiniteAdeles₄ E) d⁻¹ * algebraMap E (FiniteAdeles₄ E) d = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hd, map_one]
  have eb : {x : FiniteAdeles₄ E | Bd d x} = (fun y => algebraMap E (FiniteAdeles₄ E) d⁻¹ * y) '' (IntegralFiniteAdeles₃ E : Set (FiniteAdeles₄ E)) := by
    refine Set.Subset.antisymm (fun x hx => ⟨algebraMap E (FiniteAdeles₄ E) d * x, hx, ?_⟩) ?_
    · show algebraMap E (FiniteAdeles₄ E) d⁻¹ * (algebraMap E (FiniteAdeles₄ E) d * x) = x
      rw [← mul_assoc, u, one_mul]
    · rintro _ ⟨y, hy, rfl⟩
      show algebraMap E (FiniteAdeles₄ E) d * (algebraMap E (FiniteAdeles₄ E) d⁻¹ * y) ∈ IntegralFiniteAdeles₃ E
      rwa [← mul_assoc, mul_comm (algebraMap E (FiniteAdeles₄ E) d), u, one_mul]
  have hb : IsCompact {x : FiniteAdeles₄ E | Bd d x} := by
    rw [eb]; exact (isCompact_integralFiniteAdeles₄ (K := E)).image (continuous_const_mul _)
  have h := isCompact_univ_pi fun _ : ι => isCompact_univ_pi fun _ : ι => hb
  have e : BoundedDenominatorMatrices E ι d = (fun g : GL ι (FiniteAdeles₄ E) => ((g.val, (g⁻¹).val) : Matrix ι ι (FiniteAdeles₄ E) × Matrix ι ι (FiniteAdeles₄ E))) ⁻¹'
      ((Set.univ.pi fun _ : ι => Set.univ.pi fun _ : ι => {x : FiniteAdeles₄ E | Bd d x}) ×ˢ
        (Set.univ.pi fun _ : ι => Set.univ.pi fun _ : ι => {x : FiniteAdeles₄ E | Bd d x})) :=
    Set.Subset.antisymm (fun g hg => ⟨fun i _ j _ => hg.1 i j, fun i _ j _ => hg.2 i j⟩)
      fun g hg => ⟨fun i j => hg.1 i trivial j trivial, fun i j => hg.2 i trivial j trivial⟩
  rw [e]
  exact (SymplecticTransfer.gl_closedEmb (ι := ι)).isCompact_preimage (h.prod h)
theorem Kf_open : IsOpen (AutomorphicRepresentationsGL.Loc.Kf E ι : Set (GL ι (FiniteAdeles₄ E))) := by
  have hv : ∀ i j, Continuous fun g : GL ι (FiniteAdeles₄ E) => g.val i j := fun i j =>
    Units.continuous_val.matrix_elem i j
  have hi : ∀ i j, Continuous fun g : GL ι (FiniteAdeles₄ E) => (g⁻¹).val i j := fun i j =>
    (Units.continuous_val.comp continuous_inv).matrix_elem i j
  have : (AutomorphicRepresentationsGL.Loc.Kf E ι : Set (GL ι (FiniteAdeles₄ E))) = ⋂ i, ⋂ j, ((fun g : GL ι (FiniteAdeles₄ E) => g.val i j) ⁻¹' (IntegralFiniteAdeles₃ E) ∩
      (fun g : GL ι (FiniteAdeles₄ E) => (g⁻¹).val i j) ⁻¹' (IntegralFiniteAdeles₃ E)) := by
    ext g
    simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage, SetLike.mem_coe, mem_integralFiniteAdeles, AutomorphicRepresentationsGL.Loc.mem_Kf, SymplecticTransfer.mem_integralGLSubgroup]
    constructor
    · intro h i j
      exact ⟨fun v => (h v).1 i j, fun v => by rw [← inv_ent]; exact (h v).2 i j⟩
    · intro h v
      exact ⟨fun i j => (h i j).1 v, fun i j => by rw [inv_ent]; exact (h i j).2 v⟩
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    (isOpen_integralFiniteAdeles₄.preimage (hv i j)).inter (isOpen_integralFiniteAdeles₄.preimage (hi i j))
theorem prodGL_open {J : ∀ w : Pl E, Subgroup (GL ι (Fv E w))} (hJ : IsLev J) :
    IsOpen (prodGL J : Set (GL ι (FiniteAdeles₄ E))) := by
  have : (prodGL J : Set (GL ι (FiniteAdeles₄ E))) = (AutomorphicRepresentationsGL.Loc.Kf E ι : Set (GL ι (FiniteAdeles₄ E))) ∩
      ⋂ w ∈ {w | J w ≠ SymplecticTransfer.IntegralGLSubgroup w ι}, (localComponentGL w) ⁻¹' (J w : Set _) := by
    ext g
    simp only [prodGL, SetLike.mem_coe, Subgroup.mem_iInf, Subgroup.mem_comap, Set.mem_inter_iff, Set.mem_iInter,
      AutomorphicRepresentationsGL.Loc.mem_Kf, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · exact fun h => ⟨fun v => (hJ.1 v).2 (h v), fun v _ => h v⟩
    · intro h v
      by_cases e : J v = SymplecticTransfer.IntegralGLSubgroup v ι
      · rw [e]; exact h.1 v
      · exact h.2 v e
  rw [this]
  exact Kf_open.inter (hJ.2.isOpen_biInter fun w _ => (hJ.1 w).1.preimage (AutomorphicRepresentationsGL.Loc.continuous_localComponent₂ w))
end PGLTwoReductionCM
end ModularityOverCMFields
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv toV)
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields
namespace PGLTwoReductionCM
open ArithmeticGroupCohomology AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ eV pF)
variable {E : Type} [Field E] [NumberField E]
theorem mem_Bd {x : FiniteAdeles₄ E} (z : 𝓞 E) (h : x ∈ IntegralFiniteAdeles₃ E) : Bd (z : E) x := (IntegralFiniteAdeles₃ E).mul_mem (alg_O z) h
theorem idele : ∃ j : 𝓞 E, j ≠ 0 ∧ ∀ p : (FiniteAdeles₄ E)ˣ, ∃ q : E, q ≠ 0 ∧ algebraMap E (FiniteAdeles₄ E) q * p.val ∈ IntegralFiniteAdeles₃ E ∧
    algebraMap E (FiniteAdeles₄ E) (j : E) * (algebraMap E (FiniteAdeles₄ E) q⁻¹ * (p⁻¹).val) ∈ IntegralFiniteAdeles₃ E := by
  obtain ⟨j, j0, h⟩ := LocalHarmonicAnalysis.Red.fin_part (F := E)
  refine ⟨j, j0, fun p => ?_⟩
  have ht0 : ∀ v, ev v p.val ≠ 0 := fun v => (p.isUnit.map (ev v)).ne_zero
  obtain ⟨q, q0, hq⟩ := h (fun v => ev v p.val) ht0
    (((ev_int p.val).and (ev_int (p⁻¹).val)).mono fun _ h => nrm_one h.1 h.2)
  have e : ∀ v (x : E), ev v (algebraMap E (FiniteAdeles₄ E) x) = toV v x := fun _ _ => rfl
  refine ⟨q, q0, mem_integralFiniteAdeles.2 fun v => ?_, mem_integralFiniteAdeles.2 fun v => ?_⟩
  · rw [map_mul, e]; exact (hq v).1
  · have hqv : toV v q ≠ 0 := by simpa using q0
    have hp : ev v (p⁻¹).val = (ev v p.val)⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← map_mul]; simp
    rw [map_mul, map_mul, e, e, hp, map_inv₀, ← mul_inv, norm_mul, norm_inv]
    have : 0 < ‖toV v q * ev v p.val‖ := norm_pos_iff.2 (mul_ne_zero hqv (ht0 v))
    rw [← div_eq_mul_inv, div_le_one this]
    exact (hq v).2
theorem exists_sub_mem_integral_adeles (x : FiniteAdeles₄ E) : ∃ ξ : E, x - algebraMap E (FiniteAdeles₄ E) ξ ∈ IntegralFiniteAdeles₃ E := by
  have ho : IsOpen {z : FiniteAdeles₄ E | x - z ∈ IntegralFiniteAdeles₃ E} := isOpen_integralFiniteAdeles₄.preimage (continuous_const.sub continuous_id)
  obtain ⟨ξ, hξ⟩ := (strongApproximation_finiteAdeles (K := E)).exists_mem_open ho ⟨x, by simp [zero_mem]⟩
  exact ⟨ξ, hξ⟩
theorem levi (j : 𝓞 E) (hj : ∀ p : (FiniteAdeles₄ E)ˣ, ∃ q : E, q ≠ 0 ∧ algebraMap E (FiniteAdeles₄ E) q * p.val ∈ IntegralFiniteAdeles₃ E ∧
    algebraMap E (FiniteAdeles₄ E) (j : E) * (algebraMap E (FiniteAdeles₄ E) q⁻¹ * (p⁻¹).val) ∈ IntegralFiniteAdeles₃ E)
    (a : GL (Fin 2) (FiniteAdeles₄ E)) (h10 : a.val 1 0 = 0) :
    ∃ γ : GL (Fin 2) E, γ.val 1 0 = 0 ∧ (γ⁻¹).val 1 0 = 0 ∧ rationalToAdelicGL₅ E 2 γ * a ∈ BoundedDenominatorMatrices E (Fin 2) (j : E) := by
  have e1 : a.val * (a⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have e2 : (a⁻¹).val * a.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have m00 : (a⁻¹).val 0 0 * a.val 0 0 = 1 := by
    have := congrFun (congrFun e2 0) 0
    simpa [mul_apply, Fin.sum_univ_two, h10] using this
  have m11 : a.val 1 1 * (a⁻¹).val 1 1 = 1 := by
    have := congrFun (congrFun e1 1) 1
    simpa [mul_apply, Fin.sum_univ_two, h10] using this
  let p : (FiniteAdeles₄ E)ˣ := ⟨a.val 0 0, (a⁻¹).val 0 0, by rw [mul_comm]; exact m00, m00⟩
  let r : (FiniteAdeles₄ E)ˣ := ⟨a.val 1 1, (a⁻¹).val 1 1, m11, by rw [mul_comm]; exact m11⟩
  obtain ⟨q0, n0, P1, P2⟩ := hj p
  obtain ⟨q1, n1, R1, R2⟩ := hj r
  set A := algebraMap E (FiniteAdeles₄ E) with hA
  obtain ⟨ξ, hξ⟩ := exists_sub_mem_integral_adeles (A q0 * a.val 0 1 * (A q1⁻¹ * (r⁻¹).val))
  set y := A q0 * a.val 0 1 * (A q1⁻¹ * (r⁻¹).val) - A ξ with hy
  set P := A q0 * p.val with hP
  set R := A q1 * r.val with hR
  set P' := A q0⁻¹ * (p⁻¹).val with hP'
  set R' := A q1⁻¹ * (r⁻¹).val with hR'
  have iq0 : A q0 * A q0⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ n0, map_one]
  have iq1 : A q1 * A q1⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ n1, map_one]
  have ip : p.val * (p⁻¹).val = 1 := p.mul_inv
  have ir : r.val * (r⁻¹).val = 1 := r.mul_inv
  have iP : P * P' = 1 := by
    calc P * P' = (A q0 * A q0⁻¹) * (p.val * (p⁻¹).val) := by rw [hP, hP']; ring
      _ = 1 := by rw [iq0, ip, one_mul]
  have iR : R * R' = 1 := by
    calc R * R' = (A q1 * A q1⁻¹) * (r.val * (r⁻¹).val) := by rw [hR, hR']; ring
      _ = 1 := by rw [iq1, ir, one_mul]
  let γ : GL (Fin 2) E := ⟨!![q0, -ξ * q1; 0, q1], !![q0⁻¹, ξ * q0⁻¹; 0, q1⁻¹], by
    ext i k; fin_cases i <;> fin_cases k <;> simp [mul_apply, Fin.sum_univ_two, n0, n1] <;> field_simp <;> ring, by
    ext i k; fin_cases i <;> fin_cases k <;> simp [mul_apply, Fin.sum_univ_two, n0, n1] <;> field_simp <;> ring⟩
  have g00 : γ.val 0 0 = q0 := rfl
  have g01 : γ.val 0 1 = -ξ * q1 := rfl
  have g10 : γ.val 1 0 = 0 := rfl
  have g11 : γ.val 1 1 = q1 := rfl
  have pv : p.val = a.val 0 0 := rfl
  have rv : r.val = a.val 1 1 := rfl
  have hc : (rationalToAdelicGL₅ E 2 γ * a).val = !![P, y * R; 0, R] := by
    have hval : (rationalToAdelicGL₅ E 2 γ * a).val = γ.val.map A * a.val := rfl
    have e01 : A q0 * a.val 0 1 - A ξ * (A q1 * r.val) = y * R := by
      have : y * R = A q0 * a.val 0 1 * (R' * R) - A ξ * R := by rw [hy]; ring
      rw [this, mul_comm R' R, iR, mul_one]
    rw [hval, ← Matrix.ext_iff]
    simp only [Fin.forall_fin_two, mul_apply, Fin.sum_univ_two, map_apply, g00, g01, g10, g11, h10, map_zero,
      zero_mul, mul_zero, add_zero, zero_add, map_mul, map_neg]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · show _ = P
      rw [hP, pv]
    · show _ = y * R
      rw [← e01, rv]; ring
    · rfl
    · show _ = R
      rw [hR, rv]
  have hi : ((rationalToAdelicGL₅ E 2 γ * a)⁻¹).val = !![P', -(P' * y); 0, R'] := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [hc, ← Matrix.ext_iff]
    simp [Fin.forall_fin_two, mul_apply, Fin.sum_univ_two, iP, iR]
    linear_combination (-y) * iP + y * iR
  refine ⟨γ, g10, rfl, fun i k => ?_, fun i k => ?_⟩
  · rw [hc]
    revert i k
    simp only [Fin.forall_fin_two]
    exact ⟨⟨mem_Bd j P1, mem_Bd j (mul_mem hξ R1)⟩, Bd_zero _, mem_Bd j R1⟩
  · rw [hi]
    revert i k
    simp only [Fin.forall_fin_two]
    have := Bd.mul (d := (j : E)) (d' := 1) P2 (Bd_one hξ)
    rw [mul_one] at this
    exact ⟨⟨P2, this.neg⟩, Bd_zero _, R2⟩
section lift
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def prM (x : Matrix ι ι (ArchimedeanCompletionProduct E)) (y : Matrix ι ι (FiniteAdeles₄ E)) : Matrix ι ι (AdeleRingProduct E) := of fun i j => (x i j, y i j)
theorem pairMatrix_mul (x x' : Matrix ι ι (ArchimedeanCompletionProduct E)) (y y' : Matrix ι ι (FiniteAdeles₄ E)) : prM x y * prM x' y' = prM (x * x') (y * y') := by
  ext1 i j
  refine Prod.ext ?_ ?_ <;> simp [prM, mul_apply, Prod.fst_sum, Prod.snd_sum]
theorem pairMatrix_one : prM (1 : Matrix ι ι (ArchimedeanCompletionProduct E)) (1 : Matrix ι ι (FiniteAdeles₄ E)) = 1 := by
  ext1 i j
  by_cases h : i = j <;> simp [prM, one_apply, h]
def finiteToAdelicGL (g : GL ι (FiniteAdeles₄ E)) : GL ι (AdeleRingProduct E) := ⟨prM 1 g.val, prM 1 (g⁻¹).val, by
  rw [pairMatrix_mul, ← Units.val_mul, mul_inv_cancel, mul_one, Units.val_one, pairMatrix_one], by
  rw [pairMatrix_mul, ← Units.val_mul, inv_mul_cancel, mul_one, Units.val_one, pairMatrix_one]⟩
theorem pF_lift_eq (g : GL ι (FiniteAdeles₄ E)) : pF (R := ArchimedeanCompletionProduct E) (B := FiniteAdeles₄ E) (finiteToAdelicGL g) = g := Units.ext (Matrix.ext fun _ _ => rfl)
theorem pF_mem_Kf {k : GL ι (AdeleRingProduct E)} (h : k ∈ AdelicMaximalCompact₂ E ι) : pF k ∈ AutomorphicRepresentationsGL.Loc.Kf E ι :=
  AutomorphicRepresentationsGL.Loc.mem_Kf.2 fun v => (LocalHarmonicAnalysis.FlathNumberField.mem_adelicMaximalCompact_iff.1 h).2 v
end lift
variable [IsCMField E]
theorem iwasawa_decomposition_glTwo (g : GL (Fin 2) (FiniteAdeles₄ E)) : ∃ b, ∃ k ∈ AutomorphicRepresentationsGL.Loc.Kf E (Fin 2), b.val 1 0 = 0 ∧ g = b * k := by
  have hw : Function.Injective fun i : Fin 2 => -(i.val : ℤ) := fun a b h => by
    have : (a.val : ℤ) = b.val := neg_injective h
    exact Fin.ext (by exact_mod_cast this)
  obtain ⟨b, k, hk, hb, h⟩ := UnitaryWhittaker.Red.iwasawa_decomposition_weight_order hw (finiteToAdelicGL g)
  refine ⟨pF b, pF k, pF_mem_Kf hk, ?_, ?_⟩
  · show (b.val 1 0).2 = 0
    rw [hb 1 0 (by simp)]; rfl
  · rw [← map_mul, ← h, pF_lift_eq]
theorem gl_red : ∃ d : E, d ≠ 0 ∧ ∀ g : GL (Fin 2) (FiniteAdeles₄ E), ∃ γ : GL (Fin 2) E, γ.val 1 0 = 0 ∧ (γ⁻¹).val 1 0 = 0 ∧
    rationalToAdelicGL₅ E 2 γ * g ∈ BoundedDenominatorMatrices E (Fin 2) d := by
  obtain ⟨j, j0, hj⟩ := idele (E := E)
  refine ⟨j * 1, by simpa using j0, fun g => ?_⟩
  obtain ⟨b, k, hk, hb, rfl⟩ := iwasawa_decomposition_glTwo g
  obtain ⟨γ, h1, h2, h3⟩ := levi j hj b hb
  exact ⟨γ, h1, h2, by rw [← mul_assoc]; exact mul_mem_CB_mul h3 (mem_boundedDenominatorMatrices_one hk)⟩
theorem range_eq {G H : Type} [Group G] [Group H] (f : G →* H) (P : Subgroup G) :
    (Set.range fun p : P => f p.1) = ((P.map f : Subgroup H) : Set H) := by
  ext x; simp
end PGLTwoReductionCM
end ModularityOverCMFields
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv toV)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
open ModularityOverCMFields.PGLTwoReductionCM in
theorem dCfinP : ArithmeticGroupCohomology.DoubleCosetFinitePGL := by
  intro E _ _ _ K hK P hP
  obtain ⟨-, J, hJ, hJK⟩ := hK
  obtain ⟨d, d0, hd⟩ := gl_red (E := E)
  obtain ⟨R, hR, hc⟩ := reps (MonoidHom.id _) (prodGL J) (prodGL J) (prodGL_open hJ) le_rfl (isCompact_CB₂ (ι := Fin 2) d0)
  rw [range_eq]
  refine fin_reps _ _ (ProjGenLinGroup.mk '' R) (hR.image _) fun g => ?_
  obtain ⟨g, rfl⟩ := ProjGenLinGroup.mk_surjective g
  obtain ⟨γ, h1, h2, h3⟩ := hd g
  obtain ⟨r, hr, k, hk, e⟩ := hc _ h3
  have hB : ProjGenLinGroup.mk γ⁻¹ ∈ P := by
    have : ProjGenLinGroup.mk γ⁻¹ ∈ borelP E := ⟨γ⁻¹, ⟨h2, by rw [inv_inv]; exact h1⟩, rfl⟩
    rcases hP with rfl | rfl
    · trivial
    · exact this
  refine ⟨ProjGenLinGroup.mk r, ⟨r, hr, rfl⟩, rationalToAdelicPGL E (ProjGenLinGroup.mk γ⁻¹), ⟨_, hB, rfl⟩,
    ProjGenLinGroup.mk k, hJK ⟨k, hk, rfl⟩, ?_⟩
  have e' : g = rationalToAdelicGL₅ E 2 γ⁻¹ * r * k := by
    rw [mul_assoc, ← show rationalToAdelicGL₅ E 2 γ * g = r * k from e, map_inv, inv_mul_cancel_left]
  rw [e', map_mul, map_mul]
  rfl
end ArithmeticGroupCohomology
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields
namespace HermitianFormAction
open ArithmeticGroupCohomology LocalHarmonicAnalysis.FlathNumberField

theorem gl_map_cont {A B : Type} [CommRing A] [CommRing B] [TopologicalSpace A] [TopologicalSpace B]
    {ι : Type} [Fintype ι] [DecidableEq ι] (f : A →+* B) (hf : Continuous f) :
    Continuous (GeneralLinearGroup.map f : GL ι A → GL ι B) :=
  Units.continuous_iff.2 ⟨Units.continuous_val.matrix_map hf, Units.continuous_coe_inv.matrix_map hf⟩

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem map_complexPlace_rational (χ : ArchimedeanCompletionProduct E →ₐ[ℝ] ℂ) (w : AutomorphicRepresentationsGL.CP E) (γ : GL (Fin 2) E) :
    GeneralLinearGroup.map (eC w) ((adK χ).rat γ) = atC w γ := Units.ext rfl

theorem finitePart_rational (χ : ArchimedeanCompletionProduct E →ₐ[ℝ] ℂ) (γ : GL (Fin 2) E) :
    pF (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) ((adK χ).rat γ) = rationalToAdelicGL₅ E 2 γ := Units.ext rfl

theorem map_eC_aT_eq_scalar_mul_dg (w : AutomorphicRepresentationsGL.CP E) (t : Fin 2 → ℝ) : GeneralLinearGroup.map (eC w) (aT t : GL (Fin 2) (AdeleRingProduct E)) =
    GeneralLinearGroup.scalar (Fin 2) (Units.mk0 ((Real.exp (t 1) : ℝ) : ℂ) (by exact_mod_cast (Real.exp_pos _).ne'))
      * dg (t 0 - t 1) := by
  refine Units.ext ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [LocalHarmonicAnalysis.FlathNumberField.aT, LocalHarmonicAnalysis.Red.dU, LocalHarmonicAnalysis.FlathNumberField.eU, LocalHarmonicAnalysis.FlathNumberField.eA, eC, dg, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    diagonal_apply, ← Complex.exp_add]

theorem finitePart_splitTorus (t : Fin 2 → ℝ) : pF (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) (aT t) = 1 := by
  refine Units.ext ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [LocalHarmonicAnalysis.FlathNumberField.aT, LocalHarmonicAnalysis.Red.dU, LocalHarmonicAnalysis.FlathNumberField.eU, LocalHarmonicAnalysis.FlathNumberField.eA, diagonal_apply]

theorem map_complexPlace_unitary_of_mem_maximalCompact {k : GL (Fin 2) (AdeleRingProduct E)} (hk : k ∈ AdelicMaximalCompact₂ E (Fin 2)) (w : AutomorphicRepresentationsGL.CP E) :
    (GeneralLinearGroup.map (eC w) k).val * (GeneralLinearGroup.map (eC w) k).valᴴ = 1 :=
  (mem_adelicMaximalCompact_iff.1 hk).1.2 w

def GG (h : AutomorphicRepresentationsGL.CP E → GL (Fin 2) ℂ) (g : GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : GL (Fin 2) (AdeleRingProduct E) := jG ((fun _ => 1, h), g)
theorem map_complexPlace_mk (h : AutomorphicRepresentationsGL.CP E → GL (Fin 2) ℂ) (g : GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (w : AutomorphicRepresentationsGL.CP E) :
    GeneralLinearGroup.map (eC w) (GG h g) = h w := rfl
theorem finitePart_mk (h : AutomorphicRepresentationsGL.CP E → GL (Fin 2) ℂ) (g : GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) :
    pF (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) (GG h g) = g := rfl

theorem nrm_le_one_iff {u : Pl E} {x : Fv E u} : ‖x‖ ≤ 1 ↔ Valued.v x ≤ 1 := by
  rw [FinitePlace.norm_def]
  exact_mod_cast (WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal u))

theorem det_le {u : Pl E} {g : Matrix (Fin 2) (Fin 2) (Fv E u)} (h : ∀ i j, ‖g i j‖ ≤ 1) : ‖g.det‖ ≤ 1 := by
  have hv : ∀ i j, Valued.v (g i j) ≤ 1 := fun i j => nrm_le_one_iff.1 (h i j)
  refine nrm_le_one_iff.2 ?_
  rw [det_fin_two]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_) <;> rw [map_mul] <;> exact mul_le_one' (hv _ _) (hv _ _)

theorem norm_det_eq_one_of_mem_integralGL₂ {u : Pl E} {k : GL (Fin 2) (Fv E u)} (hk : k ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin 2)) : ‖k.val.det‖ = 1 := by
  let S : Subgroup (GL (Fin 2) (Fv E u)) :=
    { carrier := {g | ‖g.val.det‖ = 1}
      one_mem' := by simp
      mul_mem' := fun {a b} (ha : _ = _) (hb : _ = _) => by
        show ‖(a * b).val.det‖ = 1
        rw [Units.val_mul, det_mul, norm_mul, ha, hb, one_mul]
      inv_mem' := fun {a} (ha : _ = _) => by
        show ‖(a⁻¹).val.det‖ = 1
        have e : (a⁻¹).val.det * a.val.det = 1 := by rw [← det_mul, Units.inv_mul, det_one]
        have := congrArg norm e
        rwa [norm_mul, ha, mul_one, norm_one] at this }
  refine (Subgroup.closure_le S).2 (fun g hg => ?_) hk
  obtain ⟨h1, h2⟩ := hg
  have a := det_le h1
  have b := det_le h2
  have e : (g⁻¹).val.det * g.val.det = 1 := by rw [← det_mul, Units.inv_mul, det_one]
  have := congrArg norm e
  rw [norm_mul, norm_one] at this
  show ‖g.val.det‖ = 1
  nlinarith [norm_nonneg g.val.det, norm_nonneg (g⁻¹).val.det]

theorem fin_det_one {k : GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)} (hk : k ∈ prodGL (fun u : Pl E => SymplecticTransfer.IntegralGLSubgroup u (Fin 2))) :
    ∏ᶠ u : Pl E, (absF u (AutomorphicRepresentationsGL.ev u k.val.det) : ℝ) = 1 := by
  refine (finprod_congr fun u => ?_).trans finprod_one
  have h := norm_det_eq_one_of_mem_integralGL₂ (Subgroup.mem_iInf.1 hk u)
  rw [finiteAbs_eq_norm, ← h]
  exact congrArg norm (RingHom.map_det (AutomorphicRepresentationsGL.ev u) k.val)
end HermitianFormAction
end ModularityOverCMFields
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open scoped ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields
namespace HermitianFormAction
open ArithmeticGroupCohomology LocalHarmonicAnalysis.FlathNumberField

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem smul_mk (γ : GL (Fin 2) E) (x : HyperbolicThreeSpaces E) (w : AutomorphicRepresentationsGL.CP E) :
    (ProjGenLinGroup.mk γ • x).1 w = normalizedHermitianFormAction (atC w γ) (x.1 w) := rfl

theorem archHeightPGL_e0 (Q : HyperbolicThreeSpaces E) : archHeightPGL Q (![1, 0] : Fin 2 → E) = ∏ w, hermitianFormValue (Q.1 w) e0 := by
  refine Finset.prod_congr rfl fun w _ => ?_
  have : (fun i => AutomorphicRepresentationsGL.coE w ((![1, 0] : Fin 2 → E) i)) = e0 := by
    funext i; fin_cases i <;> simp
  rw [this]; rfl

abbrev standardLine : ProjectiveLinePGL E := QuotientGroup.mk 1

theorem lineVector_standardLine : ∃ c : E, c ≠ 0 ∧ projectiveLineVector (standardLine (E := E)) = c • (![1, 0] : Fin 2 → E) := by
  have h1 : Quotient.out (standardLine (E := E)) ∈ borelP E := by
    have := QuotientGroup.out_eq' (standardLine (E := E))
    rw [QuotientGroup.eq] at this
    simpa using this
  obtain ⟨b₀, ⟨hb1, -⟩, hb⟩ := Subgroup.mem_map.1 h1
  have ho : ProjGenLinGroup.mk b₀ = ProjGenLinGroup.mk (liftToGL (Quotient.out (standardLine (E := E)))) := by
    rw [mk_lift, hb]
  obtain ⟨u, hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.1 ho
  refine ⟨b₀.val 0 0 * u, mul_ne_zero (borel00 hb1) u.ne_zero, ?_⟩
  funext i
  show (liftToGL (Quotient.out (standardLine (E := E)))).val i 0 = _
  rw [← hu]
  fin_cases i <;> simp [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, hb1]

theorem ht0 (h : HtP) (M : GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (Q : HyperbolicThreeSpaces E) : htP standardLine (ProjGenLinGroup.mk M) Q =
    archHeightPGL Q (![1, 0] : Fin 2 → E) * (finiteLatticeHeight M (![1, 0] : Fin 2 → E) *
      Real.sqrt (∏ᶠ u : Pl E, (absF u (AutomorphicRepresentationsGL.ev u M.val.det) : ℝ))) := by
  obtain ⟨c, hc, hv⟩ := lineVector_standardLine (E := E)
  obtain ⟨z, hz⟩ := ProjGenLinGroup.mk_eq_mk_iff.1 (mk_lift (ProjGenLinGroup.mk M)).symm
  have e : liftToGL (ProjGenLinGroup.mk M) = GeneralLinearGroup.scalar (Fin 2) z * M := by
    rw [← hz]
    refine Units.ext ?_
    simp only [Units.val_mul, GeneralLinearGroup.coe_scalar]
    exact (Matrix.scalar_commute (n := Fin 2) (z : AutomorphicRepresentationsGL.FiniteAdeles₄ E) (fun _ => Commute.all _ _) _).eq.symm
  have ne : (![1, 0] : Fin 2 → E) ≠ 0 := fun h0 => by simpa using congrFun h0 0
  unfold htP
  rw [hv, (h E).2.1 _ _ _ c hc, e, mul_assoc, (h E).2.2.1 M z _ ne]

def Phi (p : GL (Fin 2) (AdeleRingProduct E) × (Fin 2 → (AdeleRingProduct E)ˣ) × ℝ) : HyperbolicThreeSpaces E :=
  ⟨fun w => normalizedHermitianFormAction (GeneralLinearGroup.map (eC w) p.1) (normalizedHermitianFormAction (dg p.2.2)
    (normalizedHermitianFormAction (GeneralLinearGroup.map (eC w) (LocalHarmonicAnalysis.Red.dU p.2.1)) 1)), fun w => by
    have a := normalizedHermitianFormAction_posDef_det (GeneralLinearGroup.map (eC w) (LocalHarmonicAnalysis.Red.dU p.2.1)) Matrix.PosDef.one det_one
    have b := normalizedHermitianFormAction_posDef_det (dg p.2.2) a.1 a.2
    exact normalizedHermitianFormAction_posDef_det _ b.1 b.2⟩

theorem Phi_cont : Continuous (Phi (E := E)) := by
  refine continuous_induced_rng.2 (continuous_pi fun w => ?_)
  have hm : Continuous (GeneralLinearGroup.map (eC (K := E) w) : GL (Fin 2) (AdeleRingProduct E) → GL (Fin 2) ℂ) :=
    gl_map_cont _ (continuous_complexComponent w)
  have h0 : Continuous fun p : GL (Fin 2) (AdeleRingProduct E) × (Fin 2 → (AdeleRingProduct E)ˣ) × ℝ =>
      GeneralLinearGroup.map (eC w) (LocalHarmonicAnalysis.Red.dU p.2.1) :=
    hm.comp (LocalHarmonicAnalysis.Red.continuous_dU.comp (continuous_fst.comp continuous_snd))
  have h1 := continuous_normalizedHermitianFormAction_comp h0 (continuous_const (y := (1 : Matrix (Fin 2) (Fin 2) ℂ)))
  have h2 := continuous_normalizedHermitianFormAction_comp (continuous_diagonalMatrix.comp (continuous_snd.comp continuous_snd)) h1
  exact continuous_normalizedHermitianFormAction_comp (hm.comp continuous_fst) h2
end HermitianFormAction
end ModularityOverCMFields
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open scoped ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields
namespace HermitianFormAction
open ArithmeticGroupCohomology LocalHarmonicAnalysis.FlathNumberField

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem unitriangular_mulVec_eq_and_norm_det {u : GL (Fin 2) (AdeleRingProduct E)} (hu : LocalHarmonicAnalysis.Red.IsUpperUnitriangularGL u) (w : AutomorphicRepresentationsGL.CP E) :
    (GeneralLinearGroup.map (eC w) u).val *ᵥ e0 = e0 ∧ ‖(GeneralLinearGroup.map (eC w) u).val.det‖ = 1 := by
  have hv : ∀ i j, (GeneralLinearGroup.map (eC w) u).val i j = eC w (u.val i j) := fun _ _ => rfl
  have h00 := hu 0 0 le_rfl
  have h10 := hu 1 0 (by decide)
  have h11 := hu 1 1 le_rfl
  refine ⟨?_, ?_⟩
  · ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, hv, h00, h10]
  · rw [det_fin_two, hv, hv, hv, hv, h00, h10, h11]; simp

def Psi (d : Fin 2 → (AdeleRingProduct E)ˣ) : ℝ := ∏ w, hermitianFormValue (normalizedHermitianFormAction (GeneralLinearGroup.map (eC w) (LocalHarmonicAnalysis.Red.dU d)) 1) e0

theorem archHeightPGL_iwasawa_eq {u : GL (Fin 2) (AdeleRingProduct E)} (hu : LocalHarmonicAnalysis.Red.IsUpperUnitriangularGL u) (d : Fin 2 → (AdeleRingProduct E)ˣ) (s : ℝ) :
    archHeightPGL (Phi (u, d, s)) (![1, 0] : Fin 2 → E) = Real.exp (-s) ^ Fintype.card (AutomorphicRepresentationsGL.CP E) * Psi d := by
  rw [archHeightPGL_e0, Psi, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  obtain ⟨h1, h2⟩ := unitriangular_mulVec_eq_and_norm_det hu w
  show hermitianFormValue (normalizedHermitianFormAction _ (normalizedHermitianFormAction (dg s) _)) e0 = _
  rw [qv_mjP_e0_of_fixed h1 h2, qv_mjP_dg_e0]

theorem Psi_cont : Continuous (Psi (E := E)) := by
  refine continuous_finset_prod _ fun w _ => ?_
  have hm : Continuous (GeneralLinearGroup.map (eC (K := E) w) : GL (Fin 2) (AdeleRingProduct E) → GL (Fin 2) ℂ) :=
    gl_map_cont _ (continuous_complexComponent w)
  have h1 := continuous_normalizedHermitianFormAction_comp (hm.comp LocalHarmonicAnalysis.Red.continuous_dU) (continuous_const (y := (1 : Matrix (Fin 2) (Fin 2) ℂ)))
  unfold hermitianFormValue
  exact Complex.continuous_re.comp (continuous_const.dotProduct (h1.matrix_mulVec continuous_const))

theorem key (χ : ArchimedeanCompletionProduct E →ₐ[ℝ] ℂ) (x : HyperbolicThreeSpaces E) (hh : AutomorphicRepresentationsGL.CP E → GL (Fin 2) ℂ) (hx : ∀ w, x.1 w = normalizedHermitianFormAction (hh w) 1)
    (g : GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (γ : GL (Fin 2) E) (u : GL (Fin 2) (AdeleRingProduct E)) (t : Fin 2 → ℝ) (d : Fin 2 → (AdeleRingProduct E)ˣ)
    (k : GL (Fin 2) (AdeleRingProduct E)) (hk : k ∈ AdelicMaximalCompact₂ E (Fin 2))
    (e : (adK χ).rat γ * GG hh g = u * aT t * (LocalHarmonicAnalysis.Red.dU d * k)) :
    ProjGenLinGroup.mk γ • x = Phi (u, d, t 0 - t 1) := by
  refine Subtype.ext (funext fun w => ?_)
  show normalizedHermitianFormAction (atC w γ) (x.1 w) = normalizedHermitianFormAction (GeneralLinearGroup.map (eC w) u) (normalizedHermitianFormAction (dg (t 0 - t 1))
    (normalizedHermitianFormAction (GeneralLinearGroup.map (eC w) (LocalHarmonicAnalysis.Red.dU d)) 1))
  rw [hx w, ← normalizedHermitianFormAction_mul, ← map_complexPlace_rational χ w γ, ← map_complexPlace_mk hh g w, ← map_mul, e]
  simp only [map_mul, normalizedHermitianFormAction_mul]
  rw [map_eC_aT_eq_scalar_mul_dg, normalizedHermitianFormAction_mul, normalizedHermitianFormAction_scalar, normalizedHermitianFormAction_unitary_one (map_complexPlace_unitary_of_mem_maximalCompact hk w)]

theorem fin_two_zero_covBy_one : (0 : Fin 2) ⋖ 1 := ⟨by decide, fun c h1 h2 => by
  rw [Fin.lt_def] at h1 h2; simp at h1 h2; omega⟩
theorem continuous_finitePart₃ : Continuous (pF (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) (ι := Fin 2)) :=
  gl_map_cont (RingHom.snd (ArchimedeanCompletionProduct E) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) continuous_snd

theorem S_cpt {ω : Set (GL (Fin 2) (AdeleRingProduct E))} {Es : Set (Fin 2 → (AdeleRingProduct E)ˣ)} (hω : IsCompact ω) (hE : IsCompact Es) :
    IsCompact ((fun p : GL (Fin 2) (AdeleRingProduct E) × (Fin 2 → (AdeleRingProduct E)ˣ) × GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) =>
      pF p.1 * (pF (LocalHarmonicAnalysis.Red.dU p.2.1) * p.2.2)) '' (ω ×ˢ Es ×ˢ (AutomorphicRepresentationsGL.Loc.Kf E (Fin 2) : Set _))) := by
  refine (hω.prod (hE.prod AutomorphicRepresentationsGL.Loc.Kf_compact)).image ?_
  have h1 : Continuous fun p : GL (Fin 2) (AdeleRingProduct E) × (Fin 2 → (AdeleRingProduct E)ˣ) × GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) =>
      pF (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) p.1 := continuous_finitePart₃.comp continuous_fst
  have h2 : Continuous fun p : GL (Fin 2) (AdeleRingProduct E) × (Fin 2 → (AdeleRingProduct E)ˣ) × GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) =>
      pF (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) (LocalHarmonicAnalysis.Red.dU p.2.1) :=
    continuous_finitePart₃.comp (LocalHarmonicAnalysis.Red.continuous_dU.comp (continuous_fst.comp continuous_snd))
  have h3 : Continuous fun p : GL (Fin 2) (AdeleRingProduct E) × (Fin 2 → (AdeleRingProduct E)ˣ) × GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) => p.2.2 :=
    continuous_snd.comp continuous_snd
  exact h1.mul (h2.mul h3)

theorem s_le {ε s B Fm P F : ℝ} {N : ℕ} (hε : 0 < ε) (hN : 1 ≤ N) (hP : P ≤ B) (hB0 : 0 ≤ B) (hF0 : 0 ≤ F)
    (hF : F ≤ Fm) (h : ε ≤ Real.exp (-s) ^ N * P * F) : s ≤ max 0 (B * Fm / ε) := by
  rcases le_or_gt s 0 with hs | hs
  · exact hs.trans (le_max_left _ _)
  refine le_max_of_le_right ?_
  have X0 : 0 < Real.exp (-s) := Real.exp_pos _
  have X1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hXN : Real.exp (-s) ^ N ≤ Real.exp (-s) := pow_le_of_le_one X0.le X1 (by omega)
  have h' : ε ≤ Real.exp (-s) ^ N * (P * F) := by rw [← mul_assoc]; exact h
  have hPF : 0 ≤ P * F := by
    by_contra hc
    push_neg at hc
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (pow_pos X0 N).le hc.le]
  have h1 : ε ≤ Real.exp (-s) * (B * Fm) :=
    h'.trans (mul_le_mul hXN (mul_le_mul hP hF hF0 hB0) hPF X0.le)
  have h2 : Real.exp s * ε ≤ B * Fm := by
    have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos s).le
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
  have h3 := Real.add_one_le_exp s
  rw [le_div_iff₀ hε]
  nlinarith
end HermitianFormAction
end ModularityOverCMFields
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv toV)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
open ModularityOverCMFields.PGLTwoReductionCM in
theorem clsP : ArithmeticGroupCohomology.ReductionClassesPGL := by
  intro E _ _ _ K hK
  obtain ⟨-, J, hJ, hJK⟩ := hK
  obtain ⟨d, d0, hd⟩ := gl_red (E := E)
  obtain ⟨R, hR, hc⟩ := reps (MonoidHom.id _) (prodGL J) (prodGL J) (prodGL_open hJ) le_rfl
    (isCompact_CB₂ (ι := Fin 2) d0)
  classical
  refine ⟨(hR.image ProjGenLinGroup.mk).toFinset, fun g => ?_⟩
  obtain ⟨g, rfl⟩ := ProjGenLinGroup.mk_surjective g
  obtain ⟨γ, -, -, h3⟩ := hd g
  obtain ⟨r, hr, k, hk, e⟩ := hc _ h3
  refine ⟨ProjGenLinGroup.mk γ, ProjGenLinGroup.mk r, by simpa using ⟨r, hr, rfl⟩, ?_⟩
  have : rationalToAdelicPGL E (ProjGenLinGroup.mk γ) * ProjGenLinGroup.mk g = ProjGenLinGroup.mk (r * k) := by
    rw [← show rationalToAdelicGL₅ E 2 γ * g = r * k from e]; rfl
  rw [this, map_mul, inv_mul_cancel_left]
  exact hJK ⟨k, hk, rfl⟩

open ModularityOverCMFields.PGLTwoReductionCM ModularityOverCMFields.HermitianFormAction LocalHarmonicAnalysis.FlathNumberField in
theorem coreP (h : HtP) : ReductionCorePGL := by
  intro E _ _ _ K hK ε hε
  obtain ⟨-, J, hJ, hJK⟩ := hK
  obtain ⟨χ, hχ⟩ := exists_chi (K := E) (ι := Fin 2)
  let P : KD (adK χ) (Fin 2) := ⟨AdelicMaximalCompact₂ E _, isCompact_adelicMaximalCompact₂ χ, iwasawa_adelicGL, hχ⟩
  obtain ⟨ω, Es, c, hω, hE, hUT, hsieg⟩ := LocalHarmonicAnalysis.FlathNumberField.siegel P
  have hSc := S_cpt (E := E) hω hE
  obtain ⟨R, hR, hc⟩ := reps (MonoidHom.id _) (prodGL J) (prodGL J) (prodGL_open hJ) le_rfl hSc
  let F : GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) → ℝ := fun r => finiteLatticeHeight r (![1, 0] : Fin 2 → E) *
    Real.sqrt (∏ᶠ u : Pl E, (absF u (AutomorphicRepresentationsGL.ev u r.val.det) : ℝ))
  have hF0 : ∀ r, 0 ≤ F r := fun r =>
    mul_nonneg (finprod_nonneg fun _ => NNReal.coe_nonneg _) (Real.sqrt_nonneg _)
  classical
  obtain ⟨B, hB⟩ := hE.exists_bound_of_continuousOn Psi_cont.continuousOn
  refine ⟨Phi '' (ω ×ˢ Es ×ˢ Set.Icc (-c) (max 0 (B * (∑ r ∈ hR.toFinset, F r) / ε))),
    (hω.prod (hE.prod isCompact_Icc)).image Phi_cont, (hR.image ProjGenLinGroup.mk).toFinset, fun g x hx => ?_⟩
  choose hh hhx using fun w => exists_cholesky_factor_of_posDef (x.2 w).1 (x.2 w).2
  obtain ⟨γ, u, hu, t, d, hd, k, hk, ht, e⟩ := hsieg (GG hh (liftToGL g))
  have hγx := key χ x hh (fun w => (hhx w).symm) (liftToGL g) γ u t d k hk e
  have ef : rationalToAdelicGL₅ E 2 γ * liftToGL g = pF u * (pF (LocalHarmonicAnalysis.Red.dU d) * pF k) := by
    have := congrArg (pF (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E)) e
    rwa [map_mul, map_mul, map_mul, map_mul, finitePart_rational, finitePart_mk, finitePart_splitTorus, mul_one] at this
  obtain ⟨r, hr, k', hk', er⟩ := hc (rationalToAdelicGL₅ E 2 γ * liftToGL g) ⟨(u, d, pF k), ⟨hu, hd, pF_mem_Kf hk⟩, ef.symm⟩
  have hk'K : k' ∈ prodGL (fun u : Pl E => SymplecticTransfer.IntegralGLSubgroup u (Fin 2)) :=
    Subgroup.mem_iInf.2 fun w => (hJ.1 w).2 (Subgroup.mem_iInf.1 hk' w)
  have hPG : rationalToAdelicPGL E (ProjGenLinGroup.mk γ) * g = ProjGenLinGroup.mk (r * k') := by
    rw [← show rationalToAdelicGL₅ E 2 γ * liftToGL g = r * k' from er]
    conv_lhs => rw [← mk_lift g]
    rfl
  have hl := hx ((ProjGenLinGroup.mk γ)⁻¹ • standardLine)
  rw [← htInv h (ProjGenLinGroup.mk γ), smul_inv_smul, hPG, ht0 h, hγx, archHeightPGL_iwasawa_eq (hUT u hu)] at hl
  have hFr : finiteLatticeHeight (r * k') (![1, 0] : Fin 2 → E) * Real.sqrt (∏ᶠ u : Pl E, (absF u (AutomorphicRepresentationsGL.ev u (r * k').val.det) : ℝ))
      = F r := by
    rw [(h E).2.2.2.1 r k' _ hk'K, Units.val_mul, det_mul, finprod_mul' _ (r⁻¹).val.det _ (k'⁻¹).val.det
      (by rw [← det_mul, Units.mul_inv, det_one]) (by rw [← det_mul, Units.mul_inv, det_one]),
      fin_det_one hk'K, mul_one]
  rw [hFr] at hl
  have hN : 1 ≤ Fintype.card (AutomorphicRepresentationsGL.CP E) :=
    Fintype.card_pos_iff.2 ⟨⟨Classical.arbitrary _, NumberField.IsTotallyComplex.isComplex _⟩⟩
  have hPs : Psi d ≤ B := (Real.le_norm_self _).trans (hB d hd)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB d hd)
  have hs := s_le hε hN hPs hB0 (hF0 r)
    (Finset.single_le_sum (fun r _ => hF0 r) (hR.mem_toFinset.2 hr)) hl
  refine ⟨ProjGenLinGroup.mk γ, ⟨(u, d, t 0 - t 1), ⟨hu, hd, ht 0 1 fin_two_zero_covBy_one, hs⟩, hγx.symm⟩,
    ProjGenLinGroup.mk r, by simpa using ⟨r, hr, rfl⟩, ?_⟩
  rw [hPG, map_mul, inv_mul_cancel_left]
  exact hJK ⟨k', hk', rfl⟩
end ArithmeticGroupCohomology
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace UnipotentInvariantForms
section pig
variable {A : Type} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
theorem exists_nsmul_mem_of_isCompact₂ {Q : Set A} (hQ : IsCompact Q) (W : AddSubgroup A) (hW : IsOpen (W : Set A)) (x : A)
    (hx : ∀ k : ℕ, k • x ∈ Q) : ∃ m : ℕ, 0 < m ∧ m • x ∈ W := by
  obtain ⟨t, ht⟩ := hQ.elim_finite_subcover (fun c : A => (fun z => z - c) ⁻¹' (W : Set A))
    (fun c => hW.preimage (continuous_id.sub continuous_const))
    (fun z _ => Set.mem_iUnion.2 ⟨z, by simp [W.zero_mem]⟩)
  have h : ∀ k : ℕ, ∃ c : t, k • x - c.1 ∈ W := fun k => by
    obtain ⟨c, hc, h⟩ := Set.mem_iUnion₂.1 (ht (hx k))
    exact ⟨⟨c, hc⟩, h⟩
  choose f hf using h
  obtain ⟨a, b, hab, e⟩ := Finite.exists_ne_map_eq_of_infinite f
  have key : ∀ a b : ℕ, a < b → f a = f b → ∃ m : ℕ, 0 < m ∧ m • x ∈ W := fun a b hl e => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl.le
    refine ⟨d, by omega, ?_⟩
    have := W.sub_mem (hf (a + d)) (hf a)
    rw [e] at this
    have e2 : ((a + d) • x - (f (a + d)).1) - (a • x - (f (a + d)).1) = d • x := by rw [add_nsmul]; abel
    rwa [e2] at this
  rcases lt_or_gt_of_ne hab with h | h
  · exact key a b h e
  · exact key b a h e.symm
end pig
section un
variable {R R' : Type} [CommRing R] [CommRing R']
def un (a : R) : GL (Fin 2) R := ⟨!![1, a; 0, 1], !![1, -a; 0, 1], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩
theorem upperUnipotent_val₆ (a : R) : (un a).val = !![1, a; 0, 1] := rfl
theorem upperUnipotent_add₂ (a b : R) : un (a + b) = un a * un b := Units.ext (by
  simp [upperUnipotent_val₆, add_comm])
theorem upperUnipotent_zero₄ : un (0 : R) = 1 := Units.ext (by simp [upperUnipotent_val₆, Matrix.one_fin_two])
theorem upperUnipotent_neg₂ (a : R) : un (-a) = (un a)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← upperUnipotent_add₂, neg_add_cancel, upperUnipotent_zero₄])
theorem upperUnipotent_sub (a b : R) : un (a - b) = un a * (un b)⁻¹ := by rw [sub_eq_add_neg, upperUnipotent_add₂, upperUnipotent_neg₂]
theorem generalLinearGroup_map_un (f : R →+* R') (a : R) : Matrix.GeneralLinearGroup.map f (un a) = un (f a) := Units.ext (by
  ext i j; fin_cases i <;> fin_cases j <;> simp [upperUnipotent_val₆])
theorem un_nsmul_eq_pow (m : ℕ) (a : R) : un (m • a) = un a ^ m := by
  induction m with
  | zero => simp [upperUnipotent_zero₄]
  | succ m h => rw [add_nsmul, one_nsmul, upperUnipotent_add₂, h, pow_succ]
theorem continuous_upperUnipotent [TopologicalSpace R] [IsTopologicalRing R] : Continuous (un : R → GL (Fin 2) R) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [upperUnipotent_val₆] <;> first | exact continuous_const | exact continuous_id
  · show Continuous fun a : R => !![1, -a; 0, 1]
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp <;> first | exact continuous_const | exact continuous_neg
end un
section adele
variable {E : Type} [Field E] [NumberField E]
def UnipotentParameterSubgroup (V : Subgroup (GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) : AddSubgroup (AutomorphicRepresentationsGL.FiniteAdeles₄ E) where
  carrier := {a | un a ∈ V}
  zero_mem' := by simp [upperUnipotent_zero₄, V.one_mem]
  add_mem' ha hb := by simpa [upperUnipotent_add₂] using V.mul_mem ha hb
  neg_mem' ha := by simpa [upperUnipotent_neg₂] using V.inv_mem ha
theorem isOpen_Wg {V : Subgroup (GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))} (hV : IsOpen (V : Set (GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)))) :
    IsOpen (UnipotentParameterSubgroup V : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := hV.preimage continuous_upperUnipotent
theorem mult {V : Subgroup (GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))} (hV : IsOpen (V : Set (GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)))) (z : 𝓞 E) :
    ∃ m : ℕ, 0 < m ∧ un (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (z : E)) ^ m ∈ V := by
  obtain ⟨m, h, h'⟩ := exists_nsmul_mem_of_isCompact₂ (AutomorphicRepresentationsGL.isCompact_integralFiniteAdeles₄ (K := E)) (UnipotentParameterSubgroup V) (isOpen_Wg hV) (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (z : E))
    fun k => (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E).toAddSubgroup.nsmul_mem (ModularityOverCMFields.PGLTwoReductionCM.alg_O z) k
  have h2 : un (m • algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (z : E)) ∈ V := h'
  rw [un_nsmul_eq_pow] at h2
  exact ⟨m, h, h2⟩
theorem near {V : Subgroup (GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))} (hV : IsOpen (V : Set (GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)))) (a : AutomorphicRepresentationsGL.FiniteAdeles₄ E) :
    ∃ e : E, un (a - algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) e) ∈ V := by
  have ho : IsOpen ((fun b => a - b) ⁻¹' (UnipotentParameterSubgroup V : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) :=
    (isOpen_Wg hV).preimage (continuous_const.sub continuous_id)
  obtain ⟨e, he⟩ := AutomorphicRepresentationsGL.strongApproximation_finiteAdeles.exists_mem_open ho ⟨a, by simp [(UnipotentParameterSubgroup V).zero_mem]⟩
  exact ⟨e, he⟩
theorem prodGL_cpt {J : ∀ w : Pl E, Subgroup (GL (Fin 2) (Fv E w))} (hJ : ArithmeticGroupCohomology.IsLev J) :
    IsCompact (ArithmeticGroupCohomology.prodGL J : Set (GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) :=
  AutomorphicRepresentationsGL.Loc.Kf_compact.of_isClosed_subset ((ArithmeticGroupCohomology.prodGL J).isClosed_of_isOpen (ModularityOverCMFields.PGLTwoReductionCM.prodGL_open hJ)) fun g hg =>
    AutomorphicRepresentationsGL.Loc.mem_Kf.2 fun v => (hJ.1 v).2 (Subgroup.mem_iInf.1 hg v)
end adele
end UnipotentInvariantForms
end LocallySymmetricDeRham
end
end
