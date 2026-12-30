import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.Statements02
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.FixedUniformiser
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.QuotientIntegrals
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.IwasawaDecomposition
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.QuotientIntegral
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.ModuliOfLinearMaps
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.SphericalSums
import Gln.Functoriality.SmallRank.LFunctions.UnitarySections.Admissibility
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.SectionExtensionByZero
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
  {J : Subgroup (LocalOddUnitary n v)} {f : LocalEvenUnitary n v → FnL n v}
theorem extendByZero_eq_of_mem (hJ : ∀ x, emb x ∈ J → rt x f = f) {x : LocalEvenUnitary n v} {g : LocalOddUnitary n v} (hx : (emb x)⁻¹ * g ∈ J) :
    sectionExtendByZero J f g = f x := by
  have he : ∃ x : LocalEvenUnitary n v, (emb x)⁻¹ * g ∈ J := ⟨x, hx⟩
  rw [sectionExtendByZero, dif_pos he]
  set y := he.choose
  have hy : (emb y)⁻¹ * g ∈ J := he.choose_spec
  have : emb (y⁻¹ * x) ∈ J := by
    have := J.mul_mem hy (J.inv_mem hx)
    simpa [map_mul, map_inv, mul_assoc] using this
  have e := congrFun (hJ _ this) y
  simp only [rt, mul_inv_cancel_left] at e
  exact e.symm
theorem extendByZero_eq_zero {g : LocalOddUnitary n v} (h : ¬ ∃ x : LocalEvenUnitary n v, (emb x)⁻¹ * g ∈ J) : sectionExtendByZero J f g = 0 := by
  rw [sectionExtendByZero, dif_neg h]
theorem extendByZero_mul_right (hJ : ∀ x, emb x ∈ J → rt x f = f) (g : LocalOddUnitary n v) {j : LocalOddUnitary n v} (hj : j ∈ J) :
    sectionExtendByZero J f (g * j) = sectionExtendByZero J f g := by
  by_cases h : ∃ x : LocalEvenUnitary n v, (emb x)⁻¹ * g ∈ J
  · obtain ⟨x, hx⟩ := h
    rw [extendByZero_eq_of_mem hJ hx, extendByZero_eq_of_mem hJ (x := x) (by rw [← mul_assoc]; exact J.mul_mem hx hj)]
  · rw [extendByZero_eq_zero h, extendByZero_eq_zero fun ⟨x, hx⟩ => h ⟨x, by
      have := J.mul_mem hx (J.inv_mem hj); rwa [mul_assoc, mul_assoc, mul_inv_cancel, mul_one] at this⟩]
theorem extendByZero_smooth (hJo : IsOpen (J : Set (LocalOddUnitary n v))) (hJ : ∀ x, emb x ∈ J → rt x f = f) : FSmooth (sectionExtendByZero J f) :=
  smooth_iff_exists_open_subgroup.2 ⟨J, hJo, fun j hj => funext fun g => extendByZero_mul_right hJ g hj⟩
theorem mat_heisenbergElement_last_row (x : Fin n → SemilocalCompletion v) (i : Fin n) : mat (uX x) (.inr ()) (.inl (.inr i)) = x i := by
  simp [uX, mat_oddUnipotent]
theorem row_emb_mul (h : LocalEvenUnitary n v) (k : LocalOddUnitary n v) (c : OddUnitaryIndex n) : mat (emb h * k) (.inr ()) c = mat k (.inr ()) c := by
  simp [mat_mul, mat_emb, mul_apply, Fintype.sum_sum_type]
theorem supp_bd (hJK : J ≤ OddUnitaryIntegralPoints n v) (g : LocalOddUnitary n v) : ∃ R, ∀ x : Fin n → SemilocalCompletion v,
    (∃ h : LocalEvenUnitary n v, (emb h)⁻¹ * (uX x * g) ∈ J) → ‖x‖ ≤ R := by
  set B := ∑ a, ∑ b, ‖mat g⁻¹ a b‖
  have hB : ∀ a b, ‖mat g⁻¹ a b‖ ≤ B := fun a b =>
    (Finset.single_le_sum (f := fun b => ‖mat g⁻¹ a b‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, ‖mat g⁻¹ a b‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (Finset.mem_univ a))
  have B0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨B, fun x ⟨h, hk⟩ => ?_⟩
  set k := (emb h)⁻¹ * (uX x * g)
  have e : uX x = emb h * (k * g⁻¹) := by simp [k, mul_assoc]
  have kb := mem_oddUnitaryIntegralPoints_iff.1 (hJK hk)
  refine (pi_norm_le_iff_of_nonneg B0).2 fun i => ?_
  rw [← mat_heisenbergElement_last_row x i, e, row_emb_mul, mat_mul]
  simpa using norm_semilocal_matrix_mul_apply_le zero_le_one B0 kb hB (.inr ()) (.inl (.inr i))
end UnitaryLift.SectionExtensionByZero
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.SectionExtensionByZero
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
  {J : Subgroup (LocalOddUnitary n v)} {f : LocalEvenUnitary n v → FnL n v}
theorem a3 (hJo : IsOpen (J : Set (LocalOddUnitary n v))) (hJK : J ≤ OddUnitaryIntegralPoints n v) (hJ : ∀ x, emb x ∈ J → rt x f = f) (g : LocalOddUnitary n v) :
    IsLocallyConstant (fun x => sectionExtendByZero J f (uX x * g)) ∧ HasCompactSupport fun x => sectionExtendByZero J f (uX x * g) := by
  refine ⟨(extendByZero_smooth hJo hJ).isLocallyConstant.comp_continuous (continuous_radicalSection.mul continuous_const), ?_⟩
  obtain ⟨R, hR⟩ := supp_bd hJK g
  refine HasCompactSupport.intro (isCompact_semilocal_vector_closedBall R) fun x hx => extendByZero_eq_zero fun h => hx (hR x h)
theorem a4 (hJ : ∀ x, emb x ∈ J → rt x f = f) {j : LocalOddUnitary n v} (hj : j ∈ J) :
    rt j (sectionWhittakerIntegral ψ (sectionExtendByZero J f)) = sectionWhittakerIntegral ψ (sectionExtendByZero J f) := by
  funext g
  simp only [rt, sectionWhittakerIntegral, ← mul_assoc, extendByZero_mul_right hJ _ hj]
theorem extendByZero_siegelParabolic_mul {P : Submodule ℂ (FnL n v)} {s : ℂ} (hf : IsSec P s f) (hJ : ∀ x, emb x ∈ J → rt x f = f)
    (a : LocalSiegelLevi n v) (b : Skew n (SemilocalCompletion v)) (g : LocalOddUnitary n v) :
    sectionExtendByZero J f (emb (mH a * nH b) * g) = ((abA a : ℂ) ^ (s + n / 2)) • rt a (sectionExtendByZero J f g) := by
  by_cases h : ∃ x : LocalEvenUnitary n v, (emb x)⁻¹ * g ∈ J
  · obtain ⟨x, hx⟩ := h
    rw [extendByZero_eq_of_mem hJ hx, extendByZero_eq_of_mem hJ (x := mH a * nH b * x) (by simpa [map_mul, mul_assoc] using hx), hf.2.1]
  · have h' : ¬ ∃ x : LocalEvenUnitary n v, (emb x)⁻¹ * (emb (mH a * nH b) * g) ∈ J := fun ⟨y, hy⟩ =>
      h ⟨(mH a * nH b)⁻¹ * y, by simpa [map_mul, map_inv, mul_assoc] using hy⟩
    rw [extendByZero_eq_zero h, extendByZero_eq_zero h']
    funext c; simp [rt]
theorem extendByZero_isWhittaker {P : Submodule ℂ (FnL n v)} {s : ℂ} (hf : IsSec P s f) (hP : ∀ W ∈ P, WhL ψ W)
    (hJ : ∀ x, emb x ∈ J → rt x f = f) (g : LocalOddUnitary n v) : WhL ψ (sectionExtendByZero J f g) := by
  by_cases h : ∃ x : LocalEvenUnitary n v, (emb x)⁻¹ * g ∈ J
  · obtain ⟨x, hx⟩ := h
    rw [extendByZero_eq_of_mem hJ hx]; exact hP _ (hf.1 x)
  · rw [extendByZero_eq_zero h]; intro u _ a; simp
theorem extendByZero_unipotent_mul_apply_one {P : Submodule ℂ (FnL n v)} {s : ℂ} (hf : IsSec P s f) (hP : ∀ W ∈ P, WhL ψ W)
    (hJ : ∀ x, emb x ∈ J → rt x f = f) {u : LocalSiegelLevi n v} (hu : UniT u) (b : Skew n (SemilocalCompletion v)) (g : LocalOddUnitary n v) :
    sectionExtendByZero J f (emb (mH u * nH b) * g) 1 = semilocalAddChar₂ ψ (supA u.val) * sectionExtendByZero J f g 1 := by
  rw [extendByZero_siegelParabolic_mul hf hJ, absDet_eq_one_of_unitriangular hu]
  simp only [Pi.smul_apply, rt, one_mul, Complex.ofReal_one, Complex.one_cpow, smul_eq_mul]
  have := extendByZero_isWhittaker hf hP hJ g u hu 1
  rwa [mul_one] at this
end UnitaryLift.SectionExtensionByZero
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory MeasureTheory.Measure Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.SectionExtensionByZero
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
theorem vectorVolume_vecMul_unitBall_eq_inv_absDet (a : LocalSiegelLevi n v) : semilocalVectorHaarMeasure n v {x | ‖x ᵥ* a.val‖ ≤ 1} = ENNReal.ofReal (abA a)⁻¹ := by
  let e : (∀ w : Ov v, Fin n → Fv E w.1) → Fin n → SemilocalCompletion v := fun y i => mkA fun w => y w i
  have m : Measurable e := Continuous.measurable (continuous_pi fun i => continuous_semilocalCompletion_of_eval fun w => by
    simp only [e, semilocalEval_mk]; fun_prop)
  have k : ∀ a : LocalSiegelLevi n v, Measure.pi (fun w : Ov v => integralVectorHaar n w.1) (e ⁻¹' {x | ‖x ᵥ* a.val‖ ≤ 1}) =
      ENNReal.ofReal (abA a)⁻¹ := fun a => by
    rw [show e ⁻¹' {x | ‖x ᵥ* a.val‖ ≤ 1} = Set.univ.pi fun w => (· ᵥ* (gw w a).val) ⁻¹' {x | ‖x‖ ≤ 1} from
      Set.ext fun x => by
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi, pi_norm_le_iff_of_nonneg zero_le_one,
          semilocalCompletion_norm_le_iff, vecMul, dotProduct, _root_.map_sum, map_mul, e, semilocalEval_mk, placeComponent_val_apply]
        exact forall_comm, Measure.pi_pi, absDet_eq_prod_norm_det, ← Finset.prod_inv_distrib,
      ENNReal.ofReal_prod_of_nonneg fun _ _ => by positivity]
    refine Finset.prod_congr rfl fun w _ => ?_
    show integralVectorHaar n w.1 ((vecMulH (gw w a)) ⁻¹' _) = _
    rw [← map_apply (vecMulH (gw w a)).continuous.measurable (meas_ball 1)]
    erw [vec_map_vecMul]; simp [vectorVolume_unitBall]
  have hS : MeasurableSet {x : Fin n → SemilocalCompletion v | ‖x ᵥ* a.val‖ ≤ 1} :=
    (meas_ball 1).preimage (continuous_id.matrix_vecMul continuous_const).measurable
  rw [addHaar_chart (Measure.pi fun w : Ov v => integralVectorHaar n w.1) m (fun a => map_of_mp m (measurePreserving_add_left _
    fun w i => evO w (a i)) fun x => funext fun i => localAlgebra_ext fun w => by simp [e]) (semilocalVectorHaarMeasure n v) (isCompact_semilocal_vector_closedBall 1)
    (isOpen_semilocal_vector_closedBall one_pos) (by simpa using k 1) vectorVolume_unitBall_eq_one, map_apply m hS, k]
def vecMulA (a : LocalSiegelLevi n v) : (Fin n → SemilocalCompletion v) ≃ₜ (Fin n → SemilocalCompletion v) where
  toFun x := x ᵥ* a.val
  invFun x := x ᵥ* (a⁻¹).val
  left_inv x := by simp
  right_inv x := by simp
  continuous_toFun := continuous_id.matrix_vecMul continuous_const
  continuous_invFun := continuous_id.matrix_vecMul continuous_const
theorem vectorVolume_map_vecMul (a : LocalSiegelLevi n v) : (semilocalVectorHaarMeasure n v).map (vecMulA a) = ENNReal.ofReal (abA a)⁻¹ • semilocalVectorHaarMeasure n v := by
  let e : (Fin n → SemilocalCompletion v) ≃+ (Fin n → SemilocalCompletion v) :=
    { toFun := fun x => x ᵥ* a.val, invFun := fun x => x ᵥ* (a⁻¹).val, left_inv := fun x => by simp,
      right_inv := fun x => by simp, map_add' := fun x y => add_vecMul a.val x y }
  have := map_eq_of_set (semilocalVectorHaarMeasure n v) e (continuous_id.matrix_vecMul continuous_const)
    (continuous_id.matrix_vecMul continuous_const) (meas_ball 1) (by rw [vectorVolume_unitBall_eq_one]; simp) (by rw [vectorVolume_unitBall_eq_one]; simp)
    (c := ENNReal.ofReal (abA a)⁻¹) (by rw [vectorVolume_unitBall_eq_one, mul_one]; exact vectorVolume_vecMul_unitBall_eq_inv_absDet a)
  exact this
theorem integral_vecMul (a : LocalSiegelLevi n v) (F : (Fin n → SemilocalCompletion v) → ℂ) :
    ∫ x, F (x ᵥ* a.val) ∂semilocalVectorHaarMeasure n v = ((abA a)⁻¹ : ℝ) * ∫ x, F x ∂semilocalVectorHaarMeasure n v :=
  integral_of_map (vecMulA a) (inv_nonneg.2 (absDet_pos₃ a).le) (vectorVolume_map_vecMul a) F
theorem integral_add (y : Fin n → SemilocalCompletion v) (F : (Fin n → SemilocalCompletion v) → ℂ) :
    ∫ x, F (x + y) ∂semilocalVectorHaarMeasure n v = ∫ x, F x ∂semilocalVectorHaarMeasure n v := integral_add_right_eq_self F y
end UnitaryLift.SectionExtensionByZero
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.SectionExtensionByZero
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
  {J : Subgroup (LocalOddUnitary n v)} {f : LocalEvenUnitary n v → FnL n v}
theorem psi_arg (z : Fin n → SemilocalCompletion v) : (semilocalAddChar₂ ψ (whittakerArgument (uX z)))⁻¹ = semilocalAddChar₂ ψ (eA n _ ⬝ᵥ star z) := by
  rw [whittakerArg_radicalSection, semilocalAddChar_neg, inv_inv]
theorem dotProduct_star_vecMul_conjTranspose (z : Fin n → SemilocalCompletion v) (a : LocalSiegelLevi n v) : eA n _ ⬝ᵥ star (z ᵥ* a.valᴴ) = (eA n _ ᵥ* a.val) ⬝ᵥ star z := by
  rw [star_vecMul, conjTranspose_conjTranspose, dotProduct_mulVec]
theorem vecMul_invConjTranspose_vecMul (z : Fin n → SemilocalCompletion v) (a : LocalSiegelLevi n v) : (z ᵥ* (invConjTranspose a).val) ᵥ* a.valᴴ = z := by
  rw [invConjTranspose_val, vecMul_vecMul, ← conjTranspose_mul, Units.mul_inv, conjTranspose_one, vecMul_one]
theorem uX_mul_mG (z : Fin n → SemilocalCompletion v) (a : LocalSiegelLevi n v) : uX z * mG a = mG a * uX (z ᵥ* (invConjTranspose a).val) := by
  rw [oddLevi_mul_vectorUnipotent, vecMul_invConjTranspose_vecMul]
theorem uX_mul_emb_nH_comm (w : Fin n → SemilocalCompletion v) (c : Skew n (SemilocalCompletion v)) : uX w * emb (nH c) = emb (nH c) * uX w :=
  (emb_evenUnipotent_comm_oddUnipotent _ _ _ c).symm
theorem a6 {P : Submodule ℂ (FnL n v)} {s : ℂ} (hf : IsSec P s f) (hJ : ∀ x, emb x ∈ J → rt x f = f)
    (a : LocalSiegelLevi n v) (g : LocalOddUnitary n v) : sectionWhittakerIntegral ψ (sectionExtendByZero J f) (mG a * g) = (abA a : ℂ) ^ (s + 1 + n / 2) *
      ∫ x, sectionExtendByZero J f (uX x * g) a * semilocalAddChar₂ ψ ((eA n _ ᵥ* a.val) ⬝ᵥ star x) ∂semilocalVectorHaarMeasure n v := by
  set c : ℂ := (abA a : ℂ) ^ (s + n / 2)
  set G : (Fin n → SemilocalCompletion v) → ℂ := fun x => c * (sectionExtendByZero J f (uX x * g) a * semilocalAddChar₂ ψ ((eA n _ ᵥ* a.val) ⬝ᵥ star x))
  have e : ∀ z, sectionExtendByZero J f (uX z * (mG a * g)) 1 * (semilocalAddChar₂ ψ (whittakerArgument (uX z)))⁻¹ = G (z ᵥ* (invConjTranspose a).val) := fun z => by
    have h1 : uX z * (mG a * g) = emb (mH a * nH 0) * (uX (z ᵥ* (invConjTranspose a).val) * g) := by
      rw [siegelUnipotent_zero₄, mul_one, ← mul_assoc, uX_mul_mG, mul_assoc]
    rw [h1, extendByZero_siegelParabolic_mul hf hJ, psi_arg]
    simp only [G, Pi.smul_apply, rt, one_mul, smul_eq_mul, c]
    rw [← dotProduct_star_vecMul_conjTranspose, vecMul_invConjTranspose_vecMul]
    ring
  have h0 : (abA a : ℂ) ≠ 0 := by exact_mod_cast (absDet_pos₃ a).ne'
  simp only [sectionWhittakerIntegral, e]
  rw [integral_vecMul, absDet_invConjTranspose, inv_inv]
  simp only [G, integral_const_mul]
  rw [show s + 1 + n / 2 = (s + n / 2) + 1 by ring, Complex.cpow_add _ _ h0, Complex.cpow_one]
  ring
end UnitaryLift.SectionExtensionByZero
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.SectionExtensionByZero
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
  {J : Subgroup (LocalOddUnitary n v)} {f : LocalEvenUnitary n v → FnL n v}
theorem a5 {P : Submodule ℂ (FnL n v)} {s : ℂ} (hf : IsSec P s f) (hP : ∀ W ∈ P, WhL ψ W)
    (hJ : ∀ x, emb x ∈ J → rt x f = f) (x : LocalOddUnitary n v) (hx : x ∈ OddUnitaryBorelRadical n (SemilocalCompletion v)) (g : LocalOddUnitary n v) :
    sectionWhittakerIntegral ψ (sectionExtendByZero J f) (x * g) = semilocalAddChar₂ ψ (whittakerArgument x) * sectionWhittakerIntegral ψ (sectionExtendByZero J f) g := by
  obtain ⟨u, y, b, h, hu, rfl⟩ := mem_oddUnitaryBorelRadical_iff_levi_mul.1 hx
  obtain ⟨c, -, e⟩ := exists_oddUnipotent_eq_vectorUnipotent_mul y b h
  set N := invConjTranspose u
  set G : (Fin n → SemilocalCompletion v) → ℂ := fun w =>
    semilocalAddChar₂ ψ (supA u.val) * (sectionExtendByZero J f (uX (w + y) * g) 1 * semilocalAddChar₂ ψ (eA n _ ⬝ᵥ star w))
  have e1 : ∀ z, sectionExtendByZero J f (uX z * (mG u * uG y b h * g)) 1 * (semilocalAddChar₂ ψ (whittakerArgument (uX z)))⁻¹ = G (z ᵥ* N.val) := by
    intro z
    obtain ⟨c', hc'⟩ := radicalSection_mul (z ᵥ* N.val) y
    have h1 : uX z * (mG u * uG y b h * g) = emb (mH u * nH (c' + c)) * (uX (z ᵥ* N.val + y) * g) := by
      have hc1 := uX_mul_emb_nH_comm (z ᵥ* N.val + y) c'
      have hc2 := uX_mul_emb_nH_comm (z ᵥ* N.val + y) c
      rw [e, ← mul_assoc, ← mul_assoc, ← mul_assoc, uX_mul_mG, mul_assoc (mG u), hc', map_mul, nH_add, map_mul]
      simp only [mul_assoc]
      rw [← mul_assoc (uX _) (emb (nH c')), hc1, mul_assoc, ← mul_assoc (uX _) (emb (nH c)), hc2, mul_assoc]
    rw [h1, extendByZero_unipotent_mul_apply_one hf hP hJ hu, psi_arg]
    simp only [G]
    have e2 : eA n (SemilocalCompletion v) ⬝ᵥ star (z ᵥ* N.val) = eA n (SemilocalCompletion v) ⬝ᵥ star z := by
      rw [invConjTranspose_val, star_vecMul, conjTranspose_conjTranspose, dotProduct_mulVec, lastBasisVector_vecMul hu.inv]
    rw [e2, mul_assoc]
  have e3 : ∀ w, G (w - y) = semilocalAddChar₂ ψ (whittakerArgument (mG u * uG y b h)) *
      (sectionExtendByZero J f (uX w * g) 1 * (semilocalAddChar₂ ψ (whittakerArgument (uX w)))⁻¹) := fun w => by
    simp only [G, sub_add_cancel]
    rw [whittakerArg_unitriangular_mul_oddUnipotent hu, psi_arg, star_sub, dotProduct_sub]
    simp only [sub_eq_add_neg, semilocalAddChar_add₂, semilocalAddChar_neg]
    ring
  simp only [sectionWhittakerIntegral, e1]
  rw [integral_vecMul, absDet_invConjTranspose, absDet_eq_one_of_unitriangular hu, inv_one, inv_one, Complex.ofReal_one, one_mul,
    ← integral_add (-y) G]
  simp only [← sub_eq_add_neg, e3, integral_const_mul]
end UnitaryLift.SectionExtensionByZero
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer SectionExtensionByZero
theorem tExt_of (hA : ExtensionZetaIntegralIdentity) (hB : ExtensionL1Bounds) : ExtensionByZeroAll := by
  intro E _ _ _ n v ψ hn hok J hJo hJK
  obtain ⟨cJ, c0, c1, hA7⟩ := hA E n v ψ hn hok J hJo hJK
  refine ⟨cJ, c0, c1, fun P s f hf hP hJ => ⟨fun x j hj => extendByZero_eq_of_mem hJ (by simpa using hj),
    fun g h => extendByZero_eq_zero h, a3 hJo hJK hJ, fun j hj => a4 hJ hj, fun x hx g => a5 hf hP hJ x hx g,
    fun a g => a6 hf hJ a g, hA7 P s f hf hP hJ⟩, hB E n v ψ hn hok J hJo hJK⟩
end UnitaryLift
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory MeasureTheory.Measure Filter Topology
open scoped NNReal ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
section alg
variable {A : Type} [CommRing A] [StarRing A] {n : ℕ} {θ : A} (hθ : θ + star θ = 1)
def uT (x : Fin n → A) : GG n A := uG x (-(θ • vecMulVec (star x) x)) (by
  ext i j
  simp only [Matrix.add_apply, conjTranspose_apply, Matrix.neg_apply, vecMulVec_apply, Pi.star_apply,
    Matrix.smul_apply, smul_eq_mul, star_neg, star_mul', star_star]
  linear_combination (-(star (x i) * x j)) * hθ)
theorem mul_emb_mem_oddUnitaryParabolicRadical (x : Fin n → A) (b) : uT hθ x * emb (nH b) ∈ UQ n n A := by
  rw [uT, oddUnipotent_mul_emb_evenUnipotent]; exact oddUnipotent_mem_UQ _ _ _
theorem mG_mul_uT (a : GL (Fin n) A) (x) : mG a * uT hθ x = uT hθ (x ᵥ* a.valᴴ) * mG a := by
  rw [uT, oddLevi_mul_oddUnipotent, uT]; congr 1
  refine oddUnipotent_congr₂ rfl ?_
  rw [star_vecMul, conjTranspose_conjTranspose, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul,
    mul_vecMulVec, vecMulVec_mul]
theorem zG_mul_uT (ε : unitary A) (x : Fin n → A) : anisotropicDiagonalElement ε * uT hθ x = uT hθ (ε.1 • x) * anisotropicDiagonalElement ε := by
  rw [uT, zG_mul_oddUnipotent, uT]; congr 1
  refine oddUnipotent_congr₂ rfl ?_
  ext i j
  simp only [Matrix.neg_apply, vecMulVec_apply, Pi.star_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, star_mul']
  linear_combination (θ * star (x i) * x j) * ε.2.1
theorem conj_uT_mul_emb_nH (a : GL (Fin n) A) (ε : unitary A) (x b) : (mG a * anisotropicDiagonalElement ε)⁻¹ * (uT hθ x * emb (nH b)) * (mG a * anisotropicDiagonalElement ε) =
    uT hθ ((ε⁻¹).1 • (x ᵥ* (a⁻¹).valᴴ)) * emb (nH (skC (a⁻¹).val b)) := by
  rw [_root_.mul_inv_rev, ← oddLevi_inv, ← zG_unitary_inv, mul_assoc (anisotropicDiagonalElement ε⁻¹), ← mul_assoc (mG a⁻¹), mG_mul_uT, ← mul_assoc, ← mul_assoc,
    ← mul_assoc, zG_mul_uT, ← evenLevi_conj_evenUnipotent, map_mul, map_mul, ← map_inv, inv_inv]
  simp only [mul_assoc, mG]
  congr 1
  rw [← mul_assoc (emb (nH b)), ← mul_assoc (emb _), ← map_mul, ← map_mul, ← zG_mul_emb_comm, ← mul_assoc, ← zG_unitary_mul]
  simp
theorem conj_mG_zG_mem_UQ (a : GL (Fin n) A) (ε : unitary A) {y} (hy : y ∈ UQ n n A) :
    (mG a * anisotropicDiagonalElement ε)⁻¹ * y * (mG a * anisotropicDiagonalElement ε) ∈ UQ n n A := by
  obtain ⟨x, b, h, rfl⟩ := mem_oddUnitaryParabolicRadical_iff.1 hy
  rw [_root_.mul_inv_rev, ← oddLevi_inv, ← zG_unitary_inv, mul_assoc (anisotropicDiagonalElement ε⁻¹), oddLevi_mul_oddUnipotent, ← mul_assoc, ← mul_assoc, zG_mul_oddUnipotent,
    mul_assoc _ (mG a⁻¹), ← oddLevi_mul, inv_mul_cancel, oddLevi_one, mul_one, mul_assoc, ← zG_unitary_mul, inv_mul_cancel, anisotropicUnitary_one,
    mul_one]
  exact oddUnipotent_mem_UQ _ _ _
end alg
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
abbrev LeviUnipotentSubgroup (n : ℕ) (v : V E) := unitriangularSubgroup (Fin n) (SemilocalCompletion v)
theorem isClosed_NL : IsClosed (LeviUnipotentSubgroup n v : Set (LocalSiegelLevi n v)) := isClosed_unitriangularGroup
instance : LocallyCompactSpace (LeviUnipotentSubgroup n v) := locallyCompactSpace_closed_subgroup isClosed_NL
instance : (normalizedHaar (LeviUnipotentSubgroup n v) {x | x.1 ∈ SemilocalIntegralGL (Fin n) v}).IsHaarMeasure := (normalizedHaar_isHaarMeasure_and_eq_one isClosed_NL isOpen_semilocalIntegralGL isCompact_semilocalIntegralGL).1
theorem conjugateVolume_leviUnipotentSubgroup_torus (μ : LocalCocharacter n v) : doubleCosetVolume (LeviUnipotentSubgroup n v) (SemilocalIntegralGL _ v) (tA μ) = ENNReal.ofReal (∏ w, δnh w.1 (μ w) ^ 2) := by
  let ν := fun w : Ov v => normalizedHaar (WhittakerFunctionals.UpperUnipotentGroup n w.1) {x | x.1 ∈ IntegralGLSubgroup w.1 (Fin n)}
  have h := fun w : Ov v => normalizedHaar_isHaarMeasure_and_eq_one (N := WhittakerFunctionals.UpperUnipotentGroup n w.1) isClosed_unitriangularGroup integralGLSubgroup_open integralGLSubgroup_compact
  have : ∀ w : Ov v, LocallyCompactSpace (WhittakerFunctionals.UpperUnipotentGroup n w.1) := fun w => locallyCompactSpace_closed_subgroup isClosed_unitriangularGroup
  have : ∀ w, (ν w).IsHaarMeasure := fun w => (h w).1
  let e : (∀ w : Ov v, WhittakerFunctionals.UpperUnipotentGroup n w.1) → LeviUnipotentSubgroup n v := fun x => ⟨semilocalGLOfComponents fun w => (x w).1, unitriangular_iff_components.2 fun w => by
    rw [placeComponent_mkGL]; exact (x w).2⟩
  have m : Measurable e := Continuous.measurable ((continuous_semilocalGLOfComponents.comp (by fun_prop)).subtype_mk _)
  have k : ∀ μ : LocalCocharacter n v, Measure.pi ν {x | (tA μ)⁻¹ * (e x).1 * tA μ ∈ SemilocalIntegralGL _ v} =
      ENNReal.ofReal (∏ w, δnh w.1 (μ w) ^ 2) := fun μ => by
    rw [show {x | (tA μ)⁻¹ * (e x).1 * tA μ ∈ SemilocalIntegralGL _ v} = Set.univ.pi fun w =>
      {x | (tμ n w.1 (μ w))⁻¹ * x.1 * tμ n w.1 (μ w) ∈ (IntegralGLSubgroup w.1 (Fin n) : Set _)} from Set.ext fun x => by
        simp only [Set.mem_ofPred_eq, mem_semilocalIntegralGL_iff, map_mul, map_inv, placeComponent_tA, e, placeComponent_mkGL, Set.mem_univ_pi, SetLike.mem_coe],
      Measure.pi_pi, ENNReal.ofReal_prod_of_nonneg fun _ _ => sq_nonneg _]
    refine Finset.prod_congr rfl fun w _ => ?_
    obtain ⟨c, h1, h2⟩ := LocalHarmonicAnalysis.MirabolicRankinSelberg.exists_isModulus_unipotent (v := w.1) (μ w)
    rw [WhittakerFunctionals.isMod_any h1 _ integralGLSubgroup_open.measurableSet, ← h2, ENNReal.ofReal_coe_nnreal]
    exact (congrArg _ (h w).2).trans (mul_one _)
  rw [conjugateVolume_eq_of_haar_eq_map isOpen_semilocalIntegralGL m (haar_chart (Measure.pi ν) m (fun a => map_of_mp m (measurePreserving_mul_left _
    fun w => ⟨gw w a.1, unitriangular_iff_components.1 a.2 w⟩) fun x => Subtype.ext (semilocalGL_ext fun w => by simp [e]))
    (isClosed_NL.isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_semilocalIntegralGL) (isOpen_semilocalIntegralGL.preimage continuous_subtype_val)
    (by simpa [δnh] using k 0)), k]
theorem vectorVolume_norm_vecMul_le_one (a : LocalSiegelLevi n v) : semilocalVectorHaarMeasure n v {x | ‖x ᵥ* a.val‖ ≤ 1} = ENNReal.ofReal (abA a)⁻¹ := by
  let e : (∀ w : Ov v, Fin n → Fv E w.1) → Fin n → SemilocalCompletion v := fun y i => mkA fun w => y w i
  have m : Measurable e := Continuous.measurable (continuous_pi fun i => continuous_semilocalCompletion_of_eval fun w => by
    simp only [e, semilocalEval_mk]; fun_prop)
  have k : ∀ a : LocalSiegelLevi n v, Measure.pi (fun w : Ov v => integralVectorHaar n w.1) (e ⁻¹' {x | ‖x ᵥ* a.val‖ ≤ 1}) =
      ENNReal.ofReal (abA a)⁻¹ := fun a => by
    rw [show e ⁻¹' {x | ‖x ᵥ* a.val‖ ≤ 1} = Set.univ.pi fun w => (· ᵥ* (gw w a).val) ⁻¹' {x | ‖x‖ ≤ 1} from
      Set.ext fun x => by
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi, pi_norm_le_iff_of_nonneg zero_le_one,
          semilocalCompletion_norm_le_iff, vecMul, dotProduct, _root_.map_sum, map_mul, e, semilocalEval_mk, placeComponent_val_apply]
        exact forall_comm, Measure.pi_pi, absDet_eq_prod_norm_det, ← Finset.prod_inv_distrib,
      ENNReal.ofReal_prod_of_nonneg fun _ _ => by positivity]
    refine Finset.prod_congr rfl fun w _ => ?_
    refine (map_apply (vecMulH (gw w a)).continuous.measurable (meas_ball 1)).symm.trans ?_
    erw [vec_map_vecMul]; simp [vectorVolume_unitBall]
  rw [addHaar_chart (Measure.pi fun w : Ov v => integralVectorHaar n w.1) m (fun a => map_of_mp m (measurePreserving_add_left _
    fun w i => evO w (a i)) fun x => funext fun i => localAlgebra_ext fun w => by simp [e]) (semilocalVectorHaarMeasure n v) (isCompact_semilocal_vector_closedBall 1)
    (isOpen_semilocal_vector_closedBall one_pos) (by simpa using k 1) vectorVolume_unitBall_eq_one]
  exact (map_apply m ((meas_ball 1).preimage (continuous_id.matrix_vecMul continuous_const).measurable)).trans (k a)
def eH (p : LeviUnipotentSubgroup n v × Skew n (SemilocalCompletion v)) : EvenUnitaryBorelRadical n (SemilocalCompletion v) := ⟨mH p.1.1 * nH p.2, mem_evenUnitaryBorelRadical_iff.2 ⟨_, _, p.1.2, rfl⟩⟩
theorem measurable_evenUnipotentChart : Measurable (eH (n := n) (v := v)) := Continuous.measurable
  (((continuous_siegelLevi₄.comp (continuous_subtype_val.comp continuous_fst)).mul (continuous_siegelUnipotent₃.comp continuous_snd)).subtype_mk _)
theorem haar_evenUnipotent_eq_map_prod : normalizedHaar (EvenUnitaryBorelRadical n (SemilocalCompletion v)) {x | x.1 ∈ EvenUnitaryIntegralPoints n v} =
    ((normalizedHaar (LeviUnipotentSubgroup n v) {x | x.1 ∈ SemilocalIntegralGL (Fin n) v}).prod (volU n v)).map eH := by
  refine haar_chart _ measurable_evenUnipotentChart (fun a => ?_) ((isClosed_unitaryUnipotentRadical _).isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_evenIntegralSubgroup)
    (isOpen_evenIntegralSubgroup.preimage continuous_subtype_val) ?_
  · obtain ⟨u, b, hu, e⟩ := mem_evenUnitaryBorelRadical_iff.1 a.2
    exact map_of_skew measurable_evenUnipotentChart (measurable_evenUnipotentChart.const_mul a) (measurePreserving_mul_left _ ⟨u, hu⟩) fun x =>
      ⟨_, measurePreserving_add_left _ (skC (x.1⁻¹).val b), fun y => Subtype.ext (by
        change a.1 * (mH x.1 * nH y) = mH (u * x.1) * nH _
        rw [e, evenLevi_mul_evenUnipotent_mul])⟩
  · rw [show eH ⁻¹' {x | x.1 ∈ EvenUnitaryIntegralPoints n v} = {x | x.1 ∈ SemilocalIntegralGL (Fin n) v} ×ˢ {b | ∀ i j, ‖b.1 i j‖ ≤ 1} from
      Set.ext fun p => evenLevi_mul_evenUnipotent_mem_integral_iff, prod_prod, (normalizedHaar_isHaarMeasure_and_eq_one isClosed_NL isOpen_semilocalIntegralGL isCompact_semilocalIntegralGL).2, matrixVolume_integral_eq_one, one_mul]
theorem conjugateVolume_evenUnipotent_siegelLevi (a : LocalSiegelLevi n v) : doubleCosetVolume (EvenUnitaryBorelRadical n _) (EvenUnitaryIntegralPoints n v) (mH a) =
    doubleCosetVolume (LeviUnipotentSubgroup n v) (SemilocalIntegralGL _ v) a * volU n v {b | ∀ i j, ‖(skC (a⁻¹).val b).1 i j‖ ≤ 1} := by
  rw [conjugateVolume_eq_of_haar_eq_map isOpen_evenIntegralSubgroup measurable_evenUnipotentChart haar_evenUnipotent_eq_map_prod, doubleCosetVolume, ← prod_prod]
  congr 1; ext p
  refine Iff.trans ?_ evenLevi_mul_evenUnipotent_mem_integral_iff
  rw [map_mul, map_mul, mul_assoc _ (mH a), ← evenUnipotent_mul_evenLevi, map_inv, ← mul_assoc, mul_assoc _ (mH _)]; rfl
variable {θ : SemilocalCompletion v} (hθ : θ + star θ = 1)
theorem uT_mul_emb_nH_mem_KG_iff (h1 : ‖θ‖ ≤ 1) {x : Fin n → SemilocalCompletion v} {b} :
    uT hθ x * emb (nH b) ∈ OddUnitaryIntegralPoints n v ↔ ‖x‖ ≤ 1 ∧ ∀ i j, ‖b.1 i j‖ ≤ 1 := by
  have h : ‖x‖ ≤ 1 → uT hθ x ∈ OddUnitaryIntegralPoints n v := fun hx => oddUnipotent_mem_oddIntegralSubgroup_iff.2 ⟨hx, IsIntegralMatrix₁₂.neg (IsIntegralMatrix₁₂.smul h1 fun i j =>
    Av_norm_mul_le_one ((norm_star _).trans_le ((norm_le_pi_norm x i).trans hx)) ((norm_le_pi_norm x j).trans hx))⟩
  refine ⟨fun hk => ?_, fun hk => mul_mem (h hk.1) (emb_mem_oddUnitaryIntegralPoints_iff.2 (evenUnipotent_mem_evenIntegralSubgroup_iff.2 hk.2))⟩
  have hx : ‖x‖ ≤ 1 := by rw [uT, oddUnipotent_mul_emb_evenUnipotent] at hk; exact (oddUnipotent_mem_oddIntegralSubgroup_iff.1 hk).1
  exact ⟨hx, evenUnipotent_mem_evenIntegralSubgroup_iff.1 (emb_mem_oddUnitaryIntegralPoints_iff.1 ((mul_mem_cancel_left (h hx)).1 hk))⟩
def eU (p : (Fin n → SemilocalCompletion v) × Skew n (SemilocalCompletion v)) : UQ n n (SemilocalCompletion v) := ⟨uT hθ p.1 * emb (nH p.2), mul_emb_mem_oddUnitaryParabolicRadical hθ _ _⟩
theorem continuous_radicalSection₂ : Continuous (uT (n := n) hθ) := continuous_oddUnipotent _ continuous_id (continuous_matrix fun i j => by
  simp only [Matrix.neg_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul]; fun_prop)
theorem measurable_eU : Measurable (eU (n := n) hθ) := Continuous.measurable
  ((((continuous_radicalSection₂ hθ).comp continuous_fst).mul (emb_cont.comp (continuous_siegelUnipotent₃.comp continuous_snd))).subtype_mk _)
theorem haar_oddUnitaryParabolicRadical_eq_map_prod (h1 : ‖θ‖ ≤ 1) : normalizedHaar (UQ n n (SemilocalCompletion v)) {x | x.1 ∈ OddUnitaryIntegralPoints n v} = ((semilocalVectorHaarMeasure n v).prod (volU n v)).map (eU hθ) := by
  refine haar_chart _ (measurable_eU hθ) (fun a => ?_)
    ((isClosed_unitaryUnipotentRadical _).isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_oddIntegralSubgroup)
    (isOpen_oddIntegralSubgroup.preimage continuous_subtype_val) ?_
  · obtain ⟨y, c, h, e⟩ := mem_oddUnitaryParabolicRadical_iff.1 a.2
    refine map_of_skew (measurable_eU hθ) ((measurable_eU hθ).const_mul a) (measurePreserving_add_left _ y) fun x => ?_
    obtain ⟨s, hs⟩ : ∃ s, a.1 * uT hθ x = uT hθ (y + x) * emb (nH s) := by
      rw [e, uT, oddUnipotent_mul]; exact (exists_oddUnipotent_eq_mul_emb_evenUnipotent _ _).imp fun _ h => h.2
    refine ⟨_, measurePreserving_add_left _ s, fun b => Subtype.ext ?_⟩
    change a.1 * (uT hθ x * _) = uT hθ _ * _
    rw [← mul_assoc, hs, nH_add, map_mul, mul_assoc]
  · rw [show eU hθ ⁻¹' {x | x.1 ∈ OddUnitaryIntegralPoints n v} = {x | ‖x‖ ≤ 1} ×ˢ {b | ∀ i j, ‖b.1 i j‖ ≤ 1} from
      Set.ext fun p => uT_mul_emb_nH_mem_KG_iff hθ h1, prod_prod, vectorVolume_unitBall_eq_one, matrixVolume_integral_eq_one, one_mul]
theorem absDet_scalar_unitary (ε : unitary (SemilocalCompletion v)) : abA (dg fun _ : Fin n => Unitary.toUnits ε) = 1 := by
  have h := absDet_invConjTranspose (dg fun _ : Fin n => Unitary.toUnits ε)
  rw [show invConjTranspose (dg fun _ : Fin n => Unitary.toUnits ε) = dg fun _ => Unitary.toUnits ε from by
    rw [invConjTranspose_diagonal]; congr 1; funext; exact inv_eq_of_mul_eq_one_right (Units.ext ε.2.1)] at h
  have p := absDet_pos₃ (dg fun _ : Fin n => Unitary.toUnits ε)
  exact (mul_self_eq_one_iff.1 (by nth_rw 1 [h]; exact inv_mul_cancel₀ p.ne')).resolve_right (by linarith)
theorem conjugateVolume_oddParabolicRadical_levi (h : IsUnramifiedAdditiveDatum ψ) (a : LocalSiegelLevi n v) (ε) : doubleCosetVolume (UQ n n _) (OddUnitaryIntegralPoints n v) (mG a * anisotropicDiagonalElement ε) =
    ENNReal.ofReal (abA a) * volU n v {b | ∀ i j, ‖(skC (a⁻¹).val b).1 i j‖ ≤ 1} := by
  obtain ⟨θ, h1, hθ⟩ := exists_theta h
  have := vectorVolume_norm_vecMul_le_one (invConjTranspose a * dg fun _ => Unitary.toUnits ε⁻¹)
  rw [absDet_mul₂, absDet_scalar_unitary, absDet_invConjTranspose, mul_one, inv_inv] at this
  rw [conjugateVolume_eq_of_haar_eq_map isOpen_oddIntegralSubgroup (measurable_eU hθ) (haar_oddUnitaryParabolicRadical_eq_map_prod hθ h1), ← this, ← prod_prod]
  congr 1; ext p
  rw [Set.mem_ofPred_eq, eU, conj_uT_mul_emb_nH, uT_mul_emb_nH_mem_KG_iff hθ h1]
  refine and_congr_left' (iff_of_eq (congrArg (‖·‖ ≤ 1) ?_))
  rw [Units.val_mul, ← vecMul_vecMul, invConjTranspose_val, diagonalGL_val]
  ext i; simp [vecMul_diagonal, mul_comm]
theorem mG_mul_mem_KG_iff_of_mem_UQ {a : LocalSiegelLevi n v} {y} (hy : y ∈ UQ n n (SemilocalCompletion v)) :
    mG a * y ∈ OddUnitaryIntegralPoints n v ↔ a ∈ SemilocalIntegralGL (Fin n) v ∧ y ∈ OddUnitaryIntegralPoints n v := by
  refine ⟨fun h => ?_, fun h => mul_mem (oddLevi_mem_oddIntegralSubgroup_iff.2 h.1) h.2⟩
  have ha : a ∈ SemilocalIntegralGL (Fin n) v := by
    obtain ⟨x, b, c, rfl⟩ := mem_oddUnitaryParabolicRadical_iff.1 hy
    have h' := mem_oddUnitaryIntegralPoints_iff.1 h
    refine mem_KA'.2 ⟨fun i j => ?_, fun i j => (norm_star _).symm.trans_le ?_⟩
    · simpa [mat_oddLevi, mat_oddUnipotent, fromBlocks_multiply] using h' (.inl (.inl i)) (.inl (.inl j))
    · simpa [mat_oddLevi, mat_oddUnipotent, fromBlocks_multiply, -coe_units_inv] using h' (.inl (.inr j)) (.inl (.inr i))
  exact ⟨ha, (mul_mem_cancel_left (oddLevi_mem_oddIntegralSubgroup_iff.2 ha)).1 h⟩
def eG (p : LeviUnipotentSubgroup n v × UQ n n (SemilocalCompletion v)) : OddUnitaryBorelRadical n (SemilocalCompletion v) := ⟨mG p.1.1 * p.2.1, mul_mem (oddLevi_mem_NG_iff.2 p.1.2) (oddUnitaryParabolicRadical_le_borelRadical p.2.2)⟩
theorem measurable_eG : Measurable (eG (n := n) (v := v)) := Continuous.measurable
  (((continuous_oddLevi.comp (continuous_subtype_val.comp continuous_fst)).mul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
theorem haar_oddUnitaryBorelRadical_eq_map_prod : normalizedHaar (OddUnitaryBorelRadical n (SemilocalCompletion v)) {x | x.1 ∈ OddUnitaryIntegralPoints n v} =
    ((normalizedHaar (LeviUnipotentSubgroup n v) {x | x.1 ∈ SemilocalIntegralGL (Fin n) v}).prod (normalizedHaar (UQ n n (SemilocalCompletion v)) {x | x.1 ∈ OddUnitaryIntegralPoints n v})).map eG := by
  refine haar_chart _ measurable_eG (fun a => ?_) ((isClosed_unitaryUnipotentRadical _).isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_oddIntegralSubgroup)
    (isOpen_oddIntegralSubgroup.preimage continuous_subtype_val) ?_
  · obtain ⟨u, y, b, h, hu, e⟩ := mem_oddUnitaryBorelRadical_iff_levi_mul.1 a.2
    refine map_of_skew measurable_eG (measurable_eG.const_mul a) (measurePreserving_mul_left _ ⟨u, hu⟩) fun x =>
      ⟨_, measurePreserving_mul_left _ ⟨_, conj_mG_zG_mem_UQ x.1 1 (oddUnipotent_mem_UQ y b h)⟩, fun z => Subtype.ext ?_⟩
    change a.1 * (mG x.1 * z.1) = mG (u * x.1) * ((mG x.1 * anisotropicDiagonalElement 1)⁻¹ * uG y b h * (mG x.1 * anisotropicDiagonalElement 1) * z.1)
    rw [e, oddLevi_mul, anisotropicUnitary_one]; group
  · rw [show eG ⁻¹' {x | x.1 ∈ OddUnitaryIntegralPoints n v} = {x | x.1 ∈ SemilocalIntegralGL (Fin n) v} ×ˢ {x | x.1 ∈ OddUnitaryIntegralPoints n v} from
      Set.ext fun p => mG_mul_mem_KG_iff_of_mem_UQ p.2.2, prod_prod, (normalizedHaar_isHaarMeasure_and_eq_one isClosed_NL isOpen_semilocalIntegralGL isCompact_semilocalIntegralGL).2,
      (normalizedHaar_isHaarMeasure_and_eq_one (isClosed_unitaryUnipotentRadical _) isOpen_oddIntegralSubgroup isCompact_oddIntegralSubgroup).2, one_mul]
theorem conjugateVolume_oddBorelRadical_levi_eq_mul (a : LocalSiegelLevi n v) (ε) : doubleCosetVolume (OddUnitaryBorelRadical n _) (OddUnitaryIntegralPoints n v) (mG a * anisotropicDiagonalElement ε) =
    doubleCosetVolume (LeviUnipotentSubgroup n v) (SemilocalIntegralGL _ v) a * doubleCosetVolume (UQ n n _) (OddUnitaryIntegralPoints n v) (mG a * anisotropicDiagonalElement ε) := by
  rw [conjugateVolume_eq_of_haar_eq_map isOpen_oddIntegralSubgroup measurable_eG haar_oddUnitaryBorelRadical_eq_map_prod, doubleCosetVolume, doubleCosetVolume, ← prod_prod]
  congr 1; ext p
  refine Iff.trans (iff_of_eq (congrArg (· ∈ OddUnitaryIntegralPoints n v) ?_)) (mG_mul_mem_KG_iff_of_mem_UQ (conj_mG_zG_mem_UQ a ε p.2.2))
  have : mG (a⁻¹ * p.1.1 * a) = (anisotropicDiagonalElement ε)⁻¹ * (anisotropicDiagonalElement ε * mG (a⁻¹ * p.1.1 * a)) := by group
  rw [this, zG_mul_emb_comm]
  change _ * (mG p.1.1 * p.2.1) * _ = _
  simp only [map_mul, map_inv, mG]
  group
end UnitaryLift
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory MeasureTheory.Measure Filter Topology
open scoped NNReal ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
theorem exists_delta (h : IsUnramifiedAdditiveDatum ψ) : ∃ δ δ' : SemilocalCompletion v, ‖δ‖ ≤ 1 ∧ ‖δ'‖ ≤ 1 ∧ δ' * δ = 1 ∧ star δ = -δ := by
  by_cases hs : Split v
  · obtain ⟨a, b⟩ := eW_add_star_and_mul_star hs (chosenPlaceAbove₂ v)
    have c : ‖eW (chosenPlaceAbove₂ v) + -star (eW (chosenPlaceAbove₂ v))‖ ≤ 1 := localAlgebra_norm_add_le (norm_eW_le_one _) (by simpa using norm_eW_le_one _)
    refine ⟨_, _, c, c, ?_, by simp⟩
    linear_combination (eW (chosenPlaceAbove₂ v) + star (eW (chosenPlaceAbove₂ v)) + 1) * a - 4 * b
  obtain ⟨x, h1, h2⟩ := h.unr
  have h3 := fun w => h2 w ((not_split_iff w).1 hs)
  obtain ⟨d, hd⟩ : IsUnit (star x - x) := semilocalCompletion_isUnit_iff.2 fun w => norm_ne_zero_iff.1 ((h3 w).trans_ne one_ne_zero)
  refine ⟨star x - x, (d⁻¹).val, semilocalCompletion_norm_le_iff.2 fun w => (h3 w).le, semilocalCompletion_norm_le_iff.2 fun w => ?_, hd ▸ d.inv_mul, by simp⟩
  have := congrArg (fun y => ‖evO w y‖) d.mul_inv
  simp only [map_mul, norm_mul, hd, h3, map_one, norm_one, one_mul] at this
  exact this.le
theorem vec_box_meas {w : Pl E} {ι : Type} [Fintype ι] (r : ι → ℝ) : MeasurableSet {y : ι → Fv E w | ∀ q, ‖y q‖ ≤ r q} := by
  simp only [Set.ofPred_forall]
  exact (isClosed_iInter fun q => isClosed_le (continuous_apply q).norm continuous_const).measurableSet
theorem skewVolume_torus_conj_unitBall (h : IsUnramifiedAdditiveDatum ψ) (μ : LocalCocharacter n v) : volU n v {b | ∀ i j, ‖(skC ((tA μ)⁻¹).val b).1 i j‖ ≤ 1} =
    ENNReal.ofReal (abA (tA μ) ^ n) := by
  obtain ⟨θ, t1, t2⟩ := exists_theta h
  obtain ⟨δ, δ', d1, d2, d3, d4⟩ := exists_delta h
  have d5 : star δ' = -δ' := by
    have := congrArg star d3
    rw [star_mul', d4, star_one] at this
    linear_combination (-star δ') * d3 - δ' * this
  have I : ∀ b c : Skew n (SemilocalCompletion v), IsIntegralMatrix₁₂ (b.1 + (θ * δ) • c.1) ↔ IsIntegralMatrix₁₂ b.1 ∧ IsIntegralMatrix₁₂ c.1 := fun b c => by
    refine ⟨fun H => ?_, fun H => H.1.add (H.2.smul (Av_norm_mul_le_one t1 d1))⟩
    have hc : IsIntegralMatrix₁₂ c.1 := by
      convert (H.add H.star).smul d2 using 1
      rw [conjTranspose_add, conjTranspose_smul, skew_star, skew_star, star_mul', d4]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
      linear_combination (-c.1 i j) * d3 - δ' * δ * c.1 i j * t2
    exact ⟨by simpa using H.sub (hc.smul (Av_norm_mul_le_one t1 d1)), hc⟩
  let e : Skew n (SemilocalCompletion v) × Skew n (SemilocalCompletion v) → ∀ w : Ov v, Fin n × Fin n → Fv E w.1 :=
    fun p w q => evO w ((p.1.1 + (θ * δ) • p.2.1) q.1 q.2)
  have m : Measurable e := Continuous.measurable (continuous_pi fun w => continuous_pi fun q => (continuous_semilocalEval w).comp
    (Continuous.matrix_elem (by fun_prop) _ _))
  let B : LocalCocharacter n v → Set (∀ w : Ov v, Fin n × Fin n → Fv E w.1) := fun μ =>
    Set.univ.pi fun w => {y | ∀ q, ‖y q‖ ≤ qv w.1 ^ (-μ w q.1 + -μ (cO w) q.2)}
  have k : ∀ μ : LocalCocharacter n v, e ⁻¹' B μ = {b | ∀ i j, ‖(skC ((tA μ)⁻¹).val b).1 i j‖ ≤ 1} ×ˢ
      {b | ∀ i j, ‖(skC ((tA μ)⁻¹).val b).1 i j‖ ≤ 1} := fun μ => Set.ext fun p => by
    refine Iff.trans ?_ (I _ _)
    rw [skewCongruence_val, skewCongruence_val, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.add_mul, ← Matrix.mul_add, ← cocharacterTorusElement_neg, cocharacterTorusElement_eq_diagonal,
      diagonalGL_val, diagonal_conjTranspose]
    simp only [IsIntegralMatrix₁₂, semilocalCompletion_norm_le_iff, mul_diagonal, diagonal_mul, map_mul, norm_mul, Pi.star_apply, norm_semilocalEval_star, norm_evalAt_uniformiserPower,
      Set.mem_preimage, B, Set.mem_univ_pi, Set.mem_ofPred_eq, e, qv_placeOver_eq_qE, Prod.forall, Pi.neg_apply, neg_neg]
    refine forall_comm.trans (forall_congr' fun i => forall_comm.trans (forall₂_congr fun j w => ?_))
    rw [mul_right_comm, ← zpow_add₀ (residueCardAbove_pos₂ v).ne', ← neg_add, _root_.zpow_neg, ← one_div,
      le_div_iff₀' (zpow_pos (residueCardAbove_pos₂ v) _)]
  have vB : ∀ μ, Measure.pi (fun w : Ov v => Measure.pi fun _ : Fin n × Fin n => localFieldHaar w.1) (B μ) =
      ENNReal.ofReal (abA (tA μ) ^ n) ^ 2 := fun μ => by
    rw [Measure.pi_pi, ← ENNReal.ofReal_pow (pow_pos (absDet_pos₃ _) _).le, absDet_torusElement]
    simp only [pi_box]
    simp only [qv_placeOver_eq_qE]
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (zpow_pos (residueCardAbove_pos₂ v) _).le, ← pow_mul, ← zpow_natCast,
      ← _root_.zpow_mul]
    congr 1
    refine (G1.prod_q (v := (chosenPlaceAbove₂ v).1) _ _).trans (congrArg _ ?_)
    simp only [Fintype.sum_prod_type, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_neg_distrib, ← Finset.mul_sum, sum_comp_conjPlaceOver fun w => ∑ i, μ w i]
    push_cast; ring
  have b0 : B 0 = Set.univ.pi fun w => {y | ‖y‖ ≤ 1} := by simp [B, vec_ball_eq]
  have := vB μ
  rw [addHaar_chart ((volU n v).prod (volU n v)) m (fun a => ?_) (Measure.pi _) (B := B 0)
    (b0 ▸ isCompact_univ_pi fun _ => vec_ball_compact 1) (b0 ▸ isOpen_set_pi Set.finite_univ fun _ _ =>
    vec_ball_open one_pos) (by rw [k, prod_prod]; simp [matrixVolume_integral_eq_one, -skewCongruence_val]) (by simp [vB]),
    map_apply m (MeasurableSet.univ_pi fun w => (vec_box_meas _)), k, prod_prod, ← sq] at this
  · exact (ENNReal.pow_right_strictMono two_ne_zero).injective this
  let M : Matrix (Fin n) (Fin n) (SemilocalCompletion v) := of fun i j => mkA fun w => a w (i, j)
  refine map_of_mp m (measurePreserving_add_left _ (⟨M - θ • (M + Mᴴ), ?_⟩, ⟨δ' • (M + Mᴴ), ?_⟩)) fun p => ?_
  rotate_left
  · change _ᴴ = _
    ext i j
    simp only [conjTranspose_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul,
      star_sub, star_mul', star_add, star_star]
    linear_combination (-(M i j + star (M j i))) * t2
  · change _ᴴ = _
    rw [conjTranspose_smul, d5, conjTranspose_add, conjTranspose_conjTranspose, add_comm, neg_smul]
  · funext w q
    change evO w (M q.1 q.2) + evO w _ = evO w _
    rw [← map_add]; congr 1
    simp only [Prod.fst_add, Prod.snd_add, AddSubgroup.coe_add, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    linear_combination (-θ * (M q.1 q.2 + Mᴴ q.1 q.2)) * d3
theorem δHi_pos (μ : LocalCocharacter n v) : 0 < δHi μ := Finset.prod_pos fun w _ => Finset.prod_pos fun i _ => zpow_pos (residueCard_pos₃ _) _
theorem δG_pos' (μ : LocalCocharacter n v) : 0 < δG μ := Finset.prod_pos fun w _ => Finset.prod_pos fun i _ => zpow_pos (residueCard_pos₃ _) _
theorem absDet_torus_eq_prod_zpow (μ : LocalCocharacter n v) : abA (tA μ) = ∏ w, qv w.1 ^ (-∑ i, μ w i) := by
  simp only [absDet_eq_prod_norm_det, placeComponent_tA, norm_det_tμ]
theorem conjugateVolume_evenUnipotent_torus (h : IsUnramifiedAdditiveDatum ψ) (μ : LocalCocharacter n v) : doubleCosetVolume (EvenUnitaryBorelRadical n _) (EvenUnitaryIntegralPoints n v) (mH (tA μ)) = ENNReal.ofReal (δHi μ)⁻¹ := by
  rw [conjugateVolume_evenUnipotent_siegelLevi, conjugateVolume_leviUnipotentSubgroup_torus, skewVolume_torus_conj_unitBall h, ← ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ => sq_nonneg _), absDet_torus_eq_prod_zpow, δHi,
    ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib]
  congr 1
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.auxiliarySquare, G1.prod_q, ← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ (residueCard_ne_zero₄ _), ← _root_.zpow_neg, neg_mul,
    ← neg_add, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact congrArg (fun x => _ ^ (-x)) (Finset.sum_congr rfl fun _ _ => by ring)
theorem conjugateVolume_oddBorelRadical_torus (h : IsUnramifiedAdditiveDatum ψ) (μ : LocalCocharacter n v) (ε) :
    doubleCosetVolume (OddUnitaryBorelRadical n _) (OddUnitaryIntegralPoints n v) (mG (tA μ) * anisotropicDiagonalElement ε) = ENNReal.ofReal (δG μ ^ 2) := by
  rw [conjugateVolume_oddBorelRadical_levi_eq_mul, conjugateVolume_oddParabolicRadical_levi h, conjugateVolume_leviUnipotentSubgroup_torus, skewVolume_torus_conj_unitBall h, ← ENNReal.ofReal_mul (absDet_pos₃ _).le, ← pow_succ',
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ => sq_nonneg _), absDet_torus_eq_prod_zpow, δG,
    ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.auxiliarySquare, G1.prod_q, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, ← zpow_add₀ (residueCard_ne_zero₄ _),
    neg_mul, ← neg_add, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  exact congrArg (fun x => _ ^ x) (Finset.sum_congr rfl fun _ _ => by push_cast; ring)
theorem iwasawa_levi_cocharacter_unique {μ μ' : LocalCocharacter n v} {u u' k k'} (hu : UniT u) (hu' : UniT u') (hk : k ∈ SemilocalIntegralGL (Fin n) v)
    (hk' : k' ∈ SemilocalIntegralGL (Fin n) v) (e : u * tA μ * k = u' * tA μ' * k') : μ = μ' := funext fun w =>
  iwasawa_unique (unitriangular_iff_components.1 hu w) (unitriangular_iff_components.1 hu' w) (mem_semilocalIntegralGL_iff.1 hk w) (mem_semilocalIntegralGL_iff.1 hk' w) (by
    simpa only [map_mul, placeComponent_tA] using congrArg (gw w) e)
theorem iwasawaH_levi_inv_mul_mem_maximalCompact {a a' : LocalSiegelLevi n v} {b b' k k'} (hk : k ∈ EvenUnitaryIntegralPoints n v) (hk' : k' ∈ EvenUnitaryIntegralPoints n v)
    (e : mH a * nH b * k = mH a' * nH b' * k') : a'⁻¹ * a ∈ SemilocalIntegralGL (Fin n) v := by
  have : (mH a' * nH b')⁻¹ * (mH a * nH b) ∈ EvenUnitaryIntegralPoints n v := by
    rw [eq_mul_inv_of_mul_eq e, mul_assoc, inv_mul_cancel_left]; exact mul_mem hk' (inv_mem hk)
  rw [_root_.mul_inv_rev, ← evenUnipotent_neg, ← map_inv, evenUnipotent_mul_evenLevi, evenLevi_mul_evenUnipotent_mul] at this
  exact (evenLevi_mul_evenUnipotent_mem_integral_iff.1 this).1
theorem Ht_eq (a : LocalSiegelLevi n v) (b) {k} (hk : k ∈ EvenUnitaryIntegralPoints n v) : LocalSiegelHeight (mH a * nH b * k) = abA a := by
  obtain ⟨a', b', k', hk', e, e'⟩ := Classical.epsilon_spec (p := fun r => ∃ a' b', ∃ k' ∈ EvenUnitaryIntegralPoints n v,
    mH a * nH b * k = mH a' * nH b' * k' ∧ r = abA a') ⟨_, a, b, k, hk, rfl, rfl⟩
  rw [LocalSiegelHeight, e', ← mul_one (abA a'), ← absDet_eq_one_of_mem_integralGL (iwasawaH_levi_inv_mul_mem_maximalCompact hk hk' e), ← absDet_mul₂, mul_inv_cancel_left]
theorem existsUnique_iwasawa_evenUnitary (h : IsUnramifiedAdditiveDatum ψ) (g : LocalEvenUnitary n v) : ∃! μ, ∃ x ∈ EvenUnitaryBorelRadical n (SemilocalCompletion v), ∃ k ∈ EvenUnitaryIntegralPoints n v, g = x * mH (tA μ) * k := by
  obtain ⟨x, hx, μ, k, hk, e⟩ := iwasawa_decomposition_H h g
  refine ⟨μ, ⟨x, hx, k, hk, e⟩, fun μ' ⟨x', hx', k', hk', e'⟩ => ?_⟩
  obtain ⟨u, b, hu, rfl⟩ := mem_evenUnitaryBorelRadical_iff.1 hx
  obtain ⟨u', b', hu', rfl⟩ := mem_evenUnitaryBorelRadical_iff.1 hx'
  rw [mul_assoc (mH _), evenUnipotent_mul_evenLevi, ← mul_assoc, ← map_mul] at e e'
  exact iwasawa_levi_cocharacter_unique hu' hu (iwasawaH_levi_inv_mul_mem_maximalCompact hk hk' (e.symm.trans e')) (one_mem _) (by group)
theorem quotientIntegral_evenUnitary_eq_tsum (h : IsUnramifiedAdditiveDatum ψ) (f : LocalEvenUnitary n v → ℂ) (hf : ∀ x ∈ EvenUnitaryBorelRadical n (SemilocalCompletion v), ∀ g, f (x * g) = f g) :
    doubleCosetNormIntegral (EvenUnitaryBorelRadical n _) (EvenUnitaryIntegralPoints n v) f = (∑' μ : LocalCocharacter n v, ENNReal.ofReal (δHi μ) *
      ∫⁻ k : EvenUnitaryIntegralPoints n v, ‖f (mH (tA μ) * k.1)‖ₑ ∂normalizedHaar _ Set.univ) ∧
    doubleCosetIntegral (EvenUnitaryBorelRadical n _) (EvenUnitaryIntegralPoints n v) f = ∑' μ : LocalCocharacter n v, (δHi μ : ℂ) * ∫ k : EvenUnitaryIntegralPoints n v, f (mH (tA μ) * k.1) ∂normalizedHaar _ Set.univ := by
  have := quotientIntegral_eq_tsum_representatives (isClosed_unitaryUnipotentRadical _) isOpen_evenIntegralSubgroup isCompact_evenIntegralSubgroup inferInstance _ (existsUnique_iwasawa_evenUnitary h) f hf
  simpa only [conjugateVolume_evenUnipotent_torus h, ENNReal.ofReal_inv_of_pos (δHi_pos _), inv_inv, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (δHi_pos _).le, Complex.ofReal_inv] using this
theorem iwasawaPropertiesAll_holds : IwasawaPropertiesAll := fun _ _ _ _ _ _ _ _ h => ⟨iwasawa_levi, iwasawa_evenUnitary h, iwasawa_oddUnitary_borel h, fun a b _ => Ht_eq a b, fun f hf hN =>
  ⟨(quotientIntegral_evenUnitary_eq_tsum h f hN).1, (quotientIntegral_evenUnitary_eq_tsum h f hN).2, quotientIntegral_rightTranslate (isClosed_unitaryUnipotentRadical _) isOpen_evenIntegralSubgroup isCompact_evenIntegralSubgroup (unimod_H h _) inferInstance f
    hf.continuous.measurable hN⟩⟩
end UnitaryLift
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory MeasureTheory.Measure Filter Topology Set
open scoped NNReal ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Xa
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
open UnitaryLift.SectionExtensionByZero (extendByZero_eq_of_mem extendByZero_eq_zero extendByZero_mul_right)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
theorem exists_radicalSection_mul_emb_eq {θ : SemilocalCompletion v} (hθ : θ + star θ = 1) (x : Fin n → SemilocalCompletion v) :
    ∃ s : Skew n (SemilocalCompletion v), ∀ b : Skew n (SemilocalCompletion v), uT hθ x * emb (nH b) = emb (nH (b + s)) * uX x := by
  obtain ⟨c, e⟩ : ∃ c : Skew n (SemilocalCompletion v), uT hθ x = uX x * emb (nH c) := by
    unfold uT; exact (exists_oddUnipotent_eq_vectorUnipotent_mul x _ _).imp fun c h => h.2
  refine ⟨c, fun b => ?_⟩
  have comm : ∀ c : Skew n (SemilocalCompletion v), emb (nH c) * uX x = uX x * emb (nH c) := fun c => emb_evenUnipotent_comm_oddUnipotent x _ _ c
  rw [comm, e, mul_assoc, ← map_mul, ← nH_add, add_comm c b]
theorem chart {θ : SemilocalCompletion v} (hθ : θ + star θ = 1) (h1 : ‖θ‖ ≤ 1) (φ : LocalOddUnitary n v → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ y : OddUnitaryBorelRadical n (SemilocalCompletion v), φ y.1 ∂normalizedHaar (OddUnitaryBorelRadical n (SemilocalCompletion v)) {x | x.1 ∈ OddUnitaryIntegralPoints n v} =
      ∫⁻ x, ∫⁻ m : EvenUnitaryBorelRadical n (SemilocalCompletion v), φ (emb m.1 * uX x) ∂normalizedHaar (EvenUnitaryBorelRadical n (SemilocalCompletion v)) {x | x.1 ∈ EvenUnitaryIntegralPoints n v} ∂semilocalVectorHaarMeasure n v := by
  have := (vectorVolume_isAddHaarMeasure_and_unitBall_eq_one (n := n) (v := v)).1
  have := (matrixVolume_isAddHaarMeasure_and_integral_eq_one (n := n) (v := v)).1
  have := locallyCompactSpace_closed_subgroup (isClosed_NL (n := n) (v := v))
  have := locallyCompactSpace_closed_subgroup (isClosed_unitaryUnipotentRadical (S := OddFormMatrix n (SemilocalCompletion v)) (wt := wG (maximalParabolicWeight n n)))
  have := (normalizedHaar_isHaarMeasure_and_eq_one (isClosed_NL (n := n) (v := v)) isOpen_semilocalIntegralGL isCompact_semilocalIntegralGL).1
  have := (normalizedHaar_isHaarMeasure_and_eq_one (isClosed_unitaryUnipotentRadical (S := OddFormMatrix n (SemilocalCompletion v)) (wt := wG (maximalParabolicWeight n n))) isOpen_oddIntegralSubgroup isCompact_oddIntegralSubgroup).1
  have mval : Measurable fun y : OddUnitaryBorelRadical n (SemilocalCompletion v) => φ y.1 := hφ.comp measurable_subtype_coe
  have mvalH : ∀ x, Measurable fun m : EvenUnitaryBorelRadical n (SemilocalCompletion v) => φ (emb m.1 * uX x) := fun x =>
    hφ.comp (Continuous.measurable ((emb_cont.comp continuous_subtype_val).mul continuous_const))
  have mu : ∀ a : LeviUnipotentSubgroup n v, Measurable fun y : UQ n n (SemilocalCompletion v) => φ (mG a.1 * y.1) := fun a =>
    hφ.comp (Continuous.measurable (continuous_const.mul continuous_subtype_val))
  have c1 : Continuous fun p : (LeviUnipotentSubgroup n v × (Fin n → SemilocalCompletion v)) × Skew n (SemilocalCompletion v) =>
      emb (mH p.1.1.1 * nH p.2) * uX p.1.2 :=
    (emb_cont.comp ((continuous_siegelLevi₄.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).mul
      (continuous_siegelUnipotent₃.comp continuous_snd))).mul (continuous_radicalSection.comp (continuous_snd.comp continuous_fst))
  have e1 : ∀ a : LeviUnipotentSubgroup n v, ∫⁻ y : UQ n n (SemilocalCompletion v), φ (mG a.1 * y.1) ∂normalizedHaar (UQ n n (SemilocalCompletion v)) {x | x.1 ∈ OddUnitaryIntegralPoints n v} =
      ∫⁻ x, ∫⁻ b, φ (emb (mH a.1 * nH b) * uX x) ∂volU n v ∂semilocalVectorHaarMeasure n v := fun a => by
    rw [haar_oddUnitaryParabolicRadical_eq_map_prod hθ h1, lintegral_map (mu a) (measurable_eU hθ), lintegral_prod (fun p => φ (mG a.1 * (eU hθ p).1)) ((mu a).comp (measurable_eU hθ)).aemeasurable]
    refine lintegral_congr fun x => ?_
    obtain ⟨s, hs⟩ := exists_radicalSection_mul_emb_eq hθ x
    rw [← lintegral_add_right_eq_self (μ := volU n v) (fun b => φ (emb (mH a.1 * nH b) * uX x)) s]
    refine lintegral_congr fun b => ?_
    simp only [eU, hs, map_mul, mul_assoc, mG]
  have e2 : ∀ x, ∫⁻ m : EvenUnitaryBorelRadical n (SemilocalCompletion v), φ (emb m.1 * uX x) ∂normalizedHaar (EvenUnitaryBorelRadical n (SemilocalCompletion v)) {x | x.1 ∈ EvenUnitaryIntegralPoints n v} =
      ∫⁻ a : LeviUnipotentSubgroup n v, ∫⁻ b, φ (emb (mH a.1 * nH b) * uX x) ∂volU n v ∂normalizedHaar (LeviUnipotentSubgroup n v) {x | x.1 ∈ SemilocalIntegralGL (Fin n) v} := fun x => by
    rw [haar_evenUnipotent_eq_map_prod, lintegral_map (mvalH x) measurable_evenUnipotentChart, lintegral_prod (fun p => φ (emb (eH p).1 * uX x)) ((mvalH x).comp measurable_evenUnipotentChart).aemeasurable]
    rfl
  rw [haar_oddUnitaryBorelRadical_eq_map_prod, lintegral_map mval measurable_eG, lintegral_prod (fun p => φ (eG p).1) (mval.comp measurable_eG).aemeasurable]
  simp only [e2]
  refine Eq.trans (lintegral_congr fun a => e1 a) ?_
  exact lintegral_lintegral_swap (Measurable.aemeasurable (Measurable.lintegral_prod_right'
    (f := fun p : (LeviUnipotentSubgroup n v × (Fin n → SemilocalCompletion v)) × Skew n (SemilocalCompletion v) => φ (emb (mH p.1.1.1 * nH p.2) * uX p.1.2))
    (hφ.comp c1.measurable)))
def phi (J : Subgroup (LocalOddUnitary n v)) (W : LocalOddUnitary n v → ℂ) (f : LocalEvenUnitary n v → FnL n v) (g : LocalOddUnitary n v) : ℂ := W g * sectionExtendByZero J f g 1
variable {J : Subgroup (LocalOddUnitary n v)} {W : LocalOddUnitary n v → ℂ} {f : LocalEvenUnitary n v → FnL n v}
theorem phi_inv {P : Submodule ℂ (FnL n v)} {s : ℂ} (hs : IsSec P s f) (hP : ∀ W ∈ P, WhL ψ W)
    (hJ : ∀ x, emb x ∈ J → rt x f = f) (hW : IsUnitaryWhittakerFunction ψ W) (m) (hm : m ∈ EvenUnitaryBorelRadical n (SemilocalCompletion v)) (g) :
    phi J W f (emb m * g) = phi J W f g := by
  by_cases h : ∃ x : LocalEvenUnitary n v, (emb x)⁻¹ * g ∈ J
  · obtain ⟨x, hx⟩ := h
    have e1 := extendByZero_eq_of_mem hJ hx
    have e2 : sectionExtendByZero J f (emb m * g) = f (m * x) := extendByZero_eq_of_mem hJ (x := m * x) (by simpa [mul_assoc] using hx)
    obtain ⟨a, b, ha, rfl⟩ := mem_evenUnitaryBorelRadical_iff.1 hm
    have e3 : f (mH a * nH b * x) 1 = semilocalAddChar₂ ψ (supA a.val) * f x 1 := by
      rw [hs.2.1 a b x, Pi.smul_apply, absDet_eq_one_of_unitriangular ha]
      have := hP _ (hs.1 x) a ha 1
      simp only [mul_one] at this
      simp [rt, this]
    simp only [phi, e1, e2, e3, hW _ (emb_mem_oddUnitaryBorelRadical_iff.2 hm), whittakerArg_emb_siegelLevi_mul_unipotent]
    have := semilocalAddChar_ne_zero (ψ := ψ) (supA a.val)
    field_simp
  · have h' : ¬ ∃ x : LocalEvenUnitary n v, (emb x)⁻¹ * (emb m * g) ∈ J := fun ⟨y, hy⟩ => h ⟨m⁻¹ * y, by
      simpa [mul_assoc] using hy⟩
    simp [phi, extendByZero_eq_zero h, extendByZero_eq_zero h']
theorem phi_supp {g} (h : phi J W f g ≠ 0) : ∃ x, ∃ j ∈ J, g = emb x * j := by
  by_contra q
  refine h ?_
  have : ¬ ∃ x : LocalEvenUnitary n v, (emb x)⁻¹ * g ∈ J := fun ⟨x, hx⟩ => q ⟨x, _, hx, by simp⟩
  simp [phi, extendByZero_eq_zero this]
theorem phi_cont (hJo : IsOpen (J : Set (LocalOddUnitary n v))) (hJ : ∀ x, emb x ∈ J → rt x f = f) (hW : FSmooth W) :
    Continuous (phi J W f) := by
  have : FSmooth fun g => sectionExtendByZero J f g 1 := smooth_iff_exists_open_subgroup.2 ⟨J, hJo, fun j hj => funext fun g => by
    simp only [rt, extendByZero_mul_right hJ g hj]⟩
  exact hW.isLocallyConstant.continuous.mul this.isLocallyConstant.continuous
end UnitaryLift.Xa
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory MeasureTheory.Measure Filter Topology Set
open scoped NNReal ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
open UnitaryLift.SectionExtensionByZero (extendByZero_eq_of_mem extendByZero_eq_zero extendByZero_mul_right)
open UnitaryLift.Xa
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
  {J : Subgroup (LocalOddUnitary n v)} {W : LocalOddUnitary n v → ℂ} {f : LocalEvenUnitary n v → FnL n v}
theorem xa_J_compact (hJo : IsOpen (J : Set (LocalOddUnitary n v))) (hJK : J ≤ OddUnitaryIntegralPoints n v) : IsCompact (J : Set (LocalOddUnitary n v)) :=
  isCompact_oddIntegralSubgroup.of_isClosed_subset (J.isClosed_of_isOpen hJo) hJK
theorem whittaker_mul_extendByZero_eq_integral (hW : IsUnitaryWhittakerFunction ψ W) (g : LocalOddUnitary n v) :
    W g * sectionWhittakerIntegral ψ (sectionExtendByZero J f) g = ∫ x, phi J W f (uX x * g) ∂semilocalVectorHaarMeasure n v := by
  rw [sectionWhittakerIntegral, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [phi, hW _ (vectorUnipotent_mem_NG x)]
  ring
theorem subgroupAverage_mul_eq_integral (hJ : ∀ x, emb x ∈ J → rt x f = f) (h : LocalEvenUnitary n v) :
    subgroupAverage J W (emb h) * f h 1 = ∫ j : J, phi J W f (emb h * j.1) ∂normalizedHaar J univ := by
  rw [subgroupAverage, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun j => ?_)
  simp only [phi, extendByZero_eq_of_mem hJ (x := h) (g := emb h * j.1) (by simp)]
theorem xa_fin (hJo : IsOpen (J : Set (LocalOddUnitary n v))) (hJK : J ≤ OddUnitaryIntegralPoints n v) (hJ : ∀ x, emb x ∈ J → rt x f = f)
    (hf : FSmooth f) (hW : FSmooth W) (h : zetaIntegrandNorm (subgroupAverage J fun g => (‖W g‖ : ℂ)) f < ⊤) :
    ∫⁻ h, ∫⁻ j : J, ‖phi J W f (emb h * j.1)‖ₑ ∂normalizedHaar J univ ∂mQ (EvenUnitaryBorelRadical n (SemilocalCompletion v)) (EvenUnitaryIntegralPoints n v) < ⊤ := by
  have : CompactSpace J := isCompact_iff_compactSpace.1 (xa_J_compact hJo hJK)
  have cW := hW.isLocallyConstant.continuous
  have c1 : Continuous fun p : LocalEvenUnitary n v × J => (‖W (emb p.1 * p.2.1)‖ : ℂ) :=
    Complex.continuous_ofReal.comp (cW.comp ((emb_cont.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd))).norm
  have cf : Continuous fun x : LocalEvenUnitary n v => f x 1 := (hf.isLocallyConstant.comp fun F : FnL n v => F 1).continuous
  have m : Measurable fun h : LocalEvenUnitary n v => subgroupAverage J (fun g => (‖W g‖ : ℂ)) (emb h) * f h 1 :=
    (c1.stronglyMeasurable.integral_prod_right'.measurable).mul cf.measurable
  rw [zetaIntegrandNorm, quotientNorm_eq_lintegral m] at h
  refine lt_of_eq_of_lt (lintegral_congr fun x => ?_) h
  have i : Integrable (fun j : J => W (emb x * j.1)) (normalizedHaar J univ) :=
    (cW.comp (continuous_const.mul continuous_subtype_val)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have e : ∀ j : J, ‖phi J W f (emb x * j.1)‖ₑ = ‖W (emb x * j.1)‖ₑ * ‖f x 1‖ₑ := fun j => by
    rw [phi, extendByZero_eq_of_mem hJ (x := x) (g := emb x * j.1) (by simp), enorm_mul]
  simp only [e]
  rw [lintegral_mul_const' _ _ enorm_ne_top, enorm_mul, subgroupAverage]
  congr 1
  rw [integral_complex_ofReal, ← ofReal_integral_norm_eq_lintegral_enorm i, ← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
theorem extensionZetaIntegralIdentity_holds : ExtensionZetaIntegralIdentity := fun E _ _ _ n v ψ hn hψ J hJo hJK => by
  have hJc := xa_J_compact hJo hJK
  obtain ⟨θ, h1, hθ⟩ := exists_theta hψ
  have := (normalisedHaar_isHaarMeasure_and_eq_one (K := EvenUnitaryIntegralPoints n v) isCompact_evenIntegralSubgroup isOpen_evenIntegralSubgroup).1
  have hH := unimod_H hψ (normalizedHaar (LocalEvenUnitary n v) (EvenUnitaryIntegralPoints n v))
  have hG := unimod_G hψ (normalizedHaar (LocalOddUnitary n v) (OddUnitaryIntegralPoints n v))
  have hNH := isClosed_unitaryUnipotentRadical (S := EvenFormMatrix n (SemilocalCompletion v)) (wt := wtB n)
  have hNG := isClosed_unitaryUnipotentRadical (S := OddFormMatrix n (SemilocalCompletion v)) (wt := wG (wtB n))
  have := locallyCompactSpace_closed_subgroup hNH
  have := (normalizedHaar_isHaarMeasure_and_eq_one hNH isOpen_evenIntegralSubgroup isCompact_evenIntegralSubgroup).1
  have hC : ∀ h, emb h ∈ J → h ∈ EvenUnitaryIntegralPoints n v := fun h q => emb_mem_oddUnitaryIntegralPoints_iff₂.1 (hJK q)
  have a0 : normalizedHaar (LocalOddUnitary n v) (OddUnitaryIntegralPoints n v) J ≠ 0 := (hJo.measure_pos _ ⟨1, J.one_mem⟩).ne'
  have a1 : normalizedHaar (LocalOddUnitary n v) (OddUnitaryIntegralPoints n v) J ≠ ⊤ := hJc.measure_lt_top.ne
  have b0 : normalizedHaar (LocalEvenUnitary n v) (EvenUnitaryIntegralPoints n v) {h | emb h ∈ J} ≠ 0 :=
    ((hJo.preimage emb_cont).measure_pos _ ⟨1, by simp⟩).ne'
  have b1 : normalizedHaar (LocalEvenUnitary n v) (EvenUnitaryIntegralPoints n v) {h | emb h ∈ J} ≠ ⊤ :=
    ((measure_mono hC).trans_lt (by rw [normalizedHaar_maximalCompactH_eq_one]; simp)).ne
  refine ⟨(normalizedHaar (LocalOddUnitary n v) (OddUnitaryIntegralPoints n v) J).toReal / (normalizedHaar (LocalEvenUnitary n v) (EvenUnitaryIntegralPoints n v) {h | emb h ∈ J}).toReal,
    div_pos (ENNReal.toReal_pos a0 a1) (ENNReal.toReal_pos b0 b1), ?_, ?_⟩
  · rintro rfl
    have : {h | emb h ∈ OddUnitaryIntegralPoints n v} = (EvenUnitaryIntegralPoints n v : Set (LocalEvenUnitary n v)) := Set.ext fun h => emb_mem_oddUnitaryIntegralPoints_iff₂
    simp [this, normalizedHaar_maximalCompactG_eq_one, normalizedHaar_maximalCompactH_eq_one]
  intro P s f hs hP hJ W hW hWh hfin
  have := stage_c (lam := semilocalVectorHaarMeasure n v) (ι := emb) (u := uX) emb_cont hJo hJc hNH isOpen_evenIntegralSubgroup isCompact_evenIntegralSubgroup hH inferInstance
    hNG isOpen_oddIntegralSubgroup isCompact_oddIntegralSubgroup hG continuous_radicalSection.measurable (chart hθ h1) (phi_cont hJo hJ hW).measurable
    (phi_inv hs hP hJ hWh) (fun g h => phi_supp h) hC (xa_fin hJo hJK hJ hs.2.2 hW hfin)
  have e1 : OddUnitaryWhittakerIntegral W (sectionWhittakerIntegral ψ (sectionExtendByZero J f)) = doubleCosetIntegral (OddUnitaryBorelRadical n _) (OddUnitaryIntegralPoints n v) fun g => ∫ x, phi J W f (uX x * g) ∂semilocalVectorHaarMeasure n v := by
    rw [OddUnitaryWhittakerIntegral]; simp only [whittaker_mul_extendByZero_eq_integral hWh]
  have e2 : EvenUnitaryZetaIntegral (subgroupAverage J W) f = doubleCosetIntegral (EvenUnitaryBorelRadical n _) (EvenUnitaryIntegralPoints n v) fun h => ∫ j : J, phi J W f (emb h * j.1) ∂normalizedHaar J univ := by
    rw [EvenUnitaryZetaIntegral]; simp only [subgroupAverage_mul_eq_integral hJ]
  rw [e1, e2]
  have b2 : ((normalizedHaar (LocalEvenUnitary n v) (EvenUnitaryIntegralPoints n v) {h | emb h ∈ J}).toReal : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (ENNReal.toReal_pos b0 b1).ne'
  push_cast
  field_simp
  linear_combination -this
end UnitaryLift
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.SphericalIntertwiner
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
theorem sec_val {P : Submodule ℂ (FnL n v)} {f : LocalEvenUnitary n v → FnL n v} (hf : IsSec P 0 f) (a : LocalSiegelLevi n v) (b x) :
    f (mH a * nH b * x) = ((abA a : ℂ) ^ ((n : ℂ) / 2)) • rt a (f x) := by
  rw [hf.2.1, zero_add]
theorem sph_val {W : FnL n v} {f : LocalEvenUnitary n v → FnL n v} (hf : IsSph W f) (a : LocalSiegelLevi n v) (b) {k} (hk : k ∈ EvenUnitaryIntegralPoints n v) :
    f (mH a * nH b * k) = ((abA a : ℂ) ^ ((n : ℂ) / 2)) • rt a W := by
  rw [sec_val hf.1, hf.2 k hk]
theorem sph_right (h : IsUnramifiedAdditiveDatum ψ) {W : FnL n v} {f : LocalEvenUnitary n v → FnL n v} (hf : IsSph W f) (x) {k} (hk : k ∈ EvenUnitaryIntegralPoints n v) :
    f (x * k) = f x := by
  obtain ⟨a, b, k', hk', rfl⟩ := iwasawa_evenUnitary h x
  rw [mul_assoc, sph_val hf a b (mul_mem hk' hk), sph_val hf a b hk']
theorem skewCongruenceAction_eq_skewConj (c : LocalSiegelLevi n v) (b : Skew n (SemilocalCompletion v)) : Rat.skewCongruenceAction c b = skC c.val b := rfl
theorem isSec_apply_nH_mul_mH {P : Submodule ℂ (FnL n v)} {f : LocalEvenUnitary n v → FnL n v} (hf : IsSec P 0 f) (c : LocalSiegelLevi n v) (x) (b) (a) :
    f ((w0 n _)⁻¹ * nH b * (mH c * x)) (dSign n _ * stU a) =
      ((abA c : ℂ)⁻¹ ^ ((n : ℂ) / 2)) * f ((w0 n _)⁻¹ * nH (Rat.skewCongruenceAction c⁻¹ b) * x) (dSign n _ * stU (a * c)) := by
  have e : (w0 n (SemilocalCompletion v))⁻¹ * nH b * (mH c * x) = mH (stU c) * nH 0 * ((w0 n _)⁻¹ * nH (Rat.skewCongruenceAction c⁻¹ b) * x) := by
    rw [siegelUnipotent_zero₄, mul_one, w0_inv, ← mul_assoc, mul_assoc (w0 n _), evenUnipotent_mul_evenLevi, ← mul_assoc, antidiagWeyl_mul_siegelLevi, skewCongruenceAction_eq_skewConj]
    simp only [mul_assoc]
  rw [e, sec_val hf, Pi.smul_apply, smul_eq_mul, absDet_outerInvolution, Complex.ofReal_inv]
  simp only [rt, mul_assoc, outerInvolution_mul]
theorem Mint_mH_mul (h : IsUnramifiedAdditiveDatum ψ) {P : Submodule ℂ (FnL n v)} {f : LocalEvenUnitary n v → FnL n v} (hf : IsSec P 0 f) (c : LocalSiegelLevi n v) (x a) :
    SiegelIntertwiningIntegral f (mH c * x) a = ((abA c : ℂ)⁻¹ ^ ((n : ℂ) / 2)) * ((abA c ^ n : ℝ) : ℂ) * SiegelIntertwiningIntegral f x (a * c) := by
  obtain ⟨u, hu⟩ := Rat.skew_unit h
  simp only [SiegelIntertwiningIntegral]
  rw [show (fun b => f ((w0 n _)⁻¹ * nH b * (mH c * x)) (dSign n _ * stU a)) = fun b =>
    ((abA c : ℂ)⁻¹ ^ ((n : ℂ) / 2)) * f ((w0 n _)⁻¹ * nH (Rat.skewCongruenceAction c⁻¹ b) * x) (dSign n _ * stU (a * c)) from
    funext fun b => isSec_apply_nH_mul_mH hf c x b a, integral_const_mul, Rat.integral_skewCongruenceAction u hu c⁻¹ (fun b => f ((w0 n _)⁻¹ * nH b * x) (dSign n _ * stU (a * c))), absDet_inv₂]
  push_cast; rw [inv_pow, inv_inv]; ring
theorem integrable_intertwining_siegelLevi_iff (h : IsUnramifiedAdditiveDatum ψ) {P : Submodule ℂ (FnL n v)} {f : LocalEvenUnitary n v → FnL n v} (hf : IsSec P 0 f) (c : LocalSiegelLevi n v) (x a) :
    Integrable (fun b => f ((w0 n _)⁻¹ * nH b * (mH c * x)) (dSign n _ * stU a)) (volU n v) ↔
      Integrable (fun b => f ((w0 n _)⁻¹ * nH b * x) (dSign n _ * stU (a * c))) (volU n v) := by
  obtain ⟨u, hu⟩ := Rat.skew_unit h
  rw [show (fun b => f ((w0 n _)⁻¹ * nH b * (mH c * x)) (dSign n _ * stU a)) = fun b =>
    ((abA c : ℂ)⁻¹ ^ ((n : ℂ) / 2)) * f ((w0 n _)⁻¹ * nH (Rat.skewCongruenceAction c⁻¹ b) * x) (dSign n _ * stU (a * c)) from
    funext fun b => isSec_apply_nH_mul_mH hf c x b a, integrable_const_mul_iff (isUnit_iff_ne_zero.2 (Complex.cpow_ne_zero_iff.2 (.inl (inv_ne_zero (by exact_mod_cast (absDet_pos₃ c).ne'))))), Rat.integrable_skewCongruenceAction_iff u hu c⁻¹
    (F := fun b => f ((w0 n _)⁻¹ * nH b * x) (dSign n _ * stU (a * c)))]
theorem intertwiningIntegrand_siegelUnipotent_mul (f : LocalEvenUnitary n v → FnL n v) (β : Skew n (SemilocalCompletion v)) (x) (a : LocalSiegelLevi n v) (b) :
    f ((w0 n _)⁻¹ * nH b * (nH β * x)) a = f ((w0 n _)⁻¹ * nH (b + β) * x) a := by
  rw [nH_add]; simp only [mul_assoc]
theorem Mint_nH_mul (f : LocalEvenUnitary n v → FnL n v) (β : Skew n (SemilocalCompletion v)) (x a) : SiegelIntertwiningIntegral f (nH β * x) a = SiegelIntertwiningIntegral f x a := by
  simp only [SiegelIntertwiningIntegral, intertwiningIntegrand_siegelUnipotent_mul]
  exact integral_add_right_eq_self (fun b => f ((w0 n _)⁻¹ * nH b * x) (dSign n _ * stU a)) β
theorem integrable_intertwining_siegelUnipotent_iff (f : LocalEvenUnitary n v → FnL n v) (β : Skew n (SemilocalCompletion v)) (x a) :
    Integrable (fun b => f ((w0 n _)⁻¹ * nH b * (nH β * x)) a) (volU n v) ↔
      Integrable (fun b => f ((w0 n _)⁻¹ * nH b * x) a) (volU n v) := by
  simp only [intertwiningIntegrand_siegelUnipotent_mul]
  exact ⟨fun h => by simpa using h.comp_add_right (-β), fun h => h.comp_add_right β⟩
theorem Mint_mul_of_mem_KH (h : IsUnramifiedAdditiveDatum ψ) {W : FnL n v} {f : LocalEvenUnitary n v → FnL n v} (hf : IsSph W f) (x) {k} (hk : k ∈ EvenUnitaryIntegralPoints n v) (a) :
    SiegelIntertwiningIntegral f (x * k) a = SiegelIntertwiningIntegral f x a := by
  simp only [SiegelIntertwiningIntegral, ← mul_assoc, sph_right h hf _ hk]
theorem arg_gen {P : Submodule ℂ (FnL n v)} {f : LocalEvenUnitary n v → FnL n v} (hf : IsSec P 0 f) (c : LocalSiegelLevi n v) (x) (b) (a) :
    f ((w0 n _)⁻¹ * nH b * (mH c * x)) a =
      ((abA c : ℂ)⁻¹ ^ ((n : ℂ) / 2)) * f ((w0 n _)⁻¹ * nH (Rat.skewCongruenceAction c⁻¹ b) * x) (a * stU c) := by
  have e : (w0 n (SemilocalCompletion v))⁻¹ * nH b * (mH c * x) = mH (stU c) * nH 0 * ((w0 n _)⁻¹ * nH (Rat.skewCongruenceAction c⁻¹ b) * x) := by
    rw [siegelUnipotent_zero₄, mul_one, w0_inv, ← mul_assoc, mul_assoc (w0 n _), evenUnipotent_mul_evenLevi, ← mul_assoc, antidiagWeyl_mul_siegelLevi, skewCongruenceAction_eq_skewConj]
    simp only [mul_assoc]
  rw [e, sec_val hf, Pi.smul_apply, smul_eq_mul, absDet_outerInvolution, Complex.ofReal_inv]; rfl
theorem int_gen (h : IsUnramifiedAdditiveDatum ψ) {P : Submodule ℂ (FnL n v)} {f : LocalEvenUnitary n v → FnL n v} (hf : IsSec P 0 f) (c : LocalSiegelLevi n v) (x a) :
    Integrable (fun b => f ((w0 n _)⁻¹ * nH b * (mH c * x)) a) (volU n v) ↔
      Integrable (fun b => f ((w0 n _)⁻¹ * nH b * x) (a * stU c)) (volU n v) := by
  obtain ⟨u, hu⟩ := Rat.skew_unit h
  rw [show (fun b => f ((w0 n _)⁻¹ * nH b * (mH c * x)) a) = fun b =>
    ((abA c : ℂ)⁻¹ ^ ((n : ℂ) / 2)) * f ((w0 n _)⁻¹ * nH (Rat.skewCongruenceAction c⁻¹ b) * x) (a * stU c) from
    funext fun b => arg_gen hf c x b a, integrable_const_mul_iff (isUnit_iff_ne_zero.2
    (Complex.cpow_ne_zero_iff.2 (.inl (inv_ne_zero (by exact_mod_cast (absDet_pos₃ c).ne'))))),
    Rat.integrable_skewCongruenceAction_iff u hu c⁻¹ (F := fun b => f ((w0 n _)⁻¹ * nH b * x) (a * stU c))]
theorem cpow_fac (r : ℝ) (hr : 0 < r) (n : ℕ) :
    ((r : ℂ)⁻¹ ^ ((n : ℂ) / 2)) * ((r ^ n : ℝ) : ℂ) = (r : ℂ) ^ ((n : ℂ) / 2) := by
  have r0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have t : (r : ℂ) ^ (n : ℂ) = (r : ℂ) ^ ((n : ℂ) / 2) * (r : ℂ) ^ ((n : ℂ) / 2) := by
    rw [← Complex.cpow_add _ _ r0]; ring_nf
  rw [Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg hr.le]; exact Real.pi_pos.ne), Complex.ofReal_pow,
    ← Complex.cpow_natCast, t, ← mul_assoc, inv_mul_cancel₀ (Complex.cpow_ne_zero_iff.2 (.inl r0)), one_mul]
theorem reduce (h : IsUnramifiedAdditiveDatum ψ) {W W' : FnL n v} {f f' : LocalEvenUnitary n v → FnL n v} (hf : IsSph W f) (hf' : IsSph W' f')
    {c1 c2 : ℂ} (H : ∀ a, c1 * SiegelIntertwiningIntegral f 1 a = c2 * W' a) (x a) : c1 * SiegelIntertwiningIntegral f x a = c2 * f' x a := by
  obtain ⟨c, β, k, hk, rfl⟩ := iwasawa_evenUnitary h x
  rw [sph_val hf' c β hk, Pi.smul_apply, smul_eq_mul, mul_assoc, Mint_mH_mul h hf.1, Mint_nH_mul, ← one_mul k,
    Mint_mul_of_mem_KH h hf _ hk, cpow_fac _ (absDet_pos₃ c), ← mul_assoc, mul_comm c1, mul_assoc, H]
  simp only [rt]; ring
theorem reduce_int (h : IsUnramifiedAdditiveDatum ψ) {W : FnL n v} {f : LocalEvenUnitary n v → FnL n v} (hf : IsSph W f)
    (H : ∀ a, Integrable (fun b => f ((w0 n _)⁻¹ * nH b) a) (volU n v)) (x a) :
    Integrable (fun b => f ((w0 n _)⁻¹ * nH b * x) a) (volU n v) := by
  obtain ⟨c, β, k, hk, rfl⟩ := iwasawa_evenUnitary h x
  rw [mul_assoc, int_gen h hf.1, integrable_intertwining_siegelUnipotent_iff]
  simp only [sph_right h hf _ hk]
  exact H (a * stU c)
end UnitaryLift.SphericalIntertwiner
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.CasselmanShalikaAveraging
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
open UnitaryLift.SphericalIntertwiner
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
abbrev xb (b : Skew n (SemilocalCompletion v)) : LocalEvenUnitary n v := (w0 n _)⁻¹ * nH b
theorem arg_K (h : IsUnramifiedAdditiveDatum ψ) {W : FnL n v} {f : LocalEvenUnitary n v → FnL n v} (hf : IsSph W f) {c : LocalSiegelLevi n v} (hc : c ∈ SemilocalIntegralGL (Fin n) v)
    (b : Skew n (SemilocalCompletion v)) (a : LocalSiegelLevi n v) : f (xb b) a = f (xb (Rat.skewCongruenceAction c⁻¹ b)) (a * stU c) := by
  have e := arg_gen hf.1 c 1 b a
  rw [mul_one, mul_one, sph_right h hf _ (evenLevi_mem_evenIntegralSubgroup_iff.2 hc), absDet_eq_one_of_mem_integralGL hc] at e
  simpa using e
theorem measurePreserving_skewCongruenceAction (h : IsUnramifiedAdditiveDatum ψ) {c : LocalSiegelLevi n v} (hc : c ∈ SemilocalIntegralGL (Fin n) v) : MeasurePreserving (Rat.skewCongruenceAction c) (volU n v) (volU n v) := by
  obtain ⟨u, hu⟩ := Rat.skew_unit h
  have := (matrixVolume_isAddHaarMeasure_and_integral_eq_one (n := n) (v := v)).1
  refine ⟨(Rat.skewCongruenceEquiv c).continuous.measurable, ?_⟩
  rw [Rat.haar_map_skewCongruenceAction u hu, absDet_eq_one_of_mem_integralGL hc]; simp
theorem int_K (h : IsUnramifiedAdditiveDatum ψ) {W : FnL n v} {f : LocalEvenUnitary n v → FnL n v} (hf : IsSph W f) {k : LocalSiegelLevi n v} (hk : k ∈ SemilocalIntegralGL (Fin n) v)
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (H : ℂ → X) (a : LocalSiegelLevi n v) :
    ∫ b, H (f (xb b) (a * k)) ∂volU n v = ∫ b, H (f (xb b) a) ∂volU n v := by
  have hc : stU k ∈ SemilocalIntegralGL (Fin n) v := outerInvolution_mem_integralGL_iff.2 hk
  have hc' : (stU k)⁻¹ ∈ SemilocalIntegralGL (Fin n) v := inv_mem hc
  have e := (measurePreserving_skewCongruenceAction h hc').integral_comp (Rat.skewCongruenceEquiv _).toHomeomorph.measurableEmbedding (fun b => H (f (xb b) (a * k)))
  rw [← e]
  refine integral_congr_ae (.of_forall fun b => ?_)
  show H _ = H _
  rw [arg_K h hf hc b a, outerInvolution_outerInvolution]
theorem integrable_K (h : IsUnramifiedAdditiveDatum ψ) {W : FnL n v} {f : LocalEvenUnitary n v → FnL n v} (hf : IsSph W f) {k : LocalSiegelLevi n v} (hk : k ∈ SemilocalIntegralGL (Fin n) v)
    (a : LocalSiegelLevi n v) : Integrable (fun b => f (xb b) (a * k)) (volU n v) ↔ Integrable (fun b => f (xb b) a) (volU n v) := by
  have hc : stU k ∈ SemilocalIntegralGL (Fin n) v := outerInvolution_mem_integralGL_iff.2 hk
  have hc' : (stU k)⁻¹ ∈ SemilocalIntegralGL (Fin n) v := inv_mem hc
  have e := (measurePreserving_skewCongruenceAction h hc').integrable_comp_emb (Rat.skewCongruenceEquiv _).toHomeomorph.measurableEmbedding (g := fun b => f (xb b) (a * k))
  rw [← e]
  have ef : ((fun b => f (xb b) (a * k)) ∘ Rat.skewCongruenceAction (stU k)⁻¹) = fun b : Skew n (SemilocalCompletion v) => f (xb b) a := funext fun b => by
    show _ = f (xb b) a
    rw [arg_K h hf hc b a, outerInvolution_outerInvolution]; rfl
  rw [ef]
theorem continuous_of_mul_right_invariant_isOpen {G X : Type} [Group G] [TopologicalSpace G] [ContinuousMul G] [TopologicalSpace X] {U : Set G}
    (hU : IsOpen U) (h1 : (1 : G) ∈ U) {F : G → X} (hF : ∀ k ∈ U, ∀ a, F (a * k) = F a) : Continuous F :=
  continuous_iff_continuousAt.2 fun a => by
    have c : Continuous fun x : G => a⁻¹ * x := by fun_prop
    have : (fun x : G => a⁻¹ * x) ⁻¹' U ∈ 𝓝 a := (hU.preimage c).mem_nhds (by simpa using h1)
    refine (continuousAt_const (y := F a)).congr (Filter.eventually_of_mem this fun x hx => ?_)
    have := hF _ hx a
    rw [mul_inv_cancel_left] at this
    exact this.symm
theorem W_cont {W : FnL n v} (hW : ∀ k ∈ SemilocalIntegralGL (Fin n) v, rt k W = W) : Continuous W :=
  continuous_of_mul_right_invariant_isOpen isOpen_semilocalIntegralGL (one_mem _) fun k hk a => congrFun (hW k hk) a
theorem sec_cont (h : IsUnramifiedAdditiveDatum ψ) {W : FnL n v} {f : LocalEvenUnitary n v → FnL n v} (hf : IsSph W f)
    (hW : ∀ k ∈ SemilocalIntegralGL (Fin n) v, rt k W = W) (x : LocalEvenUnitary n v) : Continuous (f x) := by
  obtain ⟨a, b, k, hk, rfl⟩ := iwasawa_evenUnitary h x
  rw [show f (mH a * nH b * k) = fun g => ((abA a : ℂ) ^ ((n : ℂ) / 2)) * W (g * a) from by
    rw [sph_val hf a b hk]; rfl]
  exact continuous_const.mul ((W_cont hW).comp (continuous_id.mul continuous_const))
variable {T : Type} [TopologicalSpace T] [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T]
theorem joint_cont (h : IsUnramifiedAdditiveDatum ψ) {W : FnL n v} {f : LocalEvenUnitary n v → FnL n v} (hf : IsSph W f)
    (hW : ∀ k ∈ SemilocalIntegralGL (Fin n) v, rt k W = W) {κ : T → LocalSiegelLevi n v} (hκ : Continuous κ) (g : LocalSiegelLevi n v) :
    Continuous fun p : Skew n (SemilocalCompletion v) × T => f (xb p.1) (g * κ p.2) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  have c0 : Continuous fun q : Skew n (SemilocalCompletion v) × T => f (xb p.1) (g * κ q.2) :=
    (sec_cont h hf hW _).comp (continuous_const.mul (hκ.comp continuous_snd))
  have c1 : Continuous fun q : Skew n (SemilocalCompletion v) × T => (xb p.1)⁻¹ * xb q.1 :=
    continuous_const.mul (continuous_const.mul (continuous_siegelUnipotent₃.comp continuous_fst))
  have : (fun q : Skew n (SemilocalCompletion v) × T => (xb p.1)⁻¹ * xb q.1) ⁻¹' (EvenUnitaryIntegralPoints n v : Set (LocalEvenUnitary n v)) ∈ 𝓝 p :=
    (isOpen_evenIntegralSubgroup.preimage c1).mem_nhds (by simp [one_mem])
  refine c0.continuousAt.congr (Filter.eventually_of_mem this fun q hq => ?_)
  have := sph_right h hf (xb p.1) hq
  rw [mul_inv_cancel_left] at this
  simp only [this]
theorem avg_swap (h : IsUnramifiedAdditiveDatum ψ) {W : FnL n v} {f : LocalEvenUnitary n v → FnL n v} (hf : IsSph W f)
    (hW : ∀ k ∈ SemilocalIntegralGL (Fin n) v, rt k W = W) (P : Measure T) [IsProbabilityMeasure P] {κ : T → LocalSiegelLevi n v}
    (hκ : Continuous κ) (hK : ∀ t, κ t ∈ SemilocalIntegralGL (Fin n) v) (g : LocalSiegelLevi n v)
    (hi : Integrable (fun b => f (xb b) g) (volU n v)) :
    Integrable (fun b => ∫ t, f (xb b) (g * κ t) ∂P) (volU n v) ∧
      ∫ b, ∫ t, f (xb b) (g * κ t) ∂P ∂volU n v = ∫ b, f (xb b) g ∂volU n v := by
  have := (matrixVolume_isAddHaarMeasure_and_integral_eq_one (n := n) (v := v)).1
  have c := joint_cont h hf hW hκ g
  have m : AEStronglyMeasurable (fun p : Skew n (SemilocalCompletion v) × T => f (xb p.1) (g * κ p.2)) ((volU n v).prod P) :=
    c.aestronglyMeasurable
  have I : Integrable (fun p : Skew n (SemilocalCompletion v) × T => f (xb p.1) (g * κ p.2)) ((volU n v).prod P) := by
    refine (integrable_prod_iff' m).2 ⟨.of_forall fun t => (integrable_K h hf (hK t) g).2 hi, ?_⟩
    rw [show (fun t => ∫ b, ‖f (xb b) (g * κ t)‖ ∂volU n v) = fun _ => ∫ b, ‖f (xb b) g‖ ∂volU n v from
      funext fun t => int_K h hf (hK t) (fun z => ‖z‖) g]
    exact integrable_const _
  refine ⟨I.integral_prod_left, ?_⟩
  rw [integral_integral_swap (f := fun b t => f (xb b) (g * κ t)) I]
  rw [show (fun t => ∫ b, f (xb b) (g * κ t) ∂volU n v) = fun _ => ∫ b, f (xb b) g ∂volU n v from
    funext fun t => int_K h hf (hK t) id g]
  simp
end UnitaryLift.CasselmanShalikaAveraging
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnipotentQuotientIntegral₂
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
open UnitaryLift.SectionExtensionByZero
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
  {J : Subgroup (LocalOddUnitary n v)} {f : LocalEvenUnitary n v → FnL n v} {θ : SemilocalCompletion v} (hθ : θ + star θ = 1)
theorem uT_zero_eq_one : uT hθ (0 : Fin n → SemilocalCompletion v) = 1 := (oddUnipotent_congr₂ rfl (by simp)).trans oddUnipotent_zero
theorem emb_siegelUnipotent_mul_heisenberg_comm (c : Skew n (SemilocalCompletion v)) (x : Fin n → SemilocalCompletion v) : emb (nH c) * uX x = uX x * emb (nH c) := by
  obtain ⟨h, e⟩ := radicalSection_eq_oddUnipotent x
  rw [e]; exact emb_evenUnipotent_comm_oddUnipotent _ _ _ _
theorem exists_uT_eq_emb_nH_mul_uX (x : Fin n → SemilocalCompletion v) : ∃ c : Skew n (SemilocalCompletion v), uT hθ x = emb (nH c) * uX x := by
  obtain ⟨c, -, e⟩ := exists_oddUnipotent_eq_vectorUnipotent_mul x (-(θ • vecMulVec (star x) x)) (by
    ext i j
    simp only [Matrix.add_apply, conjTranspose_apply, Matrix.neg_apply, vecMulVec_apply, Pi.star_apply,
      Matrix.smul_apply, smul_eq_mul, star_neg, star_mul', star_star]
    linear_combination (-(star (x i) * x j)) * hθ)
  exact ⟨c, e.trans (emb_siegelUnipotent_mul_heisenberg_comm c x).symm⟩
theorem exists_uX_mul_uT_eq_emb_nH_mul_uX_add (x y : Fin n → SemilocalCompletion v) : ∃ c : Skew n (SemilocalCompletion v), uX x * uT hθ y = emb (nH c) * uX (x + y) := by
  obtain ⟨c, e⟩ := exists_uT_eq_emb_nH_mul_uX hθ y
  obtain ⟨c', e'⟩ := radicalSection_mul x y
  refine ⟨c + c', ?_⟩
  rw [e, ← mul_assoc, ← emb_siegelUnipotent_mul_heisenberg_comm, mul_assoc, e', ← emb_siegelUnipotent_mul_heisenberg_comm, ← mul_assoc, ← map_mul]
  first | rw [nH_add] | rw [← nH_add]
section sec
variable {P : Submodule ℂ (FnL n v)} {s : ℂ}
theorem extendByZero_siegelUnipotent_mul (hf : IsSec P s f) (hJ : ∀ x, emb x ∈ J → rt x f = f) (c : Skew n (SemilocalCompletion v)) (g : LocalOddUnitary n v) :
    sectionExtendByZero J f (emb (nH c) * g) = sectionExtendByZero J f g := by
  have := extendByZero_siegelParabolic_mul hf hJ 1 c g
  have e : abA (1 : LocalSiegelLevi n v) = 1 := by simp [abA]
  simpa [e, rt] using this
theorem extendByZero_heisenberg_add (hf : IsSec P s f) (hJ : ∀ x, emb x ∈ J → rt x f = f) {x y : Fin n → SemilocalCompletion v} {g : LocalOddUnitary n v}
    (hy : g⁻¹ * uT hθ y * g ∈ J) : sectionExtendByZero J f (uX (x + y) * g) = sectionExtendByZero J f (uX x * g) := by
  obtain ⟨c, e⟩ := exists_uX_mul_uT_eq_emb_nH_mul_uX_add hθ x y
  rw [← extendByZero_mul_right hJ (uX x * g) hy, show uX x * g * (g⁻¹ * uT hθ y * g) = uX x * uT hθ y * g by group, e, mul_assoc,
    extendByZero_siegelUnipotent_mul hf hJ]
def UnipotentFourierIntegral (ψ : Psi v) (ff : LocalOddUnitary n v → FnL n v) (a : LocalSiegelLevi n v) (g : LocalOddUnitary n v) : ℂ :=
  ∫ x, ff (uX x * g) a * semilocalAddChar₂ ψ ((eA n _ ᵥ* a.val) ⬝ᵥ star x) ∂semilocalVectorHaarMeasure n v
theorem Ix_extJ_eq_zero_of_psiA_ne_one (hf : IsSec P s f) (hJ : ∀ x, emb x ∈ J → rt x f = f) {y : Fin n → SemilocalCompletion v} {g : LocalOddUnitary n v}
    (hy : g⁻¹ * uT hθ y * g ∈ J) {a : LocalSiegelLevi n v} (hc : semilocalAddChar₂ ψ ((eA n _ ᵥ* a.val) ⬝ᵥ star y) ≠ 1) :
    UnipotentFourierIntegral ψ (sectionExtendByZero J f) a g = 0 := by
  have e : UnipotentFourierIntegral ψ (sectionExtendByZero J f) a g = UnipotentFourierIntegral ψ (sectionExtendByZero J f) a g * semilocalAddChar₂ ψ ((eA n _ ᵥ* a.val) ⬝ᵥ star y) := by
    conv_lhs => rw [UnipotentFourierIntegral, ← integral_add y, ]
    rw [UnipotentFourierIntegral, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [extendByZero_heisenberg_add hθ hf hJ hy, star_add, dotProduct_add, semilocalAddChar_add₂, mul_assoc]
  by_contra h0
  exact hc (mul_left_cancel₀ h0 ((mul_one _).trans e)).symm
end sec
theorem lastRow_torus_dotProduct_star_single (hn : 1 ≤ n) (μ : LocalCocharacter n v) (z : SemilocalCompletion v) :
    (eA n _ ᵥ* (tA μ).val) ⬝ᵥ star (Pi.single ⟨n - 1, by omega⟩ z : Fin n → SemilocalCompletion v) =
      (tU μ ⟨n - 1, by omega⟩).val * star z := by
  classical
  rw [cocharacterTorusElement_eq_diagonal, diagonalGL_val, dotProduct, Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
  · simp [eA, vecMul_diagonal, show n - 1 + 1 = n by omega]
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · simp
theorem norm_single (hn : 1 ≤ n) (z : SemilocalCompletion v) : ‖(Pi.single ⟨n - 1, by omega⟩ z : Fin n → SemilocalCompletion v)‖ ≤ ‖z‖ := by
  classical
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  by_cases h : i = ⟨n - 1, by omega⟩
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]
theorem char_core {w : Ov v} {y : Fv E w.1} (hy : ψ w y ≠ 1) (t : (SemilocalCompletion v)ˣ) :
    ∃ z : SemilocalCompletion v, ‖z‖ ≤ ‖y‖ / ‖evO w t.val‖ ∧ semilocalAddChar₂ ψ (t.val * star z) ≠ 1 := by
  classical
  have ht : evO w t.val ≠ 0 := (t.isUnit.map (evO w)).ne_zero
  let z' : SemilocalCompletion v := mkA (Pi.single (M := fun w : Ov v => Fv E w.1) w (y / evO w t.val))
  have h1 : evO w z' = y / evO w t.val := by simp [z']
  have h2 : ∀ u, u ≠ w → evO u z' = 0 := fun u hu => by simp [z', Pi.single_eq_of_ne hu]
  refine ⟨star z', ?_, ?_⟩
  · rw [norm_star]
    refine semilocalCompletion_norm_le_iff.2 fun u => ?_
    by_cases h : u = w
    · subst h; rw [h1, norm_div]
    · rw [h2 u h, norm_zero]; positivity
  · rw [star_star, semilocalAddChar₂, Finset.prod_eq_single w (fun u _ hu => by rw [map_mul, h2 u hu, mul_zero, AddChar.map_zero_eq_one]; simp)
      (by simp), map_mul, h1, mul_div_cancel₀ _ ht]
    intro h
    exact hy (Circle.ext (by simpa using h))
theorem exists_L (h : IsUnramifiedAdditiveDatum ψ) (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) : ∃ L : ℕ, ∀ (μ : LocalCocharacter n v) (w : Ov v),
    μ w ⟨n - 1, by omega⟩ < -(L : ℤ) → ∃ y : Fin n → SemilocalCompletion v, ‖y‖ ≤ δ ∧
      semilocalAddChar₂ ψ ((eA n _ ᵥ* (tA μ).val) ⬝ᵥ star y) ≠ 1 := by
  have hy : ∀ w : Ov v, ∃ y, ψ w y ≠ 1 := fun w => by
    by_contra hc
    push Not at hc
    exact h.ne w (DFunLike.ext _ _ fun y => by simpa using hc y)
  choose y hy using hy
  set R : ℝ := ∑ w, ‖y w‖
  have hR : ∀ w, ‖y w‖ ≤ R := fun w =>
    Finset.single_le_sum (f := fun w => ‖y w‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ w)
  have R0 : 0 ≤ R := (norm_nonneg _).trans (hR (chosenPlaceAbove₂ v))
  have Q := one_lt_placeResidueCard v
  obtain ⟨L, hL⟩ := exists_nat_gt (R / δ)
  obtain ⟨L', hL'⟩ := pow_unbounded_of_one_lt (R / δ) Q
  refine ⟨L', fun μ w hμ => ?_⟩
  obtain ⟨z, h1, h2⟩ := char_core (hy w) (tU μ ⟨n - 1, by omega⟩)
  refine ⟨_, (norm_single hn z).trans (h1.trans ?_), by rwa [lastRow_torus_dotProduct_star_single hn]⟩
  rw [norm_evalAt_uniformiserPower, _root_.zpow_neg, div_inv_eq_mul]
  have h3 : residueCardAbove v ^ μ w ⟨n - 1, by omega⟩ ≤ (residueCardAbove v ^ L')⁻¹ := by
    rw [← zpow_natCast, ← _root_.zpow_neg]
    exact zpow_le_zpow_right₀ Q.le hμ.le
  have h4 : 0 < residueCardAbove v ^ L' := pow_pos (residueCardAbove_pos₂ v) _
  calc _ ≤ R * (residueCardAbove v ^ L')⁻¹ := by gcongr; exact hR w
    _ ≤ δ := by
      rw [← div_eq_mul_inv, div_le_iff₀ h4]
      rw [div_lt_iff₀ hδ] at hL'
      linarith
theorem exists_odd (h : Odd ψ) (hn : 1 ≤ n) (μ : LocalCocharacter n v) (w : Ov v) (hμ : μ w ⟨n - 1, by omega⟩ < 0) :
    ∃ y : Fin n → SemilocalCompletion v, ‖y‖ ≤ 1 ∧ semilocalAddChar₂ ψ ((eA n _ ᵥ* (tA μ).val) ⬝ᵥ star y) ≠ 1 := by
  obtain ⟨y, hy, hy'⟩ := (h w).2.2
  obtain ⟨z, h1, h2⟩ := char_core hy' (tU μ ⟨n - 1, by omega⟩)
  refine ⟨_, (norm_single hn z).trans (h1.trans ?_), by rwa [lastRow_torus_dotProduct_star_single hn]⟩
  rw [norm_evalAt_uniformiserPower, _root_.zpow_neg, div_inv_eq_mul, qv_placeOver_eq_qE] at *
  have Q := one_lt_placeResidueCard v
  have h3 : residueCardAbove v ^ μ w ⟨n - 1, by omega⟩ ≤ (residueCardAbove v)⁻¹ := by
    rw [← _root_.zpow_neg_one]
    exact zpow_le_zpow_right₀ Q.le (by omega)
  calc _ ≤ residueCardAbove v * (residueCardAbove v)⁻¹ := by gcongr
    _ = 1 := mul_inv_cancel₀ (residueCardAbove_pos₂ v).ne'
theorem level_abs {G Y : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PseudoMetricSpace Y]
    {φ : Y → G} (hφ : Continuous φ) {y0 : Y} (h0 : φ y0 = 1) {K U : Subgroup G} (hK : IsCompact (K : Set G))
    (hU : IsOpen (U : Set G)) : ∃ δ : ℝ, 0 < δ ∧ ∀ k ∈ K, ∀ y, dist y y0 ≤ δ → k⁻¹ * φ y * k ∈ U := by
  have hc : Continuous fun p : G × Y => p.1⁻¹ * φ p.2 * p.1 :=
    (continuous_fst.inv.mul (hφ.comp continuous_snd)).mul continuous_fst
  have ho := hU.preimage hc
  obtain ⟨A, B, hA, hB, h1, h2, h3⟩ := generalized_tube_lemma hK (isCompact_singleton (x := y0)) ho
    (by
      rintro ⟨k, y⟩ ⟨a, b⟩
      obtain rfl : y = y0 := b
      simp [h0, U.one_mem])
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hB y0 (h2 rfl)
  refine ⟨ε / 2, by positivity, fun k hk y hy => h3 (Set.mk_mem_prod (h1 hk) (hb ?_))⟩
  simp only [Metric.mem_ball]
  linarith
theorem level {U : Subgroup (LocalOddUnitary n v)} (hU : IsOpen (U : Set (LocalOddUnitary n v))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k ∈ OddUnitaryIntegralPoints n v, ∀ y : Fin n → SemilocalCompletion v, ‖y‖ ≤ δ → k⁻¹ * uT hθ y * k ∈ U := by
  obtain ⟨δ, h0, h⟩ := level_abs (continuous_radicalSection₂ hθ) (uT_zero_eq_one hθ) (isCompact_oddIntegralSubgroup (n := n) (v := v)) hU
  exact ⟨δ, h0, fun k hk y hy => h k hk y (by simpa using hy)⟩
theorem row_bd (hJK : J ≤ OddUnitaryIntegralPoints n v) {x : Fin n → SemilocalCompletion v} {ε : unitary (SemilocalCompletion v)} {k : LocalOddUnitary n v} (hk : k ∈ OddUnitaryIntegralPoints n v)
    (h : ∃ h : LocalEvenUnitary n v, (emb h)⁻¹ * (uX x * (anisotropicDiagonalElement ε * k)) ∈ J) : ‖x‖ ≤ 1 ∧ ‖ε.1‖ ≤ 1 := by
  obtain ⟨h, hj⟩ := h
  have hκ : (emb h)⁻¹ * (uX x * anisotropicDiagonalElement ε) ∈ OddUnitaryIntegralPoints n v := by
    have := mul_mem (hJK hj) (inv_mem hk)
    simpa [mul_assoc] using this
  have e : ∀ c, mat (uX x * anisotropicDiagonalElement ε) (.inr ()) c = mat ((emb h)⁻¹ * (uX x * anisotropicDiagonalElement ε)) (.inr ()) c := fun c => by
    have := row_emb_mul h ((emb h)⁻¹ * (uX x * anisotropicDiagonalElement ε)) c
    rwa [mul_inv_cancel_left] at this
  have hm := mem_oddUnitaryIntegralPoints_iff.1 hκ
  have h1 : ∀ i, mat (uX x * anisotropicDiagonalElement ε) (.inr ()) (.inl (.inr i)) = x i := fun i => by
    simp [mat_mul, mat_anisotropicUnitary, uX, mat_oddUnipotent, mul_apply, Fintype.sum_sum_type, one_apply]
  have h2 : mat (uX x * anisotropicDiagonalElement ε) (.inr ()) (.inr ()) = ε.1 := by
    simp [mat_mul, mat_anisotropicUnitary, uX, mat_oddUnipotent, mul_apply, Fintype.sum_sum_type, one_apply]
  refine ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_, ?_⟩
  · rw [← h1, e]; exact hm _ _
  · rw [← h2, e]; exact hm _ _
end UnitaryLift.UnipotentQuotientIntegral₂
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnipotentQuotientIntegral₂
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
open UnitaryLift.SectionExtensionByZero
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
  {J : Subgroup (LocalOddUnitary n v)} {f : LocalEvenUnitary n v → FnL n v} {θ : SemilocalCompletion v} (hθ : θ + star θ = 1)
  {P : Submodule ℂ (FnL n v)} {s : ℂ}
theorem zG_apply_one : anisotropicDiagonalElement (n := n) (1 : unitary (SemilocalCompletion v)) = 1 := unitaryGroup_ext_mat (by
  ext (i | i) (j | j) <;> simp [mat_anisotropicUnitary, one_apply, diagonal_apply])
include hθ in
theorem extendByZero_heisenberg_eq_zero_or (h1 : ‖θ‖ ≤ 1) (hJK : J ≤ OddUnitaryIntegralPoints n v) (hf : IsSec P s f) (hJ : ∀ x, emb x ∈ J → rt x f = f)
    (x : Fin n → SemilocalCompletion v) {k : LocalOddUnitary n v} (hk : k ∈ OddUnitaryIntegralPoints n v) :
    sectionExtendByZero J f (uX x * k) = 0 ∨ (‖x‖ ≤ 1 ∧ ∃ h ∈ EvenUnitaryIntegralPoints n v, sectionExtendByZero J f (uX x * k) = f h) := by
  by_cases hx : ∃ h : LocalEvenUnitary n v, (emb h)⁻¹ * (uX x * k) ∈ J
  swap
  · exact .inl (extendByZero_eq_zero hx)
  have hb : ‖x‖ ≤ 1 := (row_bd hJK (ε := 1) hk (by simpa [zG_apply_one] using hx)).1
  obtain ⟨c, e⟩ := exists_uT_eq_emb_nH_mul_uX hθ x
  have e1 : sectionExtendByZero J f (uX x * k) = sectionExtendByZero J f (uT hθ x * k) := by rw [e, mul_assoc, extendByZero_siegelUnipotent_mul hf hJ]
  have hT : uT hθ x ∈ OddUnitaryIntegralPoints n v := by simpa using (uT_mul_emb_nH_mem_KG_iff hθ h1 (b := 0)).2 ⟨hb, by simp⟩
  rw [e1]
  by_cases hy : ∃ h : LocalEvenUnitary n v, (emb h)⁻¹ * (uT hθ x * k) ∈ J
  · obtain ⟨h, hh⟩ := hy
    have : emb h ∈ OddUnitaryIntegralPoints n v := by
      have := mul_mem (mul_mem hT hk) (inv_mem (hJK hh))
      simpa [mul_assoc] using this
    exact .inr ⟨hb, h, emb_mem_oddUnitaryIntegralPoints_iff.1 this, extendByZero_eq_of_mem hJ hh⟩
  · exact .inl (extendByZero_eq_zero hy)
include hθ in
theorem norm_Ix_extJ_le (h1 : ‖θ‖ ≤ 1) (hJK : J ≤ OddUnitaryIntegralPoints n v) (hf : IsSec P s f) (hJ : ∀ x, emb x ∈ J → rt x f = f)
    {a : LocalSiegelLevi n v} {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ h ∈ EvenUnitaryIntegralPoints n v, ‖f h a‖ ≤ M) {k : LocalOddUnitary n v} (hk : k ∈ OddUnitaryIntegralPoints n v) :
    ‖UnipotentFourierIntegral ψ (sectionExtendByZero J f) a k‖ ≤ M := by
  have hm : MeasurableSet {x : Fin n → SemilocalCompletion v | ‖x‖ ≤ 1} := (isOpen_semilocal_vector_closedBall one_pos).measurableSet
  have hI : Integrable (Set.indicator {x : Fin n → SemilocalCompletion v | ‖x‖ ≤ 1} fun _ => M) (semilocalVectorHaarMeasure n v) := by
    refine (integrable_indicator_iff hm).2 (integrableOn_const ?_)
    rw [vectorVolume_unitBall_eq_one]; exact ENNReal.one_ne_top
  have := norm_integral_le_of_norm_le (f := fun x => sectionExtendByZero J f (uX x * k) a *
    semilocalAddChar₂ ψ ((eA n _ ᵥ* a.val) ⬝ᵥ star x)) hI (Eventually.of_forall fun x => ?_)
  · rw [integral_indicator_const _ hm] at this
    simpa [UnipotentFourierIntegral, Measure.real, vectorVolume_unitBall_eq_one] using this
  · rw [norm_mul, norm_semilocalAddChar, mul_one]
    rcases extendByZero_heisenberg_eq_zero_or hθ h1 hJK hf hJ x hk with e | ⟨hx, h, hh, e⟩
    · rw [e]
      by_cases hx : ‖x‖ ≤ 1 <;> simp [hx, Set.indicator, hM0]
    · rw [e, Set.indicator_of_mem (show x ∈ {x : Fin n → SemilocalCompletion v | ‖x‖ ≤ 1} from hx)]
      exact hM h hh
def wt (ς : ℝ) (μ : LocalCocharacter n v) : ℝ := δHi μ * abA (tA μ) ^ (ς + (n : ℝ) / 2)
theorem wt_pos (ς : ℝ) (μ : LocalCocharacter n v) : 0 < wt ς μ := mul_pos (δHi_pos μ) (Real.rpow_pos_of_pos (absDet_pos₃ _) _)
theorem δ_rel (μ : LocalCocharacter n v) : (δG μ ^ 2)⁻¹ * abA (tA μ) = δHi μ := by
  have Q := residueCardAbove_pos₂ v
  simp only [δHi, δG, absDet_torusElement, qv_placeOver_eq_qE, ← Real.rpow_intCast, ← Real.rpow_mul Q.le, ← Real.rpow_sum_of_pos Q]
  rw [← Real.rpow_natCast, ← Real.rpow_mul Q.le, ← Real.rpow_neg Q.le, ← Real.rpow_add Q]
  congr 1
  push_cast
  simp only [Finset.sum_neg_distrib, neg_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun i _ => ?_
  ring
theorem wt_G (ς : ℝ) (μ : LocalCocharacter n v) : (δG μ ^ 2)⁻¹ * abA (tA μ) ^ (ς + 1 + (n : ℝ) / 2) = wt ς μ := by
  rw [wt, ← δ_rel, show ς + 1 + (n : ℝ) / 2 = 1 + (ς + (n : ℝ) / 2) by ring, Real.rpow_add (absDet_pos₃ _), Real.rpow_one,
    mul_assoc]
include hθ in
theorem G_main (h : IsUnramifiedAdditiveDatum ψ) (h1 : ‖θ‖ ≤ 1) (hJK : J ≤ OddUnitaryIntegralPoints n v) (hf : IsSec P s f) (hP : ∀ W ∈ P, WhL ψ W)
    (hJ : ∀ x, emb x ∈ J → rt x f = f) {δ : ℝ}
    (hδ : ∀ k ∈ OddUnitaryIntegralPoints n v, ∀ y : Fin n → SemilocalCompletion v, ‖y‖ ≤ δ → k⁻¹ * uT hθ y * k ∈ J) {ς : ℝ} (hs : s.re = ς)
    (b : LocalCocharacter n v → ℝ≥0∞)
    (hM : ∀ μ : LocalCocharacter n v, (∀ y : Fin n → SemilocalCompletion v, ‖y‖ ≤ δ → semilocalAddChar₂ ψ ((eA n _ ᵥ* (tA μ).val) ⬝ᵥ star y) = 1) →
      ∃ M : ℝ, 0 ≤ M ∧ (∀ h ∈ EvenUnitaryIntegralPoints n v, ‖f h (tA μ)‖ ≤ M) ∧ ENNReal.ofReal (wt ς μ * M) ≤ b μ) :
    doubleCosetNormIntegral (OddUnitaryBorelRadical n _) (OddUnitaryIntegralPoints n v) (sectionWhittakerIntegral ψ (sectionExtendByZero J f)) ≤ ∑' μ, b μ := by
  refine quotientNorm_le_tsum_cells (isClosed_unitaryUnipotentRadical _) isOpen_oddIntegralSubgroup isCompact_oddIntegralSubgroup inferInstance (fun μ => mG (tA μ)) (fun x hx g => ?_)
    (fun g hg => ?_) (fun μ k hk => ?_)
  · rw [a5 hf hP hJ x hx, norm_mul, norm_semilocalAddChar, one_mul]
  · obtain ⟨k, hk, hne⟩ := hg
    obtain ⟨x, hx, μ, ε, k₀, hk₀, rfl⟩ := iwasawa_oddUnitary_borel h g
    have e : x * mG (tA μ) * anisotropicDiagonalElement ε * k₀ * k = x * (mG (tA μ) * (anisotropicDiagonalElement ε * (k₀ * k))) := by group
    rw [e, a5 hf hP hJ x hx, a6 hf hJ] at hne
    have : ∃ x', ∃ h : LocalEvenUnitary n v, (emb h)⁻¹ * (uX x' * (anisotropicDiagonalElement ε * (k₀ * k))) ∈ J := by
      by_contra hc
      push Not at hc
      apply hne
      have : ∀ x', sectionExtendByZero J f (uX x' * (anisotropicDiagonalElement ε * (k₀ * k))) = 0 := fun x' => extendByZero_eq_zero (by
        rintro ⟨h, hh⟩; exact hc x' h hh)
      simp [this]
    obtain ⟨x', hh⟩ := this
    have hε := (row_bd hJK (mul_mem hk₀ hk) hh).2
    exact ⟨μ, x, hx, anisotropicDiagonalElement ε * k₀, mul_mem (zG_mem_oddIntegralSubgroup.2 hε) hk₀, by group⟩
  · by_cases hc : ∀ y : Fin n → SemilocalCompletion v, ‖y‖ ≤ δ → semilocalAddChar₂ ψ ((eA n _ ᵥ* (tA μ).val) ⬝ᵥ star y) = 1
    · obtain ⟨M, hM0, hMb, hb⟩ := hM μ hc
      have hv := conjugateVolume_oddBorelRadical_torus h μ (1 : unitary (SemilocalCompletion v))
      rw [zG_apply_one, mul_one] at hv
      have hp : 0 < δG μ ^ 2 := pow_pos (δG_pos' μ) 2
      rw [hv, ← ENNReal.ofReal_inv_of_pos hp, ← ofReal_norm, ← ENNReal.ofReal_mul (inv_pos.2 hp).le]
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) hb
      rw [a6 hf hJ, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (absDet_pos₃ _), ← wt_G, mul_assoc, ← mul_assoc]
      have e : (s + 1 + (n : ℂ) / 2).re = ς + 1 + (n : ℝ) / 2 := by simp [hs]
      rw [e, mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (absDet_pos₃ _).le _))
        (inv_pos.2 hp).le
      exact norm_Ix_extJ_le hθ h1 hJK hf hJ hM0 hMb hk
    · push Not at hc
      obtain ⟨y, hy, hne⟩ := hc
      have e := Ix_extJ_eq_zero_of_psiA_ne_one (ψ := ψ) hθ hf hJ (hδ k hk y hy) hne
      have : sectionWhittakerIntegral ψ (sectionExtendByZero J f) (mG (tA μ) * k) = 0 := by
        rw [a6 hf hJ]
        rw [UnipotentFourierIntegral] at e
        rw [e, mul_zero]
      simp [this]
theorem dom_lower' (hn : 1 ≤ n) {μ : LocalCocharacter n v} {c : ℤ} {L : ℕ}
    (hd : ∀ w, ∀ i j : Fin n, (j : ℕ) = i + 1 → μ w j - c ≤ μ w i)
    (hL : ∀ w, -(L : ℤ) ≤ μ w ⟨n - 1, by omega⟩) (w i) : -((L + n * c.natAbs : ℕ) : ℤ) ≤ μ w i := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp)
  have := dom_lower (μ := μ w) (hd w) (by have := hL w; rwa [e] at this) i
  push_cast
  exact this
def gc (b0 ς C : ℝ) (n : ℕ) (v : V E) (L : ℕ) (c : ℤ) : ℝ :=
  |C| * residueCardAbove v ^ ((Fintype.card (Ov v) * n : ℝ) * (((L + n * c.natAbs : ℕ) : ℝ) * (|ς| + b0 + 2)))
theorem gc_nonneg (b0 ς C : ℝ) (L : ℕ) (c : ℤ) : 0 ≤ gc b0 ς C n v L c :=
  mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (residueCardAbove_pos₂ v).le _)
theorem prod_modulus_mul_rpow_nonneg (b0 : ℝ) (μ : LocalCocharacter n v) :
    0 ≤ ∏ w, (δnh w.1 (μ w) * qv w.1 ^ (b0 * ∑ i, |(μ w i : ℝ)|)) :=
  Finset.prod_nonneg fun w _ => mul_nonneg (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (residueCard_pos₃ _).le _)
    (Real.rpow_nonneg (residueCard_pos₃ _).le _)
theorem gen_M (hn : 1 ≤ n) {b0 ς C : ℝ} {c : ℤ} {D : ℕ} (hb0 : 0 ≤ b0) (hς : b0 + n + 1 < ς)
    {F : LocalEvenUnitary n v → FnL n v} (hF : ∀ k ∈ EvenUnitaryIntegralPoints n v, SemilocalWhittakerBound b0 C c D (F k)) {L : ℕ} (μ : LocalCocharacter n v)
    (hL : ∀ w, -(L : ℤ) ≤ μ w ⟨n - 1, by omega⟩) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ h ∈ EvenUnitaryIntegralPoints n v, ‖F h (tA μ)‖ ≤ M) ∧ wt ς μ * M ≤ gc b0 ς C n v L c * halfPowMulPoly D (nm μ) := by
  have hg : 0 ≤ halfPowMulPoly D (nm μ) := halfPowMulPoly_nonneg D (cocharacterNorm_nonneg μ)
  have hX := prod_modulus_mul_rpow_nonneg b0 μ
  have hN : (0 : ℝ) ≤ 1 + nm μ := by linarith [cocharacterNorm_nonneg μ]
  by_cases hd : ∀ w, ∀ i j : Fin n, (j : ℕ) = i + 1 → μ w j - c ≤ μ w i
  · refine ⟨|C| * (∏ w, (δnh w.1 (μ w) * qv w.1 ^ (b0 * ∑ i, |(μ w i : ℝ)|))) * (1 + nm μ) ^ D, by positivity,
      fun h hh => ?_, ?_⟩
    · have := ((hF h hh) μ 1 (one_mem _)).2
      rw [mul_one] at this
      refine this.trans ?_
      have := le_abs_self C
      rw [nm]
      gcongr
    · have := Tq_le_rpow_mul_half_pow hb0 hς (L + n * c.natAbs) (fun w i => dom_lower' hn hd hL w i)
      calc _ = |C| * Tq b0 ς μ * (1 + nm μ) ^ D := by rw [Tq, wt]; ring
        _ ≤ |C| * (residueCardAbove v ^ ((Fintype.card (Ov v) * n : ℝ) * (((L + n * c.natAbs : ℕ) : ℝ) * (|ς| + b0 + 2))) *
            (1 / 2 : ℝ) ^ nm μ) * (1 + nm μ) ^ D := by gcongr
        _ = _ := by rw [gc, halfPowMulPoly]; ring
  · refine ⟨0, le_rfl, fun h hh => ?_, by rw [mul_zero]; exact mul_nonneg (gc_nonneg _ _ _ _ _) hg⟩
    by_contra hne
    have h0 : F h (tA μ) ≠ 0 := fun e => hne (by rw [e, norm_zero])
    exact hd ((hF h hh μ 1 (one_mem _)).1 (by rwa [mul_one]))
open Classical in
def bS (μ : LocalCocharacter n v) : ℝ≥0∞ := if μ = 0 then 1 else if ∀ w i, 0 ≤ μ w i then
  ENNReal.ofReal ((1 + nm μ) ^ (n * (n - 1)) * residueCardAbove v ^ (-(3 / 2) * nm μ)) else 0
theorem tsum_bS_le : ∑' μ : LocalCocharacter n v, bS μ ≤ ENNReal.ofReal (1 + Cst n * residueCardAbove v ^ (-3 / 2 : ℝ)) := by
  refine sph_sum _ (by simp [bS]) fun μ h0 hne => ?_
  rw [bS, if_neg h0] at hne ⊢
  split_ifs at hne ⊢ with h1
  · exact ⟨h1, le_rfl⟩
  · exact absurd rfl hne
theorem sph_M (hn : 1 ≤ n) {b0 ς : ℝ} (hς : b0 + n + 1 < ς) {W : FnL n v} (hW : SemilocalWhittakerBound b0 1 0 (n * (n - 1)) W)
    (μ : LocalCocharacter n v) (hL : ∀ w, 0 ≤ μ w ⟨n - 1, by omega⟩) : ENNReal.ofReal (wt ς μ * ‖W (tA μ)‖) ≤ bS μ := by
  classical
  by_cases h0 : W (tA μ) = 0
  · simp [h0]
  have hd := (hW μ 1 (one_mem _)).1 (by rwa [mul_one])
  have hp : ∀ w i, 0 ≤ μ w i := fun w i => by
    have := dom_lower' (L := 0) hn (μ := μ) (c := 0) hd (by simpa using hL) w i
    simpa using this
  have hb := (hW μ 1 (one_mem _)).2
  rw [mul_one] at hb
  have hX := prod_modulus_mul_rpow_nonneg b0 μ
  have hN : (0 : ℝ) ≤ 1 + nm μ := by linarith [cocharacterNorm_nonneg μ]
  have ht := wt_pos ς μ
  have key : wt ς μ * ‖W (tA μ)‖ ≤ (1 + nm μ) ^ (n * (n - 1)) * residueCardAbove v ^ (-(3 / 2) * nm μ) := by
    calc _ ≤ wt ς μ * (1 * (∏ w, (δnh w.1 (μ w) * qv w.1 ^ (b0 * ∑ i, |(μ w i : ℝ)|))) *
          (1 + nm μ) ^ (n * (n - 1))) := by gcongr; exact hb
      _ = Tq b0 ς μ * (1 + nm μ) ^ (n * (n - 1)) := by rw [Tq, wt]; ring
      _ ≤ residueCardAbove v ^ (-(3 / 2) * nm μ) * (1 + nm μ) ^ (n * (n - 1)) := by gcongr; exact Tq_le_rpow_of_nonneg hς hp
      _ = _ := by ring
  rw [bS]
  split_ifs with e
  · subst e
    refine ENNReal.ofReal_le_one.2 (key.trans ?_)
    simp [nm]
  · exact ENNReal.ofReal_le_ofReal key
end UnitaryLift.UnipotentQuotientIntegral₂
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnipotentQuotientIntegral₂
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
open UnitaryLift.SectionExtensionByZero
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
  {J : Subgroup (LocalOddUnitary n v)} {f : LocalEvenUnitary n v → FnL n v} {θ : SemilocalCompletion v} (hθ : θ + star θ = 1)
  {P : Submodule ℂ (FnL n v)} {s : ℂ}
include hθ in
theorem W_supp {W : LocalOddUnitary n v → ℂ} (hS : FSmooth W) (hW : IsUnitaryWhittakerFunction ψ W) : ∃ δ : ℝ, 0 < δ ∧ ∀ (μ : LocalCocharacter n v), ∀ k ∈ OddUnitaryIntegralPoints n v,
    W (mG (tA μ) * k) ≠ 0 → ∀ y : Fin n → SemilocalCompletion v, ‖y‖ ≤ δ → semilocalAddChar₂ ψ ((eA n _ ᵥ* (tA μ).val) ⬝ᵥ star y) = 1 := by
  obtain ⟨U, hU, hUW⟩ := smooth_iff_exists_open_subgroup.1 hS
  obtain ⟨δ, h0, hδ⟩ := level hθ hU
  refine ⟨δ, h0, fun μ k hk hne y hy => ?_⟩
  have e1 := congrFun (hUW _ (hδ k hk y hy)) (mG (tA μ) * k)
  have e2 : mG (tA μ) * k * (k⁻¹ * uT hθ y * k) = uT hθ (y ᵥ* (tA μ).valᴴ) * (mG (tA μ) * k) := by
    rw [← mul_assoc (uT hθ _), ← mG_mul_uT]; group
  rw [rt, e2, hW (uT hθ (y ᵥ* (tA μ).valᴴ)) (oddUnipotent_mem_NG _ _ _)] at e1
  have e3 : whittakerArgument (uT hθ (y ᵥ* (tA μ).valᴴ)) = -((eA n _ ᵥ* (tA μ).val) ⬝ᵥ star y) := by
    rw [uT, whittakerArg_oddUnipotent, dotProduct_star_vecMul_conjTranspose]
  rw [e3, semilocalAddChar_neg, inv_inv] at e1
  exact mul_right_cancel₀ hne (e1.trans (one_mul _).symm)
theorem prob_J (hJo : IsOpen (J : Set (LocalOddUnitary n v))) (hJK : J ≤ OddUnitaryIntegralPoints n v) : IsProbabilityMeasure (normalizedHaar J Set.univ) := by
  have hc : IsCompact (J : Set (LocalOddUnitary n v)) := isCompact_oddIntegralSubgroup.of_isClosed_subset (Subgroup.isClosed_of_isOpen J hJo) hJK
  haveI : CompactSpace J := isCompact_iff_compactSpace.1 hc
  exact ⟨(normalizedHaar_spec_of_isCompact_isOpen (H := J) isCompact_univ isOpen_univ ⟨1, Set.mem_univ _⟩).2⟩
theorem norm_subgroupAverage_norm_le (hJo : IsOpen (J : Set (LocalOddUnitary n v))) (hJK : J ≤ OddUnitaryIntegralPoints n v) {W : LocalOddUnitary n v → ℂ} {C : ℝ} (hC : ∀ g, ‖W g‖ ≤ C)
    (g : LocalOddUnitary n v) : ‖subgroupAverage J (fun g => (‖W g‖ : ℂ)) g‖ ≤ C := by
  haveI := prob_J hJo hJK
  have := norm_integral_le_of_norm_le_const (μ := normalizedHaar J Set.univ) (f := fun j : J => ((‖W (g * j.1)‖ : ℝ) : ℂ)) (C := C)
    (Eventually.of_forall fun j => by simpa using hC _)
  simpa [subgroupAverage, Measure.real] using this
theorem subgroupAverage_norm_eq_zero {W : LocalOddUnitary n v → ℂ} {g : LocalOddUnitary n v} (h : ∀ j ∈ J, W (g * j) = 0) : subgroupAverage J (fun g => (‖W g‖ : ℂ)) g = 0 := by
  have : ∀ j : J, ((‖W (g * j.1)‖ : ℝ) : ℂ) = 0 := fun j => by simp [h j.1 j.2]
  simp [subgroupAverage, this]
theorem subgroupAverage_norm_mul_left {W : LocalOddUnitary n v → ℂ} (hW : IsUnitaryWhittakerFunction ψ W) {x : LocalOddUnitary n v} (hx : x ∈ OddUnitaryBorelRadical n (SemilocalCompletion v)) (g : LocalOddUnitary n v) :
    subgroupAverage J (fun g => (‖W g‖ : ℂ)) (x * g) = subgroupAverage J (fun g => (‖W g‖ : ℂ)) g := by
  have : ∀ j : J, ((‖W (x * g * j.1)‖ : ℝ) : ℂ) = ((‖W (g * j.1)‖ : ℝ) : ℂ) := fun j => by
    rw [mul_assoc, hW x hx, norm_mul, norm_inv, norm_semilocalAddChar, inv_one, one_mul]
  simp only [subgroupAverage, this]
theorem sec_val (hf : IsSec P s f) (a : LocalSiegelLevi n v) (k : LocalEvenUnitary n v) :
    f (mH a * k) 1 = (abA a : ℂ) ^ (s + n / 2) * f k a := by
  have := congrFun (hf.2.1 a 0 k) 1
  simpa [rt, siegelUnipotent_zero₄] using this
theorem sec_left (hf : IsSec P s f) (hP : ∀ W ∈ P, WhL ψ W) {x : LocalEvenUnitary n v} (hx : x ∈ EvenUnitaryBorelRadical n (SemilocalCompletion v)) (h : LocalEvenUnitary n v) :
    ‖f (x * h) 1‖ = ‖f h 1‖ := by
  obtain ⟨u, b, hu, rfl⟩ := mem_evenUnitaryBorelRadical_iff.1 hx
  have e := congrFun (hf.2.1 u b h) 1
  have e2 := hP _ (hf.1 h) u hu 1
  simp only [rt, Pi.smul_apply, one_mul, smul_eq_mul, absDet_eq_one_of_unitriangular hu, Complex.ofReal_one, Complex.one_cpow] at e
  rw [mul_one] at e2
  rw [e, e2, norm_mul, norm_semilocalAddChar, one_mul]
theorem Z_fin (h : IsUnramifiedAdditiveDatum ψ) (hn : 1 ≤ n) (hJo : IsOpen (J : Set (LocalOddUnitary n v))) (hJK : J ≤ OddUnitaryIntegralPoints n v) {b0 ς C : ℝ} {c : ℤ} {D : ℕ}
    (hb0 : 0 ≤ b0) (hς : b0 + n + 1 < ς) (hP : ∀ W ∈ P, WhL ψ W) (hf : IsSec P s f) (hs : s.re = ς)
    (hF : ∀ k ∈ EvenUnitaryIntegralPoints n v, SemilocalWhittakerBound b0 C c D (f k)) {W : LocalOddUnitary n v → ℂ} (hS : FSmooth W) (hW : IsUnitaryWhittakerFunction ψ W) {C₀ : ℝ}
    (hC : ∀ g, ‖W g‖ ≤ C₀) : zetaIntegrandNorm (subgroupAverage J fun g => (‖W g‖ : ℂ)) f < ⊤ := by
  obtain ⟨θ, t1, hθ⟩ := exists_theta h
  obtain ⟨δ, h0, hδ⟩ := W_supp hθ hS hW
  obtain ⟨L, hL⟩ := exists_L h hn h0
  set A := subgroupAverage J fun g => (‖W g‖ : ℂ) with hA
  have C0 : 0 ≤ C₀ := (norm_nonneg _).trans (hC 1)
  let F : LocalEvenUnitary n v → ℂ := fun x => ((‖A (emb x) * f x 1‖ : ℝ) : ℂ)
  have e0 : zetaIntegrandNorm A f = doubleCosetNormIntegral (EvenUnitaryBorelRadical n _) (EvenUnitaryIntegralPoints n v) F := quotientNorm_congr fun x => by simp [F]
  have hinv : ∀ x ∈ EvenUnitaryBorelRadical n (SemilocalCompletion v), ∀ g, F (x * g) = F g := fun x hx g => by
    simp only [F, map_mul, norm_mul, hA, subgroupAverage_norm_mul_left hW (emb_mem_oddUnitaryBorelRadical_iff.2 hx), sec_left hf hP hx]
  have e1 := (quotientIntegral_evenUnitary_eq_tsum h F hinv).1
  set gcc := gc b0 ς C n v L c
  have hg : 0 ≤ gcc := gc_nonneg _ _ _ _ _
  have hterm : ∀ μ : LocalCocharacter n v, ENNReal.ofReal (δHi μ) * ∫⁻ k : EvenUnitaryIntegralPoints n v, ‖F (mH (tA μ) * k.1)‖ₑ ∂normalizedHaar _ Set.univ ≤
      ENNReal.ofReal (C₀ * gcc) * ENNReal.ofReal (halfPowMulPoly D (nm μ)) := fun μ => by
    by_cases hμ : ∀ w, -(L : ℤ) ≤ μ w ⟨n - 1, by omega⟩
    · obtain ⟨M, M0, hM, hb⟩ := gen_M (ς := ς) hn hb0 hς hF μ hμ
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (lintegral_mono (g := fun _ => ENNReal.ofReal (C₀ * gcc) * ENNReal.ofReal (halfPowMulPoly D (nm μ))) fun k => ?_).trans
        (by simp)
      rw [← ENNReal.ofReal_mul (mul_nonneg C0 hg), ← ofReal_norm, ← ENNReal.ofReal_mul (δHi_pos μ).le]
      refine ENNReal.ofReal_le_ofReal ?_
      have e2 : ‖F (mH (tA μ) * k.1)‖ ≤ C₀ * (abA (tA μ) ^ (ς + (n : ℝ) / 2) * M) := by
        simp only [F, Complex.norm_real, norm_norm, norm_mul]
        rw [sec_val hf, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (absDet_pos₃ _)]
        have e : (s + (n : ℂ) / 2).re = ς + (n : ℝ) / 2 := by simp [hs]
        rw [e]
        exact mul_le_mul (norm_subgroupAverage_norm_le hJo hJK hC _) (mul_le_mul_of_nonneg_left (hM k.1 k.2)
          (Real.rpow_nonneg (absDet_pos₃ _).le _)) (mul_nonneg (Real.rpow_nonneg (absDet_pos₃ _).le _) (norm_nonneg _)) C0
      calc _ ≤ δHi μ * (C₀ * (abA (tA μ) ^ (ς + (n : ℝ) / 2) * M)) := by
            have := (δHi_pos μ).le
            gcongr
        _ = C₀ * (wt ς μ * M) := by rw [wt]; ring
        _ ≤ C₀ * (gcc * halfPowMulPoly D (nm μ)) := by gcongr
        _ = _ := by ring
    · have hz : ∀ k : EvenUnitaryIntegralPoints n v, F (mH (tA μ) * k.1) = 0 := fun k => by
        have : A (emb (mH (tA μ) * k.1)) = 0 := subgroupAverage_norm_eq_zero fun j hj => by
          by_contra hne
          rw [map_mul, mul_assoc] at hne
          refine hμ fun w => ?_
          by_contra hlt
          obtain ⟨y, hy, hy'⟩ := hL μ w (by omega)
          exact hy' (hδ μ _ (mul_mem (emb_mem_oddUnitaryIntegralPoints_iff.2 k.2) (hJK hj)) hne y hy)
        simp only [F]
        rw [this, zero_mul, norm_zero, Complex.ofReal_zero]
      simp [hz]
  have := tsum_halfPowMulPoly_ne_top (n := n) (v := v) D
  rw [e0, e1]
  refine (ENNReal.tsum_le_tsum hterm).trans_lt ?_
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top this.lt_top
end UnitaryLift.UnipotentQuotientIntegral₂
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnipotentQuotientIntegral₂
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
open UnitaryLift.SectionExtensionByZero
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
  {J : Subgroup (LocalOddUnitary n v)} {P : Submodule ℂ (FnL n v)} {b0 ς : ℝ} {sg : ℤ} {f : ℂ → LocalEvenUnitary n v → FnL n v}
theorem G_gen (h : IsUnramifiedAdditiveDatum ψ) (hn : 1 ≤ n) (hJo : IsOpen (J : Set (LocalOddUnitary n v))) (hJK : J ≤ OddUnitaryIntegralPoints n v) (hb0 : 0 ≤ b0)
    (hς : b0 + n + 1 < ς) (hP : ∀ W ∈ P, WhL ψ W) (hf : HolSec P b0 sg f)
    (hJ : ∀ s : ℂ, b0 + 1 < sg * s.re → ∀ x, emb x ∈ J → rt x (f s) = f s) :
    ∃ B : ℝ, ∀ s : ℂ, sg * s.re = ς → doubleCosetNormIntegral (OddUnitaryBorelRadical n _) (OddUnitaryIntegralPoints n v) (sectionWhittakerIntegral ψ (sectionExtendByZero J (f s))) ≤ ENNReal.ofReal B := by
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have h1 : b0 + 1 < ς := by linarith
  obtain ⟨θ, t1, hθ⟩ := exists_theta h
  obtain ⟨δ, h0, hδ⟩ := level hθ hJo
  obtain ⟨L, hL⟩ := exists_L h hn h0
  obtain ⟨C, c, D, hCD⟩ := hf.2.2.2 ς h1
  have hg := gc_nonneg (n := n) (v := v) b0 ς C L c
  have hS := tsum_halfPowMulPoly_ne_top (n := n) (v := v) D
  refine ⟨gc b0 ς C n v L c * (∑' μ : LocalCocharacter n v, ENNReal.ofReal (halfPowMulPoly D (nm μ))).toReal, fun s hs => ?_⟩
  have hs' : b0 + 1 < sg * s.re := by rw [hs]; exact h1
  have := G_main hθ h t1 hJK (hf.1 s hs') hP (hJ s hs') hδ (ς := ς) (by simpa using hs)
    (fun μ => ENNReal.ofReal (gc b0 ς C n v L c) * ENNReal.ofReal (halfPowMulPoly D (nm μ))) fun μ hc => by
      have hμ : ∀ w, -(L : ℤ) ≤ μ w ⟨n - 1, by omega⟩ := fun w => by
        by_contra hlt
        obtain ⟨y, hy, hy'⟩ := hL μ w (by omega)
        exact hy' (hc y hy)
      obtain ⟨M, M0, hM, hb⟩ := gen_M (ς := ς) hn hb0 hς (hCD s hs) μ hμ
      exact ⟨M, M0, hM, by rw [← ENNReal.ofReal_mul hg]; exact ENNReal.ofReal_le_ofReal hb⟩
  refine this.trans ?_
  rw [ENNReal.tsum_mul_left, ENNReal.ofReal_mul hg, ENNReal.ofReal_toReal hS]
theorem G_sph (h : IsUnramifiedAdditiveDatum ψ) (hn : 1 ≤ n) (hς : b0 + n + 1 < ς) (ho : Odd ψ) (hP : ∀ W ∈ P, WhL ψ W)
    (hf : HolSec P b0 sg f) (hJ : ∀ s : ℂ, b0 + 1 < sg * s.re → ∀ x, emb x ∈ OddUnitaryIntegralPoints n v → rt x (f s) = f s)
    (hsph : SphSec b0 sg f) {s : ℂ} (hs : sg * s.re = ς) (hs' : b0 + 1 < sg * s.re) :
    doubleCosetNormIntegral (OddUnitaryBorelRadical n _) (OddUnitaryIntegralPoints n v) (sectionWhittakerIntegral ψ (sectionExtendByZero (OddUnitaryIntegralPoints n v) (f s))) ≤ ENNReal.ofReal (1 + Cst n * residueCardAbove v ^ (-3 / 2 : ℝ)) := by
  obtain ⟨W, -, -, hWB, hfW⟩ := hsph
  obtain ⟨θ, t1, hθ⟩ := exists_theta h
  have hδ : ∀ k ∈ OddUnitaryIntegralPoints n v, ∀ y : Fin n → SemilocalCompletion v, ‖y‖ ≤ 1 → k⁻¹ * uT hθ y * k ∈ OddUnitaryIntegralPoints n v := fun k hk y hy => by
    have hT : uT hθ y ∈ OddUnitaryIntegralPoints n v := by simpa using (uT_mul_emb_nH_mem_KG_iff hθ t1 (b := 0)).2 ⟨hy, by simp⟩
    exact mul_mem (mul_mem (inv_mem hk) hT) hk
  refine (G_main hθ h t1 le_rfl (hf.1 s hs') hP (hJ s hs') hδ (ς := ς) (by simpa using hs) bS fun μ hc =>
    ⟨‖W (tA μ)‖, norm_nonneg _, fun h' hh => by rw [hfW s hs' h' hh], sph_M hn hς hWB μ fun w => ?_⟩).trans tsum_bS_le
  by_contra hlt
  obtain ⟨y, hy, hy'⟩ := exists_odd ho hn μ w (by omega)
  exact hy' (hc y hy)
end UnitaryLift.UnipotentQuotientIntegral₂
namespace UnitaryLift
open UnitaryLift.UnipotentQuotientIntegral₂
theorem ext_B (_ : QuotientIntegralFormula) (_ : IwasawaPropertiesAll) : ExtensionL1Bounds := by
  classical
  intro E _ _ _ n v ψ hn h J hJo hJK P b0 sg f ς hsg hb0 hς hP hf hJ
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have h1 : b0 + 1 < ς := by linarith
  obtain ⟨B, hB⟩ := G_gen h hn hJo hJK hb0 hς hP hf hJ
  obtain ⟨C, c, D, hCD⟩ := hf.2.2.2 ς h1
  refine ⟨if J = OddUnitaryIntegralPoints n v ∧ Odd ψ ∧ SphSec b0 sg f then 1 + Cst n * residueCardAbove v ^ (-3 / 2 : ℝ) else B,
    fun a b c => by rw [if_pos ⟨a, b, c⟩], fun s hs => ?_⟩
  have hs' : b0 + 1 < sg * s.re := by rw [hs]; exact h1
  refine ⟨?_, fun W hS hW ⟨C₀, hC⟩ => Z_fin h hn hJo hJK hb0 hς hP (hf.1 s hs') (by simpa using hs) (hCD s hs) hS hW hC⟩
  split_ifs with hc
  · obtain ⟨rfl, ho, hsph⟩ := hc
    exact G_sph h hn hς ho hP hf hJ hsph hs hs'
  · exact hB s hs
end UnitaryLift
end
end
section
noncomputable section
namespace UnitaryLift
theorem tExt (hQ : QuotientIntegralFormula) (hI : IwasawaPropertiesAll) : ExtensionByZeroAll := tExt_of extensionZetaIntegralIdentity_holds (ext_B hQ hI)
end UnitaryLift
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.SphericalIntertwiner
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
  {𝔉 : FamilyOverPlaces n v} {Λ : FunctionalsOverPlaces 𝔉}
structure SphericalLineData (ψ : Psi v) (𝔉 : FamilyOverPlaces n v) (Λ : FunctionalsOverPlaces 𝔉) (du : Bool) (Wd : ZZ 𝔉 → FnL n v) (lam : ZZ 𝔉 → ℂ) :
    Prop where
  lau : LocalFactorsTheory.Laurent (residueCardAbove v) lam
  ne : lam ≠ 0
  sphericalLineIntegralInvariant : ∀ z, ∀ k ∈ SemilocalIntegralGL (Fin n) v, rt k (Wd z) = Wd z
  flat : (fun z => lam z • Wd z) ∈ flatWhittakerFamilies 𝔉 Λ du
  uniq : ∀ F ∈ flatWhittakerFamilies 𝔉 Λ (!du), (∀ z, ∀ k ∈ SemilocalIntegralGL (Fin n) v, rt k (F z) = F z) →
    ∃ c : ℂ, F = fun z => (c * lam z) • dualWhittakerFunction₂ (Wd z)
theorem Mint_smul_apply (c : ℂ) (f : LocalEvenUnitary n v → FnL n v) (x a) : SiegelIntertwiningIntegral (c • f) x a = c * SiegelIntertwiningIntegral f x a := by
  simp only [SiegelIntertwiningIntegral, Pi.smul_apply, smul_eq_mul]; exact integral_const_mul _ _
theorem Mint_one_mul_of_mem_KA (h : IsUnramifiedAdditiveDatum ψ) {W : FnL n v} {f : LocalEvenUnitary n v → FnL n v} (hf : IsSph W f) (a) {k} (hk : k ∈ SemilocalIntegralGL (Fin n) v) :
    SiegelIntertwiningIntegral f 1 (a * k) = SiegelIntertwiningIntegral f 1 a := by
  have e := Mint_mH_mul h hf.1 k 1 a
  rw [mul_one, ← one_mul (mH k), Mint_mul_of_mem_KH h hf 1 (evenLevi_mem_evenIntegralSubgroup_iff.2 hk), absDet_eq_one_of_mem_integralGL hk] at e
  simp only [Complex.ofReal_one, inv_one, Complex.one_cpow, one_pow, one_mul] at e
  exact e.symm
theorem sec_smul {f : LocalEvenUnitary n v → FnL n v} (hf : IsSec ⊤ 0 f) (c : ℂ) :
    IsSec ⊤ 0 (c • f) := by
  refine ⟨fun _ => Submodule.mem_top, fun a b x => ?_, hf.2.2.smul c⟩
  simp only [Pi.smul_apply, hf.2.1, rightTranslate_smul, smul_comm c]
theorem flatSec_sph (h : IsUnramifiedAdditiveDatum ψ) {du : Bool} {Wd : ZZ 𝔉 → FnL n v} {lam : ZZ 𝔉 → ℂ}
    (hfl : (fun z => lam z • Wd z) ∈ flatWhittakerFamilies 𝔉 Λ du) {fo : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v} (hfo : ∀ z, IsSph (Wd z) (fo z)) :
    FlatSec 𝔉 Λ du fun z => lam z • fo z := by
  refine ⟨fun z => sec_smul (hfo z).1 _, fun k hk => ?_, ?_⟩
  · convert hfl using 2 with z
    simp only [Pi.smul_apply, (hfo z).2 k hk]
  · refine isOpen_iff_forall_mem_open.2 fun g hg => ⟨(fun x => g * x) '' (EvenUnitaryIntegralPoints n v : Set (LocalEvenUnitary n v)), ?_,
      (isOpenMap_mul_left g) _ isOpen_evenIntegralSubgroup, ⟨1, one_mem _, mul_one g⟩⟩
    rintro _ ⟨k, hk, rfl⟩ z
    rw [rightTranslate_mul₂, show rt k (lam z • fo z) = lam z • fo z from funext fun x => by
      simp only [rt, Pi.smul_apply, sph_right h (hfo z) x hk]]
    exact hg z
theorem avg_apply {ι : Type} [Fintype ι] (t : ι → LocalSiegelLevi n v) (G : ZZ 𝔉 → FnL n v) (z a) :
    (∑ i, Sec.rtF (t i) G) z a = ∑ i, G z (a * t i) := by
  simp only [Finset.sum_apply, Sec.rtF, rt]
theorem dom_ident (h : IsUnramifiedAdditiveDatum ψ) (hA : FlatFamilyAndSectionProperties ψ 𝔉 Λ) (hR : StRat ψ 𝔉) {du : Bool} {Wd : ZZ 𝔉 → FnL n v}
    {lam : ZZ 𝔉 → ℂ} (hS : SphericalLineData ψ 𝔉 Λ du Wd lam) {fo : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v} (hfo : ∀ z, IsSph (Wd z) (fo z)) :
    ∃ (D L : ZZ 𝔉 → ℂ) (N : ℕ), 0 < N ∧ LocalFactorsTheory.Laurent (residueCardAbove v) D ∧ NonzeroOnDiagonalLines D ∧ LocalFactorsTheory.Laurent (residueCardAbove v) L ∧
      ∀ B : ℝ, ∃ X : ℝ, ∀ z₀ : ZZ 𝔉, (∀ j, |(z₀ j).re| ≤ B) → ∀ s : ℂ, X < dualSignReal du * s.re →
        (∀ x a, Integrable (fun b => lam (fun j => z₀ j + s) *
          fo (fun j => z₀ j + s) ((w0 n _)⁻¹ * nH b * x) a) (volU n v)) ∧
        ∀ a, (N : ℂ) * D (fun j => z₀ j + s) * lam (fun j => z₀ j + s) * SiegelIntertwiningIntegral (fo fun j => z₀ j + s) 1 a =
          L (fun j => z₀ j + s) * lam (fun j => z₀ j + s) * dualWhittakerFunction₂ (Wd fun j => z₀ j + s) a := by
  obtain ⟨D, m, ρ, f', d1, d2, hρ, H⟩ := hR Λ hA du (fun z => lam z • fo z) (flatSec_sph h hS.flat hfo)
  let G : Fin m → ZZ 𝔉 → FnL n v := fun l z => f' l z 1
  have hG : ∀ l, G l ∈ flatWhittakerFamilies 𝔉 Λ (!du) := fun l => (hρ l).2.2.1 1 (one_mem _)
  obtain ⟨ι, _, _, t, ht, hinv⟩ := Sec.avg_fam (hA (!du)).1 (SemilocalIntegralGL (Fin n) v) le_rfl G hG
  have hmem : ∀ l, (∑ i, Sec.rtF (t i) (G l)) ∈ flatWhittakerFamilies 𝔉 Λ (!du) := fun l =>
    Submodule.sum_mem _ fun i _ => (hA (!du)).1.compact_stable _ (hG l) _ (ht i)
  choose c hc using fun l => hS.uniq _ (hmem l) fun z k hk => congrFun (hinv l k hk) z
  refine ⟨D, fun z => ∑ l, c l * ρ l z, Fintype.card ι, Fintype.card_pos, d1, d2,
    LC.lsum _ fun l _ => (LocalFactorsTheory.Laurent.const (c l)).mul (hρ l).1, fun B => ?_⟩
  obtain ⟨X, hX⟩ := H B
  refine ⟨X, fun z₀ hz s hs => ⟨fun x a => by simpa using (hX z₀ hz s hs x a).1, fun a => ?_⟩⟩
  set z : ZZ 𝔉 := fun j => z₀ j + s
  have e : ∀ i, D z * (lam z * SiegelIntertwiningIntegral (fo z) 1 a) = ∑ l, ρ l z * G l z (a * t i) := fun i => by
    have := (hX z₀ hz s hs 1 (a * t i)).2
    rw [Mint_smul_apply, Mint_one_mul_of_mem_KA h (hfo z) a (ht i)] at this
    exact this
  have e2 := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => e i
  rw [Finset.sum_const, Finset.card_univ, Finset.sum_comm] at e2
  simp only [← Finset.mul_sum, ← avg_apply, hc, Pi.smul_apply, smul_eq_mul] at e2
  rw [nsmul_eq_mul] at e2
  rw [Finset.sum_mul, Finset.sum_mul]
  calc _ = (Fintype.card ι : ℂ) * (D z * (lam z * SiegelIntertwiningIntegral (fo z) 1 a)) := by ring
    _ = _ := e2
    _ = _ := Finset.sum_congr rfl fun l _ => by ring
end UnitaryLift.SphericalIntertwiner
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.SphericalIntertwiner
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
  {𝔉 : FamilyOverPlaces n v} {Λ : FunctionalsOverPlaces 𝔉}
theorem dualWhittaker_smul (c : ℂ) (W : FnL n v) : dualWhittakerFunction₂ (c • W) = c • dualWhittakerFunction₂ W := rfl
theorem rt_dualU_of_mem_KA {W : FnL n v} (hW : ∀ k ∈ SemilocalIntegralGL (Fin n) v, rt k W = W) (k) (hk : k ∈ SemilocalIntegralGL (Fin n) v) :
    rt k (dualWhittakerFunction₂ W) = dualWhittakerFunction₂ W := by
  rw [rightTranslate_dualU, hW _ (outerInvolution_mem_integralGL_iff.2 hk)]
theorem dualU_dualU_of_KA_invariant {W : FnL n v} (hW : ∀ k ∈ SemilocalIntegralGL (Fin n) v, rt k W = W) (a) : dualWhittakerFunction₂ (dualWhittakerFunction₂ W) a = W a := by
  rw [dualFunction_dualFunction, centralSign_comm]; exact congrFun (hW _ centralSign_mem_integralGL) a
theorem satakeParameter_ne_zero₂ {χ : ZZ 𝔉} (h1 : ∀ j, ‖χ j‖ = 1) (z : ZZ 𝔉) (w : Ov v) (i : Fin n) : yV 𝔉 χ z w i ≠ 0 := by
  simp only [yV, Fam.y, zc]
  refine mul_ne_zero (fun e => ?_) (Complex.cpow_ne_zero_iff.2 (.inl ?_))
  · have := h1 ⟨w, (𝔉 w).β.blk i⟩
    rw [e, norm_zero] at this
    exact zero_ne_one this
  exact_mod_cast (residueCard_pos₃ w.1).ne'
theorem sph_data (ho : Odd ψ) (hU : IsUnramifiedFamily 𝔉) {χ : ZZ 𝔉} (hχ : IsSat 𝔉 χ) (h1 : ∀ j, ‖χ j‖ = 1) (hΛ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ)
    (hF : ∀ du, FlatWhittakerFamilyProperties ψ 𝔉 Λ du) (hC : CasselmanShalikaFamilies ψ 𝔉) :
    ∃ (W : ZZ 𝔉 → FnL n v) (lam : ZZ 𝔉 → ℂ), (∀ z, IsTensorCasselmanShalika ψ (yV 𝔉 χ z) (W z)) ∧
      (∀ a, LocalFactorsTheory.Laurent (residueCardAbove v) fun z => W z a) ∧
      (∀ z (s : ℂ) a, W (fun j => z j + s) a = (abA a : ℂ) ^ s * W z a) ∧
      (∀ z, (∀ w, Antitone fun i => (zc z w i).re) → lam z ≠ 0) ∧
      ∀ du, SphericalLineData ψ 𝔉 Λ du (fun z => if du then dualWhittakerFunction₂ (W z) else W z) lam := by
  obtain ⟨C1, C2⟩ := hC ho
  obtain ⟨W, lam, c1, c2, c3, c4, c5, c6, c7, c8⟩ := (C2 hU).2 χ Λ hχ hΛ
  have P := fun z => C1 _ (W z) (satakeParameter_ne_zero₂ h1 z) (c1 z)
  have kW : ∀ z, ∀ k ∈ SemilocalIntegralGL (Fin n) v, rt k (W z) = W z := fun z => (P z).2.2.1
  refine ⟨W, lam, c1, c2, c3, fun z hz => ?_, fun du => ?_⟩
  · obtain ⟨F, hF1, hF2⟩ := (hF false).surj z (W z) (c8 z hz).1
    obtain ⟨ι, _, _, t, ht, hinv⟩ := Sec.avg_fam (hF false) (SemilocalIntegralGL (Fin n) v) le_rfl (fun _ : Fin 1 => F) fun _ => hF1
    obtain ⟨c, hc⟩ := c7 _ (Submodule.sum_mem _ fun i _ => (hF false).compact_stable _ hF1 _ (ht i))
      fun z k hk => congrFun (hinv 0 k hk) z
    have e := congrFun (congrFun hc z) 1
    simp only [Finset.sum_apply, rt, hF2, one_mul, Pi.smul_apply, smul_eq_mul] at e
    have e1 : ∀ i, W z (t i) = 1 := fun i => by
      have := congrFun (kW z _ (ht i)) 1
      simp only [rt, one_mul] at this; rw [this]; exact (P z).1
    simp only [e1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, (P z).1] at e
    intro h0
    rw [h0, mul_zero] at e
    exact (Nat.cast_ne_zero.2 Fintype.card_pos.ne') e
  cases du
  · refine ⟨c4, c5, fun z => kW z, c6, fun F hF' hK => ?_⟩
    obtain ⟨c, hc⟩ := c7 _ ((hF true).dual F hF') fun z k hk => rt_dualU_of_mem_KA (hK z) k hk
    refine ⟨c, funext fun z => funext fun a => ?_⟩
    rw [← dualU_dualU_of_KA_invariant (hK z) a, show dualWhittakerFunction₂ (F z) = (c * lam z) • W z from congrFun hc z]; rfl
  · refine ⟨c4, c5, fun z => rt_dualU_of_mem_KA (kW z), ?_, fun F hF' hK => ?_⟩
    · simpa only [dualWhittaker_smul, if_true, Bool.not_false] using (hF false).dual _ c6
    · obtain ⟨c, hc⟩ := c7 F hF' hK
      refine ⟨c, funext fun z => ?_⟩
      simp only [if_true, (P z).2.2.2.2.1, hc]
end UnitaryLift.SphericalIntertwiner
end
end
