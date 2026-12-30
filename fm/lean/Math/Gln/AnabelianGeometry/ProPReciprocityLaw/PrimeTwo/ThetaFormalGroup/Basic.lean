import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.CoordinateStatements
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Model.Taylor
import Gln.AnabelianGeometry.ProPReciprocityLaw.Reduction.Isotypic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Model
open Matrix MvPowerSeries ProP.Family
open ProP.Count (Mat firstKind)
open ProP.Comparison (HasTaylor hasTaylor hasTaylor_const)
open Reduction (riemannTheta dotProduct_riemannForm_mulVec periods_mulVec)
open Reduction.Fock (toReal riemannForm_swap)

variable {ι : ℂ ≃+* ℂ_[2]} {d d' g g' k l : ℕ} {Ω : Mat g ℂ} {Ω' : Mat g' ℂ} {B B' : Mat (g + g) ℤ}
  {f u : (Fin (g + g) → ℂ) → ℂ}

theorem toComplex_apply (x : Fin d → ℚ) (i) : toComplex x i = x i := rfl

theorem toComplex_mulVec (φ : Matrix (Fin d') (Fin d) ℤ) (x : Fin d → ℚ) :
    toComplex (φ.map Int.cast *ᵥ x) = φ.map Int.cast *ᵥ toComplex x := by
  ext
  simp [toComplex_apply, mulVec, dotProduct]

theorem analyticAt_mulVec (A : Matrix (Fin d') (Fin d) ℂ) (x) : AnalyticAt ℂ (A *ᵥ ·) x :=
  A.mulVecLin.toContinuousLinearMap.analyticAt x

theorem cocycle_ne_zero (B : Mat d ℤ) (a x) : cocycle B a x ≠ 0 := Complex.exp_ne_zero _

theorem cocycle_add (B B' : Mat d ℤ) (a x) : cocycle (B + B') a x = cocycle B a x * cocycle B' a x := by
  simp [cocycle, Matrix.map_add, add_mulVec, mul_add, Complex.exp_add]

theorem cocycle_add_right (B : Mat d ℤ) (a x y) : cocycle B a (x + y) = cocycle B a x * cocycle B a y := by
  simp [cocycle, mulVec_add, mul_add, Complex.exp_add]

theorem cocycle_pullback (B : Mat d' ℤ) (φ : Matrix (Fin d') (Fin d) ℤ) (a x) :
    cocycle (φᵀ * B * φ) a x = cocycle B (φ.map Int.cast *ᵥ a) (φ.map Int.cast *ᵥ x) := by
  simp only [cocycle, ← Int.coe_castRingHom, Matrix.map_mul, transpose_map, ← mulVec_mulVec]
  rw [dotProduct_mulVec, vecMul_transpose]

theorem cocycle_riemannForm (a x) :
    cocycle (riemannForm ℤ g) a x = Complex.exp (Real.pi * Complex.I * (a ⬝ᵥ riemannForm ℂ g *ᵥ x)) := by
  rw [← Reduction.Rosati.map_riemannForm (Int.castRingHom ℂ)]
  rfl

theorem analyticAt_cocycle (B : Mat d ℤ) (a x) : AnalyticAt ℂ (cocycle B a) x :=
  (analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun i _ =>
    analyticAt_const.mul (analyticAt_pi_iff.1 (analyticAt_mulVec _ x) i))).cexp

theorem norm_cocycle (B : Mat d ℤ) (a x) : ‖ι (cocycle B (toComplex a) (toComplex x))‖ = 1 := by
  simpa [cocycle, dotProduct, mulVec, toComplex_apply] using
    Reduction.norm_map_exp_ratCast (ι : ℂ →+* ℂ_[2]) (a ⬝ᵥ B.map Int.cast *ᵥ x)

instance instGradedMonoidMatHAddNatIntForallForallFinComplexSubmoduleThetaFunctions : SetLike.GradedMonoid (thetaFunctions Ω) where
  one_mem := ⟨fun _ => analyticAt_const, by simp [cocycle]⟩
  mul_mem _ _ _ _ h k := ⟨fun x => (h.1 x).mul (k.1 x),
    fun v hv x => by simp only [Pi.mul_apply, h.2.1 v hv, k.2.1 v hv, cocycle_add]; ring,
    fun n x => by rw [Pi.mul_apply, cocycle_add, mul_mul_mul_comm, h.2.2, k.2.2, Pi.mul_apply]⟩

theorem mul_mem_ofDegree (hf : f ∈ ofDegree Ω k) (hu : u ∈ ofDegree Ω l) : f * u ∈ ofDegree Ω (k + l) := by
  rw [ofDegree, add_smul]
  exact SetLike.mul_mem_graded hf hu

theorem pow_mem_ofDegree (hf : f ∈ ofDegree Ω 1) (k : ℕ) : f ^ k ∈ ofDegree Ω k :=
  SetLike.pow_mem_graded k (one_smul ℕ (riemannForm ℤ g) ▸ hf)

theorem pullback_mem {φ} (hf : f ∈ thetaFunctions Ω B) (hφ : IsHom Ω' Ω φ) :
    (fun x => f (φ.map Int.cast *ᵥ x)) ∈ thetaFunctions Ω' (φᵀ * B * φ) := by
  obtain ⟨A, hA⟩ := hφ
  refine ⟨fun x => (hf.1 _).comp (analyticAt_mulVec _ x), fun v hv x => ?_, fun n x => ?_⟩ <;>
    simp only [mulVec_add, cocycle_pullback]
  · exact hf.2.1 _ (by rw [mulVec_mulVec, hA, ← mulVec_mulVec, hv, mulVec_zero]) _
  · rw [show (φ.map Int.cast *ᵥ fun i => (4 * n i : ℂ)) = fun i => (4 * (φ *ᵥ n) i : ℂ) by
      ext; simp [mulVec, dotProduct, Finset.mul_sum, mul_left_comm], hf.2.2]

theorem exists_unit_of_period (ι : ℂ ≃+* ℂ_[2]) (B) {x y : Fin (g + g) → ℚ} (n : Fin (g + g) → ℤ)
    (h : ∀ i, y i = x i + 4 * n i) :
    ∃ c : ℂ, ‖ι c‖ = 1 ∧ ∀ Ω, ∀ f ∈ thetaFunctions Ω B, f (toComplex x) = c * f (toComplex y) :=
  ⟨_, norm_cocycle B (fun i => 4 * n i) x, fun Ω f hf => by
    convert (hf.2.2 n _).symm using 3 <;> ext <;> simp [toComplex_apply, h]⟩

theorem exists_unit_of_label (ι : ℂ ≃+* ℂ_[2]) (B) [Fact l.Prime] {a : ℕ} {t : Fin (g + g) → ℤ_[l]}
    {m : Fin (g + g) → ℤ} (h : ∀ i, PadicInt.toZModPow a (t i) = m i) :
    ∃ c : ℂ, ‖ι c‖ = 1 ∧ ∀ Ω, ∀ f ∈ thetaFunctions Ω B,
      f (labelPoint a t) = c * f (toComplex fun i => 8 * m i / l ^ a) :=
  exists_unit_of_period ι B (fun i => 2 * (m i / (l ^ a : ℕ))) fun i => by
    have := NeZero.ne (l : ℚ)
    rw [h, ← Int.cast_natCast (ZMod.val _), ZMod.val_intCast, Int.emod_def]
    push_cast
    field_simp
    ring

theorem complexTheta_eq (hΩ : Ω.IsSymm) (x : Fin (g + g) → ℂ) :
    complexTheta Ω x = Complex.exp (Real.pi * Complex.I * (fun i => x (Fin.castAdd g i)) ⬝ᵥ periods Ω *ᵥ x) *
      riemannTheta Ω (periods Ω *ᵥ x) := by
  rw [riemannTheta, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  have swap (a b : Fin g → ℂ) : a ⬝ᵥ Ω *ᵥ b = b ⬝ᵥ Ω *ᵥ a := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hΩ, dotProduct_comm]
  simp only [← Complex.exp_add, periods_mulVec, mulVec_add, add_dotProduct, dotProduct_add, smul_dotProduct,
    swap (fun i => x (Fin.castAdd g i)) fun i => (m i : ℂ), smul_eq_mul]
  ring_nf

theorem complexTheta_analyticAt (hΩ : IsPeriodMatrix Ω) (x) : AnalyticAt ℂ (complexTheta Ω) x := by
  rw [funext (complexTheta_eq hΩ.1)]
  exact (analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun i _ => (analyticAt_pi_iff.1 analyticAt_id _).mul
    (analyticAt_pi_iff.1 (analyticAt_mulVec _ x) i))).cexp.mul
      ((Reduction.analyticAt_riemannTheta hΩ _).comp (analyticAt_mulVec _ x))

theorem riemannForm_eq_periods (hΩ : Ω.IsSymm) (x y : Fin (g + g) → ℂ) : x ⬝ᵥ riemannForm ℂ g *ᵥ y =
    (fun i => x (Fin.castAdd g i)) ⬝ᵥ periods Ω *ᵥ y - (fun i => y (Fin.castAdd g i)) ⬝ᵥ periods Ω *ᵥ x := by
  rw [dotProduct_riemannForm_mulVec, periods_mulVec, periods_mulVec, dotProduct_add, dotProduct_add,
    dotProduct_mulVec, ← mulVec_transpose, hΩ, dotProduct_comm (Ω *ᵥ _), add_sub_add_left_eq_sub]
  simp [dotProduct, mul_comm]

theorem complexTheta_add (hΩ : Ω.IsSymm) {v} (hv : periods Ω *ᵥ v = 0) (x) :
    complexTheta Ω (x + v) = cocycle (riemannForm ℤ g) v x * complexTheta Ω x := by
  simp only [complexTheta_eq hΩ, cocycle_riemannForm, riemannForm_eq_periods hΩ, mulVec_add, hv, add_zero,
    dotProduct_zero, sub_zero, ← mul_assoc, ← Complex.exp_add, ← mul_add, ← add_dotProduct]
  rw [add_comm x]
  rfl

theorem exists_eq_real_add (hΩ : IsPeriodMatrix Ω) (x : Fin (g + g) → ℂ) :
    ∃ (y : Fin (g + g) → ℝ) (v : _), periods Ω *ᵥ v = 0 ∧ x = (fun i => (y i : ℂ)) + v := by
  obtain ⟨a, ha⟩ := mulVec_surjective_iff_isUnit.2 hΩ.2.isUnit fun i => ((periods Ω *ᵥ x) i).im
  refine ⟨Fin.append a fun i => ((periods Ω *ᵥ x - Ω *ᵥ fun j => (a j : ℂ)) i).re, _, ?_, (add_sub_cancel ..).symm⟩
  rw [mulVec_sub]
  generalize periods Ω *ᵥ x = z at ha
  rw [periods_mulVec]
  refine funext fun i => Complex.ext ?_ ?_ <;> simp [mulVec, dotProduct, ← congrFun ha i, -Fin.natAdd_eq_addNat]

theorem thetaGerm_one_zero (β : Quarter g) (x) : thetaGerm Ω 1 0 β x =
    cocycle (riemannForm ℤ g) (fun i => (β i : ℕ) / 4) x * complexTheta Ω (x + fun i => ((β i : ℕ) / 4 : ℂ)) := by
  simp [thetaGerm, complexWeyl, cocycle_riemannForm, ← Pi.zero_def]

theorem thetaGerm_ofReal (β : Quarter g) (x : Fin (g + g) → ℝ) : thetaGerm Ω 1 0 β (fun i => x i) = coord Ω x β := by
  simp [thetaGerm_one_zero, coord, cocycle_riemannForm, dotProduct_riemannForm_mulVec, complexTheta, theta]

theorem thetaForm_apply (s x) : thetaForm Ω s x = ∑ β, s β * thetaGerm Ω 1 0 β x := by
  simp [thetaForm, Fintype.linearCombination_apply]

theorem thetaForm_ofReal (s) (x : Fin (g + g) → ℝ) : thetaForm Ω s (fun i => x i) = s ⬝ᵥ coord Ω x := by
  simp [thetaForm_apply, thetaGerm_ofReal, dotProduct]

theorem thetaForm_toComplex (s x) : thetaForm Ω s (toComplex x) = s ⬝ᵥ coord Ω (toReal x) :=
  thetaForm_ofReal s (toReal x)

theorem thetaForm_origin (s) : thetaForm Ω s 0 = s ⬝ᵥ null Ω := thetaForm_ofReal s 0

theorem thetaGerm_mem (hΩ : IsPeriodMatrix Ω) (β) : thetaGerm Ω 1 0 β ∈ thetaFunctions Ω (riemannForm ℤ g) := by
  have inverse (a b) : cocycle (riemannForm ℤ g) a b * cocycle (riemannForm ℤ g) b a = 1 := by
    simp [cocycle_riemannForm, riemannForm_swap a b, ← Complex.exp_add]
  have horizontal (v) (hv : periods Ω *ᵥ v = 0) (x) :
      thetaGerm Ω 1 0 β (x + v) = cocycle (riemannForm ℤ g) v x * thetaGerm Ω 1 0 β x := by
    simp only [thetaGerm_one_zero, add_right_comm x v, complexTheta_add hΩ.1 hv, cocycle_add_right]
    have := inverse v fun i => (β i : ℕ) / 4
    grind
  refine ⟨fun x => ?_, horizontal, fun n x => ?_⟩
  · rw [funext (thetaGerm_one_zero β)]
    exact (analyticAt_cocycle ..).mul ((complexTheta_analyticAt hΩ _).comp (analyticAt_id.add analyticAt_const))
  obtain ⟨y, v, hv, rfl⟩ := exists_eq_real_add hΩ x
  have real : cocycle (riemannForm ℤ g) (fun i => 4 * n i) (fun i => y i) *
      thetaGerm Ω 1 0 β ((fun i => (y i : ℂ)) + fun i => (4 * n i : ℂ)) = thetaGerm Ω 1 0 β fun i => y i := by
    rw [show ((fun i => (y i : ℂ)) + fun i => (4 * n i : ℂ)) = fun i => (((y + Int.cast ∘ (4 • n) : _ → ℝ) i : ℝ) : ℂ) by
      ext; simp, thetaGerm_ofReal, thetaGerm_ofReal, coord, coord, add_right_comm, Reduction.theta_add_intCast,
      cocycle_riemannForm, ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    refine congrArg (· * _) (Complex.exp_eq_exp_iff_exists_int.2 ⟨∑ i, ((β (Fin.castAdd g i) : ℕ) * n (Fin.natAdd g i) -
      (β (Fin.natAdd g i) : ℕ) * n (Fin.castAdd g i) - 8 * n (Fin.castAdd g i) * n (Fin.natAdd g i)), ?_⟩)
    simp only [dotProduct_riemannForm_mulVec]
    push_cast
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp; ring
  rw [add_right_comm, horizontal v hv, horizontal v hv, ← real, cocycle_add_right, cocycle_add_right]
  have := inverse v fun i => 4 * n i
  grind

theorem thetaForm_mem (hΩ : IsPeriodMatrix Ω) (s) : thetaForm Ω s ∈ ofDegree Ω 1 := by
  rw [ofDegree, one_smul]
  exact sum_mem fun β _ => Submodule.smul_mem _ _ (thetaGerm_mem hΩ β)

theorem form_mem (M : Model ι Ω) (j) : M.form j ∈ ofDegree Ω 1 := thetaForm_mem M.isPeriodMatrix _

namespace SupLE
variable {C C' : ℝ} {f u : (Fin d → ℂ) → ℂ}

theorem origin (h : SupLE ι C f) : ‖ι (f 0)‖ ≤ C := by simpa using h 0

theorem mono (h : SupLE ι C f) (le : C ≤ C') : SupLE ι C' f := fun x => (h x).trans le

theorem add (h : SupLE ι C f) (k : SupLE ι C u) : SupLE ι C (f + u) := fun x => by
  simpa only [Pi.add_apply, map_add] using (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h x) (k x))

theorem mul (h : SupLE ι 1 f) (k : SupLE ι C u) : SupLE ι C (f * u) := fun x => by
  simpa using norm_mul_le_of_le (h x) (k x)

theorem smul (h : SupLE ι C f) {c : ℂ} (hc : ‖ι c‖ ≤ 1) : SupLE ι C (c • f) := mul (f := fun _ => c) (fun _ => hc) h

theorem sub (h : SupLE ι C f) (k : SupLE ι C u) : SupLE ι C (f - u) := by
  simpa [sub_eq_add_neg] using h.add (k.smul (c := -1) (by simp))

theorem pow (h : SupLE ι 1 f) (n : ℕ) : SupLE ι 1 (f ^ n) := fun x => by
  simpa using pow_le_one₀ (norm_nonneg _) (h x)

end SupLE

theorem analyticAt_append_zero (z : Fin g → ℂ) : AnalyticAt ℂ (fun z : Fin g → ℂ => Fin.append z (0 : Fin g → ℂ)) z :=
  analyticAt_pi_iff.2 <| Fin.addCases (fun i => by simpa only [Fin.append_left] using! analyticAt_pi_iff.1 analyticAt_id i)
    fun i => by simpa only [Fin.append_right] using analyticAt_const

theorem append_zero_zero : Fin.append (0 : Fin g → ℂ) (0 : Fin g → ℂ) = 0 :=
  funext (Fin.addCases (Fin.append_left _ _) (Fin.append_right _ _))

theorem hasTaylor_frameGerm (per : Mat (g + g) ℂ) (hf : AnalyticAt ℂ f 0) :
    HasTaylor (fun z : Fin g → ℂ => f (per⁻¹ *ᵥ Fin.append z 0)) (frameGerm per f) :=
  hasTaylor (hf.comp_of_eq ((analyticAt_mulVec _ _).comp (analyticAt_append_zero 0)) (by simp [append_zero_zero]))

theorem constantCoeff_frameGerm (per : Mat (g + g) ℂ) : constantCoeff (frameGerm per f) = f 0 :=
  (MumfordTateTateForms.taylorCoeff_zero₄ _).trans (by simp [append_zero_zero])

variable (M : Model ι Ω)

theorem constantCoeff_series (f) : constantCoeff (M.series f) = ι (f 0) := by
  simp [series, ProP.Comparison.IsTangent.constantCoeff_expand, constantCoeff_frameGerm]

theorem constantCoeff_quotient (f u) : constantCoeff (M.quotient f u) = ι (f 0 / u 0) := by
  simp [quotient, constantCoeff_series, div_eq_mul_inv]

theorem series_const (c : ℂ) : M.series (fun _ => c) = C (ι c) := by
  simp [series, frameGerm, (hasTaylor_const c).tc_eq, ProP.Comparison.Model.algHom_C]

theorem series_add (hf : AnalyticAt ℂ f 0) (hu : AnalyticAt ℂ u 0) : M.series (f + u) = M.series f + M.series u := by
  simp only [series, ← map_add, ← ((hasTaylor_frameGerm M.per hf).add (hasTaylor_frameGerm M.per hu)).tc_eq]
  rfl

theorem series_mul (hf : AnalyticAt ℂ f 0) (hu : AnalyticAt ℂ u 0) : M.series (f * u) = M.series f * M.series u := by
  simp only [series, ← map_mul, ← ((hasTaylor_frameGerm M.per hf).mul (hasTaylor_frameGerm M.per hu)).tc_eq]
  rfl

theorem series_pow (hf : AnalyticAt ℂ f 0) (n : ℕ) : M.series (f ^ n) = M.series f ^ n := by
  simp only [series, ← map_pow, ← ((hasTaylor_frameGerm M.per hf).pow n).tc_eq]
  rfl

theorem series_smul (hf : AnalyticAt ℂ f 0) (c : ℂ) : M.series (c • f) = C (ι c) * M.series f :=
  M.series_const c ▸ M.series_mul analyticAt_const hf

theorem form_origin (j) : M.form j 0 = if j = none then 1 else 0 := M.parameters.value j

theorem series_form (a) : M.series (M.form (some a)) = X a * M.series (M.form none) := by
  rw [series, series, ← system_form, ← system_form, ← M.isNormalised.isTangent.expand_self a, ← map_mul]
  exact congrArg _ (M.isNormalised.mul_inv_mul _).symm

theorem quotient_form (a) : M.quotient (M.form (some a)) (M.form none) = X a := by
  rw [quotient, series_form, mul_assoc, MvPowerSeries.mul_inv_cancel _ (by simp [constantCoeff_series, form_origin]),
    mul_one]

end MainClauses.AnabelianReciprocity.ProP.Two.Model
