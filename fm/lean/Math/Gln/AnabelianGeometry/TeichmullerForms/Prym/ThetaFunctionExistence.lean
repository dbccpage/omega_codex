import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Theta.Gaussian
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Main
import Gln.AbcConjecture.NumberFields.Torelli.Theta.FrobeniusBasis
import Gln.AbcConjecture.NumberFields.Torelli.Theta.GaussianLattice
import Gln.AbcConjecture.NumberFields.Torelli.Theta.PrincipalLattice
import Gln.AbcConjecture.NumberFields.Torelli.Theta.PeriodMatrices
import Gln.AbcConjecture.NumberFields.Torelli.Theta.SeriesAnalytic
import Gln.AbcConjecture.NumberFields.Torelli.Theta.SeriesTransformation
import Gln.AbcConjecture.NumberFields.Torelli.Theta.LatticeSymplecticBasis
import Gln.AbcConjecture.NumberFields.Torelli.Theta.FamilyThetaFunctions

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym.Jacobian
open Complex Matrix AbcNumberFields.Torelli AbcNumberFields.Torelli.Theta AbcNumberFields.Torelli.Theta.PeriodFamilyThetas
open scoped InnerProductSpace Real

open UnitAddTorus in
theorem exists_fourierSeries_ne_zero {ι : Type*} [Fintype ι] {a : (ι → ℤ) → ℂ}
    (ha : Summable fun n => ‖a n‖) (h₀ : a 0 ≠ 0) :
    ∃ x : ι → ℝ, ∑' n, a n * exp (2 * π * I * ∑ j, (n j * x j : ℂ)) ≠ 0 := by
  by_contra! h
  obtain ⟨f, hf⟩ : Summable fun n => a n • mFourier n := .of_norm (by simpa [norm_smul, mFourier_norm])
  obtain rfl : f = 0 := by
    ext y
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective.comp_left y
    refine ((ContinuousMap.hasSum_apply hf _).tsum_eq.symm.trans (tsum_congr fun n => ?_)).trans (h x)
    simp [mFourier, Finset.mul_sum, exp_sum, mul_assoc]
  obtain ⟨L, hL⟩ : ∃ L : C(UnitAddTorus ι, ℂ) →L[ℂ] ℂ, ∀ n, L (mFourier n) = if 0 = n then 1 else 0 :=
    ⟨(innerSL ℂ (mFourierLp 2 (0 : ι → ℤ))).comp
      (ContinuousMap.toLp 2 (.pi fun _ : ι => AddCircle.haarAddCircle (T := 1)) ℂ),
      orthonormal_iff_ite.1 orthonormal_mFourier 0⟩
  exact h₀ (by simpa [hL, @eq_comm (ι → ℤ) 0] using (L.hasSum hf).tsum_eq)

theorem exists_riemannTheta_ne_zero {g : ℕ} {Ω : ComplexSquareMatrix₈ g} (h : Upper Ω) : ∃ z, thetaWithCharacteristic Ω 0 0 z ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_fourierSeries_ne_zero ((Siegel.Theta.summable_of_posDef h.2).congr
    fun n => (Siegel.Theta.norm_e_quadratic Ω _).symm) (exp_ne_zero _)
  refine ⟨fun j => x j, ne_of_eq_of_ne (tsum_congr fun n => ?_) hx⟩
  simp only [Siegel.e, ← exp_add, Pi.zero_apply, add_zero, Function.comp_apply, ofReal_intCast, dotProduct]
  congr 1
  ring

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

theorem I_mul_symplecticForm (x y : W) : I * sy x y = (⟪x, y⟫_ℂ - ⟪y, x⟫_ℂ) / 2 := by
  rw [← inner_conj_symm y x, sub_conj, sy]
  push_cast
  ring

theorem hol_apply (n : ℕ) (s : W → ℂ) (z : W) : hol n s z = exp (π * n * ⟪z, z⟫_ℂ / 2) * s z := by
  simp [hol]

theorem hol_iff {n : ℕ} {s : W → ℂ} : Hol n s ↔ Differentiable ℂ (hol n s) := .rfl

variable (W) in
def constantFamily : Fam W ℂ where
  D := .univ
  z _ := .id ℝ W
  M _ := .id ℂ W
  ℓ := (-(π / 2) : ℂ) • (innerSL ℂ (E := W)).toAddMonoidHom.toRealLinearMap (innerSL ℂ).continuous
  isOpen := isOpen_univ
  conn := isPreconnected_univ
  an _ := analyticOnNhd_const
  cont := continuousOn_const
  symp _ _ _ _ := rfl
  gauge _ _ x y := by
    change -(π / 2) * ⟪x, y⟫_ℂ - -(π / 2) * ⟪y, x⟫_ℂ = _
    linear_combination π * I_mul_symplecticForm x y

theorem hasTheta : HasTheta := fun W _ _ _ Λ hΛ => by
  obtain ⟨T, hT⟩ := stdExists_proof latticeLaws_proof gaussLaws_proof frobenius_proof W Λ hΛ
  obtain ⟨Ω, N, hP⟩ := periodsExist_proof W ℂ (constantFamily W) _ T hT.1
  obtain ⟨χ, -, hχ⟩ := seriesLaws_proof gaussLaws_proof (Module.finrank ℂ W)
  have hb : (0 : ℂ) ∈ (constantFamily W).D := trivial
  let ϑ (y : W) := exp (Q (constantFamily W) T N (0, y)) * thetaWithCharacteristic (Ω 0) 0 0 (N 0 y)
  refine ⟨fun y => exp (-(π / 2) * ⟪y, y⟫_ℂ) * ϑ y, ⟨_, sec hT (hχ _ (hP.upper 0 hb)).1 fun x => ?_⟩,
    ?_, fun h => ?_, fun y => by simp [ϑ, Q, thetaChar_zero_even]⟩
  · rw [thetaUnitaryGauge, ← Q_eq hT hP hb, ← hP.eq 0 hb, exp_add, mul_assoc]
    rfl
  · have : Differentiable ℂ ϑ := fun y => by
      simpa using (((analyticAt_Q_of_periods hP (p := (0, y)) hb).cexp'.fun_mul
        (analyticAt_family_theta seriesAnalytic_proof hP hb 0 0 1)).curry_right).differentiableAt
    rw [hol_iff]
    convert this using 1
    ext y
    rw [hol_apply, ← mul_assoc, ← exp_add]
    ring_nf
    simp
  · obtain ⟨z, hz⟩ := exists_riemannTheta_ne_zero (hP.upper 0 hb)
    obtain ⟨y, rfl⟩ : ∃ y, N 0 y = z := ⟨_, N_sum hP hb z⟩
    simpa [ϑ, hz] using congrFun h y

end MainClauses.AnabelianReciprocity.Forms.Prym.Jacobian
