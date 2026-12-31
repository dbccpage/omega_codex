import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FiniteFibres.TraceIntegrality

noncomputable section

namespace PadicSections
namespace G

section
variable {R Ω : Type} [CommRing R] [Field Ω] [Algebra R Ω]

theorem isIntegral_of_monic_quadratic {a b x : Ω} (ha : IsIntegral R a) (hb : IsIntegral R b)
    (h : x ^ 2 + a * x + b = 0) : IsIntegral R x := by
  let A := integralClosure R Ω
  have hx : IsIntegral A x := by
    refine ⟨Polynomial.X ^ 2 + Polynomial.C (⟨a, ha⟩ : A) * Polynomial.X + Polynomial.C (⟨b, hb⟩ : A), ?_, ?_⟩
    · apply Polynomial.Monic.add_of_left
      · apply Polynomial.Monic.add_of_left (Polynomial.monic_X_pow 2)
        rw [Polynomial.degree_X_pow]
        exact (Polynomial.degree_C_mul_X_le _).trans_lt (by norm_num)
      · rw [Polynomial.degree_add_eq_left_of_degree_lt, Polynomial.degree_X_pow]
        · exact (Polynomial.degree_C_le).trans_lt (by norm_num)
        · rw [Polynomial.degree_X_pow]
          exact (Polynomial.degree_C_mul_X_le _).trans_lt (by norm_num)
    · simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
        Polynomial.eval₂_X]
      exact h
  exact isIntegral_trans x hx

theorem isIntegral_add_two_add_inv_iff {ρ : Ω} (h0 : ρ ≠ 0) :
    IsIntegral R (ρ + 2 + ρ⁻¹) ↔ IsIntegral R ρ ∧ IsIntegral R ρ⁻¹ := by
  have h2 : IsIntegral R (2 : Ω) := by
    rw [show (2 : Ω) = 1 + 1 by norm_num]; exact isIntegral_one.add isIntegral_one
  constructor
  · intro hs
    have hu : IsIntegral R (-(ρ + 2 + ρ⁻¹ - 2)) := (hs.sub h2).neg
    have h1 : IsIntegral R (1 : Ω) := isIntegral_one
    refine ⟨isIntegral_of_monic_quadratic hu h1 ?_, isIntegral_of_monic_quadratic hu h1 ?_⟩
    · field_simp; ring
    · field_simp; ring
  · rintro ⟨ha, hb⟩
    exact (ha.add h2).add hb

theorem isIntegral_and_inv_iff_pow {ρ : Ω} {k : ℕ} (hk : 1 ≤ k) :
    (IsIntegral R ρ ∧ IsIntegral R ρ⁻¹) ↔ (IsIntegral R (ρ ^ k) ∧ IsIntegral R (ρ ^ k)⁻¹) := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1.pow k, by rw [← inv_pow]; exact h2.pow k⟩
  · rintro ⟨h1, h2⟩
    refine ⟨IsIntegral.of_pow (by omega) h1, IsIntegral.of_pow (n := k) (by omega) ?_⟩
    rw [inv_pow]; exact h2

end

theorem traceSqDivDetIntegralIffOfPowEq_holds : TraceSqDivDetIntegralIffOfPowEq := by
  intro E _ ι PP x y k k' hk hk' heq
  letI : Algebra PP (AlgebraicClosure E) := (ι.comp (algebraMap PP (AlgebraicClosure ℚ))).toAlgebra
  have hI : ∀ z : Matrix.GeneralLinearGroup (Fin 2) E, HE.IsAlgebraicIntegralAt ι PP (TraceSqDivDet z) ↔
      IsIntegral PP (algebraMap E (AlgebraicClosure E) (TraceSqDivDet z)) := fun z => ppInt_iff_isIntegralElem ι PP _
  obtain ⟨ρx, hx0, hx⟩ := traceSqDivDet_pow_eq_eigenvalue_ratio x
  obtain ⟨ρy, hy0, hy⟩ := traceSqDivDet_pow_eq_eigenvalue_ratio y
  have ex : ∀ n, 1 ≤ n → (IsIntegral PP (algebraMap E (AlgebraicClosure E) (TraceSqDivDet (x ^ n))) ↔
      IsIntegral PP ρx ∧ IsIntegral PP ρx⁻¹) := by
    intro n hn
    rw [hx n, isIntegral_add_two_add_inv_iff (pow_ne_zero _ hx0), ← isIntegral_and_inv_iff_pow hn]
  have ey : ∀ n, 1 ≤ n → (IsIntegral PP (algebraMap E (AlgebraicClosure E) (TraceSqDivDet (y ^ n))) ↔
      IsIntegral PP ρy ∧ IsIntegral PP ρy⁻¹) := by
    intro n hn
    rw [hy n, isIntegral_add_two_add_inv_iff (pow_ne_zero _ hy0), ← isIntegral_and_inv_iff_pow hn]
  rw [hI, hI, ← pow_one x, ← pow_one y, ex 1 le_rfl, ey 1 le_rfl, ← ex k hk, ← ey k' hk', heq]

end G
end PadicSections
