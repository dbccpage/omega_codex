import Gln.AnabelianGeometry.Foundations.Algebra.PsiOperator.ThetaSurjective

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace ThetaImageClearingDenominators

open FrobeniusLevelData Polynomial NilpotenceDefinitions PsiThetaBasic ThetaIterateLinear FrobeniusIteratesInSpan ThetaStableTorsionSubmodule FrobeniusIterateAeval PsiIterateDenominator

variable {X : FrobeniusLevelData}

theorem E_eq : X.Dt.y * X.EvalAtCoordinate X.D0 = aeval X.Dt.y (Polynomial.X * X.D0) := by
  rw [Dy_eq_aeval, map_mul, aeval_X]

theorem exists_pow_mul_mem_of_clearing_denominators {La : Finset X.A} {S : X.A} (hC : IsIntegralLiftChoice X La S) :
    ∀ a : X.A, ∃ m : ℕ, (X.Dt.y * X.EvalAtCoordinate X.D0) ^ m * a ∈ R0 X La := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h⟩ := hC; exact h

theorem a6 (hX : X.IsFrobeniusLevelData) {n0 : ℕ} {x0 : Fin X.t → ℕ} (hG : X.Good n0 x0) {La : Finset X.A}
    {S : X.A} (hC : IsIntegralLiftChoice X La S) (D : Polynomial X.Wk) (hD : X.NzP D) (a : X.A) :
    ∃ m : ℕ, (X.Dt.y * X.EvalAtCoordinate X.D0) ^ m * a ∈ ThetaIterateSpan X n0 x0 D La := by
  set Ep : Polynomial X.Wk := Polynomial.X * X.D0 with hEp
  have hE : ∀ m, (X.Dt.y * X.EvalAtCoordinate X.D0) ^ m = aeval X.Dt.y (Ep ^ m) := by
    intro m; rw [E_eq, map_pow]
  have OmE : ∀ k, ∀ z ∈ ThetaIterateSpan X n0 x0 D La, (X.Dt.y * X.EvalAtCoordinate X.D0) ^ k * z ∈ ThetaIterateSpan X n0 x0 D La := by
    intro k z hz; rw [hE k]; exact aeval_y_mul_mem_Om hX n0 x0 D hC _ hz
  let T : Submodule X.Wk X.A :=
    { carrier := {a | ∃ m : ℕ, (X.Dt.y * X.EvalAtCoordinate X.D0) ^ m * a ∈ ThetaIterateSpan X n0 x0 D La}
      add_mem' := by
        rintro a b ⟨m, hm⟩ ⟨m', hm'⟩
        refine ⟨m + m', ?_⟩
        have e : (X.Dt.y * X.EvalAtCoordinate X.D0) ^ (m + m') * (a + b) =
            (X.Dt.y * X.EvalAtCoordinate X.D0) ^ m' * ((X.Dt.y * X.EvalAtCoordinate X.D0) ^ m * a) +
            (X.Dt.y * X.EvalAtCoordinate X.D0) ^ m * ((X.Dt.y * X.EvalAtCoordinate X.D0) ^ m' * b) := by ring
        rw [e]
        exact add_mem (OmE m' _ hm) (OmE m _ hm')
      zero_mem' := ⟨0, by rw [mul_zero]; exact zero_mem _⟩
      smul_mem' := by
        rintro c a ⟨m, hm⟩
        exact ⟨m, by rw [mul_smul_comm]; exact Submodule.smul_mem _ c hm⟩ }
  have hT0 : ∀ z ∈ T, X.ThetaOperator₂ n0 x0 0 z ∈ T := by
    rintro z ⟨m, hm⟩
    obtain ⟨w, hw⟩ := PolynomialExpandPowCard.key hX Ep n0 m
    refine ⟨m + X.κ, ?_⟩
    rw [← theta_frobenius_iterate_mul, hE, frobenius_iterate_aeval_eq_aeval_expand hX, map_pow, hw, map_mul]
    apply Th_zero_mem_Om hX
    rw [mul_comm (aeval _ (Ep ^ m)), mul_assoc, ← hE]
    exact aeval_y_mul_mem_Om hX n0 x0 D hC w hm
  have hTN : ∀ N, ∀ z ∈ T, (X.ThetaOperator₂ n0 x0 0)^[N] z ∈ T := by
    intro N; induction N with
    | zero => intro z hz; exact hz
    | succ N ih => intro z hz; rw [Function.iterate_succ_apply']; exact hT0 _ (ih z hz)
  obtain ⟨N, x, hx⟩ := exists_Th_D hX n0 (n0_pos hX hG) x0 D hD a
  obtain ⟨m, hm⟩ := exists_pow_mul_mem_of_clearing_denominators hC x
  have hDx : X.EvalAtCoordinate D * x ∈ T := ⟨m, by rw [mul_left_comm]; exact R0_mem hX n0 x0 D 0 hm⟩
  rw [← hx]; exact hTN N _ hDx

end ThetaImageClearingDenominators
end Hzk
end G
end PadicSections
