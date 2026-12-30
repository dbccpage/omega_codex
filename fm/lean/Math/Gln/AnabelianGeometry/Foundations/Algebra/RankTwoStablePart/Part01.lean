import Gln.AnabelianGeometry.Foundations.Algebra.RankTwoStablePart.Letters
import Gln.AnabelianGeometry.Foundations.Algebra.RankTwoStablePart.FrobeniusPower
import Gln.AnabelianGeometry.Foundations.Algebra.RankTwoStablePart.LevelReduction

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Polynomial HE KummerReductionSourceData

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem psiLevelDescent_X_sub_C_pow_mul (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) (t : W0 X om) (ht : t ^ qq X = t)
    (i : ℕ) (hi : 1 ≤ i) (Q : (BaseWittLevelRing X om (i + 1))[X]) :
    psiLevelDescent X om i ((Polynomial.X - C (Ideal.Quotient.mk (Ideal.span {(p : W0 X om) ^ (i + 1)}) t)) ^ (qq X ^ i) * Q) =
      (Polynomial.X - C (Ideal.Quotient.mk (Ideal.span {(p : W0 X om) ^ i}) t)) ^ (qq X ^ (i - 1)) * psiLevelDescent X om i Q := by
  obtain ⟨f, hf, hqf⟩ := exists_qq_eq_prime_pow X hX
  have hq0 : qq X ≠ 0 := by have := polyModelLetter_q3 X hX om; omega
  show (contract (positiveFieldSize X) _).map _ = _ * (contract (positiveFieldSize X) Q).map _
  rw [qv_eq_qq_of_srcAx X hX om, map_contract hq0, map_contract hq0, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  have hred : TruncatedWittModel.red (W0 X om) (p : W0 X om) i (Ideal.Quotient.mk _ t) = Ideal.Quotient.mk _ t := rfl
  rw [hred]
  set c : BaseWittLevelRing X om i := Ideal.Quotient.mk _ t
  have hc : c ^ (p ^ f) = c := by rw [← hqf, ← map_pow, ht]
  have hz : ((p : ℕ) : BaseWittLevelRing X om i) ^ (f * (i - 1) + 1) = 0 := by
    have h1 : i - 1 ≤ f * (i - 1) := Nat.le_mul_of_pos_left _ hf
    have : i ≤ f * (i - 1) + 1 := by omega
    rw [← Nat.sub_add_cancel this, pow_add, prime_pow_kappa_eq_zero_Wv X om i, mul_zero]
  have hF := X_sub_C_pow_pow_eq_of_prime_pow_eq_zero p f c hc (f * (i - 1)) hz
  have hs : qq X ^ i = qq X * qq X ^ (i - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hi]
  have hs2 : qq X ^ (i - 1) = p ^ (f * (i - 1)) := by rw [hqf, pow_mul]
  have key : (Polynomial.X - C c) ^ (qq X ^ i) = expand _ (qq X) ((Polynomial.X - C c) ^ (qq X ^ (i - 1))) := by
    rw [hs, pow_mul, map_pow, map_sub, expand_X, expand_C, hs2, hqf, hF]
  rw [key, mul_comm, contract_mul_expand hq0, mul_comm]

theorem psiLevelDescent_X_pow (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) (i : ℕ) (hi : 1 ≤ i) :
    psiLevelDescent X om i ((Polynomial.X : (BaseWittLevelRing X om (i + 1))[X]) ^ (qq X ^ i)) = Polynomial.X ^ (qq X ^ (i - 1)) := by
  have hq0 : qq X ≠ 0 := by have := polyModelLetter_q3 X hX om; omega
  show (contract (positiveFieldSize X) _).map _ = _
  rw [qv_eq_qq_of_srcAx X hX om, map_contract hq0, Polynomial.map_pow, Polynomial.map_X]
  have hs : qq X ^ i = qq X * qq X ^ (i - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hi]
  have : (Polynomial.X : (BaseWittLevelRing X om i)[X]) ^ (qq X ^ i) = expand _ (qq X) (Polynomial.X ^ (qq X ^ (i - 1))) := by
    rw [map_pow, expand_X, ← pow_mul, ← hs]
  rw [this, contract_expand _ hq0]

def PsiIterate (X : Src K) (om : TeichmullerMapData X.k p) : ∀ j, (BaseWittLevelRing X om (j + 1))[X] → (BaseWittLevelRing X om 1)[X]
  | 0, x => x
  | j + 1, x => PsiIterate X om j (psiLevelDescent X om (j + 1) x)

theorem psiIterate_eq (X : Src K) (om : TeichmullerMapData X.k p) :
    ∀ j (x : (BaseWittLevelRing X om (j + 1))[X]), IteratePsiToLevelOne (TargetPolynomialModel X om) j x = PsiIterate X om j x
  | 0, _ => rfl
  | j + 1, x => psiIterate_eq X om j (psiLevelDescent X om (j + 1) x)

theorem psiIterate_succ (X : Src K) (om : TeichmullerMapData X.k p) (j : ℕ) (x : (BaseWittLevelRing X om (j + 1 + 1))[X]) :
    PsiIterate X om (j + 1) x = PsiIterate X om j (psiLevelDescent X om (j + 1) x) := rfl

theorem psiIterate_X_sub_C_pow_mul (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) (t : W0 X om) (ht : t ^ qq X = t) :
    ∀ (j : ℕ) (Q : (BaseWittLevelRing X om (j + 1))[X]),
    PsiIterate X om j ((Polynomial.X - C (Ideal.Quotient.mk (Ideal.span {(p : W0 X om) ^ (j + 1)}) t)) ^ (qq X ^ j) * Q) =
      (Polynomial.X - C (Ideal.Quotient.mk (Ideal.span {(p : W0 X om) ^ 1}) t)) * PsiIterate X om j Q
  | 0, Q => by simp only [PsiIterate, pow_zero, pow_one]
  | j + 1, Q => by
    rw [psiIterate_succ, psiIterate_succ, psiLevelDescent_X_sub_C_pow_mul X hX om t ht (j + 1) (by omega), Nat.add_sub_cancel,
      psiIterate_X_sub_C_pow_mul X hX om t ht j]

theorem psiIterate_X_pow (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) :
    ∀ (j : ℕ), PsiIterate X om j ((Polynomial.X : (BaseWittLevelRing X om (j + 1))[X]) ^ (qq X ^ j)) = Polynomial.X
  | 0 => by simp only [PsiIterate, pow_zero, pow_one]
  | j + 1 => by
    rw [psiIterate_succ, psiLevelDescent_X_pow X hX om (j + 1) (by omega), Nat.add_sub_cancel, psiIterate_X_pow X hX om j]

end Hzk
end G
end PadicSections
