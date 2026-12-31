import Gln.AnabelianGeometry.Foundations.Algebra.WordCompression.Defs
import Gln.AnabelianGeometry.Foundations.Algebra.WordCompression.Basis

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Polynomial HE KummerReductionSourceData

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem isUnit_of_isUnit_quotPowReduction (X : Src K) (om : TeichmullerMapData X.k p) (j : ℕ) (r : BaseWittLevelRing X om (j + 1))
    (hr : IsUnit (QuotPowReduction (W0 X om) (p : W0 X om) j r)) : IsUnit r := by
  obtain ⟨v, hv⟩ := hr.exists_right_inv
  obtain ⟨s, rfl⟩ := quotPowReduction_surjective X om j v
  obtain ⟨t, ht⟩ := exists_eq_prime_mul_of_quotPowReduction_eq_zero X om j (r * s - 1) (by rw [map_sub, map_mul, hv, map_one, sub_self])
  have hnil : IsNilpotent (((p : ℕ) : BaseWittLevelRing X om (j + 1)) * t) :=
    ⟨j + 1, by rw [mul_pow, prime_pow_kappa_eq_zero_Wv X om (j + 1), zero_mul]⟩
  have h1 : r * s = 1 + ((p : ℕ) : BaseWittLevelRing X om (j + 1)) * t := by rw [← ht]; ring
  have : IsUnit (r * s) := by rw [h1]; exact hnil.isUnit_one_add
  exact isUnit_of_mul_isUnit_left this

variable (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) (hA : (TargetPolynomialModel X om).IsNonemptyWordModel) (j : ℕ) (u : List (SiV X))
include hX hA

theorem quotPowReduction_repr_eq (B : Module.Basis (Fin 2) (BaseWittLevelRing X om (j + 1)) (WordImageLattice X om j u))
    (hB0 : PsiIterate X om j (B 0) = Polynomial.X * (Polynomial.X - C (cK X om 1)))
    (hB1 : PsiIterate X om j (B 1) = Polynomial.X * (Polynomial.X - C 1))
    (z : WordImageLattice X om j u) (A0 A1 : BaseWittLevelRing X om 1)
    (hz : PsiIterate X om j z = A0 • (Polynomial.X * (Polynomial.X - C (cK X om 1))) +
      A1 • (Polynomial.X * (Polynomial.X - C 1))) :
    QuotPowReduction (W0 X om) (p : W0 X om) j (B.repr z 0) = A0 ∧
      QuotPowReduction (W0 X om) (p : W0 X om) j (B.repr z 1) = A1 := by
  have h := coefficientRingHypotheses_baseWittLevelRing X hX om
  have hs := B.sum_repr z
  rw [Fin.sum_univ_two] at hs
  have hd : PsiIterate X om j z =
      QuotPowReduction (W0 X om) (p : W0 X om) j (B.repr z 0) • (Polynomial.X * (Polynomial.X - C (cK X om 1))) +
      QuotPowReduction (W0 X om) (p : W0 X om) j (B.repr z 1) • (Polynomial.X * (Polynomial.X - C 1)) := by
    conv_lhs => rw [← hs]
    rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul, psiIterate_add, psiIterate_smul X om hA,
      psiIterate_smul X om hA, hB0, hB1]
  rw [hz] at hd
  have key : (QuotPowReduction (W0 X om) (p : W0 X om) j (B.repr z 0) - A0) • (Polynomial.X * (Polynomial.X - C (cK X om 1))) +
      (QuotPowReduction (W0 X om) (p : W0 X om) j (B.repr z 1) - A1) • (Polynomial.X * (Polynomial.X - C 1)) = 0 := by
    rw [sub_smul, sub_smul, sub_add_sub_comm, ← hd, sub_self]
  obtain ⟨e0, e1⟩ := X_mul_X_sub_C_linearIndependent_pair _ h.cu h.c1u _ _ key
  exact ⟨sub_eq_zero.mp e0, sub_eq_zero.mp e1⟩

end Hzk
end G
end PadicSections
