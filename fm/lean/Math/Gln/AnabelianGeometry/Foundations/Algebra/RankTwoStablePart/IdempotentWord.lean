import Gln.AnabelianGeometry.Foundations.Algebra.RankTwoStablePart.MiddleDigitWords
import Gln.AnabelianGeometry.Foundations.Algebra.RankTwoStablePart.IdempotentPower
import Gln.AnabelianGeometry.Foundations.Algebra.PolynomialModel.Part01

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Polynomial HE KummerReductionSourceData

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem coe_restrict_pow_apply₃ {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (T : Module.End R M)
    (L : Submodule R M) (hT : ∀ x ∈ L, T x ∈ L) (k : ℕ) (x : L) :
    (((T.restrict hT) ^ k) x : M) = (T ^ k) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, LinearMap.coe_restrict_apply, ih]

theorem exists_idempotent_pow_letterBeta (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) (hA : (TargetPolynomialModel X om).IsNonemptyWordModel)
    (h3 : 3 ≤ qq X) (κ : ℕ) :
    ∃ N, 1 ≤ N ∧ (qq X - 1) ∣ N ∧ ∀ x ∈ (TargetPolynomialModel X om).L κ,
      PolyWordOperator X om κ (List.replicate N (LetterBeta X h3))
        (PolyWordOperator X om κ (List.replicate N (LetterBeta X h3)) x) =
      PolyWordOperator X om κ (List.replicate N (LetterBeta X h3)) x := by
  haveI : Finite (BaseWittLevelRing X om κ) := finite_baseWittLevelRing X om hX.2.2.2.1 κ
  set Ld : Submodule (BaseWittLevelRing X om κ) (BaseWittLevelRing X om κ)[X] := (TargetPolynomialModel X om).L κ
  set T := TVk X om κ (LetterBeta X h3)
  have hT : ∀ x ∈ Ld, T x ∈ Ld := fun x hx => hA.2.1 _ κ x hx
  haveI : Finite Ld := by
    have e := Polynomial.degreeLTEquiv (BaseWittLevelRing X om κ) (3 * qq X ^ (κ - 1) + 1)
    exact Finite.of_equiv _ e.toEquiv.symm
  haveI : Finite (Module.End (BaseWittLevelRing X om κ) Ld) :=
    Finite.of_injective (fun f : Module.End (BaseWittLevelRing X om κ) Ld => (f : Ld → Ld)) DFunLike.coe_injective
  obtain ⟨n, hn, hid⟩ := exists_pow_mul_pow_eq_self_of_finite (T.restrict hT)
  have hid' : IsIdempotentElem ((T.restrict hT) ^ n) := hid
  have hid2 := hid'.pow (qq X - 1)
  set F := ((T.restrict hT) ^ n) ^ (qq X - 1) with hF
  have hq1 : qq X - 1 ≠ 0 := by omega
  refine ⟨n * (qq X - 1), Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) hq1), dvd_mul_left _ _, ?_⟩
  intro x hx
  rw [polyWordOperator_rep]
  have hTF : ∀ y : Ld, (T ^ (n * (qq X - 1))) (y : (BaseWittLevelRing X om κ)[X]) = ((F y : Ld) : (BaseWittLevelRing X om κ)[X]) := by
    intro y; rw [hF, ← pow_mul, coe_restrict_pow_apply₃]
  have e1 := hTF ⟨x, hx⟩
  simp only at e1
  rw [e1, hTF (F ⟨x, hx⟩)]
  show ((F * F) ⟨x, hx⟩ : (BaseWittLevelRing X om κ)[X]) = _
  rw [hid2.eq]

end Hzk
end G
end PadicSections
