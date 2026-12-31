import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.OrdinaryCharacters.KummerWords
import Gln.AnabelianGeometry.Foundations.LFunctions.ReciprocalRoots.NewtonRecursion

noncomputable section

namespace PadicSections
namespace G

open Polynomial

def NewtonCoefficientsMemWitt : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k F : Type) [Field k] [Finite k] [Field F] [Algebra k F], B.IsFunField k F →
  ∀ (om : KummerReductionSourceData.TeichmullerMapData k p) (S : Set (ValuationSubring F)) (b : F) (c : ℕ → PadicAlgCl p), c 0 = 1 →
    (∀ N : ℕ, 1 ≤ N → (N : PadicAlgCl p) * c N =
      ∑ m ∈ Finset.Icc 1 N, KummerReductionSourceData.sm (K := F) k om S (Nat.card k) m b * c (N - m)) →
    ∀ i, c i ∈ KummerReductionSourceData.TeichmullerWittSubring k om (Nat.card k)

namespace NewtonRecursionCoefficients

theorem rec_two {p : ℕ} [Fact p.Prime] {M R : ℕ} (a : Fin M → PadicAlgCl p) (b : Fin R → PadicAlgCl p)
    (N : ℕ) (hN : 1 ≤ N) :
    (N : PadicAlgCl p) * ((∏ r, (1 - C (a r) * X)) * ∏ r, (1 - C (b r) * X)).coeff N =
      ∑ m ∈ Finset.Icc 1 N, (-(∑ r, a r ^ m) - ∑ r, b r ^ m) *
        ((∏ r, (1 - C (a r) * X)) * ∏ r, (1 - C (b r) * X)).coeff (N - m) := by
  have hp : (∏ r, (1 - C (a r) * X)) * ∏ r, (1 - C (b r) * X) =
      ∏ i : Fin (M + R), (1 - C (Fin.append a b i) * X : (PadicAlgCl p)[X]) := by
    rw [Fin.prod_univ_add]; simp [Fin.append_left, Fin.append_right]
  have hs : ∀ m, (-(∑ r, a r ^ m) - ∑ r, b r ^ m) = -(∑ i : Fin (M + R), Fin.append a b i ^ m) := by
    intro m; rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]; ring
  simp only [hp, hs]
  exact EsymmNewtonRecursion.newton_rec _ N hN

theorem coeff0_two {p : ℕ} [Fact p.Prime] {M R : ℕ} (a : Fin M → PadicAlgCl p) (b : Fin R → PadicAlgCl p) :
    ((∏ r, (1 - C (a r) * X)) * ∏ r, (1 - C (b r) * X)).coeff 0 = 1 := by
  rw [mul_coeff_zero]
  simp [coeff_zero_eq_eval_zero, eval_prod]

end NewtonRecursionCoefficients
end G
end PadicSections

namespace PadicSections
namespace G

open Polynomial

variable {K : Type} [Field K]

theorem twistedEulerProductMembership_of_coefficients_mem_witt (hWF : NewtonCoefficientsMemWitt) : TwistedEulerProductMembership (K := K) := by
  intro p _ ka _ _ _ _ y th F l m ga kQ _ P0 _hH hL k1 _ hQ1 _h1F ch w _hw _hwn _hval k0 _ h10 h0F _hn
    om' _hom Fs _hFs _hOn N al _hal hS j _hj _hcard yC _hyC fC _hfC la _hla hsm
  have hrec : ∀ M : ℕ, 1 ≤ M → (M : PadicAlgCl p) *
      ((∏ r, (1 - C (al r ^ j) * X)) * ∏ r, (1 - C (la r) * X)).coeff M =
      ∑ i ∈ Finset.Icc 1 M, KummerReductionSourceData.sm (K := PrimeToPHomForm.C0 (K := K) k0 y th) k0 om' (KummerReductionSourceData.NonUnitPlacesOfTranslates k0 yC Fs)
          (Nat.card k0) i (fC ^ ((Nat.card k0 - 1) / PrimeToPartCard p (ModelPicZero (K := K) kQ y th))) *
        ((∏ r, (1 - C (al r ^ j) * X)) * ∏ r, (1 - C (la r) * X)).coeff (M - i) := by
    intro M hM
    rw [NewtonRecursionCoefficients.rec_two _ _ M hM]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    rw [hsm i hi1, hS (j * i) (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)))]
    simp only [← pow_mul]
  refine ⟨fun i => hWF p k0 (PrimeToPHomForm.C0 (K := K) k0 y th) (hL.md k0 (le_trans hQ1 h10) h0F).1 om' _ _ _
    (NewtonRecursionCoefficients.coeff0_two _ _) hrec i, NewtonRecursionCoefficients.coeff0_two _ _, hrec⟩

end G
end PadicSections
