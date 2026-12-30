import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.LPolynomialDegree.PlaceOrbits

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusOrbitSums

open KummerReductionSourceData HE Polynomial

theorem glue_holds : LPolynomialBoundOfNewton := by
  intro hAll hEx hNew hOrb hVan hEffectiveDivisorSumIntegral p _ k K _ _ _ _ _ hK g hg S hSf hSn hSP om n hn b hb hbS hram
  obtain ⟨F, _, _, ι, s, hD⟩ := hEx k K hK n hn
  have hH : Hyp p k K S n F ι s b := ⟨hK, hSf, hSn, hSP, hn, hD, hb, hbS⟩
  obtain ⟨-, -, -, -, -, -, -, hsm⟩ := hAll p k K hK S hSf hSP n hn F ι s hD
  have hO := hOrb p k K S n F ι s b hH om
  have hfin : ∀ j : ℕ, {O : Orb (k := k) ι S s | dO O = j}.Finite := (hO 1 le_rfl).1
  have hd1 : ∀ O : Orb (k := k) ι S s, 1 ≤ dO O := (hO 1 le_rfl).2.1
  obtain ⟨hA0, hrec⟩ := hNew (PadicAlgCl p) (Orb (k := k) ι S s) dO
    (cO om (Nat.card k ^ n) ι S s b) hd1 hfin
  have hsmeq : ∀ m, 1 ≤ m → sm (K := K) k om S (Nat.card k ^ n) m b =
      EffectiveDivisorNewtonIdentity.powSum dO (cO om (Nat.card k ^ n) ι S s b) m := by
    intro m hm
    rw [hsm om m hm b hb hbS]
    exact (hO m hm).2.2
  have hvan : ∀ N : ℕ, 2 * g - 2 + (CharacterLPolynomial.placeSetDegree k S : ℤ) < N →
      EffectiveDivisorNewtonIdentity.effSum dO (cO om (Nat.card k ^ n) ι S s b) N = 0 :=
    fun N hN => hVan p k K S n F ι s b hH g hg hram om N hN
  have hint : ∀ N, EffectiveDivisorNewtonIdentity.effSum dO (cO om (Nat.card k ^ n) ι S s b) N ∈
      Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om (Nat.card k ^ n)) :=
    fun N => hEffectiveDivisorSumIntegral p k K S n F ι s b hH om N
  set A : ℕ → PadicAlgCl p := EffectiveDivisorNewtonIdentity.effSum dO (cO om (Nat.card k ^ n) ι S s b) with hA
  have hD0 : 0 ≤ 2 * g - 2 + (CharacterLPolynomial.placeSetDegree k S : ℤ) := by
    by_contra h
    have h0 := hvan 0 (by push_cast; omega)
    rw [hA0] at h0
    exact one_ne_zero h0
  let L : (PadicAlgCl p)[X] :=
    ∑ N ∈ Finset.range ((2 * g - 2 + (CharacterLPolynomial.placeSetDegree k S : ℤ)).toNat + 1), C (A N) * X ^ N
  have hcoeff : ∀ N, L.coeff N = A N := by
    intro N
    simp only [L, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    split_ifs with hN
    · rfl
    · rw [Finset.mem_range, not_lt] at hN
      exact (hvan N (by omega)).symm
  refine ⟨L, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · have hle : L.natDegree ≤ (2 * g - 2 + (CharacterLPolynomial.placeSetDegree k S : ℤ)).toNat := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [hcoeff]
      exact hvan N (by omega)
    omega
  · intro i
    rw [hcoeff]
    refine (Subring.closure_le.mpr ?_) (hint i)
    intro x hx
    exact Subring.subset_closure (Set.mem_union_right _ hx)
  · rw [hcoeff]; exact hA0
  · intro N hN
    rw [hcoeff, hrec N hN]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [hsmeq m (Finset.mem_Icc.1 hm).1, hcoeff]
  · intro x hx
    obtain ⟨N, -, rfl⟩ := mem_coeffs_iff.1 hx
    rw [hcoeff]
    exact hint N

end FrobeniusOrbitSums
end G
end PadicSections
