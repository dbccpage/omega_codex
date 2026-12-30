import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.DimensionCount.Span

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.DimensionCount₂

open AbsoluteGrothendieck.GaussFieldAbelConverse

theorem exists_frobeniusIndependent_hasDegreeAtMost (hW : WeightedDegreeRules) {k L : Type} [Field k] [Field L] {g : ℕ}
    (φ : MvPolynomial (Fin g) k →+* L) (hφ : Function.Injective φ)
    [Algebra (FractionRing (MvPolynomial (Fin g) k)) L]
    [Algebra.IsAlgebraic (FractionRing (MvPolynomial (Fin g) k)) L]
    (hcomp : ∀ x, algebraMap (FractionRing (MvPolynomial (Fin g) k)) L
      (algebraMap (MvPolynomial (Fin g) k) _ x) = φ x)
    (p e : ℕ) [ExpChar L p] (S : IntermediateField (FractionRing (MvPolynomial (Fin g) k)) L)
    {m : ℕ} (u : Fin m → L) (hu : ∀ j, u j ∈ S) (hfi : isFrobeniusIndependent p e u) :
    ∃ (c : ℕ) (u' : Fin m → L), (∀ j, u' j ∈ S) ∧ isFrobeniusIndependent p e u' ∧ ∀ j, HasDegreeAtMost φ c (u' j) := by
  classical
  letI : Algebra (MvPolynomial (Fin g) k) L := φ.toAlgebra
  haveI : IsScalarTower (MvPolynomial (Fin g) k) (FractionRing (MvPolynomial (Fin g) k)) L :=
    IsScalarTower.of_algebraMap_eq (fun x => (hcomp x).symm)
  have halg : ∀ j, IsAlgebraic (MvPolynomial (Fin g) k) (u j) := fun j =>
    (IsFractionRing.isAlgebraic_iff (MvPolynomial (Fin g) k)
      (FractionRing (MvPolynomial (Fin g) k)) L).mpr (Algebra.IsAlgebraic.isAlgebraic (u j))
  choose y hy0 hyint using fun j => (halg j).exists_integral_multiple
  have hq : p ^ e ≠ 0 := pow_ne_zero _ (expChar_ne_zero L p)
  let u' : Fin m → L := fun j => φ (y j) ^ p ^ e * u j
  have hint : ∀ j, IsIntegral (MvPolynomial (Fin g) k) (u' j) := by
    intro j
    have h1 : u' j = (y j • u j) * φ (y j) ^ (p ^ e - 1) := by
      rw [Algebra.smul_def]
      show φ (y j) ^ p ^ e * u j = (φ (y j) * u j) * φ (y j) ^ (p ^ e - 1)
      conv_lhs => rw [show p ^ e = (p ^ e - 1) + 1 by omega, pow_succ]
      ring
    rw [h1]
    exact (hyint j).mul ((isIntegral_algebraMap (x := y j)).pow _)
  have hWt := hW k L g φ hφ
  have hc : ∀ j, ∃ c, HasDegreeAtMost φ c (u' j) := by
    intro j
    obtain ⟨χ, hmon, h0⟩ := hint j
    exact hWt.2.2.2.2.1 (u' j) χ hmon h0
  choose c hc using hc
  refine ⟨∑ j, c j, u', fun j => ?_, fun w hw => ?_, fun j => ?_⟩
  · refine S.mul_mem (pow_mem ?_ _) (hu j)
    rw [← hcomp]
    exact S.algebraMap_mem _
  · have h1 := hfi (fun j => w j * φ (y j)) (by
      rw [← hw]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [u']
      ring)
    funext j
    have h2 := congrFun h1 j
    have hy : φ (y j) ≠ 0 := fun h => hy0 j (hφ (h.trans (map_zero φ).symm))
    exact (mul_eq_zero.mp h2).resolve_right hy
  · exact hWt.2.2.2.1 _ _ _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)) (hc j)

end AbsoluteGrothendieck.GaussFieldAbelConverse.DimensionCount₂

end
