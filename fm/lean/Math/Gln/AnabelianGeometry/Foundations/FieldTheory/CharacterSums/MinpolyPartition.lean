import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.CharacterSums.PartitionStatement
import Gln.AnabelianGeometry.Foundations.FieldTheory.CharacterSums.FrobeniusConjugates
import Gln.AnabelianGeometry.Foundations.FieldTheory.FrobeniusFixedPointCount.WeightSum

noncomputable section

open Polynomial

namespace PadicSections
namespace G
namespace FrobeniusRootPartitionProof

variable {F : Type} [Field F] [Fintype F]

lemma mem_roots_iff (P : MonicIrreduciblePoly F) (x : AlgebraicClosure F) :
    x ∈ RootsInClosureFinset P.1 ↔ minpoly F x = P.1 := by
  classical
  have hne : P.1.map (algebraMap F (AlgebraicClosure F)) ≠ 0 :=
    Polynomial.map_ne_zero P.2.1.ne_zero
  unfold RootsInClosureFinset
  rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def, eval_map_algebraMap]
  constructor
  · intro h; exact (minpoly.eq_of_irreducible_of_monic P.2.2 h P.2.1).symm
  · intro h; rw [← h]; exact minpoly.aeval F x

def mp (x : AlgebraicClosure F) : MonicIrreduciblePoly F :=
  ⟨minpoly F x, minpoly.monic (Algebra.IsIntegral.isIntegral x),
    minpoly.irreducible (Algebra.IsIntegral.isIntegral x)⟩

theorem part : FrobeniusRootPartition := by
  intro F _ _ R _ G m hm
  classical
  set X0 := FrobeniusPowFixedRoots F m
  have hX0 : ∀ x, x ∈ X0 ↔ (minpoly F x).natDegree ∣ m := fun x => by
    rw [QuadraticFixedPointSum.mem_fix m hm, FrobeniusOrbitRoots.fix_iff]
  have hS : {P : MonicIrreduciblePoly F | P.1.natDegree ∣ m} = ↑(X0.image mp) := by
    ext P
    simp only [Set.mem_setOf_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe]
    constructor
    · intro hP
      have hdeg : (P.1.map (algebraMap F (AlgebraicClosure F))).degree ≠ 0 := by
        rw [degree_map]
        exact (degree_pos_of_irreducible P.2.2).ne'
      obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hdeg
      have hx' : x ∈ RootsInClosureFinset P.1 := by
        unfold RootsInClosureFinset
        rw [Multiset.mem_toFinset, mem_roots (Polynomial.map_ne_zero P.2.1.ne_zero)]
        exact hx
      have hmx := (mem_roots_iff P x).mp hx'
      refine ⟨x, (hX0 x).mpr (by rw [hmx]; exact hP), Subtype.ext hmx⟩
    · rintro ⟨y, hy, rfl⟩
      exact (hX0 y).mp hy
  rw [hS, finsum_mem_coe_finset, ← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_image]
    constructor
    · intro hx
      exact ⟨mp x, ⟨x, hx, rfl⟩, (mem_roots_iff _ x).mpr rfl⟩
    · rintro ⟨P, ⟨y, hy, rfl⟩, hxP⟩
      have h := (mem_roots_iff _ x).mp hxP
      rw [hX0]
      rw [hX0] at hy
      simp only [mp] at h
      rw [h]; exact hy
  · intro P _ P' _ hPP'
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    apply hPP'
    exact Subtype.ext (((mem_roots_iff P x).mp hx).symm.trans ((mem_roots_iff P' x).mp hx'))

end FrobeniusRootPartitionProof
end G
end PadicSections
