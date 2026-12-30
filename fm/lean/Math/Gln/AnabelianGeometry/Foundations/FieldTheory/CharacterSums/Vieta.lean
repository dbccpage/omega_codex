import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.CharacterSums.RootCount

noncomputable section

open Polynomial

namespace PadicSections
namespace G
namespace QuadraticCharacterVieta

open IrreducibleRootsEsymm

variable {F : Type} [Field F] [Fintype F]

lemma vieta (P : MonicIrreduciblePoly F) :
    algebraMap F (AlgebraicClosure F) (if 1 ≤ P.1.natDegree then P.1.coeff (P.1.natDegree - 1) else 0) =
      -((P.1.map (algebraMap F (AlgebraicClosure F))).roots.sum) ∧
    algebraMap F (AlgebraicClosure F) (if 2 ≤ P.1.natDegree then P.1.coeff (P.1.natDegree - 2) else 0) =
      (P.1.map (algebraMap F (AlgebraicClosure F))).roots.esymm 2 ∧
    algebraMap F (AlgebraicClosure F) ((-1) ^ P.1.natDegree * P.1.coeff 0) =
      (P.1.map (algebraMap F (AlgebraicClosure F))).roots.prod := by
  set Q := P.1.map (algebraMap F (AlgebraicClosure F)) with hQ
  have hm : Q.Monic := P.2.1.map _
  have hdeg : Q.natDegree = P.1.natDegree := natDegree_map _
  have hcard : Multiset.card Q.roots = Q.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hd1 : 1 ≤ P.1.natDegree :=
    natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible P.2.2)
  have hc : ∀ k, k ≤ P.1.natDegree → algebraMap F (AlgebraicClosure F) (P.1.coeff k) =
      (-1) ^ (P.1.natDegree - k) * Q.roots.esymm (P.1.natDegree - k) := by
    intro k hk
    rw [← coeff_map, ← hQ, coeff_eq_esymm_roots_of_card hcard (by omega), hm.leadingCoeff, one_mul,
      hdeg]
  refine ⟨?_, ?_, ?_⟩
  · rw [if_pos hd1, hc _ (by omega), show P.1.natDegree - (P.1.natDegree - 1) = 1 by omega,
      esymm_one']
    ring
  · split_ifs with h2
    · rw [hc _ (by omega), show P.1.natDegree - (P.1.natDegree - 2) = 2 by omega]
      ring
    · rw [map_zero]
      unfold Multiset.esymm
      rw [Multiset.powersetCard_eq_empty 2 (by omega)]
      simp
  · rw [map_mul, map_pow, map_neg, map_one, hc 0 (by omega), Nat.sub_zero, ← hdeg, ← hcard,
      esymm_card', ← mul_assoc, ← mul_pow]
    simp

theorem term {ψ χ : F → AlgebraicClosure ℚ} (h0 : ψ 0 = 1) (hadd : ∀ a b, ψ (a + b) = ψ a * ψ b)
    (c1 : χ 1 = 1) (cmul : ∀ a b, χ (a * b) = χ a * χ b) (t₀ : F) (P : MonicIrreduciblePoly F) (m : ℕ)
    (hdm : P.1.natDegree ∣ m) (x : AlgebraicClosure F) (hx : x ∈ RootsInClosureFinset P.1) :
    ψ (PreimageInBaseField (FrobeniusOrbitTrace F m (x ^ 2 + algebraMap F _ t₀ * x))) *
      χ (PreimageInBaseField (FrobeniusOrbitNorm F m x)) = QuadraticPolyCharacter ψ χ t₀ P.1 ^ (m / P.1.natDegree) := by
  classical
  have hd1 : 1 ≤ P.1.natDegree :=
    natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible P.2.2)
  have hroot : aeval x P.1 = 0 := (mem_roots_iff P.1 P.2.1.ne_zero x).mp hx
  have hP : P.1 = minpoly F x := minpoly.eq_of_irreducible_of_monic P.2.2 hroot P.2.1
  obtain ⟨v1, v2, v0⟩ := vieta P
  have hs := FrobeniusOrbitRoots.roots_eq x
  rw [← hP] at hs
  have hper : ∀ k' j, x ^ (Fintype.card F ^ (P.1.natDegree * k' + j)) = x ^ (Fintype.card F ^ j) := by
    have := FrobeniusOrbitRoots.periodic x; rwa [← hP] at this
  obtain ⟨k, rfl⟩ := hdm
  rw [Nat.mul_div_cancel_left k (by omega)]
  set s := (P.1.map (algebraMap F (AlgebraicClosure F))).roots with hsdef
  set A1 : F := if 1 ≤ P.1.natDegree then P.1.coeff (P.1.natDegree - 1) else 0 with hA1
  set A2 : F := if 2 ≤ P.1.natDegree then P.1.coeff (P.1.natDegree - 2) else 0 with hA2
  set c := algebraMap F (AlgebraicClosure F) t₀ with hc
  have hterm : ∀ i, (x ^ 2 + c * x) ^ (Fintype.card F ^ i) =
      (x ^ (Fintype.card F ^ i)) ^ 2 + c * x ^ (Fintype.card F ^ i) := by
    intro i
    rw [← FrobeniusOrbitRoots.pow_apply, map_add, map_mul, map_pow, hc, AlgHom.commutes,
      FrobeniusOrbitRoots.pow_apply]
  have hmulti : ∀ g : AlgebraicClosure F → AlgebraicClosure F,
      ∑ i ∈ Finset.range P.1.natDegree, g (x ^ (Fintype.card F ^ i)) = (s.map g).sum := by
    intro g
    rw [Finset.sum_eq_multiset_sum, Finset.range_val, hs, Multiset.map_map]
    rfl
  have hTr : FrobeniusOrbitTrace F (P.1.natDegree * k) (x ^ 2 + c * x) =
      algebraMap F _ ((k : F) * (A1 ^ 2 - 2 * A2 - t₀ * A1)) := by
    unfold FrobeniusOrbitTrace
    rw [Finset.sum_congr rfl (fun i _ => hterm i)]
    rw [sum_period (fun i => (x ^ (Fintype.card F ^ i)) ^ 2 + c * x ^ (Fintype.card F ^ i))
      P.1.natDegree (fun k' j => by simp only [hper]) k]
    rw [hmulti (fun y => y ^ 2 + c * y), Multiset.sum_map_add, Multiset.sum_map_mul_left,
      Multiset.map_id', sum_sq]
    have hS : s.sum = -algebraMap F (AlgebraicClosure F) A1 := by rw [v1, neg_neg]
    rw [hS, ← v2, nsmul_eq_mul]
    simp only [map_mul, map_sub, map_pow, map_natCast, map_ofNat, hc]
    ring
  have hNm : FrobeniusOrbitNorm F (P.1.natDegree * k) x =
      algebraMap F _ (((-1) ^ P.1.natDegree * P.1.coeff 0) ^ k) := by
    unfold FrobeniusOrbitNorm
    rw [prod_period (fun i => x ^ (Fintype.card F ^ i)) P.1.natDegree (fun k' j => hper k' j) k]
    rw [Finset.prod_eq_multiset_prod, Finset.range_val, ← hs, map_pow, v0]
  rw [hTr, hNm, down_map, down_map, psi_nsmul h0 hadd, chi_pow c1 cmul, ← mul_pow]
  rfl

end QuadraticCharacterVieta
end G
end PadicSections
