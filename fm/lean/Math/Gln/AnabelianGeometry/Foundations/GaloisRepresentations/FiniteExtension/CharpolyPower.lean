import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FiniteExtension.PolynomialLemmas

noncomputable section

namespace PadicSections
namespace G
namespace CharpolyOfMatrixPower

open Polynomial Matrix CharpolyRootsOfUnityProduct

variable {R : Type} [CommRing R]

theorem list_range_prod {M : Type} [CommMonoid M] (g : ℕ → M) (k : ℕ) :
    ((List.range k).map g).prod = ∏ i ∈ Finset.range k, g i := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.range_succ, List.map_append, List.prod_append, ih, Finset.prod_range_succ]; simp

theorem charpoly_pow [Nontrivial R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (B : Multiset R)
    (hB : M.charpoly = (B.map fun b => X - C b).prod) (k : ℕ) (hk : 0 < k) (ζ : R)
    (hζ : ∏ i ∈ Finset.range k, (1 - C (ζ ^ i) * X) = 1 - X ^ k) :
    (M ^ k).charpoly = (B.map fun b => X - C (b ^ k)).prod := by
  have hc : Multiset.card B = n := by
    have := M.charpoly_natDegree_eq_dim
    rw [hB, natDegree_multiset_prod_X_sub_C_eq_card] at this
    simpa using this
  have key := charpoly_of_rev (M ^ k) (B.map (· ^ k)) (by simp [hc])
  rw [Multiset.map_map, Multiset.map_map] at key
  refine key ?_
  apply expand_injective hk
  rw [expand_eq_comp_X_pow, expand_eq_comp_X_pow, ← det_comp]
  set N : Matrix (Fin n) (Fin n) R[X] := (X : R[X]) • M.map C with hN
  have e1 : (X ^ k : R[X]) • (M ^ k).map C = N ^ k := by rw [hN, _root_.smul_pow, Matrix.map_pow]
  have e2 : (1 : Matrix (Fin n) (Fin n) R[X]) - N ^ k = aeval N (1 - X ^ k : R[X]) := by simp
  rw [e1, e2, ← hζ, ← list_range_prod, map_list_prod, ← Matrix.coe_detMonoidHom, map_list_prod,
    List.map_map, List.map_map, list_range_prod]
  simp only [Function.comp_apply, Matrix.coe_detMonoidHom, aeval_one_sub, hN, smul_smul_X, det_comp,
    charpolyRev_of M B hB, multiset_prod_comp, Multiset.map_map]
  simp only [Function.comp_def, sub_comp, one_comp, mul_comp, C_comp, X_comp]
  rw [Finset.prod_eq_multiset_prod, Multiset.prod_map_prod_map]
  congr 1
  apply Multiset.map_congr rfl
  intro b _
  have := congrArg (fun p => p.comp (C b * X)) hζ
  simp only [prod_comp, sub_comp, one_comp, mul_comp, C_comp, X_comp, pow_comp] at this
  rw [← Finset.prod_eq_multiset_prod]
  calc _ = ∏ i ∈ Finset.range k, (1 - C (ζ ^ i) * (C b * X)) := by
          refine Finset.prod_congr rfl fun i _ => ?_; ring
    _ = _ := by rw [this, mul_pow, ← C_pow]

end CharpolyOfMatrixPower
end G
end PadicSections
