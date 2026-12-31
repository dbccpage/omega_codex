import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace CharpolyPowerTrace

open Polynomial

theorem det_aeval_prod {K : Type} [Field K] {n : ℕ} (B : Matrix (Fin n) (Fin n) K)
    (s : Multiset K[X]) :
    (aeval B s.prod).det = (s.map (fun q => (aeval B q).det)).prod := by
  let φ : K[X] →* K := Matrix.detMonoidHom.comp (aeval B).toRingHom.toMonoidHom
  have h : ∀ q, φ q = (aeval B q).det := fun q => rfl
  rw [← h, map_multiset_prod]
  rfl

theorem charpoly_pow_eq {K : Type} [Field K] [IsAlgClosed K] [Infinite K] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) K) (m : ℕ) (hm : 1 ≤ m) :
    (B ^ m).charpoly = ((B.charpoly.roots.map (· ^ m)).map (fun a => X - C a)).prod := by
  classical
  have hsB : Splits B.charpoly := IsAlgClosed.splits _
  have hcard : Multiset.card B.charpoly.roots = n := by
    rw [splits_iff_card_roots.1 hsB, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hdet : ∀ ρ : K, (aeval B (X - C ρ)).det =
      (B.charpoly.roots.map (fun r => r - ρ)).prod := by
    intro ρ
    have h1 : aeval B (X - C ρ) = -(Matrix.scalar (Fin n) ρ - B) := by
      rw [neg_sub]; simp; rfl
    rw [h1, Matrix.det_neg, ← Matrix.eval_charpoly, hsB.eval_eq_prod_roots_of_monic B.charpoly_monic,
      Fintype.card_fin, show ((-1 : K) ^ n) = (-1) ^ (Multiset.card B.charpoly.roots) by rw [hcard],
      ← Multiset.card_map (fun x => ρ - x) B.charpoly.roots, ← Multiset.prod_map_neg, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro r _
    simp
  apply Polynomial.funext
  intro t
  have hqm : (X ^ m - C t : K[X]).Monic := monic_X_pow_sub_C t (by omega)
  have hqs : Splits (X ^ m - C t : K[X]) := IsAlgClosed.splits _
  have haq : (aeval B (X ^ m - C t : K[X])).det =
      ((X ^ m - C t : K[X]).roots.map (fun ρ => (aeval B (X - C ρ)).det)).prod := by
    conv_lhs => rw [hqs.eq_prod_roots_of_monic hqm]
    rw [det_aeval_prod, Multiset.map_map]
    rfl
  have hn : Matrix.scalar (Fin n) t - B ^ m = -(aeval B (X ^ m - C t : K[X])) := by
    rw [map_sub, neg_sub]; simp; rfl
  rw [Matrix.eval_charpoly, hn, Matrix.det_neg, haq]
  simp_rw [hdet]
  rw [Multiset.prod_map_prod_map]
  have h3 : ∀ r : K, ((X ^ m - C t : K[X]).roots.map (fun ρ => r - ρ)).prod = r ^ m - t := by
    intro r
    rw [← hqs.eval_eq_prod_roots_of_monic hqm]
    simp
  simp_rw [h3]
  rw [eval_multiset_prod, Multiset.map_map, Multiset.map_map, Fintype.card_fin,
    show ((-1 : K) ^ n) = (-1) ^ (Multiset.card B.charpoly.roots) by rw [hcard],
    ← Multiset.card_map (fun x => x ^ m - t) B.charpoly.roots, ← Multiset.prod_map_neg, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro r _
  simp

theorem trace_pow_eq {K : Type} [Field K] [IsAlgClosed K] [Infinite K] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) K) (m : ℕ) (hm : 1 ≤ m) :
    (B ^ m).trace = (B.charpoly.roots.map (· ^ m)).sum := by
  rw [Matrix.trace_eq_sum_roots_charpoly, charpoly_pow_eq B m hm, roots_multiset_prod_X_sub_C]

end CharpolyPowerTrace
end G
end PadicSections
