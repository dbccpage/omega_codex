import Mathlib

set_option autoImplicit false

open Polynomial

namespace ArtinGaloisProofs.ReflectedHeckePolynomial

theorem exists_charpoly {R : Type} [CommRing R] [Nontrivial R] (g : R[X]) (hg : g.Monic) :
    ∃ M : Matrix (Fin g.natDegree) (Fin g.natDegree) R, M.charpoly = g := by
  let pb := AdjoinRoot.powerBasis' hg
  refine ⟨Algebra.leftMulMatrix pb.basis (AdjoinRoot.root g), ?_⟩
  set M : Matrix (Fin g.natDegree) (Fin g.natDegree) R := Algebra.leftMulMatrix pb.basis (AdjoinRoot.root g) with hMdef
  have h0 : Polynomial.aeval (AdjoinRoot.root g) M.charpoly = 0 := by
    apply Algebra.leftMulMatrix_injective pb.basis
    rw [← Polynomial.aeval_algHom_apply, map_zero]
    exact Matrix.aeval_self_charpoly M
  have hdvd : g ∣ M.charpoly := by
    rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq]
    exact h0
  exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hg (Matrix.charpoly_monic M) hdvd
    (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin])

section field
variable {L : Type} [Field L] {n : ℕ}

theorem det_sub_alg (M : Matrix (Fin n) (Fin n) L) (α : Fin n → L) (hM : M.charpoly = ∏ i, (X - C (α i))) (r : L) :
    (M - algebraMap L (Matrix (Fin n) (Fin n) L) r).det = ∏ i, (α i - r) := by
  have h1 : (Matrix.scalar (Fin n) r - M).det = ∏ i, (r - α i) := by
    rw [← Matrix.eval_charpoly, hM, Polynomial.eval_prod]
    simp
  have h2 : M - algebraMap L (Matrix (Fin n) (Fin n) L) r = -(Matrix.scalar (Fin n) r - M) := by
    rw [neg_sub]; rfl
  rw [h2, Matrix.det_neg, h1, Fintype.card_fin]
  rw [show ((-1 : L)) ^ n = ∏ _i : Fin n, (-1 : L) by simp, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by ring

theorem det_aeval_prod (M : Matrix (Fin n) (Fin n) L) (α : Fin n → L) (hM : M.charpoly = ∏ i, (X - C (α i)))
    (m : Multiset L) :
    (Polynomial.aeval M (m.map fun r => X - C r).prod).det = ∏ i, ((m.map fun r => X - C r).prod).eval (α i) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul, Matrix.det_mul, ih]
    simp only [Polynomial.eval_mul, Finset.prod_mul_distrib]
    congr 1
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, det_sub_alg M α hM a]
    simp

theorem charpoly_pow [IsAlgClosed L] (M : Matrix (Fin n) (Fin n) L) (α : Fin n → L)
    (hM : M.charpoly = ∏ i, (X - C (α i))) (f : ℕ) (hf : 0 < f) :
    (M ^ f).charpoly = ∏ i, (X - C (α i ^ f)) := by
  apply Polynomial.funext
  intro s
  set p : L[X] := X ^ f - C s with hpdef
  have hp : p.Monic := Polynomial.monic_X_pow_sub_C s hf.ne'
  have hsplit : (p.roots.map fun r => X - C r).prod = p :=
    Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp IsAlgClosed.card_roots_eq_natDegree
  have key := det_aeval_prod M α hM p.roots
  rw [hsplit] at key
  have hA : Polynomial.aeval M p = M ^ f - algebraMap L (Matrix (Fin n) (Fin n) L) s := by
    rw [hpdef, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
  rw [hA] at key
  simp only [hpdef, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at key
  rw [Matrix.eval_charpoly, Polynomial.eval_prod]
  have h2 : Matrix.scalar (Fin n) s - M ^ f = -(M ^ f - algebraMap L (Matrix (Fin n) (Fin n) L) s) := by
    rw [neg_sub]; rfl
  rw [h2, Matrix.det_neg, key, Fintype.card_fin]
  rw [show ((-1 : L)) ^ n = ∏ _i : Fin n, (-1 : L) by simp, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by simp

end field

theorem exists_charpoly_pow_of_roots {R : Type} [CommRing R] [IsDomain R] {L : Type} [Field L] [IsAlgClosed L] (ι : R →+* L)
    (hι : Function.Injective ι) (f : ℕ) (hf : 0 < f) (H G : R[X]) (hH : H.Monic) (β : Fin H.natDegree → L)
    (h1 : H.map ι = ∏ i, (X - C (β i))) (h2 : G.map ι = ∏ i, (X - C (β i ^ f))) :
    ∃ (n : ℕ) (M : Matrix (Fin n) (Fin n) R), M.charpoly = H ∧ (M ^ f).charpoly = G := by
  obtain ⟨M, hM⟩ := exists_charpoly H hH
  refine ⟨_, M, hM, ?_⟩
  apply Polynomial.map_injective ι hι
  have hMι : (M.map ι).charpoly = ∏ i, (X - C (β i)) := by
    rw [Matrix.charpoly_map, hM, h1]
  rw [h2, ← Matrix.charpoly_map, Matrix.map_pow]
  exact charpoly_pow (M.map ι) β hMι f hf

end ArtinGaloisProofs.ReflectedHeckePolynomial
