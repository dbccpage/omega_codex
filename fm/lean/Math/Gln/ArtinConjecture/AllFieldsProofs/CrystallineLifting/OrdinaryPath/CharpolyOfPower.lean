import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.WeightChoice.Statements
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.ResiduallyTrivialTowers
open Polynomial

section
variable {K : Type} [Field K] {N : ℕ}

theorem det_sub_scalar_of_charpoly (A : Matrix (Fin N) (Fin N) K) (R : Multiset K)
    (h : A.charpoly = (R.map fun r => X - C r).prod) (a : K) :
    (A - Matrix.scalar (Fin N) a).det = (R.map fun r => r - a).prod := by
  have hcard : R.card = N := by
    have h1 := Matrix.charpoly_natDegree_eq_dim A
    rw [h, Polynomial.natDegree_multiset_prod_X_sub_C_eq_card] at h1
    simpa using h1
  have e1 : A - Matrix.scalar (Fin N) a = -(Matrix.scalar (Fin N) a - A) := by abel
  rw [e1, Matrix.det_neg, ← Matrix.eval_charpoly, h, Polynomial.eval_multiset_prod, Multiset.map_map, Fintype.card_fin,
    ← hcard]
  have e2 : (R.map fun r => r - a) = (R.map fun r => a - r).map Neg.neg := by
    rw [Multiset.map_map]; apply Multiset.map_congr rfl; intro r _; simp
  rw [e2, Multiset.prod_map_neg, Multiset.card_map]
  congr 2
  apply Multiset.map_congr rfl
  intro r _
  simp

theorem charpoly_pow_of_roots [IsAlgClosed K] [CharZero K] (A : Matrix (Fin N) (Fin N) K) (R : Multiset K)
    (h : A.charpoly = (R.map fun r => X - C r).prod) (k : ℕ) :
    (A ^ k).charpoly = (R.map fun r => X - C (r ^ k)).prod := by
  have hcard : R.card = N := by
    have h1 := Matrix.charpoly_natDegree_eq_dim A
    rw [h, Polynomial.natDegree_multiset_prod_X_sub_C_eq_card] at h1
    simpa using h1
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [pow_zero, Matrix.charpoly_one, Fintype.card_fin, map_one, Multiset.map_const', Multiset.prod_replicate, hcard]
  have : NeZero (k : K) := ⟨by exact_mod_cast hk.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K k
  apply Polynomial.funext
  intro μ
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq μ hk
  have hid := X_pow_sub_C_eq_prod hζ hk hc
  let d : K[X] →* K := (Matrix.detMonoidHom).comp (Polynomial.aeval A).toRingHom.toMonoidHom
  have hd : ∀ q : K[X], d q = (Polynomial.aeval A q).det := fun _ => rfl
  have h1 := congrArg d hid
  rw [map_prod] at h1
  simp only [hd, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at h1
  have hs : ∀ a : K, (algebraMap K (Matrix (Fin N) (Fin N) K)) a = Matrix.scalar (Fin N) a := fun a => by
    rw [Matrix.algebraMap_eq_diagonal]; rfl
  simp only [hs, det_sub_scalar_of_charpoly A R h] at h1
  have h2 : ∀ r : K, r ^ k - μ = ∏ i ∈ Finset.range k, (r - ζ ^ i * c) := fun r => by
    have := congrArg (Polynomial.eval r) hid
    simpa [Polynomial.eval_prod] using this
  have h3 : (A ^ k - Matrix.scalar (Fin N) μ).det = (R.map fun r => r ^ k - μ).prod := by
    rw [h1, Finset.prod_eq_multiset_prod,
      Multiset.prod_map_prod_map (Finset.range k).val R (f := fun i r => r - ζ ^ i * c)]
    congr 1
    apply Multiset.map_congr rfl
    intro r _
    rw [h2 r, Finset.prod_eq_multiset_prod]
  rw [Matrix.eval_charpoly, Polynomial.eval_multiset_prod, Multiset.map_map]
  have e1 : Matrix.scalar (Fin N) μ - A ^ k = -(A ^ k - Matrix.scalar (Fin N) μ) := by abel
  rw [e1, Matrix.det_neg, h3, Fintype.card_fin, ← hcard]
  have e2 : (R.map fun r => μ - r ^ k) = (R.map fun r => r ^ k - μ).map Neg.neg := by
    rw [Multiset.map_map]; apply Multiset.map_congr rfl; intro r _; simp
  rw [show (R.map ((fun q => Polynomial.eval μ q) ∘ fun r => X - C (r ^ k))) = R.map fun r => μ - r ^ k by
    apply Multiset.map_congr rfl; intro r _; simp, e2, Multiset.prod_map_neg, Multiset.card_map]
end

end ArtinAllFieldsProofs.ResiduallyTrivialTowers
