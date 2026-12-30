import Mathlib

set_option autoImplicit false

open Polynomial

noncomputable section
namespace ArtinGaloisProofs.GermFrobeniusPower

def comp (n : ℕ) {R : Type*} [CommRing R] (h : R[X]) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => ((X ^ (j.val + 1)) %ₘ h).coeff i.val

theorem comp_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ) {h : R[X]} (hm : h.Monic) :
    (comp n h).map φ = comp n (h.map φ) := by
  ext i j
  simp only [comp, Matrix.map_apply, Matrix.of_apply]
  rw [← Polynomial.coeff_map, Polynomial.map_modByMonic φ hm, Polynomial.map_pow, Polynomial.map_X]

theorem charpoly_comp {R : Type*} [CommRing R] {h : R[X]} (hm : h.Monic) :
    (comp h.natDegree h).charpoly = h := by
  cases subsingleton_or_nontrivial R
  · exact Subsingleton.elim _ _
  let b : Module.Basis (Fin h.natDegree) R (AdjoinRoot h) := AdjoinRoot.powerBasisAux' hm
  have hb : ∀ j : Fin h.natDegree, b j = AdjoinRoot.root h ^ (j : ℕ) := fun j =>
    (AdjoinRoot.powerBasis' hm).basis_eq_pow j
  have e : comp h.natDegree h = Algebra.leftMulMatrix b (AdjoinRoot.root h) := by
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul, hb, ← pow_succ', ← AdjoinRoot.mk_X, ← map_pow]
    simp only [b, AdjoinRoot.powerBasisAux'_repr_apply_to_fun, AdjoinRoot.modByMonicHom_mk, comp, Matrix.of_apply]
  rw [e]
  have hinj := Algebra.leftMulMatrix_injective b
  have hc := Matrix.aeval_self_charpoly (Algebra.leftMulMatrix b (AdjoinRoot.root h))
  rw [Polynomial.aeval_algHom_apply] at hc
  have h0 : aeval (AdjoinRoot.root h) (Algebra.leftMulMatrix b (AdjoinRoot.root h)).charpoly = 0 :=
    hinj (by rw [hc, map_zero])
  rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero] at h0
  refine Polynomial.eq_of_monic_of_dvd_of_natDegree_le hm (Matrix.charpoly_monic _) h0 ?_
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem det_aeval_prod {S : Type*} [CommRing S] {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n S)
    (s : Finset ℕ) (q : ℕ → S[X]) : (aeval M (∏ i ∈ s, q i)).det = ∏ i ∈ s, (aeval M (q i)).det := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, map_mul, Matrix.det_mul, ih, Finset.prod_insert ha]

theorem charpoly_eval {K : Type*} [CommRing K] {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n K)
    (q : K[X]) : aeval q M.charpoly = (Matrix.scalar n q - M.map C).det := by
  rw [Matrix.charpoly, ← AlgHom.coe_toRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix_apply, Matrix.sub_apply,
    Matrix.scalar_apply, Matrix.diagonal_apply, AlgHom.coe_toRingHom]
  split_ifs <;> simp

theorem aeval_sub_C {K : Type*} [CommRing K] {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n K)
    (q : K[X]) : aeval (M.map C) (X - Polynomial.C q) = -(Matrix.scalar n q - M.map C) := by
  rw [neg_sub, map_sub, aeval_X, aeval_C, Matrix.algebraMap_eq_diagonal, Matrix.scalar_apply]
  rfl

theorem ru {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n] {f : ℕ} (hf : 0 < f) {ζ : K}
    (hζ : IsPrimitiveRoot ζ f) (M : Matrix n n K) :
    (-1) ^ Fintype.card n * expand K f (M ^ f).charpoly =
      ∏ i ∈ Finset.range f, ((-1) ^ Fintype.card n * aeval (C (ζ ^ i) * X) M.charpoly) := by
  have hζ' : IsPrimitiveRoot (C ζ : K[X]) f := hζ.map_of_injective C_injective
  have key := X_pow_sub_C_eq_prod hζ' hf (α := (X : K[X])) (a := X ^ f) rfl
  have hd := congrArg (fun q => (aeval (M.map C) q).det) key
  simp only [det_aeval_prod, aeval_sub_C, Matrix.det_neg] at hd
  have e1 : aeval (M.map C) ((X ^ f - Polynomial.C ((X : K[X]) ^ f) : K[X][X])) =
      -(Matrix.scalar n ((X : K[X]) ^ f) - (M ^ f).map C) := by
    rw [map_sub, map_pow, aeval_X, aeval_C, Matrix.algebraMap_eq_diagonal, Matrix.scalar_apply, neg_sub,
      Matrix.map_pow]
    rfl
  rw [e1, Matrix.det_neg] at hd
  rw [expand_eq_comp_X_pow, comp_eq_aeval, charpoly_eval, hd]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [charpoly_eval, map_pow]

theorem cl {R : Type*} [CommRing R] (n f : ℕ) (M : Matrix (Fin n) (Fin n) R) :
    (M ^ f).charpoly = ((comp n M.charpoly) ^ f).charpoly := by
  rcases Nat.eq_zero_or_pos f with rfl | hf
  · simp
  let R0 := MvPolynomial (Fin n × Fin n) ℤ
  let G : Matrix (Fin n) (Fin n) R0 := Matrix.of fun i j => MvPolynomial.X (i, j)
  let Ω := AlgebraicClosure (FractionRing R0)
  let ι : R0 →+* Ω := (algebraMap (FractionRing R0) Ω).comp (algebraMap R0 (FractionRing R0))
  have hι : Function.Injective ι :=
    (algebraMap (FractionRing R0) Ω).injective.comp (IsFractionRing.injective R0 (FractionRing R0))
  have hfΩ : (f : Ω) ≠ 0 := by
    have : (f : Ω) = ι (f : R0) := by simp [ι]
    rw [this, map_ne_zero_iff _ hι]
    exact_mod_cast hf.ne'
  have : NeZero (f : Ω) := ⟨hfΩ⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω f
  have hmG : G.charpoly.Monic := Matrix.charpoly_monic G
  have hU : ((G ^ f).charpoly).map ι = (((comp n G.charpoly) ^ f).charpoly).map ι := by
    rw [← Matrix.charpoly_map, ← Matrix.charpoly_map, Matrix.map_pow, Matrix.map_pow, comp_map ι n hmG,
      ← Matrix.charpoly_map]
    set M1 := G.map ι
    have hc : (comp n M1.charpoly).charpoly = M1.charpoly := by
      have hd1 : M1.charpoly.natDegree = n := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      have := charpoly_comp (Matrix.charpoly_monic M1)
      rwa [hd1] at this
    have r1 := ru hf hζ M1
    have r2 := ru hf hζ (comp n M1.charpoly)
    rw [hc, ← r1] at r2
    exact expand_injective hf (mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) r2.symm)
  have h0 := Polynomial.map_injective ι hι hU
  let ev : R0 →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) fun ij => M ij.1 ij.2
  have hG : G.map ev = M := by
    ext i j
    change MvPolynomial.eval₂Hom (Int.castRingHom R) (fun ij : Fin n × Fin n => M ij.1 ij.2)
      (MvPolynomial.X (i, j)) = M i j
    rw [MvPolynomial.eval₂Hom_X']
  have := congrArg (Polynomial.map ev) h0
  rwa [← Matrix.charpoly_map, ← Matrix.charpoly_map, Matrix.map_pow, Matrix.map_pow, hG, comp_map ev n hmG,
    ← Matrix.charpoly_map, hG] at this

theorem cl' {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n] (k f : ℕ) (M : Matrix n n R)
    (hk : Fintype.card n = k) : (M ^ f).charpoly = ((comp k M.charpoly) ^ f).charpoly := by
  subst hk
  let e := Fintype.equivFin n
  have hp : Matrix.reindex e e (M ^ f) = (Matrix.reindex e e M) ^ f := by
    rw [← Matrix.reindexAlgEquiv_apply R R, ← Matrix.reindexAlgEquiv_apply R R, map_pow]
  rw [← Matrix.charpoly_reindex e (M ^ f), hp, cl, Matrix.charpoly_reindex]

theorem u2 {R : Type*} [CommRing R] {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (f : ℕ) (M : Matrix n n R) (N : Matrix m m R) (h : M.charpoly = N.charpoly) :
    (M ^ f).charpoly = (N ^ f).charpoly := by
  cases subsingleton_or_nontrivial R
  · exact Subsingleton.elim _ _
  have hc : Fintype.card m = Fintype.card n := by
    rw [← Matrix.charpoly_natDegree_eq_dim M, ← Matrix.charpoly_natDegree_eq_dim N, h]
  rw [cl' _ f M rfl, cl' _ f N hc, h]

theorem charpoly_diag_pow {K : Type*} [CommRing K] {n : Type*} [Fintype n] [DecidableEq n] (α : n → K) (f : ℕ) :
    (Matrix.diagonal α ^ f).charpoly = ∏ i, (X - C (α i ^ f)) := by
  rw [Matrix.diagonal_pow, Matrix.charpoly_diagonal]
  rfl

end ArtinGaloisProofs.GermFrobeniusPower
