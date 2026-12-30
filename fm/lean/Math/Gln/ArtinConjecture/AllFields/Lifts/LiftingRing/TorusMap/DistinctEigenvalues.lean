import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
noncomputable section
namespace ArtinAllFields.GaloisLifts.LiftingRing.Tor
open Gal IsLocalRing Function Polynomial
variable {n : ℕ} {R k B : Type} [CommRing R] [Field k] [Ring B] [Algebra R B] {t : Fin n → R} {l : Fin (n + 1) → R} {y : Mat n R}

def Sep (l : Fin (n + 1) → R) : Prop := Pairwise fun i j => IsUnit (l i - l j)

theorem sep_of (h : (∏ i, (X - C (l i))).Separable) : Sep l := fun i j ne => by
  have := h.of_dvd (Finset.prod_dvd_prod_of_subset {i, j} _ _ (Finset.subset_univ _))
  rw [Finset.prod_pair ne] at this
  simpa [isCoprime_zero_left] using this.isCoprime.map (evalRingHom (l i))

theorem Sep.coprime (h : Sep l) : Pairwise (IsCoprime on fun i => X - C (l i)) := fun _ _ ne => isCoprime_X_sub_C_of_isUnit_sub (h ne)
theorem Sep.separable (h : Sep l) : (∏ i, (X - C (l i))).Separable := separable_prod h.coprime fun _ => separable_X_sub_C
theorem Sep.dvd (h : Sep l) {q : R[X]} (z : ∀ i, q.eval (l i) = 0) : ∏ i, (X - C (l i)) ∣ q :=
  Fintype.prod_dvd_of_coprime h.coprime fun i => dvd_iff_isRoot.2 (z i)

theorem Sep.surj (h : Sep l) : Surjective (aeval (R := R) l) := fun d => by
  have u : IsUnit (Matrix.vandermonde l) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_vandermonde]
    exact IsUnit.prod_iff.2 fun i _ => IsUnit.prod_iff.2 fun j m => h (Finset.mem_Ioi.1 m).ne'
  obtain ⟨c, rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.2 u d
  exact ⟨∑ i, c i • X ^ i.1, by ext; simp [Matrix.mulVec, dotProduct, mul_comm]⟩

theorem Sep.lin (h : Sep l) (M : Mat n R) (i) : ∃ c : Mat n R, ∀ Z (d : Fin (n + 1) → R),
    (∀ a : ℕ, (M ^ a * Z).trace = ∑ j, l j ^ a * d j) → (c * Z).trace = d i := by
  obtain ⟨q, e⟩ := h.surj (Pi.single i 1)
  refine ⟨aeval M q, fun Z d H => ?_⟩
  rw [← single_one_dotProduct i d, ← e]
  simp only [aeval_eq_sum_range, Finset.sum_mul, Matrix.trace_sum, smul_mul_assoc, Matrix.trace_smul, H, sum_dotProduct, smul_dotProduct]; rfl

theorem Sep.exists_hom (h : Sep l) (e : (toMat t y).charpoly = ∏ i, (X - C (l i))) : ∃ Φ : (Fin (n + 1) → R) →ₐ[R] Ot t, Φ l = Ot.of t y := by
  have k q (m : q ∈ RingHom.ker (aeval (R := R) l)) : aeval (Ot.of t y) q = 0 := by
    obtain ⟨c, rfl⟩ := h.dvd (q := q) fun i => (aeval_algHom_apply (Pi.evalAlgHom R _ i) l q).trans (congrFun m i)
    rw [map_mul, ← e, Ot.aeval_charpoly, zero_mul]
  let E := Ideal.quotientKerAlgEquivOfSurjective h.surj
  refine ⟨(Ideal.Quotient.liftₐ _ _ k).comp E.symm.toAlgHom, ?_⟩
  exact (congrArg (Ideal.Quotient.liftₐ _ _ k) ((E.symm_apply_eq (y := Ideal.Quotient.mk _ X)).2 (aeval_X (R := R) l).symm)).trans (aeval_X (R := R) _)

theorem Sep.diag [IsLocalRing R] (h : Sep l) (Φ : (Fin (n + 1) → R) →ₐ[R] Mat n R) (e : (Φ l).charpoly = ∏ i, (X - C (l i))) :
    Injective Φ ∧ ∀ a, (Φ a).charpoly = ∏ i, (X - C (a i)) := by
  have this i : ∃ r c, residue R (Φ (Pi.single i 1) r c) ≠ 0 := by
    by_contra! z
    have u : IsUnit (algebraMap R _ (l i) - l + Pi.single i 1) := Pi.isUnit_iff.2 fun j => by
      obtain rfl | ne := eq_or_ne j i
      · simp
      · simpa [ne] using h ne.symm
    have d : (algebraMap R _ (l i) - Φ l).det = 0 := (Matrix.eval_charpoly (Φ l) (l i)).symm.trans (by
      rw [e, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp))
    have := (u.map Φ).map (residue R).mapMatrix
    rw [map_add, map_add, show (residue R).mapMatrix (Φ (Pi.single i 1)) = 0 from Matrix.ext z, add_zero, Matrix.isUnit_iff_isUnit_det,
      ← RingHom.map_det, map_sub, Φ.commutes, d] at this
    simp at this
  choose r c ne using this
  let V : Mat n R := .of fun a i => Φ (Pi.single i 1) a (c i)
  have k a : Φ a * V = V * .diagonal a := by
    ext r i
    change (Φ a * Φ (Pi.single i 1)) r (c i) = _
    rw [← map_mul, ← Pi.single_mul_right, ← smul_eq_mul, Pi.single_smul', map_smul, Matrix.mul_diagonal]; exact mul_comm _ _
  have w : (Matrix.of fun i => Φ (Pi.single i 1) (r i)) * V = .diagonal fun i => V (r i) i := by
    ext i j
    refine (congrFun₂ (k (Pi.single i 1)) (r i) j).trans ?_
    obtain rfl | ne := eq_or_ne i j
    · simp
    · simp [ne, ne.symm]
  obtain ⟨U, hU⟩ : IsUnit V := isUnit_of_mul_isUnit_right (w ▸ Matrix.isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i => (residue_ne_zero_iff_isUnit _).1 (ne i)))
  rw [← hU] at k
  refine ⟨fun a b e => Matrix.diagonal_injective (U.mul_right_inj.1 (by rw [← k, e, k])), fun a => ?_⟩
  rw [← U.mul_inv_cancel_right (Φ a), k, Matrix.charpoly_mul_comm, U.inv_mul_cancel_left, Matrix.charpoly_diagonal]

open TrivSqZeroExt in
theorem centraliser (h : (toMat t y).charpoly.Separable) {z} (c : Commute (Ot.of t y) (Ot.of t z)) : ∃ q : R[X], aeval (Ot.of t y) q = Ot.of t z := by
  let t' : Fin n → DualNumber R := inlHom R R ∘ t
  let u (w : Ot t') : Ot t := Ot.of t (((Ot.of t').symm w).map fst)
  let d (w : Ot t') : Ot t := Ot.of t (((Ot.of t').symm w).map snd)
  have cs i m k : cst t' i m k = inl (cst t i m k) := (map_cst t (inlHom R R) i m k).symm
  have um a b : u (a * b) = u a * u b := congrArg (Ot.of t) (map_orderMul t' (fstHom R R R).toRingHom a b)
  have dm a b : d (a * b) = u a * d b + d a * u b := by
    simp only [u, d, ← Ot.of_algebraMul, ← map_add, Ot.symm_mul]
    refine congrArg _ (Matrix.ext fun i k => ?_)
    simp only [Matrix.map_apply, Matrix.add_apply, orderMul_apply, snd_sum, ← Finset.sum_add_distrib, cs]
    exact Finset.sum_congr rfl fun _ _ => by simp
  have al (f : DualNumber R → R) (z : f 0 = 0) (r) : Ot.of t (((Ot.of t').symm (algebraMap _ _ r)).map f) = algebraMap R _ (f r) := by
    simp only [Algebra.algebraMap_eq_smul_one, map_smul, Ot.symm_one]
    rw [← Ot.of_one, ← map_smul]
    exact congrArg _ (by ext; simp [Matrix.one_apply, apply_ite f, z])
  obtain ⟨W, uW, dW⟩ : ∃ W, u W = Ot.of t y ∧ d W = Ot.of t z := ⟨Ot.of t' (.of fun i k => (y i k, z i k)), rfl, rfl⟩
  let π := (fstHom R R R).toRingHom
  have K (q : (DualNumber R)[X]) : u (aeval W q) = aeval (Ot.of t y) (q.map π) ∧
      ∃ Q : R[X], d (aeval W q) = aeval (Ot.of t y) (derivative (q.map π)) * Ot.of t z + aeval (Ot.of t y) Q := by
    induction q using Polynomial.induction_on with
    | C r => exact ⟨by simpa using! al fst rfl r, C r.snd, by simpa using al snd rfl r⟩
    | add a b x y =>
      obtain ⟨x, P, e⟩ := x; obtain ⟨y, Q, f⟩ := y
      simp only [map_add, Polynomial.map_add]
      exact ⟨congrArg₂ (· + ·) x y, P + Q, (congrArg₂ (· + ·) e f).trans (by simp only [map_add, add_mul]; abel)⟩
    | monomial m r x =>
      rw [pow_succ, ← mul_assoc]
      generalize C r * X ^ m = q at x
      obtain ⟨x, Q, e⟩ := x
      exact ⟨by simp [um, x, uW], Q * X, by simp [dm, x, e, uW, dW, add_mul, mul_assoc, c.eq]; abel⟩
  obtain ⟨w, rfl⟩ := (Ot.of t').surjective W
  obtain ⟨-, Q, e⟩ := K (toMat t' w).charpoly
  rw [Ot.aeval_charpoly, ← Matrix.charpoly_map, map_toMat, show w.map π = y from (Ot.of t).injective uW, show π ∘ t' = t from rfl] at e
  obtain ⟨a, b, o⟩ := h
  have o := congrArg (aeval (Ot.of t y)) o
  rw [map_add, map_mul, Ot.aeval_charpoly, mul_zero, zero_add, map_mul, map_one] at o
  exact ⟨b * -Q, by rw [map_mul, map_neg, neg_eq_of_add_eq_zero_left e.symm, ← mul_assoc, o, one_mul]⟩

theorem commute_aeval {x z : B} (c : Commute x z) (q : R[X]) : Commute (aeval x q) z :=
  (Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton R x) c.symm).symm

variable {p : ℕ} [hp : Fact p.Prime]

theorem Sep.commute (h : Sep l) (e : (toMat t y).charpoly = ∏ i, (X - C (l i))) (nil : IsNilpotent (p : R)) {a : ℕ} {z}
    (c : Commute (Ot.of t y ^ p ^ a) z) : Commute (Ot.of t y) z := by
  have s : Sep (l ^ p ^ a) := fun i j ne => by
    obtain ⟨r, e⟩ := exists_add_pow_prime_pow_eq hp.out (l i - l j) (l j) a
    rw [sub_add_cancel] at e
    convert ((Commute.all _ ((l i - l j) * l j * r)).isNilpotent_mul_right nil).isUnit_add_left_of_commute ((h ne).pow (p ^ a)) (.all _ _) using 1
    simp only [Pi.pow_apply]; linear_combination e
  obtain ⟨Φ, e⟩ := h.exists_hom e
  obtain ⟨q, k⟩ := s.surj l
  have := commute_aeval c q
  rwa [← e, ← map_pow, aeval_algHom_apply, k, e] at this

theorem exists_pow (nil : IsNilpotent (p : R)) {x : B} (h : IsNilpotent (x - 1)) : ∃ a : ℕ, x ^ p ^ a = 1 := by
  obtain ⟨a, h⟩ := h
  obtain ⟨m, nil⟩ := nil.map (algebraMap R B)
  obtain ⟨r, e⟩ := exists_add_pow_prime_pow_eq hp.out (X - 1 : R[X]) 1 a
  rw [sub_add_cancel] at e
  obtain ⟨c, e⟩ := dvd_sub_pow_of_dvd_sub (p := p) (a := (X : R[X]) ^ p ^ a) (b := (X - 1) ^ p ^ a + 1) ⟨(X - 1) * r, by linear_combination e⟩ m
  rw [map_natCast] at nil
  exact ⟨a + m, by simpa [pow_add, pow_mul, nil, pow_eq_zero_of_le (Nat.lt_pow_self hp.out.one_lt).le h, sub_eq_zero] using congrArg (aeval x) e⟩

theorem exists_roots [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R] {r : R →+* k} (su : Surjective r) {M : Mat n R} {d : Fin (n + 1) → k}
    (s : (M.map r).charpoly.Separable) (e : (M.map r).charpoly = ∏ i, (X - C (d i))) : ∃ l, Sep l ∧ r ∘ l = d ∧ M.charpoly = ∏ i, (X - C (l i)) := by
  have := IsLocalHom.of_surjective r su
  rw [Matrix.charpoly_map] at s e
  have this i : ∃ l, M.charpoly.IsRoot l ∧ r l = d i := by
    obtain ⟨a, h⟩ := su (d i)
    have z : (M.charpoly.map r).eval (r a) = 0 := by rw [e, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h])
    have u := s.aeval_derivative_ne_zero z
    rw [coe_aeval_eq_eval, derivative_map] at u
    rw [eval_map, eval₂_hom] at u z
    exact (HenselianRing.is_henselian (I := maximalIdeal R) _ M.charpoly_monic a ((ker_eq_maximalIdeal r su).le z) ((u.isUnit.of_map r _).map _)).imp
      fun l m => ⟨m.1, ((RingHom.sub_mem_ker_iff r).1 ((ker_eq_maximalIdeal r su).ge m.2)).trans h⟩
  choose l z h using this
  have S : Sep l := fun i j ne => .of_map r _ (by rw [map_sub, h, h]; exact sep_of (e ▸ s) ne)
  exact ⟨l, S, funext h, eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C _ _) M.charpoly_monic (S.dvd z) (by simp)⟩

end ArtinAllFields.GaloisLifts.LiftingRing.Tor
