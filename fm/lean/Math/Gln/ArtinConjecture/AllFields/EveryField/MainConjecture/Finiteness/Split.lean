import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
noncomputable section
namespace ArtinAllFields.EF.MC.TupleFiniteness
open IsLocalRing Polynomial
variable {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι]

theorem exists_roots [IsLocalRing R] {Q : R[X]} (mon : Q.Monic) {k m : ℕ} (deg : Q.natDegree = k) (dvd : Q ∣ (X - 1) ^ m) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsLocalRing B) (f : R →+* B) (s : B →+ R) (l : Fin k → B), f.Finite ∧ s 1 = 1 ∧ (∀ a x, s (f a * x) = a * s x) ∧
      Q.map f = ∏ i, (X - C (l i)) := by
  induction k generalizing R with
  | zero => exact ⟨R, _, ‹_›, .id _, .id _, 0, .id _, rfl, fun _ _ => rfl, by simpa using mon.natDegree_eq_zero.1 deg⟩
  | succ k ih =>
  obtain ⟨t, t1⟩ : ∃ t : AdjoinRoot Q →ₗ[R] R, t 1 = 1 := ⟨lcoeff R 0 ∘ₗ AdjoinRoot.modByMonicHom mon, by
    rw [← map_one (AdjoinRoot.mk Q), LinearMap.comp_apply, AdjoinRoot.modByMonicHom_mk,
      (modByMonic_eq_self_iff mon).2 (degree_lt_degree (by simp [deg]))]; simp⟩
  have : Nontrivial (AdjoinRoot Q) := ⟨1, 0, fun h => by simp [h] at t1⟩
  have un (P : R[X]) (h : IsUnit (P.eval 1)) : IsUnit (AdjoinRoot.mk Q P) := by
    have : IsNilpotent (AdjoinRoot.mk Q (P - C (P.eval 1))) :=
      ⟨m, by rw [← map_pow, AdjoinRoot.mk_eq_zero]; exact dvd.trans (pow_dvd_pow_of_dvd X_sub_C_dvd_sub_C_eval m)⟩
    simpa using this.isUnit_add_right_of_commute (h.map (AdjoinRoot.of Q)) (.all _ _)
  have : IsLocalRing (AdjoinRoot Q) := .of_isUnit_or_isUnit_one_sub_self (AdjoinRoot.mk_surjective.forall.2 fun P =>
    (isUnit_or_isUnit_one_sub_self (P.eval 1)).imp (un P) fun h => by simpa using un (1 - P) (by simpa using h))
  obtain ⟨Q', e⟩ := dvd_iff_isRoot.2 (AdjoinRoot.isRoot_root Q)
  have mon' : Q'.Monic := (monic_X_sub_C _).of_mul_monic_left (e ▸ mon.map _)
  obtain ⟨B, _, _, f, s, l, fin, s1, lin, e'⟩ := ih mon' (by
    rw [← mon.natDegree_map (AdjoinRoot.of Q), e, (monic_X_sub_C _).natDegree_mul mon', natDegree_X_sub_C] at deg; omega)
    ((Dvd.intro_left _ e.symm).trans (by simpa using Polynomial.map_dvd (AdjoinRoot.of Q) dvd))
  refine ⟨B, _, ‹_›, f.comp (AdjoinRoot.of Q), t.toAddMonoidHom.comp s, Fin.cons (f (.root Q)) l, fin.comp (RingHom.finite_algebraMap.2 mon.finite_adjoinRoot),
    by simp [s1, t1], fun a x => ?_, by simp [← map_map, e, e', Fin.prod_univ_succ]⟩
  simpa [lin, Algebra.smul_def] using t.map_smul a (s x)

theorem charpoly_dvd {J : Ideal R} {e : ℕ} (nil : J ^ e = ⊥) {M : Matrix ι ι R} (h : ∀ i k, (M - 1) i k ∈ J) : M.charpoly ∣ (X - 1) ^ (Fintype.card ι * e) := by
  have o : M.map (Ideal.Quotient.mk J) = 1 := .trans (Matrix.ext fun i k => Ideal.Quotient.eq.2 (h i k)) (Matrix.map_one (Ideal.Quotient.mk J) rfl rfl)
  have m : (X - 1) ^ Fintype.card ι - M.charpoly ∈ J.map C := by
    rw [← J.mk_ker, ← ker_mapRingHom, RingHom.mem_ker]; simp [← Matrix.charpoly_map, o, Matrix.charpoly_one]
  have := Ideal.pow_mem_pow m e
  rw [← Ideal.map_pow, nil, Ideal.map_bot, Ideal.mem_bot] at this
  have k := sub_dvd_pow_sub_pow ((X - 1 : R[X]) ^ Fintype.card ι) ((X - 1) ^ Fintype.card ι - M.charpoly) e
  rwa [this, sub_zero, sub_sub_cancel, ← pow_mul] at k

theorem dvd_pow_sub_one {p e m i : ℕ} (hp : p.Prime) (nil : (p : R) ^ e = 0) {Q : R[X]} (h : Q ∣ (X - 1) ^ m) (le : m + e ≤ i) : Q ∣ X ^ p ^ i - 1 := by
  replace nil := congrArg (AdjoinRoot.of Q) nil
  simp only [← AdjoinRoot.mk_eq_zero, map_pow, map_sub, map_one, map_natCast, map_zero] at h nil ⊢
  generalize AdjoinRoot.mk Q X = x at h
  obtain ⟨r, k⟩ := exists_add_pow_prime_pow_eq hp (x - 1) 1 m
  rw [sub_add_cancel, pow_eq_zero_of_le (Nat.lt_pow_self hp.one_lt).le h] at k
  have := dvd_sub_pow_of_dvd_sub (p := p) (a := x ^ p ^ m) (b := 1) ⟨(x - 1) * r, by rw [k]; ring⟩ (i - m)
  rwa [pow_eq_zero_of_le (by omega) nil, zero_dvd_iff, one_pow, ← pow_mul, ← pow_add, Nat.add_sub_cancel' (by omega)] at this

variable {M : Matrix ι ι R} {l : ι → R} (h : M.charpoly = ∏ i, (X - C (l i)))
include h

theorem det_aeval {P : R[X]} (s : P.Splits) : (aeval M P).det = ∏ i, P.eval (l i) := by
  induction s using Submonoid.closure_induction with
  | one => simp
  | mul _ _ _ _ a b => simp [a, b, Finset.prod_mul_distrib]
  | mem _ m =>
    obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := m
    · simp [Algebra.algebraMap_eq_smul_one]
    rw [show aeval M (X + C a) = -(Matrix.scalar ι (-a) - M) by rw [map_add, aeval_X, aeval_C, map_neg, neg_sub, sub_neg_eq_add]; rfl,
      Matrix.det_neg, ← Matrix.eval_charpoly, h, eval_prod, ← Finset.card_univ, ← Finset.prod_neg]
    simp

theorem charpoly_pow [Nontrivial R] (k : ℕ) : (M ^ k).charpoly = ∏ i, (X - C (l i ^ k)) := by
  by_cases k0 : k = 0; · simp [k0, Matrix.charpoly_one]
  obtain ⟨B, _, _, _, _, _, s⟩ := (monic_X_pow_sub_C (X : R[X]) k0).exists_splits_map
  apply FaithfulSMul.algebraMap_injective R[X] B
  generalize algebraMap R[X] B = f at s
  have := det_aeval (M := M.map (f.comp C)) (l := fun i => f (C (l i))) (by rw [Matrix.charpoly_map, h, Polynomial.map_prod]; simp) s.neg
  simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, neg_sub, map_sub, aeval_C, aeval_X_pow, ← Matrix.map_pow] at this
  rw [Matrix.charpoly, f.map_det]
  refine .trans (congrArg _ (Matrix.ext fun i j => ?_)) (this.trans (by simp))
  by_cases e : i = j <;> simp [e, Matrix.algebraMap_matrix_apply]

end ArtinAllFields.EF.MC.TupleFiniteness
