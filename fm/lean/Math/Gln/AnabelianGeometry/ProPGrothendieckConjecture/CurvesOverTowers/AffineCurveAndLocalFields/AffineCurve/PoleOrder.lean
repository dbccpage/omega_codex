import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.AffineCurve.DivisorDegree

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Polynomial
variable {p : ℕ} [Fact p.Prime]
def a1_d (g : Rb p) : ℕ := (Algebra.norm (PrimeFieldAlgClosure p)[X] g).natDegree
theorem a1_df {g : Rb p} (h : g ≠ 0) : Module.finrank (PrimeFieldAlgClosure p) (Rb p ⧸ Ideal.span {g}) = a1_d g := finrank_quotient_span_eq_natDegree_norm (AdjoinRoot.powerBasis' artinSchreier_monic_and_natDegree.1).basis h
theorem poleOrder_mul₂ {g h : Rb p} (a : g ≠ 0) (b : h ≠ 0) : a1_d (g * h) = a1_d g + a1_d h := by
  have n {g : Rb p} := Algebra.norm_ne_zero_iff_of_basis (AdjoinRoot.powerBasis' (artinSchreier_monic_and_natDegree (p := p)).1).basis (x := g)
  rw [a1_d, map_mul, natDegree_mul (n.2 a) (n.2 b)]; rfl
def a1_Y : Rb p := AdjoinRoot.mk _ X
def a1_S : Rb p := AdjoinRoot.mk _ (C X)
theorem a1_r : (a1_S : Rb p) ^ 2 = a1_Y ^ p - a1_Y := by
  rw [eq_comm, ← sub_eq_zero]; simp only [a1_S, a1_Y, ← map_pow, ← map_sub, AdjoinRoot.mk_self]
def a1_h (a b : Rb p) (h : a ^ 2 = b ^ p - b) : Rb p →ₐ[PrimeFieldAlgClosure p] Rb p := AdjoinRoot.liftAlgHom _ (aeval a) b (by simp [-map_pow, h, aeval_X_pow])
theorem a1_hS (a b : Rb p) (h) : a1_h a b h a1_S = a := by simp [a1_h, a1_S]
theorem coordinateHom_apply_second (a b : Rb p) (h) : a1_h a b h a1_Y = b := by simp [a1_h, a1_Y]
theorem exists_eq_aeval_add_aeval_mul₂ (g : Rb p) : ∃ u v : (PrimeFieldAlgClosure p)[X], g = aeval a1_Y u + aeval a1_Y v * a1_S := by
  let T : Subalgebra (PrimeFieldAlgClosure p) (Rb p) := {
    carrier := {g | ∃ u v : (PrimeFieldAlgClosure p)[X], g = aeval a1_Y u + aeval a1_Y v * a1_S}
    algebraMap_mem' := fun a => ⟨C a, 0, by simp⟩
    add_mem' := by rintro _ _ ⟨u, v, rfl⟩ ⟨u', v', rfl⟩; exact ⟨u + u', v + v', by simp only [map_add]; ring⟩
    mul_mem' := by
      rintro _ _ ⟨u, v, rfl⟩ ⟨u', v', rfl⟩
      exact ⟨u * u' + v * v' * (X ^ p - X), u * v' + v * u', by simp only [map_add, map_mul, map_sub, aeval_X_pow, aeval_X, ← a1_r]; ring⟩ }
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective g
  show _ ∈ T
  induction g using Polynomial.induction_on with
  | C f =>
    induction f using Polynomial.induction_on with
    | C a => exact T.algebraMap_mem a
    | add a b u v => rw [map_add, map_add]; exact add_mem u v
    | monomial n a u => rw [pow_succ _ n, ← mul_assoc, map_mul, map_mul]; exact mul_mem u ⟨0, 1, by simp [a1_S]⟩
  | add a b u v => rw [map_add]; exact add_mem u v
  | monomial n a u => rw [pow_succ _ n, ← mul_assoc, map_mul]; exact mul_mem u ⟨X, 0, by simp [a1_Y]⟩
theorem poleOrder_aeval (w : (PrimeFieldAlgClosure p)[X]) (h : w ≠ 0) : aeval (a1_Y : Rb p) w ≠ 0 ∧ a1_d (aeval (a1_Y : Rb p) w) = 2 * w.natDegree := by
  induction w using WfDvdMonoid.induction_on_irreducible with
  | zero => exact absurd rfl h
  | unit u hu => exact ⟨(hu.map _).ne_zero, by rw [natDegree_eq_zero_of_isUnit hu]; exact natDegree_eq_zero_of_isUnit ((hu.map _).map _)⟩
  | mul a i a0 hi ih =>
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_root i (degree_pos_of_irreducible hi).ne'
    obtain ⟨u, rfl⟩ := (irreducible_X_sub_C b).associated_of_dvd hi (dvd_iff_isRoot.2 hb)
    have e : a1_d (aeval (a1_Y : Rb p) (X - C b)) = 2 := by
      let pb := AdjoinRoot.powerBasis' (artinSchreier_monic_and_natDegree (p := p)).1
      have := Module.Free.of_basis pb.basis
      have c : (Algebra.leftMulMatrix pb.basis pb.gen).charpoly = X ^ p - X - C (X ^ 2) := (charpoly_leftMulMatrix pb).trans ((AdjoinRoot.isAdjoinRootMonic _ artinSchreier_monic_and_natDegree.1).minpoly_eq artinSchreier_irreducible)
      have n : Algebra.norm (PrimeFieldAlgClosure p)[X] (algebraMap (PrimeFieldAlgClosure p)[X] (Rb p) (C b) - pb.gen) = -(X ^ 2 - C (b ^ p - b)) := by
        rw [Algebra.norm_eq_matrix_det pb.basis, map_sub, AlgHom.commutes]; exact (Matrix.eval_charpoly _ _).symm.trans (by rw [c]; simp)
      have : aeval (a1_Y : Rb p) (X - C b) = -1 * (algebraMap (PrimeFieldAlgClosure p)[X] (Rb p) (C b) - pb.gen) := by rw [neg_one_mul, neg_sub, map_sub, aeval_X, aeval_C]; rfl
      have un := isUnit_neg_one.map (Algebra.norm (PrimeFieldAlgClosure p)[X] (S := Rb p))
      rw [this, a1_d, map_mul, n, natDegree_mul un.ne_zero (neg_ne_zero.2 (X_pow_sub_C_ne_zero two_pos _)), natDegree_eq_zero_of_isUnit un, natDegree_neg, natDegree_X_pow_sub_C, zero_add]
    have n0 : aeval (a1_Y : Rb p) (X - C b) ≠ 0 := fun z => by
      have := (Algebra.norm_eq_zero_iff_of_basis (AdjoinRoot.powerBasis' (artinSchreier_monic_and_natDegree (p := p)).1).basis).2 z
      rw [a1_d, this] at e; simp at e
    have u0 := u.isUnit.map (aeval (a1_Y : Rb p))
    rw [map_mul, map_mul, poleOrder_mul₂ (mul_ne_zero n0 u0.ne_zero) (ih a0).1, poleOrder_mul₂ n0 u0.ne_zero, e, (ih a0).2, natDegree_mul hi.ne_zero a0, natDegree_eq_of_degree_eq_some (IsAlgClosed.degree_eq_one_of_irreducible _ hi),
      show a1_d _ = 0 from natDegree_eq_zero_of_isUnit (u0.map _)]
    exact ⟨mul_ne_zero (mul_ne_zero n0 u0.ne_zero) (ih a0).1, by ring⟩
theorem degree_add_eq_max_of_parity (p2 : p ≠ 2) {f g : (PrimeFieldAlgClosure p)[X]} {a b : WithBot ℕ} (u : f.degree = a + a) (v : g.degree = b + b + p) : (f + g).degree = max (a + a) (b + b + p) := by
  rw [← u, ← v]
  rcases lt_trichotomy f.degree g.degree with h | h | h
  · rw [degree_add_eq_right_of_degree_lt h, max_eq_right h.le]
  · obtain ⟨k, hk⟩ := (Fact.out : p.Prime).odd_of_ne_two p2
    by_cases f0 : f = 0
    · simp [f0]
    have := degree_ne_bot.2 f0
    rw [u, v] at h; rw [u] at this
    cases a <;> cases b <;> simp at h this
    rename_i a b
    have : a + a = b + b + p := WithBot.coe_injective h
    omega
  · rw [degree_add_eq_left_of_degree_lt h, max_eq_left h.le]
theorem poleOrder_aeval_add_aeval_mul (p2 : p ≠ 2) (u v : (PrimeFieldAlgClosure p)[X]) (h : u ≠ 0 ∨ v ≠ 0) : aeval a1_Y u + aeval a1_Y v * (a1_S : Rb p) ≠ 0 ∧ (a1_d (aeval a1_Y u + aeval a1_Y v * (a1_S : Rb p)) : WithBot ℕ) = max (u.degree + u.degree) (v.degree + v.degree + p) := by
  have hp : p.Prime := Fact.out
  let ι := a1_h (-a1_S) a1_Y ((neg_sq _).trans (a1_r (p := p)))
  have ιe (u v : (PrimeFieldAlgClosure p)[X]) : ι (aeval a1_Y u + aeval a1_Y v * a1_S) = aeval a1_Y u + aeval a1_Y (-v) * a1_S := by
    rw [map_add, map_mul, ← aeval_algHom_apply, ← aeval_algHom_apply, a1_hS, coordinateHom_apply_second, map_neg]; ring
  have inv : Function.Involutive ι := fun g => by obtain ⟨u, v, rfl⟩ := exists_eq_aeval_add_aeval_mul₂ g; rw [ιe, ιe, neg_neg]
  have df : (X ^ p - X : (PrimeFieldAlgClosure p)[X]).degree = p := by rw [degree_sub_eq_left_of_degree_lt (by simpa using hp.one_lt), degree_X_pow]
  have dw : (u * u + -(v * v * (X ^ p - X))).degree = max (u.degree + u.degree) (v.degree + v.degree + p) := degree_add_eq_max_of_parity p2 degree_mul (by simp only [degree_neg, degree_mul, df])
  have w0 : u * u + -(v * v * (X ^ p - X)) ≠ 0 := degree_ne_bot.1 (by rw [dw]; simpa [imp_iff_not_or] using h)
  obtain ⟨n, e⟩ := poleOrder_aeval _ w0
  have m : aeval (a1_Y : Rb p) (u * u + -(v * v * (X ^ p - X))) = (aeval a1_Y u + aeval a1_Y v * a1_S) * ι (aeval a1_Y u + aeval a1_Y v * a1_S) := by
    simp only [ιe, map_add (aeval _), map_mul (aeval _), map_neg, map_sub, aeval_X_pow, aeval_X, ← a1_r]; ring
  rw [m] at n e
  have g0 := left_ne_zero_of_mul n
  have q := (Ideal.quotientEquivAlg (Ideal.span {aeval a1_Y u + aeval a1_Y v * a1_S}) (Ideal.span {ι (aeval a1_Y u + aeval a1_Y v * a1_S)}) (AlgEquiv.ofBijective ι inv.bijective) (by rw [Ideal.map_span, Set.image_singleton]; rfl)).toLinearEquiv.finrank_eq
  rw [a1_df g0, a1_df (right_ne_zero_of_mul n)] at q
  rw [poleOrder_mul₂ g0 (right_ne_zero_of_mul n), ← q] at e
  exact ⟨g0, by rw [← dw, degree_eq_natDegree w0]; congr 1; omega⟩
end ProPGrothendieck.CurvesOverTowers
