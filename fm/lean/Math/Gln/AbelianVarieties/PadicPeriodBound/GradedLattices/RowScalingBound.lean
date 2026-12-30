import Gln.AbelianVarieties.PadicPeriodBound.GradedLattices.CuspedLatticeOperators


open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundGradedLattices
open AbcFoundations HCone HeightLimitLattices
universe u v
open MumfordTateTateForms MumfordTateTateForms.Q
namespace Da
variable {n : ℕ} {J : Type} [Fintype J] {j : J → ℕ} (Cr : Carrier n j) {S S' : Type} [CommRing S] [CommRing S']

theorem val_unitOrOne_of_isUnit {M : Type} [Monoid M] {a : M} (h : IsUnit a) : (unitOrOne₂ a).1 = a := by
  rw [unitOrOne₂, dif_pos h]; rfl
theorem col_step {r : Cr.R} (h : Cr.lv r ≠ 0) : ∃ i a r', Cr.lv r = Cr.lv r' + 1 ∧ Cr.co r' = Cr.co r + 1 ∧
    ∀ (S : Type) [CommRing S] M x, Cr.θ S M x r = ∑ y, (∑ b, M b a * (Cr.A i b x y : S)) * Cr.θ S M y r' := by
  obtain ⟨i, a, r', e⟩ := (Cr.gen r).resolve_left h
  have c : ∀ y, Cr.A i a y r' = (Pi.single r 1 : Cr.R → ℤ) y := fun y => by
    rw [← e, mulVec_single_one]; rfl
  obtain ⟨k, hk⟩ := Cr.supp i
  obtain ⟨-, -, l₁, l₂, l₃⟩ := (hk a r r').2 (by rw [c]; simp)
  refine ⟨i, a, r', by omega, l₃, fun S _ M x => ?_⟩
  have := congrFun (congrFun (Cr.θ_A S M i a) x) r'
  simpa [Matrix.mul_apply, c, Pi.single_apply, Matrix.sum_apply] using this
theorem θ_map (f : S →+* S') (M : Matrix (Fin n) (Fin n) S) : Cr.θ S' (M.map f) = (Cr.θ S M).map f := by
  suffices ∀ k r, Cr.lv r = k → ∀ x, Cr.θ S' (M.map f) x r = f (Cr.θ S M x r) from
    Matrix.ext fun x r => this _ r rfl x
  intro k
  induction k with
  | zero => intro r h x; rw [Cr.θ_zero _ _ _ _ (.inr h), Cr.θ_zero _ _ _ _ (.inr h), one_apply, one_apply]; split_ifs <;> simp
  | succ k ih =>
    intro r h x
    obtain ⟨i, a, r', l, -, e⟩ := col_step Cr (r := r) (by omega)
    rw [e, e]
    simp [ih r' (by omega)]
theorem θ_co (M : Matrix (Fin n) (Fin n) S) {x r} (h : Cr.θ S M x r ≠ 0) : Cr.co x = Cr.co r := by
  induction hk : Cr.lv r generalizing x r with
  | zero =>
    rw [Cr.θ_zero _ _ _ _ (.inr hk), one_apply] at h
    split_ifs at h with e
    exacts [e ▸ rfl, absurd rfl h]
  | succ k ih =>
    obtain ⟨i, a, r', l, l', e⟩ := col_step Cr (r := r) (by omega)
    rw [e] at h
    obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul hy)
    obtain ⟨k', hk'⟩ := Cr.supp i
    have := ((hk' b x y).2 fun z => hb (by simp [z])).2.2.2.2
    have := ih (right_ne_zero_of_mul hy) (by omega)
    omega
def spareRowScaling (z : S) : Matrix Cr.R Cr.R S := diagonal (Function.update 1 (Cr.sp 0) z)
theorem hat_eq (M) : hat Cr S M = Cr.θ S M * spareRowScaling Cr (Ring.inverse (Cr.θ S M).det) := rfl
theorem rowScaling_comm (z : S) {a : Matrix Cr.R Cr.R S} (h : ∀ r r', r ≠ r' → r = Cr.sp 0 ∨ r' = Cr.sp 0 → a r r' = 0) :
    spareRowScaling Cr z * a = a * spareRowScaling Cr z := by
  ext r r'
  rw [spareRowScaling, diagonal_mul, mul_diagonal, mul_comm]
  by_cases e : r = r'
  · rw [e]
  by_cases o : r = Cr.sp 0 ∨ r' = Cr.sp 0
  · simp [h r r' e o]
  · rw [not_or] at o; simp [o.1, o.2]
theorem rowScaling_mul_theta_comm (z : S) (M) : spareRowScaling Cr z * Cr.θ S M = Cr.θ S M * spareRowScaling Cr z := rowScaling_comm Cr z fun r r' e o => by
  rw [Cr.θ_zero _ _ _ _ (o.imp (fun x => x ▸ Cr.level_sp_eq_zero 0) fun x => x ▸ Cr.level_sp_eq_zero 0), one_apply_ne e]
theorem rowScaling_mul (z w : S) : spareRowScaling Cr z * spareRowScaling Cr w = spareRowScaling Cr (z * w) := by
  rw [spareRowScaling, spareRowScaling, diagonal_mul_diagonal]
  congr 1; funext r
  by_cases e : r = Cr.sp 0 <;> simp [e]
theorem det_rowScaling (z : S) : (spareRowScaling Cr z).det = z := by
  rw [spareRowScaling, det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ _)]; simp
theorem hat_one : hat Cr S 1 = 1 := by simp [hat]
theorem hat_mul (M M') : hat Cr S (M * M') = hat Cr S M * hat Cr S M' := by
  rw [hat_eq, hat_eq, hat_eq, map_mul, det_mul, Ring.mul_inverse_rev, mul_comm (Ring.inverse _), ← rowScaling_mul, mul_assoc, mul_assoc,
    ← mul_assoc (spareRowScaling _ _), rowScaling_mul_theta_comm, mul_assoc]
theorem det_unit {M : Matrix (Fin n) (Fin n) S} (h : IsUnit M) : IsUnit (Cr.θ S M).det :=
  (isUnit_iff_isUnit_det _).1 (h.map _)
theorem hat_det {M : Matrix (Fin n) (Fin n) S} (h : IsUnit M) : (hat Cr S M).det = 1 := by
  rw [hat_eq, det_mul, det_rowScaling, Ring.mul_inverse_cancel _ (det_unit Cr h)]
theorem hat_unit {M : Matrix (Fin n) (Fin n) S} (h : IsUnit M) : IsUnit (hat Cr S M) :=
  (isUnit_iff_isUnit_det _).2 (hat_det Cr h ▸ isUnit_one)
theorem hat_map (f : S →+* S') {M : Matrix (Fin n) (Fin n) S} (h : IsUnit M) : hat Cr S' (M.map f) = (hat Cr S M).map f := by
  obtain ⟨u, hu⟩ := det_unit Cr h
  have e : (Cr.θ S' (M.map f)).det = Units.map f.toMonoidHom u := by rw [θ_map]; exact (f.map_det _).symm.trans (congrArg f hu.symm)
  rw [hat_eq, hat_eq, e, ← hu, Ring.inverse_unit, Ring.inverse_unit, θ_map, Matrix.map_mul, spareRowScaling, spareRowScaling, diagonal_map f.map_zero]
  congr 2; funext r
  by_cases e : r = Cr.sp 0 <;> simp [e]
theorem hat_apply (M r r') : hat Cr S M r r' = Cr.θ S M r r' * Function.update (1 : Cr.R → S) (Cr.sp 0) (Ring.inverse (Cr.θ S M).det) r' :=
  mul_diagonal _ _ _ _
theorem hat_zero (M) {r r'} (h : (Cr.lv r = 0 ∧ r ≠ Cr.sp 0) ∨ (Cr.lv r' = 0 ∧ r' ≠ Cr.sp 0)) :
    hat Cr S M r r' = (1 : Matrix _ _ S) r r' := by
  rw [hat_apply, Cr.θ_zero _ _ _ _ (h.imp And.left And.left), one_apply]
  split_ifs with e
  · subst e; rw [or_self] at h; simp [h.2]
  · simp
theorem out_R {r} (h : r ∉ DistinguishedRowSet Cr) : Cr.lv r = 0 ∧ r ≠ Cr.sp 0 := by
  rw [DistinguishedRowSet, Set.mem_setOf_eq, not_and_or, not_not, not_not] at h
  rcases h with rfl | rfl <;> exact ⟨Cr.level_sp_eq_zero _, Cr.sp.injective.ne (by decide)⟩
theorem hat_off (M) {r r'} (h : r ∉ DistinguishedRowSet Cr ∨ r' ∉ DistinguishedRowSet Cr) : hat Cr S M r r' = (1 : Matrix _ _ S) r r' :=
  hat_zero Cr M (h.imp (out_R Cr) (out_R Cr))
theorem hat_co (M : Matrix (Fin n) (Fin n) S) {x r} (h : hat Cr S M x r ≠ 0) : Cr.co x = Cr.co r :=
  θ_co Cr M (left_ne_zero_of_mul (hat_apply Cr M x r ▸ h))
def sm (i : Cr.ι) (v : Fin n → S) : Matrix Cr.R Cr.R S := 1 + ∑ b, v b • (Cr.A i b).map (Int.cast : ℤ → S)
theorem shear_val_eq_linear (C : Type) (i v) : (letterShear Cr C i v).1 = Aff.lin (sm Cr i v) := Aff.ext (by
  change 1 + _ = 1 + _; congr 1) rfl
theorem row_shear_matrix_map (f : S →+* S') (i) (v : Fin n → S) : sm Cr i (fun b => f (v b)) = (sm Cr i v).map f := by
  ext r r'
  simp only [sm, Matrix.add_apply, Matrix.sum_apply, map_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_sum, map_mul,
    map_intCast, one_apply, apply_ite f, map_one, map_zero]
theorem theta_mul_vectorMatrix (M i) (v : Fin n → S) : Cr.θ S M * sm Cr i v = sm Cr i (M *ᵥ v) * Cr.θ S M := by
  simp only [sm, mul_add, add_mul, mul_one, one_mul, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Cr.θ_A, mulVec, dotProduct,
    Finset.sum_smul, Finset.smul_sum, Matrix.smul_mul, _root_.smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]
theorem hat_mul_vectorMatrix (M i) (v : Fin n → S) : hat Cr S M * sm Cr i v = sm Cr i (M *ᵥ v) * hat Cr S M := by
  rw [hat_eq, mul_assoc, rowScaling_comm, ← mul_assoc, theta_mul_vectorMatrix, mul_assoc]
  intro r r' e o
  obtain ⟨k, hk⟩ := Cr.supp i
  have : ∀ b, Cr.A i b r r' = 0 := fun b => by_contra fun z =>
    o.elim (fun x => ((hk b r r').2 z).1 ⟨0, x.symm⟩) fun x => ((hk b r r').2 z).2.1 ⟨0, x.symm⟩
  simp [sm, Matrix.sum_apply, this, one_apply_ne e]
theorem isUnit_row_shear_matrix (i) (v : Fin n → S) : IsUnit (sm Cr i v) := by
  have z : ∀ a b, (Cr.A i a).map (Int.cast : ℤ → S) * (Cr.A i b).map Int.cast = 0 := fun a b =>
    ((Matrix.map_mul (f := Int.castRingHom S)).symm.trans (by rw [Cr.sq]; simp))
  refine IsNilpotent.isUnit_one_add ⟨2, ?_⟩
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, z, _root_.smul_zero, Finset.sum_const_zero]
theorem θ_hat {M M' r : Matrix (Fin n) (Fin n) S} (h : IsUnit r) (e : r * M' = M * r) :
    Cr.θ S r * hat Cr S M' = hat Cr S M * Cr.θ S r := by
  have e' := congrArg (Cr.θ S) e
  rw [map_mul, map_mul] at e'
  have d := congrArg det e'
  rw [det_mul, det_mul, mul_comm] at d
  rw [hat_eq, hat_eq, (det_unit Cr h).mul_right_cancel d, ← mul_assoc, e', mul_assoc, mul_assoc, rowScaling_mul_theta_comm]
theorem lin_map {R C : Type} [Fintype R] [DecidableEq R] (f : S →+* S') (a : Matrix R R S) :
    Aff.map f (Aff.lin a : Aff R C S) = Aff.lin (a.map f) := Aff.ext rfl (Matrix.map_zero _ f.map_zero)
theorem poly_bd {V : Type} (p : MvPolynomial V ℤ) : ∃ T : ℕ, ∀ (x : V → ℤ) (s : ℤ), 2 ≤ s → (∀ v, |x v| ≤ s) →
    |MvPolynomial.eval x p| ≤ s ^ T := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.natAbs, fun x s h _ => ?_⟩
    rw [MvPolynomial.eval_C, Int.abs_eq_natAbs]
    exact le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two h _)
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp; obtain ⟨b, hb⟩ := hq
    refine ⟨a + b + 1, fun x s h k => ?_⟩
    have h1 := (ha x s h k).trans (pow_le_pow_right₀ (by omega) (Nat.le_add_right a b))
    have h2 := (hb x s h k).trans (pow_le_pow_right₀ (by omega) (Nat.le_add_left b a))
    rw [map_add, pow_succ]
    have := abs_add_le (MvPolynomial.eval x p) (MvPolynomial.eval x q)
    nlinarith [pow_pos (show 0 < s by omega) (a + b)]
  | mul_X p v hp =>
    obtain ⟨a, ha⟩ := hp
    refine ⟨a + 1, fun x s h k => ?_⟩
    rw [map_mul, MvPolynomial.eval_X, abs_mul, pow_succ]
    exact mul_le_mul (ha x s h k) (k v) (abs_nonneg _) (by positivity)
theorem hat_bd : ∃ T : ℕ, ∀ (M : Matrix (Fin n) (Fin n) ℤ) (s : ℤ), 2 ≤ s → (∀ a b, |M a b| ≤ s) → ∀ r r', |hat Cr ℤ M r r'| ≤ s ^ T := by
  choose T hT using fun p : Cr.R × Cr.R =>
    poly_bd (Cr.θ (MvPolynomial (Fin n × Fin n) ℤ) (.of fun a b => MvPolynomial.X (a, b)) p.1 p.2)
  refine ⟨∑ p, T p, fun M s h k r r' => ?_⟩
  have e : M = (Matrix.of fun a b => MvPolynomial.X (a, b)).map (MvPolynomial.eval fun p : Fin n × Fin n => M p.1 p.2) := by
    ext; simp
  have b : |Cr.θ ℤ M r r'| ≤ s ^ ∑ p, T p := by
    rw [e, θ_map]
    exact (hT (r, r') _ s h fun _ => k _ _).trans (pow_le_pow_right₀ (by omega)
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)))
  rw [hat_apply, abs_mul]
  refine le_trans (mul_le_of_le_one_right (abs_nonneg _) ?_) b
  rw [Function.update_apply]
  split_ifs
  · by_cases u : IsUnit (Cr.θ ℤ M).det
    · exact (Int.isUnit_iff_abs_eq.1 u.ringInverse).le
    · simp [Ring.inverse_non_unit _ u]
  · simp
end Da
end PeriodBoundGradedLattices
