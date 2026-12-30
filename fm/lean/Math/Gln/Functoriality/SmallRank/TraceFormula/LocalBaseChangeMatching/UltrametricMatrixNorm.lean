import Mathlib
section
open Matrix
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace SimpleTraceFormula.Desc
variable {K : Type} [NormedField K] [IsUltrametricDist K] {n : ℕ}
abbrev SquareMatrix₆ (K : Type) (n : ℕ) := Matrix (Fin n) (Fin n) K
theorem matrix_norm_mul_le (A B : SquareMatrix₆ K n) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ :=
  (norm_le_iff (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2 fun i j => by
    rw [Matrix.mul_apply]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ => by
      rw [norm_mul]; exact mul_le_mul (norm_entry_le_entrywise_sup_norm _) (norm_entry_le_entrywise_sup_norm _)
        (norm_nonneg _) (norm_nonneg _)
theorem matrix_norm_mulVec_le (A : SquareMatrix₆ K n) (v : Fin n → K) : ‖A *ᵥ v‖ ≤ ‖A‖ * ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2 fun i => by
    rw [Matrix.mulVec, dotProduct]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ => by
      rw [norm_mul]; exact mul_le_mul (norm_entry_le_entrywise_sup_norm _) (norm_le_pi_norm v k)
        (norm_nonneg _) (norm_nonneg _)
theorem matrix_norm_add_le_max (A B : SquareMatrix₆ K n) : ‖A + B‖ ≤ max ‖A‖ ‖B‖ :=
  (norm_le_iff (le_max_of_le_left (norm_nonneg _))).2 fun i j => (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le_max (norm_entry_le_entrywise_sup_norm _) (norm_entry_le_entrywise_sup_norm _))
theorem matrix_norm_one_le : ‖(1 : SquareMatrix₆ K n)‖ ≤ 1 := (norm_le_iff zero_le_one).2 fun i j => by
  rw [Matrix.one_apply]; split_ifs <;> simp
theorem matrix_norm_sum_le {ι : Type} (s : Finset ι) (f : ι → SquareMatrix₆ K n) {C : ℝ} (hC : 0 ≤ C) (h : ∀ i ∈ s, ‖f i‖ ≤ C) :
    ‖∑ i ∈ s, f i‖ ≤ C := (norm_le_iff hC).2 fun a b => by
  rw [Matrix.sum_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun i hi =>
    (norm_entry_le_entrywise_sup_norm _).trans (h i hi)
theorem matrix_norm_smul (c : K) (A : SquareMatrix₆ K n) : ‖c • A‖ = ‖c‖ * ‖A‖ := norm_smul c A
theorem unit_near (A : SquareMatrix₆ K n) (h : ‖A - 1‖ < 1) : IsUnit A := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have e : v = (1 - A) *ᵥ v := by rw [Matrix.sub_mulVec, hAv, Matrix.one_mulVec, sub_zero]
  have hp : 0 < ‖v‖ := norm_pos_iff.2 hv
  have := matrix_norm_mulVec_le (1 - A) v
  rw [← e] at this
  have h' : ‖1 - A‖ < 1 := by rwa [← norm_neg, neg_sub]
  nlinarith
theorem inv_near (A B : SquareMatrix₆ K n) (h : A * B = 1) (hA : ‖A - 1‖ < 1) :
    ‖B - 1‖ ≤ ‖A - 1‖ ∧ ‖B - 1 + (A - 1)‖ ≤ ‖A - 1‖ ^ 2 := by
  set X := A - 1; set Y := B - 1
  have e : Y + X = -(X * Y) := by
    have : (1 + X) * (1 + Y) = 1 := by simp [X, Y, h]
    rw [add_mul, one_mul, mul_add, mul_one, ← sub_eq_zero] at this
    rw [eq_neg_iff_add_eq_zero, ← this]; abel
  have hY : ‖Y‖ ≤ ‖X‖ := by
    by_contra hc
    have hc := not_le.1 hc
    have h1 : Y = -(X * Y) + -X := by rw [← e]; abel
    have h2 : ‖Y‖ ≤ max ‖X * Y‖ ‖X‖ := by
      calc ‖Y‖ = ‖-(X * Y) + -X‖ := by rw [← h1]
        _ ≤ max ‖-(X * Y)‖ ‖-X‖ := matrix_norm_add_le_max _ _
        _ = _ := by rw [norm_neg, norm_neg]
    have h3 : ‖X * Y‖ < ‖Y‖ := calc _ ≤ ‖X‖ * ‖Y‖ := matrix_norm_mul_le X Y
        _ < 1 * ‖Y‖ := mul_lt_mul_of_pos_right hA ((norm_nonneg X).trans_lt hc)
        _ = _ := one_mul _
    exact lt_irrefl _ (h2.trans_lt (max_lt h3 hc))
  refine ⟨hY, ?_⟩
  rw [e, norm_neg, sq]; exact (matrix_norm_mul_le X Y).trans (mul_le_mul_of_nonneg_left hY (norm_nonneg _))
end SimpleTraceFormula.Desc
end
end
section
open Matrix Filter Topology
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace SimpleTraceFormula.Desc
variable {K : Type} [NormedField K] [IsUltrametricDist K] {n : ℕ}
theorem matrix_norm_nsmul_le (m : ℕ) (A : SquareMatrix₆ K n) : ‖m • A‖ ≤ ‖A‖ := by
  rw [← Nat.cast_smul_eq_nsmul K, matrix_norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one K m)
theorem matrix_norm_natCast_le_one (m : ℕ) : ‖(m : SquareMatrix₆ K n)‖ ≤ 1 := by
  rw [← nsmul_one]; exact (matrix_norm_nsmul_le m 1).trans matrix_norm_one_le
theorem matrix_norm_le_one_of_norm_sub_one_le {A : SquareMatrix₆ K n} (h : ‖A - 1‖ ≤ 1) : ‖A‖ ≤ 1 := by
  have := matrix_norm_add_le_max (A - 1) 1; rw [sub_add_cancel] at this; exact this.trans (max_le h matrix_norm_one_le)
theorem pow_near {X : SquareMatrix₆ K n} (h : ‖X‖ ≤ 1) (k : ℕ) : ‖(1 + X) ^ k - 1‖ ≤ ‖X‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : (1 + X) ^ (k + 1) - 1 = ((1 + X) ^ k - 1) + (((1 + X) ^ k - 1) * X + X) := by
      rw [pow_succ]; noncomm_ring
    rw [e]
    refine (matrix_norm_add_le_max _ _).trans (max_le ih ((matrix_norm_add_le_max _ _).trans (max_le ?_ le_rfl)))
    exact (matrix_norm_mul_le _ _).trans (by nlinarith [norm_nonneg X, norm_nonneg ((1 + X) ^ k - 1)])
theorem binom2 {v h : SquareMatrix₆ K n} (hc : Commute v h) (hv : ‖v‖ ≤ 1) (hh : ‖h‖ ≤ 1) (m : ℕ) :
    ‖(v + h) ^ (m + 1) - v ^ (m + 1) - (m + 1) • (v ^ m * h)‖ ≤ ‖h‖ ^ 2 := by
  have hvh : ‖v + h‖ ≤ 1 := (matrix_norm_add_le_max _ _).trans (max_le hv hh)
  have pv : ∀ k : ℕ, ‖v ^ k‖ ≤ 1 := fun k => by
    induction k with
    | zero => simpa using (matrix_norm_one_le : ‖(1 : SquareMatrix₆ K n)‖ ≤ 1)
    | succ k ih => rw [pow_succ]; exact (matrix_norm_mul_le _ _).trans (by nlinarith [norm_nonneg v, norm_nonneg (v ^ k)])
  induction m with
  | zero => simp
  | succ m ih =>
    set R := (v + h) ^ (m + 1) - v ^ (m + 1) - (m + 1) • (v ^ m * h)
    have e : (v + h) ^ (m + 1 + 1) - v ^ (m + 1 + 1) - (m + 1 + 1) • (v ^ (m + 1) * h) =
        R * (v + h) + (m + 1) • (v ^ m * (h * h)) := by
      have hP : (v + h) ^ (m + 1) = v ^ (m + 1) + (m + 1) • (v ^ m * h) + R := by simp only [R]; abel
      have hvv : v ^ m * h * v = v ^ (m + 1) * h := by rw [mul_assoc, ← hc.eq, ← mul_assoc, ← pow_succ]
      rw [pow_succ (v + h), hP, pow_succ v (m + 1), succ_nsmul _ (m + 1)]
      simp only [add_mul, mul_add, smul_mul_assoc, hvv, mul_assoc]
      abel
    rw [e]
    refine (matrix_norm_add_le_max _ _).trans (max_le ((matrix_norm_mul_le _ _).trans ?_) ((matrix_norm_nsmul_le _ _).trans ((matrix_norm_mul_le _ _).trans ?_)))
    · nlinarith [norm_nonneg R, norm_nonneg (v + h)]
    · have := matrix_norm_mul_le h h; nlinarith [pv m, norm_nonneg (v ^ m), norm_nonneg (h * h), norm_nonneg h]
end SimpleTraceFormula.Desc
end
end
section
open Matrix Filter Topology Finset
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace SimpleTraceFormula.Desc
variable {K : Type} [NormedField K] [IsUltrametricDist K] {n : ℕ}
def IsPowerBounded (x : SquareMatrix₆ K n) : Prop := ∃ C, 0 ≤ C ∧ ∀ k : ℕ, ‖x ^ k‖ ≤ C
theorem matrix_norm_pow_le_one {x : SquareMatrix₆ K n} (h : ‖x‖ ≤ 1) (k : ℕ) : ‖x ^ k‖ ≤ 1 := by
  induction k with
  | zero => simpa using (matrix_norm_one_le : ‖(1 : SquareMatrix₆ K n)‖ ≤ 1)
  | succ k ih => rw [pow_succ]; exact (matrix_norm_mul_le _ _).trans (by nlinarith [norm_nonneg x, norm_nonneg (x ^ k)])
theorem isPowerBounded_of_norm_le_one {x : SquareMatrix₆ K n} (h : ‖x‖ ≤ 1) : IsPowerBounded x := ⟨1, zero_le_one, matrix_norm_pow_le_one h⟩
theorem isPowerBounded_conj {x h h' : SquareMatrix₆ K n} (hh : h' * h = 1) (hx : IsPowerBounded x) : IsPowerBounded (h * x * h') := by
  obtain ⟨C, hC0, hC⟩ := hx
  have e : ∀ k : ℕ, (h * x * h') ^ k = h * x ^ k * h' := fun k => by
    induction k with
    | zero => rw [pow_zero, pow_zero, mul_one]; exact (mul_eq_one_comm.1 hh).symm
    | succ k ih => rw [pow_succ, ih, pow_succ]; simp only [mul_assoc]; rw [← mul_assoc h' h, hh, one_mul]
  refine ⟨‖h‖ * C * ‖h'‖, by positivity, fun k => ?_⟩
  rw [e]; refine (matrix_norm_mul_le _ _).trans ?_
  exact mul_le_mul_of_nonneg_right ((matrix_norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hC k) (norm_nonneg _))) (norm_nonneg _)
theorem isPowerBounded_add {x y : SquareMatrix₆ K n} (hc : Commute x y) (hx : IsPowerBounded x) (hy : IsPowerBounded y) : IsPowerBounded (x + y) := by
  obtain ⟨C, hC0, hC⟩ := hx; obtain ⟨D, hD0, hD⟩ := hy
  refine ⟨C * D, by positivity, fun k => ?_⟩
  rw [hc.add_pow]
  refine matrix_norm_sum_le _ _ (by positivity) fun m _ => (matrix_norm_mul_le _ _).trans ?_
  calc ‖x ^ m * y ^ (k - m)‖ * ‖((k.choose m : ℕ) : SquareMatrix₆ K n)‖ ≤ (C * D) * 1 :=
        mul_le_mul ((matrix_norm_mul_le _ _).trans (mul_le_mul (hC m) (hD _) (norm_nonneg _) hC0)) (matrix_norm_natCast_le_one _)
          (norm_nonneg _) (by positivity)
    _ = _ := mul_one _
theorem isPowerBounded_mul {x y : SquareMatrix₆ K n} (hc : Commute x y) (hx : IsPowerBounded x) (hy : IsPowerBounded y) : IsPowerBounded (x * y) := by
  obtain ⟨C, hC0, hC⟩ := hx; obtain ⟨D, hD0, hD⟩ := hy
  exact ⟨C * D, by positivity, fun k => by
    rw [hc.mul_pow]; exact (matrix_norm_mul_le _ _).trans (mul_le_mul (hC k) (hD k) (norm_nonneg _) hC0)⟩
theorem isPowerBounded_smul {x : SquareMatrix₆ K n} {c : K} (hc : ‖c‖ ≤ 1) (hx : IsPowerBounded x) : IsPowerBounded (c • x) := by
  obtain ⟨C, hC0, hC⟩ := hx
  exact ⟨C, hC0, fun k => by
    rw [smul_pow, matrix_norm_smul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hc)).trans (hC k)⟩
theorem isPowerBounded_pow {x : SquareMatrix₆ K n} (hx : IsPowerBounded x) (m : ℕ) : IsPowerBounded (x ^ m) := by
  obtain ⟨C, hC0, hC⟩ := hx; exact ⟨C, hC0, fun k => by rw [← pow_mul]; exact hC _⟩
theorem isPowerBounded_sum {ι : Type} (s : Finset ι) (f : ι → SquareMatrix₆ K n) (h : ∀ i, IsPowerBounded (f i)) (hc : ∀ i j, Commute (f i) (f j)) :
    IsPowerBounded (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_le_one, fun k => by rw [sum_empty]; exact matrix_norm_pow_le_one (by simp) k⟩
  | insert a s ha ih => rw [sum_insert ha]; exact isPowerBounded_add (Commute.sum_right _ _ _ fun j _ => hc a j) (h a) ih
theorem isUnit_one_add_smul_of_isPowerBounded {x : SquareMatrix₆ K n} (hx : IsPowerBounded x) {c : K} (hc : ‖c‖ < 1) : IsUnit (1 + c • x) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro h0
  obtain ⟨e, he, hxe⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at hxe
  have hc0 : c ≠ 0 := by rintro rfl; simp at hxe; exact he hxe
  have h1 : x *ᵥ e = (-c⁻¹) • e := by
    have : c • (x *ᵥ e) = -e := eq_neg_of_add_eq_zero_right hxe
    rw [neg_smul, ← smul_neg, ← this, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  have key : ∀ k : ℕ, x ^ k *ᵥ e = (-c⁻¹) ^ k • e := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul, ih, smul_smul, pow_succ']
  obtain ⟨C, hC0, hC⟩ := hx
  have hep : 0 < ‖e‖ := norm_pos_iff.2 he
  have hgt : 1 < ‖(-c⁻¹)‖ := by rw [norm_neg, norm_inv]; exact one_lt_inv₀ (norm_pos_iff.2 hc0) |>.2 hc
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hgt).eventually_gt_atTop C).exists
  have := matrix_norm_mulVec_le (x ^ k) e
  rw [key, norm_smul, norm_pow] at this
  nlinarith [hC k]
theorem cm1 {a b : SquareMatrix₆ K n} (c : K) (h : Commute a b) : Commute (1 + c • a) (1 + c • b) :=
  Commute.add_left (Commute.one_left _) (Commute.add_right (Commute.one_right _) ((h.smul_left c).smul_right c))
theorem tors {d : ℕ} (hdK : (d : K) ≠ 0) {c : K} (hc1 : ‖c‖ ≤ 1) (hcd : ‖c / d‖ < 1) {a a' b : SquareMatrix₆ K n}
    (ha' : IsPowerBounded a') (hb : IsPowerBounded b) (c2 : Commute a' b) (c3 : Commute a b)
    (hi : (1 + c • a) * (1 + c • b) = 1) (hp : (1 + c • a) ^ d = (1 + c • a') ^ d) : 1 + c • a = 1 + c • a' := by
  set v := 1 + c • a; set v' := 1 + c • a'; set w := 1 + c • b
  have cvw : Commute v w := cm1 c c3
  have cv'w : Commute v' w := cm1 c c2
  have hwv : w * v = 1 := cvw.eq.symm.trans hi
  set e := a' + b + c • (a' * b)
  have hz : v' * w = 1 + c • e := by
    simp only [v', w, e, add_mul, mul_add, one_mul, mul_one, smul_mul_smul_comm, smul_add, smul_smul]; abel
  have pe : IsPowerBounded e := isPowerBounded_add (((Commute.add_left (Commute.mul_right (Commute.refl a') c2)
      (Commute.mul_right c2.symm (Commute.refl b)))).smul_right c) (isPowerBounded_add c2 ha' hb) (isPowerBounded_smul hc1 (isPowerBounded_mul c2 ha' hb))
  set z := v' * w
  have hzd : z ^ d = 1 := by rw [cv'w.mul_pow, ← hp, ← cvw.mul_pow, hi, one_pow]
  have cze : Commute z e := by rw [hz]; exact Commute.add_left (Commute.one_left _) ((Commute.refl e).smul_left c)
  have pz : IsPowerBounded z := by rw [hz]; exact isPowerBounded_add ((Commute.one_left _)) (isPowerBounded_of_norm_le_one matrix_norm_one_le) (isPowerBounded_smul hc1 pe)
  set P : ℕ → SquareMatrix₆ K n := fun i => ∑ j ∈ range i, z ^ j
  have cP : ∀ i i', Commute (P i) (P i') := fun i i' =>
    Commute.sum_left _ _ _ fun j _ => Commute.sum_right _ _ _ fun j' _ => Commute.pow_pow (Commute.refl z) j j'
  have cPe : ∀ i, Commute (P i) e := fun i => Commute.sum_left _ _ _ fun j _ => cze.pow_left j
  have hz' : z - 1 = c • e := by rw [hz, add_sub_cancel_left]
  have hs : ∀ i, z ^ i = 1 + c • (P i * e) := fun i => by
    have := geom_sum_mul z i
    rw [hz'] at this
    rw [← mul_smul_comm, this]; abel
  set T := ∑ i ∈ range d, P i * e
  have pT : IsPowerBounded T := isPowerBounded_sum _ _ (fun i => isPowerBounded_mul (cPe i) (isPowerBounded_sum _ _ (fun j => isPowerBounded_pow pz j)
      (fun j j' => Commute.pow_pow (Commute.refl z) j j')) pe)
    (fun i i' => Commute.mul_left (Commute.mul_right (cP i i') (cPe i)) (Commute.mul_right (cPe i').symm (Commute.refl e)))
  have hG : (∑ i ∈ range d, z ^ i) * (c • e) = 0 := by
    have := geom_sum_mul z d; rw [hz', hzd, sub_self] at this; exact this
  have hsum : ∑ i ∈ range d, z ^ i = (d : K) • (1 + (c / d) • T) := by
    simp only [hs, sum_add_distrib, sum_const, card_range, ← smul_sum, smul_add, smul_smul]
    rw [mul_div_cancel₀ _ hdK, ← Nat.cast_smul_eq_nsmul K]
  by_cases hc : c = 0
  · simp [v, v', hc]
  have hu := isUnit_one_add_smul_of_isPowerBounded pT hcd
  rw [hsum, smul_mul_assoc, mul_smul_comm, smul_smul] at hG
  have h2 : (1 + (c / d) • T) * e = 0 := (smul_eq_zero.1 hG).resolve_left (mul_ne_zero hdK hc)
  have he : e = 0 := by
    obtain ⟨u, hu⟩ := hu
    have := congrArg (fun m => (↑u⁻¹ : SquareMatrix₆ K n) * m) h2
    simp only [← hu, ← mul_assoc, Units.inv_mul, one_mul, mul_zero] at this
    exact this
  have hz1 : z = 1 := by rw [hz, he, smul_zero, add_zero]
  calc v = (v' * w) * v := by rw [show v' * w = z from rfl, hz1, one_mul]
    _ = v' := by rw [mul_assoc, hwv, mul_one]
end SimpleTraceFormula.Desc
end
end
section
open Matrix Filter Topology
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace SimpleTraceFormula.Desc
variable {K : Type} [NormedField K] [IsUltrametricDist K] {n : ℕ}
def rootApproximationSeq (γ : SquareMatrix₆ K n) (d : ℕ) : ℕ → SquareMatrix₆ K n
  | 0 => 1
  | k + 1 => rootApproximationSeq γ d k + (d : K)⁻¹ • (γ - rootApproximationSeq γ d k ^ d)
theorem rootApproximationSeq_inv {d : ℕ} (hd : 0 < d) (hdK : (d : K) ≠ 0) {γ : SquareMatrix₆ K n} {q ε : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1)
    (hε : ε ≤ q * ‖(d : K)‖ ^ 2) (hr : ε / ‖(d : K)‖ ≤ q) (hγ : ‖γ - 1‖ ≤ ε) (k : ℕ) :
    Commute (rootApproximationSeq γ d k) γ ∧ ‖rootApproximationSeq γ d k - 1‖ ≤ ε / ‖(d : K)‖ ∧ ‖γ - rootApproximationSeq γ d k ^ d‖ ≤ q ^ k * ε := by
  have hdn : 0 < ‖(d : K)‖ := norm_pos_iff.2 hdK
  have ε0 : 0 ≤ ε := (norm_nonneg _).trans hγ
  have r0 : 0 ≤ ε / ‖(d : K)‖ := div_nonneg ε0 hdn.le
  induction k with
  | zero =>
    refine ⟨Commute.one_left _, by simp [rootApproximationSeq]; positivity, by simpa [rootApproximationSeq, ← norm_neg (γ - 1)] using hγ⟩
  | succ k ih =>
    obtain ⟨hc, h1, h2⟩ := ih
    set v := rootApproximationSeq γ d k
    set E := γ - v ^ d
    set h := (d : K)⁻¹ • E
    have hvE : Commute v E := hc.sub_right (Commute.pow_right (Commute.refl v) d)
    have hvh : Commute v h := hvE.smul_right _
    have hh : ‖h‖ ≤ q ^ k * ε / ‖(d : K)‖ := by
      rw [matrix_norm_smul, norm_inv, inv_mul_eq_div]; exact div_le_div_of_nonneg_right h2 hdn.le
    have hqk : q ^ k ≤ 1 := pow_le_one₀ hq0 hq
    have hh1 : ‖h‖ ≤ ε / ‖(d : K)‖ := hh.trans (div_le_div_of_nonneg_right (by nlinarith) hdn.le)
    have hv1 : ‖v‖ ≤ 1 := matrix_norm_le_one_of_norm_sub_one_le (h1.trans (hr.trans hq))
    set D := ‖(d : K)‖ with hD
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    have hb := binom2 hvh hv1 (hh1.trans (hr.trans hq)) m
    have hE : (m + 1) • (v ^ m * h) = v ^ m * E := by
      have h' : (m + 1) • h = E := by
        simp only [h]; rw [← Nat.cast_smul_eq_nsmul K, smul_smul, mul_inv_cancel₀ hdK, one_smul]
      rw [← mul_smul_comm (m + 1 : ℕ) (v ^ m) h, h']
    have hpn := pow_near (X := v - 1) ((h1.trans (hr.trans hq))) m
    rw [add_sub_cancel] at hpn
    refine ⟨hc.add_left (((Commute.refl γ).sub_left (hc.pow_left _)).smul_left _), ?_, ?_⟩
    · show ‖v + h - 1‖ ≤ _
      rw [add_sub_right_comm]; exact (matrix_norm_add_le_max _ _).trans (max_le h1 hh1)
    · show ‖γ - (v + h) ^ (m + 1)‖ ≤ _
      have e : γ - (v + h) ^ (m + 1) = (1 - v ^ m) * E - ((v + h) ^ (m + 1) - v ^ (m + 1) - (m + 1) • (v ^ m * h)) := by
        rw [hE]; simp only [E, sub_mul, one_mul]; abel
      rw [e, sub_eq_add_neg]
      refine (matrix_norm_add_le_max _ _).trans ?_
      rw [norm_neg]
      refine max_le ((matrix_norm_mul_le _ _).trans ?_) (hb.trans ?_)
      · rw [← norm_neg, neg_sub]
        calc ‖v ^ m - 1‖ * ‖E‖ ≤ (ε / D) * (q ^ k * ε) :=
              mul_le_mul (hpn.trans h1) h2 (norm_nonneg _) r0
          _ ≤ q * (q ^ k * ε) := mul_le_mul_of_nonneg_right hr (by positivity)
          _ = _ := by ring
      · have a1 : ε / D ^ 2 ≤ q := div_le_of_le_mul₀ (by positivity) hq0 hε
        have a2 : (q ^ k) ^ 2 ≤ q ^ k := by nlinarith [pow_nonneg hq0 k]
        have a3 : 0 ≤ ε / D ^ 2 := by positivity
        calc ‖h‖ ^ 2 ≤ (q ^ k * ε / D) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hh 2
          _ = (q ^ k) ^ 2 * (ε / D ^ 2) * ε := by field_simp
          _ ≤ q ^ k * (ε / D ^ 2) * ε := by gcongr
          _ ≤ q ^ k * q * ε := by gcongr
          _ = _ := by ring
theorem root_ex [CompleteSpace K] {d : ℕ} (hd : 0 < d) (hdK : (d : K) ≠ 0) {γ : SquareMatrix₆ K n} {q ε : ℝ} (hq0 : 0 ≤ q)
    (hq : q < 1) (hε : ε ≤ q * ‖(d : K)‖ ^ 2) (hr : ε / ‖(d : K)‖ ≤ q) (hγ : ‖γ - 1‖ ≤ ε) :
    ∃ v : SquareMatrix₆ K n, ‖v - 1‖ ≤ ε / ‖(d : K)‖ ∧ v ^ d = γ := by
  have inv := rootApproximationSeq_inv hd hdK hq0 hq.le hε hr hγ
  have hdn : 0 < ‖(d : K)‖ := norm_pos_iff.2 hdK
  have hcs : CauchySeq (rootApproximationSeq γ d) := cauchySeq_of_le_geometric q (ε / ‖(d : K)‖) hq fun k => by
    rw [dist_comm, dist_eq_norm]
    show ‖rootApproximationSeq γ d k + (d : K)⁻¹ • (γ - rootApproximationSeq γ d k ^ d) - rootApproximationSeq γ d k‖ ≤ _
    rw [add_sub_cancel_left, matrix_norm_smul, norm_inv, inv_mul_eq_div, div_mul_eq_mul_div, mul_comm]
    exact div_le_div_of_nonneg_right (inv k).2.2 hdn.le
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨v, le_of_tendsto ((hv.sub_const 1).norm) (Eventually.of_forall fun k => (inv k).2.1), ?_⟩
  have t1 : Tendsto (fun k => rootApproximationSeq γ d k ^ d) atTop (𝓝 (v ^ d)) := hv.pow d
  have t2 : Tendsto (fun k => rootApproximationSeq γ d k ^ d) atTop (𝓝 γ) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    refine squeeze_zero (g := fun k => q ^ k * ε) (fun _ => norm_nonneg _) (fun k => by rw [← norm_neg, neg_sub]; exact (inv k).2.2) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).mul_const ε
  exact tendsto_nhds_unique t1 t2
end SimpleTraceFormula.Desc
end
end
section
open Finset
noncomputable section
namespace SimpleTraceFormula.Desc
variable {K : Type} [NormedField K] [IsUltrametricDist K] (s : K →+* K) (d : ℕ)
def normalisedTrace₂ (x : K) : K := (d : K)⁻¹ * ∑ i ∈ range d, s^[i] x
def tz (x : K) : K := x - normalisedTrace₂ s d x
def ah (u : K) : K := (d : K)⁻¹ * ∑ i ∈ range d, ∑ j ∈ range i, s^[j] u
variable {s d}
theorem iterate_automorphism_add (i : ℕ) (x y : K) : s^[i] (x + y) = s^[i] x + s^[i] y := by
  rw [← RingHom.coe_pow]; exact map_add _ _ _
theorem iterate_automorphism_sum (i : ℕ) {ι : Type} (t : Finset ι) (f : ι → K) : s^[i] (∑ k ∈ t, f k) = ∑ k ∈ t, s^[i] (f k) := by
  rw [← RingHom.coe_pow]; exact map_sum _ _ _
theorem iterate_automorphism_mul (i : ℕ) (x y : K) : s^[i] (x * y) = s^[i] x * s^[i] y := by
  rw [← RingHom.coe_pow]; exact map_mul _ _ _
theorem iterate_automorphism_natCast (i : ℕ) (m : ℕ) : s^[i] (m : K) = m := by rw [← RingHom.coe_pow]; exact map_natCast _ _
theorem iterate_automorphism_inv (i : ℕ) (x : K) : s^[i] x⁻¹ = (s^[i] x)⁻¹ := by rw [← RingHom.coe_pow]; exact map_inv₀ _ _
variable (hsd : ∀ x, s^[d] x = x)
include hsd
theorem s_sum (x : K) : s (∑ i ∈ range d, s^[i] x) = ∑ i ∈ range d, s^[i] x := by
  have h := (sum_range_succ' (fun i => s^[i] x) d).symm.trans (sum_range_succ (fun i => s^[i] x) d)
  simp only [hsd x, Function.iterate_zero_apply] at h
  have h' := add_right_cancel h
  rw [map_sum]; simpa only [Function.iterate_succ_apply'] using h'
theorem map_trp_eq_trp (x : K) : s (normalisedTrace₂ s d x) = normalisedTrace₂ s d x := by
  rw [normalisedTrace₂, map_mul, map_inv₀, map_natCast, s_sum hsd]
theorem iterate_automorphism_fixed {y : K} (h : s y = y) (i : ℕ) : s^[i] y = y := Function.iterate_fixed h i
theorem trp_eq_self_of_fixed (hdK : (d : K) ≠ 0) {y : K} (h : s y = y) : normalisedTrace₂ s d y = y := by
  rw [normalisedTrace₂]; simp only [iterate_automorphism_fixed hsd h, sum_const, card_range, nsmul_eq_mul]; field_simp
theorem trace_traceZeroPart (hdK : (d : K) ≠ 0) (x : K) : ∑ i ∈ range d, s^[i] (tz s d x) = 0 := by
  have : ∀ i, s^[i] (tz s d x) = s^[i] x - normalisedTrace₂ s d x := fun i => by
    rw [tz, ← RingHom.coe_pow, map_sub, RingHom.coe_pow, iterate_automorphism_fixed hsd (map_trp_eq_trp hsd x)]
  simp only [this, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, normalisedTrace₂]
  field_simp; ring
theorem additive_hilbert90_spec (hdK : (d : K) ≠ 0) (u : K) (h0 : ∑ i ∈ range d, s^[i] u = 0) : ah s d u - s (ah s d u) = u := by
  set c : ℕ → K := fun i => ∑ j ∈ range i, s^[j] u
  have hsc : ∀ i, s (c i) = c (i + 1) - u := fun i => by
    simp only [c, map_sum, sum_range_succ', Function.iterate_succ_apply', Function.iterate_zero_apply]; ring
  have hsum : ∑ i ∈ range d, c (i + 1) = ∑ i ∈ range d, c i := by
    have h := (sum_range_succ' c d).symm.trans (sum_range_succ c d)
    have c0 : c 0 = 0 := by simp [c]
    have cd : c d = 0 := h0
    rw [c0, cd, add_zero, add_zero] at h; exact h
  show (d : K)⁻¹ * ∑ i ∈ range d, c i - s ((d : K)⁻¹ * ∑ i ∈ range d, c i) = u
  rw [map_mul, map_inv₀, map_natCast, map_sum]
  simp only [hsc, sum_sub_distrib, hsum, sum_const, card_range, nsmul_eq_mul]
  field_simp; ring
omit hsd
theorem trp_map_add (x y : K) : normalisedTrace₂ s d (x + y) = normalisedTrace₂ s d x + normalisedTrace₂ s d y := by
  simp only [normalisedTrace₂, iterate_automorphism_add, sum_add_distrib, mul_add]
theorem traceZeroPart_add (x y : K) : tz s d (x + y) = tz s d x + tz s d y := by simp only [tz, trp_map_add]; ring
variable (hsn : ∀ x, ‖s x‖ = ‖x‖)
include hsn
theorem iterate_norm (i : ℕ) (x : K) : ‖s^[i] x‖ = ‖x‖ := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply, ih, hsn]
theorem norm_normalisedTrace_le (hdK : (d : K) ≠ 0) (x : K) : ‖normalisedTrace₂ s d x‖ ≤ ‖x‖ / ‖(d : K)‖ := by
  rw [normalisedTrace₂, norm_mul, norm_inv, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
    fun i _ => (iterate_norm hsn i x).le) (norm_nonneg _)
theorem d_le : ‖(d : K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K d
theorem le_div_d (hdK : (d : K) ≠ 0) (x : ℝ) (hx : 0 ≤ x) : x ≤ x / ‖(d : K)‖ :=
  (le_div_iff₀ (norm_pos_iff.2 hdK)).2 (mul_le_of_le_one_right hx (d_le hsn))
theorem norm_traceZeroPart_le (hdK : (d : K) ≠ 0) (x : K) : ‖tz s d x‖ ≤ ‖x‖ / ‖(d : K)‖ := by
  rw [tz, sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (le_div_d hsn hdK _ (norm_nonneg _))
    (by rw [norm_neg]; exact norm_normalisedTrace_le hsn hdK x))
theorem norm_ah_le_div (hdK : (d : K) ≠ 0) (u : K) : ‖ah s d u‖ ≤ ‖u‖ / ‖(d : K)‖ := by
  rw [ah, norm_mul, norm_inv, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
    fun i _ => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
      fun j _ => (iterate_norm hsn j u).le) (norm_nonneg _)
end SimpleTraceFormula.Desc
end
end
section
open Matrix Finset
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace SimpleTraceFormula.Desc
variable {K : Type} [NormedField K] [IsUltrametricDist K] {n : ℕ} (s : K →+* K) (d : ℕ)
abbrev MatrixTraceZeroPart (A : SquareMatrix₆ K n) : SquareMatrix₆ K n := A.map (tz s d)
abbrev MatrixNormalisedTrace (A : SquareMatrix₆ K n) : SquareMatrix₆ K n := A.map (normalisedTrace₂ s d)
abbrev MatrixAdditiveHilbert90 (A : SquareMatrix₆ K n) : SquareMatrix₆ K n := A.map (ah s d)
def stX (y : SquareMatrix₆ K n) : SquareMatrix₆ K n := MatrixAdditiveHilbert90 s d (MatrixTraceZeroPart s d y)
def stY (y : SquareMatrix₆ K n) : SquareMatrix₆ K n := (1 + stX s d y).map s * y * (1 + stX s d y)⁻¹
variable {s d}
variable (hsd : ∀ x, s^[d] x = x) (hsn : ∀ x, ‖s x‖ = ‖x‖) (hdK : (d : K) ≠ 0)
include hsd hdK
theorem ZM_map_add (A B : SquareMatrix₆ K n) : MatrixTraceZeroPart s d (A + B) = MatrixTraceZeroPart s d A + MatrixTraceZeroPart s d B := by ext i j; exact traceZeroPart_add _ _
theorem ZM_eq_zero_of_map_eq_self (A : SquareMatrix₆ K n) (h : A.map s = A) : MatrixTraceZeroPart s d A = 0 := by
  ext i j
  have : s (A i j) = A i j := congrFun (congrFun h i) j
  show A i j - normalisedTrace₂ s d (A i j) = 0
  rw [trp_eq_self_of_fixed hsd hdK this, sub_self]
theorem ZM_eq_sub_PM (A : SquareMatrix₆ K n) : MatrixTraceZeroPart s d A = A - MatrixNormalisedTrace s d A := by ext i j; simp [tz]
theorem map_PM_eq_PM (A : SquareMatrix₆ K n) : (MatrixNormalisedTrace s d A).map s = MatrixNormalisedTrace s d A := by ext i j; exact map_trp_eq_trp hsd _
theorem AH_ZM_sub_map_eq_ZM (y : SquareMatrix₆ K n) : MatrixAdditiveHilbert90 s d (MatrixTraceZeroPart s d y) - (MatrixAdditiveHilbert90 s d (MatrixTraceZeroPart s d y)).map s = MatrixTraceZeroPart s d y := by
  ext i j; simp only [Matrix.sub_apply, Matrix.map_apply]; exact additive_hilbert90_spec hsd hdK _ (trace_traceZeroPart hsd hdK _)
include hsn
omit hsd in
theorem norm_ZM_le_div (A : SquareMatrix₆ K n) : ‖MatrixTraceZeroPart s d A‖ ≤ ‖A‖ / ‖(d : K)‖ :=
  (norm_le_iff (by positivity)).2 fun i j => (norm_traceZeroPart_le hsn hdK _).trans
    (div_le_div_of_nonneg_right (norm_entry_le_entrywise_sup_norm _) (norm_nonneg _))
omit hsd in
theorem norm_AH_le_div (A : SquareMatrix₆ K n) : ‖MatrixAdditiveHilbert90 s d A‖ ≤ ‖A‖ / ‖(d : K)‖ :=
  (norm_le_iff (by positivity)).2 fun i j => (norm_ah_le_div hsn hdK _).trans
    (div_le_div_of_nonneg_right (norm_entry_le_entrywise_sup_norm _) (norm_nonneg _))
omit hsd hdK in
theorem θ_norm (A : SquareMatrix₆ K n) : ‖A.map s‖ = ‖A‖ := norm_map_eq A s hsn
theorem step (y : SquareMatrix₆ K n) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hy : ‖y - 1‖ ≤ ρ)
    (hX : ‖MatrixTraceZeroPart s d y‖ / ‖(d : K)‖ < 1) :
    ‖MatrixTraceZeroPart s d (stY s d y)‖ ≤ ‖MatrixTraceZeroPart s d y‖ / ‖(d : K)‖ * max ρ (‖MatrixTraceZeroPart s d y‖ / ‖(d : K)‖) / ‖(d : K)‖ ∧
    ‖stY s d y - y‖ ≤ ‖MatrixTraceZeroPart s d y‖ / ‖(d : K)‖ ∧
    stY s d y * (1 + stX s d y) = (1 + stX s d y).map s * y := by
  set u := MatrixTraceZeroPart s d y
  set m := ‖u‖ / ‖(d : K)‖
  set X := stX s d y
  have hXm : ‖X‖ ≤ m := norm_AH_le_div hsn hdK _
  have hX1 : ‖X‖ < 1 := hXm.trans_lt hX
  have hunit : IsUnit (1 + X) := unit_near (1 + X) (by simpa using hX1)
  have hdet := (isUnit_iff_isUnit_det _).1 hunit
  have hinv : (1 + X) * (1 + X)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have hinv' : (1 + X)⁻¹ * (1 + X) = 1 := Matrix.nonsing_inv_mul _ hdet
  obtain ⟨hR1, hR2⟩ := inv_near (1 + X) (1 + X)⁻¹ hinv (by simpa using hX1)
  simp only [add_sub_cancel_left] at hR1 hR2
  set R := (1 + X)⁻¹ - 1
  set Y := y - 1
  set T := X.map s
  have hT : ‖T‖ = ‖X‖ := θ_norm hsn X
  have hθ1 : (1 + X).map s = 1 + T := by
    show s.mapMatrix (1 + X) = 1 + s.mapMatrix X; rw [map_add, map_one]
  set E := T * Y + (R + X) + Y * R + T * R + T * Y * R
  have hu : X - T = u := AH_ZM_sub_map_eq_ZM hsd hdK y
  have h3 : MatrixNormalisedTrace s d y = y - u := by rw [show u = y - MatrixNormalisedTrace s d y from ZM_eq_sub_PM hsd hdK y]; abel
  have hE : stY s d y = MatrixNormalisedTrace s d y + E := by
    have h1 : (1 + X)⁻¹ = 1 + R := by simp [R]
    have h2 : y = 1 + Y := by simp [Y]
    rw [h3, ← hu]
    show (1 + X).map s * y * (1 + X)⁻¹ = _
    rw [hθ1, h1]; conv_lhs => rw [h2]
    rw [h2]; simp only [E]; noncomm_ring
  set M' := max ρ ‖X‖
  have hM0 : 0 ≤ M' := le_max_of_le_left hρ0
  have hM1 : M' ≤ 1 := max_le hρ1 hX1.le
  have hXn := norm_nonneg X
  have hEb : ‖E‖ ≤ ‖X‖ * M' := by
    have b1 : ‖T * Y‖ ≤ ‖X‖ * M' := (matrix_norm_mul_le _ _).trans (by rw [hT]; exact mul_le_mul_of_nonneg_left (hy.trans (le_max_left _ _)) hXn)
    have b2 : ‖R + X‖ ≤ ‖X‖ * M' := hR2.trans (by rw [sq]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) hXn)
    have b3 : ‖Y * R‖ ≤ ‖X‖ * M' := (matrix_norm_mul_le _ _).trans (by nlinarith [norm_nonneg Y, norm_nonneg R, le_max_left ρ ‖X‖])
    have b4 : ‖T * R‖ ≤ ‖X‖ * M' := (matrix_norm_mul_le _ _).trans (by rw [hT]; nlinarith [norm_nonneg R, le_max_right ρ ‖X‖])
    have b5 : ‖T * Y * R‖ ≤ ‖X‖ * M' := (matrix_norm_mul_le _ _).trans (by
      have := matrix_norm_mul_le T Y; rw [hT] at this
      nlinarith [norm_nonneg R, norm_nonneg Y, norm_nonneg (T * Y), le_max_left ρ ‖X‖, mul_nonneg hXn (norm_nonneg Y)])
    exact (matrix_norm_add_le_max _ _).trans (max_le ((matrix_norm_add_le_max _ _).trans (max_le ((matrix_norm_add_le_max _ _).trans (max_le
      ((matrix_norm_add_le_max _ _).trans (max_le b1 b2)) b3)) b4)) b5)
  have hEm : ‖E‖ ≤ m * max ρ m := hEb.trans (mul_le_mul hXm (max_le_max le_rfl hXm) hM0 ((norm_nonneg _).trans hXm))
  refine ⟨?_, ?_, ?_⟩
  · rw [hE, ZM_map_add hsd hdK, ZM_eq_zero_of_map_eq_self hsd hdK _ (map_PM_eq_PM hsd hdK y), zero_add]
    exact (norm_ZM_le_div hsn hdK E).trans (div_le_div_of_nonneg_right hEm (norm_nonneg _))
  · have : stY s d y - y = E + -u := by rw [hE, h3]; abel
    rw [this]
    refine (matrix_norm_add_le_max _ _).trans (max_le (hEb.trans ?_) ?_)
    · exact (mul_le_of_le_one_right hXn hM1).trans hXm
    · rw [norm_neg]; exact le_div_d hsn hdK _ (norm_nonneg _)
  · show (1 + X).map s * y * (1 + X)⁻¹ * (1 + X) = _
    rw [mul_assoc, hinv', mul_one]
end SimpleTraceFormula.Desc
end
end
section
open Matrix Finset Filter Topology
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace SimpleTraceFormula.Desc
variable {K : Type} [NormedField K] [IsUltrametricDist K] {n : ℕ} (s : K →+* K) (d : ℕ)
def nst (y0 : SquareMatrix₆ K n) : ℕ → SquareMatrix₆ K n × SquareMatrix₆ K n
  | 0 => (y0, 1)
  | i + 1 => (stY s d (nst y0 i).1, (1 + stX s d (nst y0 i).1) * (nst y0 i).2)
variable {s d}
variable (hsd : ∀ x, s^[d] x = x) (hsn : ∀ x, ‖s x‖ = ‖x‖) (hdK : (d : K) ≠ 0)
include hsd hsn hdK
theorem newtonIteration_invariant (y0 : SquareMatrix₆ K n) {ρ q : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hρq : ρ ≤ q * ‖(d : K)‖ ^ 2) (hy : ‖y0 - 1‖ ≤ ρ) (hz : ‖MatrixTraceZeroPart s d y0‖ / ‖(d : K)‖ ≤ ρ) (i : ℕ) :
    ‖MatrixTraceZeroPart s d (nst s d y0 i).1‖ ≤ q ^ i * ‖MatrixTraceZeroPart s d y0‖ ∧ ‖(nst s d y0 i).1 - 1‖ ≤ ρ ∧
    ‖(nst s d y0 i).2 - 1‖ ≤ ‖MatrixTraceZeroPart s d y0‖ / ‖(d : K)‖ ∧
    (nst s d y0 i).2.map s * y0 = (nst s d y0 i).1 * (nst s d y0 i).2 := by
  have hdn : 0 < ‖(d : K)‖ := norm_pos_iff.2 hdK
  induction i with
  | zero => exact ⟨by simp [nst], by simpa [nst] using hy, by simp only [nst, sub_self, norm_zero]; positivity,
      by simp [nst]⟩
  | succ i ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    set y := (nst s d y0 i).1; set k := (nst s d y0 i).2
    have hqi : q ^ i ≤ 1 := pow_le_one₀ hq0 hq1
    have hm : ‖MatrixTraceZeroPart s d y‖ / ‖(d : K)‖ ≤ ‖MatrixTraceZeroPart s d y0‖ / ‖(d : K)‖ :=
      div_le_div_of_nonneg_right (h1.trans (mul_le_of_le_one_left (norm_nonneg _) hqi)) hdn.le
    obtain ⟨s1, s2, s3⟩ := step hsd hsn hdK y hρ0 hρ1.le h2 ((hm.trans hz).trans_lt hρ1)
    have hX := norm_AH_le_div hsn hdK (MatrixTraceZeroPart s d y)
    have hk1 : ‖k‖ ≤ 1 := matrix_norm_le_one_of_norm_sub_one_le (h3.trans (hz.trans hρ1.le))
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine s1.trans ?_
      rw [max_eq_left ((hm.trans hz))]
      calc ‖MatrixTraceZeroPart s d y‖ / ‖(d : K)‖ * ρ / ‖(d : K)‖ = ‖MatrixTraceZeroPart s d y‖ * (ρ / ‖(d : K)‖ ^ 2) := by field_simp
        _ ≤ (q ^ i * ‖MatrixTraceZeroPart s d y0‖) * q := mul_le_mul h1 (div_le_of_le_mul₀ (by positivity) hq0 hρq)
            (by positivity) (by positivity)
        _ = _ := by ring
    · show ‖stY s d y - 1‖ ≤ ρ
      have : stY s d y - 1 = (y - 1) + (stY s d y - y) := by abel
      rw [this]; exact (matrix_norm_add_le_max _ _).trans (max_le h2 (s2.trans (hm.trans hz)))
    · show ‖(1 + stX s d y) * k - 1‖ ≤ _
      have : (1 + stX s d y) * k - 1 = (k - 1) + stX s d y * k := by noncomm_ring
      rw [this]
      exact (matrix_norm_add_le_max _ _).trans (max_le h3 ((matrix_norm_mul_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hk1).trans (hX.trans hm))))
    · show ((1 + stX s d y) * k).map s * y0 = stY s d y * ((1 + stX s d y) * k)
      rw [Matrix.map_mul, mul_assoc, h4, ← mul_assoc, ← mul_assoc, s3]
theorem newton [CompleteSpace K] (y0 : SquareMatrix₆ K n) {ρ q : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hq0 : 0 ≤ q) (hq : q < 1)
    (hρq : ρ ≤ q * ‖(d : K)‖ ^ 2) (hy : ‖y0 - 1‖ ≤ ρ) (hz : ‖MatrixTraceZeroPart s d y0‖ / ‖(d : K)‖ ≤ ρ) :
    ∃ k y : SquareMatrix₆ K n, ‖k - 1‖ ≤ ‖MatrixTraceZeroPart s d y0‖ / ‖(d : K)‖ ∧ ‖y - 1‖ ≤ ρ ∧ y.map s = y ∧ k.map s * y0 = y * k := by
  have hdn : 0 < ‖(d : K)‖ := norm_pos_iff.2 hdK
  have inv := newtonIteration_invariant hsd hsn hdK y0 hρ0 hρ1 hq0 hq.le hρq hy hz
  set C := ‖MatrixTraceZeroPart s d y0‖ / ‖(d : K)‖
  have hm : ∀ i, ‖MatrixTraceZeroPart s d (nst s d y0 i).1‖ / ‖(d : K)‖ ≤ C * q ^ i := fun i => by
    rw [mul_comm, mul_div_assoc']; exact div_le_div_of_nonneg_right (inv i).1 hdn.le
  have hstep : ∀ i, ‖stY s d (nst s d y0 i).1 - (nst s d y0 i).1‖ ≤ C * q ^ i := fun i =>
    (step hsd hsn hdK _ hρ0 hρ1.le (inv i).2.1 (((hm i).trans (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ hq0 hq.le))).trans_lt (hz.trans_lt hρ1))).2.1.trans (hm i)
  have hk1 : ∀ i, ‖(nst s d y0 i).2‖ ≤ 1 := fun i => matrix_norm_le_one_of_norm_sub_one_le ((inv i).2.2.1.trans (hz.trans hρ1.le))
  have cy : CauchySeq fun i => (nst s d y0 i).1 := cauchySeq_of_le_geometric q C hq fun i => by
    rw [dist_comm, dist_eq_norm]; exact hstep i
  have ck : CauchySeq fun i => (nst s d y0 i).2 := cauchySeq_of_le_geometric q C hq fun i => by
    rw [dist_comm, dist_eq_norm]
    show ‖(1 + stX s d (nst s d y0 i).1) * (nst s d y0 i).2 - (nst s d y0 i).2‖ ≤ _
    rw [add_mul, one_mul, add_sub_cancel_left]
    exact (matrix_norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (hk1 i)).trans ((norm_AH_le_div hsn hdK _).trans (hm i)))
  obtain ⟨y, hyl⟩ := cauchySeq_tendsto_of_complete cy
  obtain ⟨k, hkl⟩ := cauchySeq_tendsto_of_complete ck
  have hsc : Continuous s := AddMonoidHomClass.continuous_of_bound s 1 fun x => by rw [hsn, one_mul]
  have htz : Continuous (tz s d) := continuous_id.sub (continuous_const.mul
    (continuous_finset_sum _ fun i _ => hsc.iterate i))
  have hZc : Continuous (fun A : SquareMatrix₆ K n => MatrixTraceZeroPart s d A) := continuous_id.matrix_map htz
  have hθc : Continuous (fun A : SquareMatrix₆ K n => A.map s) := continuous_id.matrix_map hsc
  have hZ0 : MatrixTraceZeroPart s d y = 0 := by
    have t1 := (hZc.tendsto y).comp hyl
    have t2 : Tendsto (fun i => MatrixTraceZeroPart s d (nst s d y0 i).1) atTop (𝓝 0) := by
      refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
      refine squeeze_zero (g := fun i => q ^ i * ‖MatrixTraceZeroPart s d y0‖) (fun _ => norm_nonneg _)
        (fun i => by rw [sub_zero]; exact (inv i).1) ?_
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).mul_const ‖MatrixTraceZeroPart s d y0‖
    exact tendsto_nhds_unique t1 t2
  refine ⟨k, y, le_of_tendsto ((hkl.sub_const 1).norm) (Eventually.of_forall fun i => (inv i).2.2.1),
    le_of_tendsto ((hyl.sub_const 1).norm) (Eventually.of_forall fun i => (inv i).2.1), ?_, ?_⟩
  · have : y = MatrixNormalisedTrace s d y := by rw [← sub_eq_zero, ← ZM_eq_sub_PM hsd hdK, hZ0]
    rw [this]; exact map_PM_eq_PM hsd hdK y
  · have t1 : Tendsto (fun i => (nst s d y0 i).2.map s * y0) atTop (𝓝 (k.map s * y0)) :=
      ((hθc.tendsto k).comp hkl).mul_const y0
    have t2 : Tendsto (fun i => (nst s d y0 i).1 * (nst s d y0 i).2) atTop (𝓝 (y * k)) := hyl.mul hkl
    exact tendsto_nhds_unique t1 (t2.congr fun i => ((inv i).2.2.2).symm)
end SimpleTraceFormula.Desc
end
end
