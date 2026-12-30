import Gln.GaussianModel.FiniteCovers.Algebraicity.FunctionWithPoles.ConjugateIntegers

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Poles
open Carrier Index Finset

theorem sum_gcd_le {N B : ℕ} (h : N ≠ 0) (le : N ≤ B) : ∑ r ∈ Icc (-B : ℤ) B, Int.gcd r N ≤ #N.divisors * (3 * B) := by
  have this d (hd : d ∈ N.divisors) : #{r ∈ Icc (-B : ℤ) B | (d : ℤ) ∣ r} * d ≤ 3 * B := by
    have pos : (0 : ℤ) < d := mod_cast Nat.pos_of_mem_divisors hd
    have : #{r ∈ Icc (-B : ℤ) B | (d : ℤ) ∣ r} ≤ #(Icc (-(B / d : ℕ) : ℤ) (B / d : ℕ)) := card_le_card_of_surjOn (d * ·) fun r k => by
      obtain ⟨k, r, rfl⟩ := mem_filter.1 k
      rw [mem_Icc] at k
      refine ⟨r, ?_, rfl⟩
      simp only [coe_Icc, Set.mem_Icc, Int.natCast_ediv, neg_le (b := r), Int.le_ediv_iff_mul_le pos]
      constructor <;> linarith
    replace : #{r ∈ Icc (-B : ℤ) B | (d : ℤ) ∣ r} ≤ 2 * (B / d) + 1 := by
      generalize B / d = k at this; rw [Int.card_Icc] at this; omega
    nlinarith [Nat.div_mul_le_self B d, Nat.divisor_le hd]
  calc _ ≤ ∑ r ∈ Icc (-B : ℤ) B, ∑ d ∈ N.divisors, if (d : ℤ) ∣ r then d else 0 := sum_le_sum fun r _ =>
        le_trans (by simp [Int.gcd_dvd_left]) (single_le_sum (f := fun d : ℕ => if (d : ℤ) ∣ r then d else 0) (a := Int.gcd r N)
          (by simp) (Nat.mem_divisors.2 ⟨Nat.gcd_dvd_right .., h⟩))
    _ ≤ _ := sum_comm.trans_le (sum_le_card_nsmul _ _ _ fun d hd => by simpa [← sum_filter] using this d hd)

open Classical in
theorem card_bad {n B τ : ℕ} (N : Fin n → ℤ) (h : ∀ j, N j ≠ 0 ∧ (N j).natAbs ≤ B ∧ #(N j).natAbs.divisors ≤ τ) (G : ℝ) :
    #{ρ ∈ Fintype.piFinset fun _ => Icc (-B : ℤ) B | G ≤ (∏ j, Int.gcd (ρ j) (N j) : ℕ)} * G ≤ ((τ * (3 * B)) ^ n : ℕ) := by
  rw [← nsmul_eq_mul]
  refine (card_nsmul_le_sum _ _ _ fun ρ k => (mem_filter.1 k).2).trans ?_
  rw [← Nat.cast_sum, Nat.cast_le]
  refine (sum_le_sum_of_subset (filter_subset ..)).trans ((prod_univ_sum _ fun j r => Int.gcd r (N j)).ge.trans ?_)
  refine (prod_le_pow_card _ _ (τ * (3 * B)) fun j _ => ?_).trans (by simp)
  exact (sum_gcd_le (Int.natAbs_ne_zero.2 (h j).1) (h j).2.1).trans (Nat.mul_le_mul_right _ (h j).2.2)

variable {I : Index} {m w s x : I.K}

theorem exists_bound (h : 0 ≤ m) : ∃ B : I.Z, B.size = m + 1 ∧ ∀ᶠ i in I.𝒰, Real.exp (m.out i * I.U i) ≤ (B.out i).natAbs := by
  obtain ⟨B, ne, e⟩ := Z.exists_size (t := m + 1) (by linarith)
  refine ⟨B, e, ?_⟩
  filter_upwards [Z.ne_zero_iff.1 ne, m.is_out.eventually_lt B.is_size (by linarith)] with i ne lt
  rw [← Real.le_log_iff_exp_le (by simpa), ← le_div_iff₀ (I.U_pos i)]
  simpa using lt.le

theorem card_divisors (p : I.P) (m : I.K) : ∀ᶠ i in I.𝒰, #((p.ofSize m).out i).natAbs.divisors ≤ Real.exp ((1 : I.K).out i * I.U i) := by
  filter_upwards [p.out_ofSize m, p.out_prime, K.out_one I, (m.is_out.div p.is_log p.log_pos.ne').tame.add
    (m.is_out.div p.is_log p.log_pos.ne').tame 1 one_pos] with i e prime one le
  rw [e, Int.natAbs_pow, Int.natAbs_natCast, Nat.divisors_prime_pow prime, card_map, card_range, one, one_mul, mul_div_right_comm]
  generalize m.out i / Real.log (p.out i) = c at *
  have pos := I.U_pos i
  rw [Real.rpow_one] at le
  have : (⌊c * I.U i⌋₊ : ℝ) ≤ I.U i ^ 2 / 2 :=
    (Nat.cast_le.2 (Nat.floor_mono (by nlinarith [le_abs_self (c + c)]))).trans (Nat.floor_le (by positivity))
  push_cast
  linarith [Real.quadratic_le_exp_of_nonneg pos.le]

theorem exists_bad (n n' : I.N) {e : I.N → I.P} (he : Internal e) (hm : 0 ≤ m) (hw : 0 ≤ w) (hs : 0 ≤ s)
    (lt : n.val * (m + 3) + n'.val * (w + 1) < x + s) :
    ∃ bad : ∀ i, Finset ((((int I).pow n).prod ((int I).pow n')) i), (∀ᶠ i in I.𝒰, #(bad i) ≤ Real.exp (x.out i * I.U i)) ∧
      ∀ α : Point _, (∀ᶠ i in I.𝒰, α.out i ∉ bad i) → (((Widths.const (int I) m).pow n).prod ((Widths.const (int I) w).pow n')).Holds α →
        (n.sum fun j => ((Hom.eval _ n j (Hom.fst _ _ α)).val.gcd ((e j).ofSize m)).size) ≤ s := by
  classical
  obtain ⟨B, sB, hB⟩ := exists_bound hm
  obtain ⟨C, sC, hC⟩ := exists_bound hw
  obtain ⟨τ, sτ, hτ⟩ := exists_bound (I := I) zero_le_one
  have hN := Z.out_list n (f := fun j => (e j).ofSize m) (by fun_prop)
  generalize Z.list n _ = N at hN
  refine ⟨fun i => {ρ ∈ Fintype.piFinset fun _ : Fin (n.out i) => Icc (-(B.out i).natAbs : ℤ) (B.out i).natAbs |
    Real.exp (s.out i * I.U i) ≤ (∏ j : Fin (n.out i), Int.gcd (ρ j) (N i j) : ℕ)} ×ˢ
      Fintype.piFinset fun _ : Fin (n'.out i) => Icc (-(C.out i).natAbs : ℤ) (C.out i).natAbs, ?_, fun α good holds => ?_⟩
  · have all := n.eventually_forall_lt (Q := fun i k => N i k ≠ 0 ∧ (N i k).natAbs ≤ (B.out i).natAbs ∧
        #(N i k).natAbs.divisors ≤ (τ.out i).natAbs) fun j lt => by
      have := mt (Z.size_le_size (M := B) (N := (e j).ofSize m)) (by simp [sB, (e j).size_ofSize hm])
      filter_upwards [hN j lt, Z.ne_zero_iff.1 ((e j).ofSize_ne_zero m), card_divisors (e j) m, hτ,
        Ultrafilter.eventually_not.2 this] with i E ne c t l
      exact E ▸ ⟨ne, by zify; exact (not_le.1 l).le, mod_cast c.trans t⟩
    have three (N : I.Z) : (((3 : ℤ) : I.Z) * N).size ≤ N.size := (Z.size_mul_le ..).trans (by rw [Z.size_intCast, zero_add])
    have : ((τ * (((3 : ℤ) : I.Z) * B)).npow n * (((3 : ℤ) : I.Z) * C).npow n').size < x + s := by
      grw [Z.size_mul_le, Z.size_npow, Z.size_npow, three C, Z.size_mul_le, three B, sτ, sB, sC]
      exacts [by linarith, n.val_nonneg, n.val_nonneg, n'.val_nonneg]
    filter_upwards [all, Z.abs_lt_of_size_lt (x.is_out.add s.is_out) this, Z.out_mul ((τ * (((3 : ℤ) : I.Z) * B)).npow n) ((((3 : ℤ) : I.Z) * C).npow n'),
      Z.out_npow (τ * (((3 : ℤ) : I.Z) * B)) n, Z.out_npow (((3 : ℤ) : I.Z) * C) n', Z.out_mul τ (((3 : ℤ) : I.Z) * B), Z.out_mul ((3 : ℤ) : I.Z) B, Z.out_mul ((3 : ℤ) : I.Z) C,
      Z.out_intCast I 3, Z.ne_zero_iff.1 (show C ≠ 0 by rintro rfl; rw [Z.size_zero] at sC; linarith)] with i all lt e₁ e₂ e₃ e₄ e₅ e₆ e₇ ne
    rw [e₁, e₂, e₃, e₄, e₅, e₆, e₇, add_mul, Real.exp_add] at lt
    refine le_of_mul_le_mul_right (le_trans ?_ lt.le) (Real.exp_pos (s.out i * I.U i))
    rw [card_product, Nat.cast_mul, mul_right_comm]
    refine (mul_le_mul (card_bad (fun j => N i j) (fun j => all j j.2) _) (d := (((3 * (C.out i).natAbs) ^ n'.out i : ℕ) : ℝ))
      ?_ (by positivity) (by positivity)).trans (by simp [abs_mul])
    rw [Nat.cast_le, Fintype.card_piFinset_const, Int.card_Icc]
    exact Nat.pow_le_pow_left (by omega) _
  · rw [← Z.size_prod _ fun j _ => ne_zero_of_dvd_ne_zero ((e j).ofSize_ne_zero m) (Z.gcd_dvd_right ..)]
    refine Z.size_le_of_abs_le s.is_out hs ?_
    have := Z.out_prod n (f := fun j => (Hom.eval _ n j (Hom.fst _ _ α)).val.gcd ((e j).ofSize m))
      (r := fun i k => if h : k < n.out i then Int.gcd ((α.out i).1 ⟨k, h⟩) (N i k) else 0) fun j lt => by
        filter_upwards [hN j lt, Index.N.lt_iff_out.1 lt, Z.out_gcd (Hom.eval _ n j (Hom.fst _ _ α)).val ((e j).ofSize m),
          Point.out_val (Hom.eval _ n j (Hom.fst _ _ α)), Point.out_app (Hom.eval _ n j) (Hom.fst _ _ α),
          Point.out_app (Hom.fst _ _) α] with i e₁ lt e₂ e₃ e₄ e₅
        rw [e₂, e₁, e₃, e₄, e₅]; simp [Hom.eval, Hom.fst, lt]
    filter_upwards [this, good, holds, hB, hC] with i E good holds hB hC
    have box {r : ℤ} {B : ℕ} (h : ((|r| : ℤ) : ℝ) ≤ B) : r ∈ Icc (-B : ℤ) B := mem_Icc.2 (abs_le.1 (mod_cast h))
    rw [E, prod_range]
    simp only [Fin.is_lt, dite_true, ← Nat.cast_prod, Int.cast_natCast, Nat.abs_cast]
    exact le_of_not_ge fun h => good (mem_product.2 ⟨mem_filter.2 ⟨Fintype.mem_piFinset.2 fun j => box ((holds (.inl (j, ()))).trans hB), h⟩,
      Fintype.mem_piFinset.2 fun j => box ((holds (.inr (j, ()))).trans hC)⟩)

end FiniteCoverTheory.DivisibilityMarkings.Poles
