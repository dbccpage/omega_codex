import Gln.GaussianModel.AllRanks.Toric.PositiveMixedNumbers

noncomputable section

namespace Grand.Toric

open Finset Filter Topology Maass.Cycles
open Chow (of)

variable {E : Type} [AddCommGroup E] {ι : Type*} {D P Q H : Val E → ℝ} {L : Chow E →ₗ[ℝ] ℝ} {k d : ℕ} {v : (Val E → ℝ) → ℝ}

theorem map_prod_eq (L : Chow E →ₗ[ℝ] ℝ) (s : Finset ι) {P : ι → Val E → ℝ} (p : ∀ i, IsPolytope (P i)) :
    L (∏ i ∈ s, of (P i)) = ∑ t ∈ s.powerset, (-1) ^ (#s - #t) / (#s).factorial * L (of (∑ i ∈ t, P i) ^ #s) := by
  rw [polarise]; simp only [map_sum, map_smul, smul_eq_mul, Chow.of_sum fun i _ => (p i).toric]

theorem abs_map_prod_le {P : Fin k → Val E → ℝ} {C : ℝ} (p : ∀ i, IsPolytope (P i)) (l : ∀ i, P i ≤ H) (z : 0 ≤ H)
    (h : ∀ Q, IsPolytope Q → Q ≤ k • H → |L (of Q ^ k)| ≤ C) : |L (∏ i, of (P i))| ≤ 2 ^ k * (C / k.factorial) := by
  rw [map_prod_eq L _ p]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ (C / k.factorial) fun t _ => ?_).trans (by simp))
  grw [← h _ (.sum fun i _ => p i) ((sum_le_card_nsmul t _ _ fun i _ => l i).trans (nsmul_le_nsmul_left z (card_finset_fin_le t)))]
  simp [div_eq_inv_mul]

theorem _root_.Grand.IsToric.exists_le (a : IsToric D) : ∃ H, IsPolytope H ∧ 0 ≤ H ∧ D ≤ H :=
  have ⟨s, h⟩ := a.exists_abs_le
  ⟨fun G => 2 * ∑ φ ∈ s, |G φ|, by fun_prop, fun _ => by dsimp; positivity, fun G => (le_abs_self _).trans (h G)⟩

theorem _root_.Grand.Numbers.eq_smul {Y Z : Numbers E d} {c : ℝ} (h : ∀ P, IsPolytope P → Y.num (of P ^ d) = c * Z.num (of P ^ d)) : Y.num = c • Z.num :=
  Chow.linearMap_ext fun k P p => by
    obtain rfl | n := eq_or_ne k d
    · simp [map_prod_eq _ _ p, h _ (.sum fun i _ => p i)]
    · simp [Numbers.graded _ _ n]

variable [Module ℚ E]

section

variable (mono : ∀ P Q, IsPolytope P → IsPolytope Q → P ≤ Q → L (of P ^ (k + 1)) ≤ L (of Q ^ (k + 1)))
include mono

theorem mul_pow_nonneg (z : 0 ≤ D) (h : IsPolytope H) : 0 ≤ L (of D * of H ^ k) := by
  by_cases t : IsToric D
  swap; · simp [Chow.of_eq_zero_of_not_isToric t]
  obtain ⟨P, Q, p, q, rfl⟩ := t
  have key (P : Val E → ℝ) := (hasDerivAt_line L (of H) (of P) 1 (k + 1) 0).tendsto_slope_zero_right.comp
    (tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop)
  have := le_of_tendsto_of_tendsto' (key Q) (key P) fun n => by
    have c : (0 : ℚ) ≤ (n : ℚ)⁻¹ := by positivity
    have := mono _ _ (h.add (q.ratCast_smul c)) (h.add (p.ratCast_smul c)) (by gcongr; exact sub_nonneg.1 z)
    rw [Chow.of_add h.toric (by fun_prop), Chow.of_add h.toric (by fun_prop), Chow.of_ratCast_smul p.toric, Chow.of_ratCast_smul q.toric] at this
    exact mul_le_mul_of_nonneg_left (by simpa using this) (by simp)
  simpa [Chow.of_sub p.toric q.toric, mul_comm _ (of H ^ k), mul_sub] using le_of_mul_le_mul_left this (by positivity)

theorem exists_bound (h : IsPolytope H) (z : 0 ≤ H) : ∃ C, ∀ D (P : Fin k → Val E → ℝ), IsToric D → (∀ G, |D G| ≤ H G) → (∀ i, IsPolytope (P i)) →
    (∀ i, P i ≤ H) → |L (of D * ∏ i, of (P i))| ≤ C := by
  refine ⟨2 ^ k * (2 ^ (k + 1) * (L (of ((k + 1) • (H + k • H)) ^ (k + 1)) / (k + 1).factorial) / k.factorial), fun D P t a p l =>
    abs_map_prod_le (L := L ∘ₗ .mulLeft ℝ (of D)) p l z fun Q q l => ?_⟩
  have u := mul_pow_nonneg mono (D := H - D) (fun G => sub_nonneg.2 (abs_le.1 (a G)).2) q
  have v := mul_pow_nonneg mono (D := H + D) (fun G => neg_le_iff_add_nonneg'.1 (abs_le.1 (a G)).1) q
  have z' := nsmul_nonneg z k
  refine le_trans ?_ (abs_map_prod_le (L := L) (P := Fin.cons H fun _ => Q) (H := H + k • H) (Fin.cases h fun _ => q)
    (Fin.cases (le_add_of_nonneg_right z') fun _ => le_add_of_nonneg_of_le z l) (add_nonneg z z') fun R r l => ?_)
  · simp only [Chow.of_sub h.toric t, Chow.of_add h.toric t, sub_mul, add_mul, map_sub, map_add] at u v
    simpa [Fin.prod_univ_succ] using abs_le_abs (sub_nonneg.1 u) (by linarith)
  · obtain ⟨φ, m⟩ := r.nonempty
    rw [abs_of_nonneg (by simpa using mono _ _ (isPolytope_lin φ) r m)]
    exact mono _ _ r (by fun_prop) l

end

theorem hasMass (mono : ∀ P Q, IsPolytope P → IsPolytope Q → P ≤ Q → L (of P ^ (k + 2)) ≤ L (of Q ^ (k + 2))) {T : Fin k → Val E → ℝ}
    (t : ∀ i, IsPolytope (T i)) : HasMass (L ∘ₗ .mulRight ℝ (∏ i, of (T i))) := fun A B a b => by
  obtain ⟨H, h, z, l⟩ := ((a.sup b).sup (.sum (s := univ) fun i _ => (t i).toric.abs)).exists_le
  simp only [sup_le_iff] at l
  refine (exists_bound mono h z).imp fun C c D P m n m0 n0 d p u v => ?_
  have := c (((m : ℚ)⁻¹ : ℚ) • D) (Fin.cons (((n : ℚ)⁻¹ : ℚ) • P) T) (d.smul _)
    (fun G => le_trans (by simpa [Rat.smul_def, inv_mul_le_iff₀, m0] using u G) (l.1.1 G)) (Fin.cases (p.smul (by positivity)) t)
    (Fin.cases (fun G => le_trans (by simpa [Rat.smul_def, inv_mul_le_iff₀, n0] using v G) (l.1.2 G)) fun i =>
      (le_abs_self (T i)).trans ((single_le_sum (fun i _ => abs_nonneg (T i)) (mem_univ i)).trans l.2))
  simp [Fin.prod_univ_succ, Chow.of_smul d, Chow.of_smul p.toric, inv_mul_le_iff₀, m0, n0] at this
  simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, mul_assoc]; linarith

theorem mul_prod_nonneg (mono : ∀ P Q, IsPolytope P → IsPolytope Q → P ≤ Q → L (of P ^ (k + 1)) ≤ L (of Q ^ (k + 1))) {P : Fin k → Val E → ℝ}
    (z : 0 ≤ D) (p : ∀ i, IsPolytope (P i)) : 0 ≤ L (of D * ∏ i, of (P i)) := by
  obtain ⟨s, h⟩ : ∃ s : Finset (Fin k), ∀ i ∉ s, of (P i) ^ 2 = 0 := ⟨univ, by simp⟩
  induction s using Finset.induction generalizing D P with
  | empty =>
    have e := (sum_pow_card univ (h · (by simp))).1
    have := mul_pow_nonneg mono z (.sum (s := univ) fun i _ => p i)
    rw [card_fin, ← nsmul_eq_mul] at e
    rwa [Chow.of_sum fun i _ => (p i).toric, e, mul_smul_comm, map_nsmul, nsmul_nonneg_iff k.factorial_ne_zero] at this
  | insert i s _ ih =>
    obtain _ | k := k; · exact i.elim0
    have := (hasMass mono fun j => p (i.succAbove j)).nonneg (fun D φ z => ?_) (p i) D z
    · simpa [Fin.prod_univ_succAbove _ i, mul_assoc] using this
    have := ih (P := Function.update P i (seg φ)) z (fun j => by by_cases e : j = i <;> simp [e, p]) fun j n => by
      by_cases e : j = i
      · rw [e, Function.update_self]; exact Chow.of_posPart_sq φ
      · simp [e, h, n]
    simpa [Fin.prod_univ_succAbove _ i, mul_assoc] using this

theorem coeff_eq_zero {s : Finset ℕ} {a : ℕ → ℝ} {C : ℝ} (h : ∀ t : ℚ, 0 < t → |∑ j ∈ s, a j * t ^ j| ≤ C * t ^ d) {j : ℕ} (m : j ∈ s) (n : j ≠ d) : a j = 0 := by
  induction s using Finset.strongInduction generalizing a C with | _ s ih
  obtain rfl | l := eq_singleton_or_nontrivial m
  · have key (e : ℕ) (z : e ≠ 0) (h : ∀ N : ℕ, 0 < N → |a j| * N ^ e ≤ C) : a j = 0 := abs_nonpos_iff.1 <|
      ge_of_tendsto (((tendsto_pow_atTop z).comp tendsto_natCast_atTop_atTop).const_div_atTop C) <|
        (eventually_gt_atTop 0).mono fun N p => (le_div_iff₀ (by dsimp; positivity)).2 (h N p)
    rcases n.lt_or_gt with l | l <;> obtain ⟨e, z, rfl⟩ := exists_pos_add_of_lt' l <;> refine key e z.ne' fun N p => ?_
    · have := h (N : ℚ)⁻¹ (by positivity)
      simp [pow_add] at this; field_simp at this; exact this
    · have := h N (by positivity)
      simp only [sum_singleton, Rat.cast_natCast, abs_mul, abs_pow, Nat.abs_cast, pow_add] at this; field_simp at this; exact this
  obtain ⟨i, k, ne⟩ := l.exists_ne j
  have := ih _ (erase_ssubset k) (a := fun j => a j * (2 ^ j - 2 ^ i)) (C := C * 2 ^ d + 2 ^ i * C) (fun t p => ?_) (mem_erase.2 ⟨ne.symm, m⟩)
  · simpa [sub_eq_zero, ne.symm] using this
  rw [sum_erase _ (by simp), show ∑ j ∈ s, a j * (2 ^ j - 2 ^ i) * t ^ j = ∑ j ∈ s, a j * (2 * t : ℚ) ^ j - 2 ^ i * ∑ j ∈ s, a j * t ^ j by
    rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by push_cast; ring]
  grw [abs_sub, abs_mul, h t p, h _ (by positivity)]
  simp [mul_pow]; linarith

theorem IsValuation.exists_numbers (h : IsValuation v) (mono : ∀ P Q, IsPolytope P → IsPolytope Q → P ≤ Q → v P ≤ v Q)
    (bound : ∀ P, IsPolytope P → ∃ C, ∀ t : ℚ, 0 < t → |v ((t : ℝ) • P)| ≤ C * t ^ d) :
    ∃ Y : Numbers E d, ∀ P, IsPolytope P → Y.num (of P ^ d) / d.factorial = v P := by
  obtain ⟨L, e⟩ := h.exists_euler
  have nil (P : Val E → ℝ) j : ∃ n, j < n ∧ of P ^ n = 0 := let ⟨n, z⟩ := Chow.isNilpotent P; ⟨n + j + 1, by omega, by simp [pow_add, z]⟩
  have z {P j} (p : IsPolytope P) (n : j ≠ d) : L (of P ^ j) = 0 := by
    obtain ⟨C, c⟩ := bound P p
    obtain ⟨m, l, z⟩ := nil P j
    have := coeff_eq_zero (a := fun j => L (of P ^ j) / j.factorial) (C := C) (fun t t0 => le_of_eq_of_le ?_ (c t t0)) (mem_range.2 l) n
    · simpa [j.factorial_ne_zero] using this
    rw [e _ (p.ratCast_smul t0.le) m] <;> simp [Chow.of_ratCast_smul p.toric, smul_pow, z, mul_comm, mul_div_assoc]
  have vol P (p : IsPolytope P) : L (of P ^ d) / d.factorial = v P := by
    obtain ⟨m, l, n⟩ := nil P d
    rw [e P p m n, sum_eq_single_of_mem d (mem_range.2 l) fun j _ n => by simp [z p n]]
  have graded {k} (D : Fin k → Val E → ℝ) (n : k ≠ d) : L (∏ i, of (D i)) = 0 := by
    by_cases! t : ∃ i, ¬IsToric (D i)
    · obtain ⟨i, t⟩ := t
      rw [prod_eq_zero (mem_univ i) (Chow.of_eq_zero_of_not_isToric t), map_zero]
    choose P Q p q e using t
    have e i : of (D i) = ∑ b : Bool, (bif b then 1 else -1 : ℝ) • of (bif b then P i else Q i) := by
      simp [e, Chow.of_sub (p i).toric (q i).toric, ← sub_eq_add_neg]
    simp only [e, Fintype.prod_sum, prod_smul, map_sum, map_smul]
    refine sum_eq_zero fun b _ => ?_
    have r i : IsPolytope (bif b i then P i else Q i) := by cases b i; exacts [q i, p i]
    simp only [map_prod_eq _ _ r, card_fin, z (.sum fun i _ => r i) n, mul_zero, sum_const_zero, smul_zero]
  refine ⟨⟨L, graded, fun {k D P} a p => ?_⟩, vol⟩
  obtain rfl | n := eq_or_ne (k + 1) d
  · exact mul_prod_nonneg (fun P Q p q l => (div_le_div_iff_of_pos_right (by positivity)).1 (vol P p ▸ vol Q q ▸ mono P Q p q l)) a p
  · simpa [Fin.prod_univ_succ] using (graded (Fin.cons D P) n).ge

end Grand.Toric
