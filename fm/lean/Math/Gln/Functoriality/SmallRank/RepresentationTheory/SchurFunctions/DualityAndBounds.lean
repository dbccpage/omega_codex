import Gln.Functoriality.SmallRank.RepresentationTheory.SchurFunctions.JacobiTrudi
open Matrix Finset Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace WhittakerFunctionals
open SymplecticTransfer
theorem alt_rev {n : ℕ} (e : Fin n → ℤ) (y : Fin n → ℂ) :
    alt (fun i => e i.rev) y = (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : ℂ) * alt e y := by
  rw [alt, alt, ← det_permute]; rfl
theorem alt_perm {n : ℕ} (e : Fin n → ℤ) (y : Fin n → ℂ) (π : Equiv.Perm (Fin n)) :
    alt e (fun k => y (π k)) = (Equiv.Perm.sign π : ℂ) * alt e y := by
  rw [alt, alt, ← det_permute']; rfl
theorem alt_inv {n : ℕ} (e : Fin n → ℤ) (c : ℤ) {y : Fin n → ℂ} (h0 : ∀ i, y i ≠ 0) :
    alt (fun i => c - e i) y = (∏ k, y k ^ c) * alt e fun k => (y k)⁻¹ := by
  rw [alt, alt, ← det_mul_row]
  congr 1; ext i k
  simp [zpow_sub₀ (h0 k), div_eq_mul_inv]
theorem alt_mul {n : ℕ} (e : Fin n → ℤ) (c : ℂ) (y : Fin n → ℂ) :
    alt e (fun k => c * y k) = (∏ i, c ^ e i) * alt e y := by
  rw [alt, alt, ← det_mul_column]
  congr 1; ext i k
  simp [mul_zpow]
theorem by_generic {n : ℕ} {y : Fin n → ℂ} (h0 : ∀ i, y i ≠ 0) {f g : (Fin n → ℂ) → ℂ} (hf : ContinuousAt f y)
    (hg : ContinuousAt g y) (h : ∀ y, Function.Injective y → (∀ i, y i ≠ 0) → f y = g y) : f y = g y := by
  obtain ⟨u, a, b⟩ := generic h0
  exact tendsto_nhds_unique_of_eventuallyEq (hf.tendsto.comp a) (hg.tendsto.comp a)
    (b.mono fun t ht => h _ ht.1 ht.2)
theorem inSchurDual (n : ℕ) : InSchurDual n := by
  intro μ y hμ h0
  refine ⟨by_generic h0 (g := fun y => schur μ fun i => (y i)⁻¹) (schur_cont _ h0)
    (ContinuousAt.comp (f := fun y : Fin n → ℂ => fun i => (y i)⁻¹) (schur_cont μ fun i => inv_ne_zero (h0 i))
      (continuousAt_pi.2 fun i => (continuous_apply i).continuousAt.inv₀ (h0 i))) fun y h h0 => ?_,
    fun c hc => by_generic h0 (f := fun y => schur μ fun i => c * y i)
      (ContinuousAt.comp (f := fun y : Fin n → ℂ => fun i => c * y i)
        (schur_cont μ fun i => mul_ne_zero hc (h0 i)) (Continuous.continuousAt (by fun_prop)))
      (continuousAt_const.mul (schur_cont _ h0)) fun y h h0 => ?_⟩
  · obtain ⟨a, b⟩ := schur_alt h h0
    obtain ⟨-, b'⟩ := schur_alt (y := fun i => (y i)⁻¹) (inv_injective.comp h) fun i => inv_ne_zero (h0 i)
    have key : ∀ ν : Fin n → ℤ, alt (fun i => -ν i.rev + (n - 1 - i)) y =
        (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : ℂ) * ((∏ k, y k ^ ((n : ℤ) - 1)) *
          alt (fun i => ν i + (n - 1 - i)) fun k => (y k)⁻¹) := fun ν => by
      rw [← alt_inv _ _ h0, ← alt_rev]
      congr 1; funext i
      have := i.2
      rw [Fin.val_rev]; omega
    have k0 := key fun _ => 0
    simp only [neg_zero, zero_add] at k0
    refine mul_right_cancel₀ a ?_
    rw [b _ fun i j hij => neg_le_neg (hμ (Fin.rev_le_rev.2 hij)), key, k0, ← b' μ hμ]; ring
  · obtain ⟨a, b⟩ := schur_alt h h0
    obtain ⟨a', b'⟩ := schur_alt (y := fun i => c * y i) ((mul_right_injective₀ hc).comp h)
      fun i => mul_ne_zero hc (h0 i)
    refine mul_right_cancel₀ a' ?_
    have sz : ∀ f : Fin n → ℤ, ∏ i, c ^ f i = c ^ ∑ i, f i := fun f => by
      induction (univ : Finset (Fin n)) using Finset.induction with
      | empty => simp
      | insert a s h ih => rw [prod_insert h, sum_insert h, ih, zpow_add₀ hc]
    rw [b' μ hμ, alt_mul, alt_mul, ← b μ hμ, sz, sz, sum_add_distrib, zpow_add₀ hc]
    simp only [Pi.mul_apply]; ring
theorem zpow_telescoping_sum {x z : ℂ} (hx : x ≠ 0) (hz : z ≠ 0) (a b i : ℤ) (h : a ≤ b) :
    x ^ (b + (i + 1)) = (x - z) * ∑ t ∈ Icc a b, z ^ (b - t) * x ^ (t + i) +
      z ^ (b + 1 - a) * x ^ (a + i) := by
  induction b, h using Int.leInduction with
  | base =>
    simp only [Icc_self, sum_singleton, sub_self, zpow_zero, add_sub_cancel_left, zpow_one, ← add_assoc,
      zpow_add_one₀ hx]; ring
  | succ b h ih =>
    rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), sum_insert (by simp)]
    have e : ∑ t ∈ Icc a b, z ^ (b + 1 - t) * x ^ (t + i) = z * ∑ t ∈ Icc a b, z ^ (b - t) * x ^ (t + i) := by
      rw [mul_sum]; refine sum_congr rfl fun t _ => ?_
      rw [show b + 1 - t = b - t + 1 by ring, zpow_add_one₀ hz]; ring
    rw [e, show b + 1 + 1 - a = b + 1 - a + 1 by ring, zpow_add_one₀ hz, sub_self, zpow_zero,
      show b + 1 + (i + 1) = b + (i + 1) + 1 by ring, zpow_add_one₀ hx, show b + 1 + i = b + (i + 1) by ring]
    linear_combination z * ih
theorem alt_branch {N : ℕ} {m : Fin (N + 1) → ℤ} (hm : Monotone m) {y : Fin (N + 1) → ℂ} (h0 : ∀ i, y i ≠ 0) :
    alt (fun i => m i + i) y = y 0 ^ m 0 * (∏ k : Fin N, (y k.succ - y 0)) *
      ∑ ν ∈ Fintype.piFinset (fun i : Fin N => Icc (m i.castSucc) (m i.succ)),
        (∏ i : Fin N, y 0 ^ (m i.succ - ν i)) * alt (fun i => ν i + i) fun k => y k.succ := by
  let B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := Matrix.of (Fin.cons (fun k => y k ^ m 0) fun i k =>
    (y k - y 0) * ∑ t ∈ Icc (m i.castSucc) (m i.succ), y 0 ^ (m i.succ - t) * y k ^ (t + i))
  rw [alt, det_eq_of_forall_row_eq_smul_add_pred (B := B) (fun i => y 0 ^ (m i.succ + 1 - m i.castSucc))
    (fun j => by simp [B]) fun i j => by
      simpa [B] using zpow_telescoping_sum (h0 j) (h0 0) _ _ i (hm (Fin.castSucc_lt_succ (i := i)).le),
    det_succ_column_zero, Fin.sum_univ_succ, sum_eq_zero fun i _ => by simp [B], add_zero, mul_assoc, mul_assoc]
  have : B.submatrix (Fin.succAbove 0) Fin.succ = Matrix.of fun i k => (y k.succ - y 0) *
      (Matrix.of fun (i : Fin N) (k : Fin N) => ∑ t ∈ Icc (m i.castSucc) (m i.succ),
        y 0 ^ (m i.succ - t) * y k.succ ^ (t + i)) i k := by ext i k; simp [B]
  rw [this, det_mul_row]
  have e := (detRowAlternating (n := Fin N) (R := ℂ)).toMultilinearMap.map_sum_finset
    (fun (i : Fin N) (t : ℤ) => y 0 ^ (m i.succ - t) • fun k : Fin N => y k.succ ^ (t + i))
    (fun i => Icc (m i.castSucc) (m i.succ))
  simp only [MultilinearMap.map_smul_univ, smul_eq_mul] at e
  simp only [B, Fin.val_zero, pow_zero, one_mul, of_apply, Fin.cons_zero]
  congr 2
  refine Eq.trans ?_ e
  change _ = det _
  congr 1; ext i k; simp
def NN {n : ℕ} (m : Fin n → ℤ) : ℝ := ∏ i, ∏ j ∈ Ioi i, (1 + (m j : ℝ) - m i)
theorem alt_bd (N : ℕ) : ∀ (m : Fin N → ℤ) (y : Fin N → ℂ), Monotone m → (∀ i, y i ≠ 0) →
    (Monotone fun i => ‖y i‖) → ‖alt (fun i => m i + i) y‖ ≤ ‖alt (fun i => i) y‖ * (NN m * ∏ i, ‖y i‖ ^ m i) := by
  induction N with
  | zero => intro m y _ _ _; simp [alt, NN]
  | succ N ih =>
    intro m y hm h0 hy
    have z := alt_branch (m := fun _ => 0) monotone_const h0
    simp only [Icc_self, Fintype.piFinset_singleton, sum_singleton, zero_add, sub_self, zpow_zero,
      prod_const_one, one_mul] at z
    have p : ∀ i, 0 < ‖y i‖ := fun i => norm_pos_iff.2 (h0 i)
    let R : ℝ := ∏ i : Fin N, ∏ j ∈ Ioi i, (1 + (m j.succ : ℝ) - m i.castSucc)
    have mm : ∀ {i j}, i ≤ j → (m i : ℝ) ≤ m j := fun h => by exact_mod_cast hm h
    have bd : ∀ ν ∈ Fintype.piFinset (fun i : Fin N => Icc (m i.castSucc) (m i.succ)),
        ‖(∏ i : Fin N, y 0 ^ (m i.succ - ν i)) * alt (fun i => ν i + i) fun k => y k.succ‖ ≤
          ‖alt (fun i : Fin N => i) fun k => y k.succ‖ * (R * ∏ i : Fin N, ‖y i.succ‖ ^ m i.succ) := by
      intro ν hν
      have hν : ∀ i, m i.castSucc ≤ ν i ∧ ν i ≤ m i.succ := fun i => mem_Icc.1 (Fintype.mem_piFinset.1 hν i)
      have mν : Monotone ν := monotone_iff_forall_lt.2 fun i j h =>
        (hν i).2.trans ((hm (Fin.succ_le_castSucc_iff.2 h)).trans (hν j).1)
      have h1 := ih ν (fun k => y k.succ) mν (fun i => h0 _) fun i j h => hy (Fin.succ_le_succ_iff.2 h)
      have n0 : ∀ i j, j ∈ Ioi i → 0 ≤ 1 + (ν j : ℝ) - ν i := fun i j h => by
        have : (ν i : ℝ) ≤ ν j := by exact_mod_cast mν (mem_Ioi.1 h).le
        linarith
      have h2 : NN ν ≤ R := prod_le_prod₀ (fun i _ => prod_nonneg (n0 i)) fun i _ =>
        prod_le_prod₀ (n0 i) fun j _ => by
          have a : (m i.castSucc : ℝ) ≤ ν i := by exact_mod_cast (hν i).1
          have b : (ν j : ℝ) ≤ m j.succ := by exact_mod_cast (hν j).2
          linarith
      have h3 : (∏ i : Fin N, ‖y 0‖ ^ (m i.succ - ν i)) * ∏ i : Fin N, ‖y i.succ‖ ^ ν i ≤
          ∏ i : Fin N, ‖y i.succ‖ ^ m i.succ := by
        rw [← prod_mul_distrib]
        refine prod_le_prod₀ (fun i _ => (mul_pos (zpow_pos (p _) _) (zpow_pos (p _) _)).le) fun i _ => ?_
        calc _ ≤ ‖y i.succ‖ ^ (m i.succ - ν i) * ‖y i.succ‖ ^ ν i :=
            mul_le_mul_of_nonneg_right (zpow_le_zpow_left₀ (sub_nonneg.2 (hν i).2) (p 0).le
              (hy (Fin.zero_le _))) (zpow_pos (p _) _).le
          _ = _ := by rw [← zpow_add₀ (p _).ne', sub_add_cancel]
      have nn : 0 ≤ NN ν := prod_nonneg fun i _ => prod_nonneg (n0 i)
      have q1 : 0 ≤ ∏ i : Fin N, ‖y 0‖ ^ (m i.succ - ν i) := prod_nonneg fun i _ => (zpow_pos (p _) _).le
      have q2 : 0 ≤ ∏ i : Fin N, ‖y i.succ‖ ^ ν i := prod_nonneg fun i _ => (zpow_pos (p _) _).le
      rw [norm_mul, norm_prod]
      simp only [norm_zpow]
      calc _ ≤ (∏ i : Fin N, ‖y 0‖ ^ (m i.succ - ν i)) * (‖alt (fun i : Fin N => i) fun k => y k.succ‖ *
            (NN ν * ∏ i : Fin N, ‖y i.succ‖ ^ ν i)) := mul_le_mul_of_nonneg_left h1 q1
        _ = ‖alt (fun i : Fin N => i) fun k => y k.succ‖ * (NN ν * ((∏ i : Fin N, ‖y 0‖ ^ (m i.succ - ν i)) *
            ∏ i : Fin N, ‖y i.succ‖ ^ ν i)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul h2 h3 (mul_nonneg q1 q2) (nn.trans h2)) (norm_nonneg _)
    have cn : NN m = (Fintype.piFinset fun i : Fin N => Icc (m i.castSucc) (m i.succ)).card * R := by
      rw [Fintype.card_piFinset, NN, Fin.prod_univ_castSucc, show Ioi (Fin.last N) = ∅ from Ioi_top, prod_empty, mul_one,
        Nat.cast_prod, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      have e : Ioi i.castSucc = (Ici i).map (Fin.succEmb N) := by
        ext j
        refine Fin.cases ?_ (fun j => ?_) j
        · simp
        · simp [Fin.castSucc_lt_succ_iff]
      rw [e, prod_map, ← Ioi_insert, prod_insert (by simp), Int.card_Icc]
      congr 1
      have := hm (Fin.castSucc_lt_succ (i := i)).le
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]; simp; ring
    have s := (norm_sum_le _ _).trans (sum_le_card_nsmul _ _ _ bd)
    rw [alt_branch hm h0, z, cn, norm_mul, norm_mul, norm_mul, norm_zpow, Fin.prod_univ_succ (f := fun i => ‖y i‖ ^ m i)]
    refine (mul_le_mul_of_nonneg_left s (by positivity)).trans (le_of_eq ?_)
    rw [nsmul_eq_mul]; ring
theorem inSchurBd (n : ℕ) : InSchurBd n := by
  intro μ y hμ h0
  have gen : ∀ y : Fin n → ℂ, Function.Injective y → (∀ i, y i ≠ 0) → ∃ π : Equiv.Perm (Fin n), ‖schur μ y‖ ≤
      (∏ i, ∏ j ∈ Ioi i, (1 + (μ i : ℝ) - μ j)) * ∏ i, ‖y (π i)‖ ^ μ i := fun y h h0 => by
    obtain ⟨a, b⟩ := schur_alt h h0
    let σ := Tuple.sort fun i => ‖y i‖
    have k := alt_bd n (fun i => μ i.rev) (fun i => y (σ i)) (fun i j hij => hμ (Fin.rev_le_rev.2 hij))
      (fun i => h0 _) (Tuple.monotone_sort fun i => ‖y i‖)
    have sg : ∀ π : Equiv.Perm (Fin n), ‖((Equiv.Perm.sign π : ℤ) : ℂ)‖ = 1 := fun π => by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with e | e <;> simp [e]
    have r : ∀ ν : Fin n → ℤ, ‖alt (fun i => ν i + (n - 1 - i)) y‖ =
        ‖alt (fun i => ν i.rev + i) fun i => y (σ i)‖ := fun ν => by
      have := alt_rev (fun i => ν i.rev + i) y
      rw [alt_perm, norm_mul, sg, one_mul, ← one_mul ‖alt (fun i => ν i.rev + i) y‖, ← sg Fin.revPerm,
        ← norm_mul, ← this]
      congr 2; funext i
      have := i.2
      rw [Fin.rev_rev, Fin.val_rev]; omega
    have r0 := r fun _ => 0
    simp only [zero_add] at r0
    rw [← r, ← r0, ← b μ hμ, norm_mul, mul_comm] at k
    refine ⟨Fin.revPerm.trans σ, (le_of_mul_le_mul_left k (norm_pos_iff.2 a)).trans (le_of_eq ?_)⟩
    congr 1
    · simp only [NN, ← filter_lt_eq_Ioi, prod_filter]
      rw [Finset.prod_comm, ← Equiv.prod_comp Fin.revPerm]
      refine prod_congr rfl fun i _ => ?_
      rw [← Equiv.prod_comp Fin.revPerm]
      simp
    · rw [← Equiv.prod_comp Fin.revPerm]; simp
  by_contra! H
  obtain ⟨u, a, b⟩ := generic h0
  have ev : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ π : Equiv.Perm (Fin n),
      (∏ i, ∏ j ∈ Ioi i, (1 + (μ i : ℝ) - μ j)) * ∏ i, ‖u t (π i)‖ ^ μ i < ‖schur μ (u t)‖ :=
    eventually_all.2 fun π => Tendsto.eventually_lt (tendsto_const_nhds.mul (tendsto_finsetProd _ fun i _ =>
      (tendsto_pi_nhds.1 a (π i)).norm.zpow₀ _ (Or.inl (norm_ne_zero_iff.2 (h0 _)))))
      ((schur_cont μ h0).tendsto.comp a).norm (H π)
  obtain ⟨t, h1, h2⟩ := (ev.and b).exists
  obtain ⟨π, h⟩ := gen _ h2.1 h2.2
  exact absurd h (not_le.2 (h1 π))
end WhittakerFunctionals
