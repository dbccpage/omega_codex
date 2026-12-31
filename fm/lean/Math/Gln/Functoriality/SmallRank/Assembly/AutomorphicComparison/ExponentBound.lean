import Gln.Functoriality.SmallRank.Assembly.AutomorphicComparison.LocalStatement
open Finset
namespace AutomorphicComparison
open SymmetricPowerDeduction
theorem abel_le {n : ℕ} (d H : Fin (n + 1) → ℝ) (hH : InPositiveChamber H) (hd : ∀ i, ∑ j ∈ Iic i, d j ≤ 0) :
    ∑ i, d i * H i ≤ 0 := by
  have key : ∀ i, ∑ j ∈ Iic i, d j * H j ≤ (∑ j ∈ Iic i, d j) * H i := by
    intro i
    induction i using Fin.induction with
    | zero =>
      have : (Iic 0 : Finset (Fin (n + 1))) = {0} := by ext j; simp
      simp [this]
    | succ i ih =>
      have e : Iic i.succ = insert i.succ (Iic i.castSucc) := by
        ext j; simp only [mem_Iic, mem_insert, Fin.le_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]; omega
      have h : i.succ ∉ Iic i.castSucc := by simp [Fin.lt_def]
      rw [e, sum_insert h, sum_insert h]
      have := mul_le_mul_of_nonpos_left (hH.1 (Fin.castSucc_lt_succ (i := i)).le) (hd i.castSucc)
      nlinarith
  have e : (Iic (Fin.last n) : Finset (Fin (n + 1))) = univ := by ext j; simp [Fin.le_last]
  have := key (Fin.last n)
  rw [e] at this
  exact this.trans (mul_nonpos_of_nonpos_of_nonneg (e ▸ hd _) (hH.2 _))

theorem sum_rho (n : ℕ) : ∑ i : Fin n, ((n : ℝ) - i) = n * (n + 1) / 2 := by
  have : ∀ m : ℕ, ∑ i ∈ range m, (i : ℝ) = m * (m - 1) / 2 := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; push_cast; ring
  rw [Fin.sum_univ_eq_sum_range (fun i => (n : ℝ) - i), sum_sub_distrib, this]; simp; ring

theorem part_le {n L : ℕ} {lam : Fin n → ℕ} (h : Spread L lam) (p : Equiv.Perm (Fin n)) (e : Fin n → ℤˣ)
    (i : Fin n) (h0 : ∑ j ∈ Iic i, ((e j : ℤ) : ℝ) * lam (p j) < 0) :
    ∑ j ∈ Iic i, ((e j : ℤ) : ℝ) * lam (p j) ≤ -L := by
  let ε : Fin n → ℤ := fun k => if p.symm k ≤ i then e (p.symm k) else 0
  have e1 : ∑ k, ε k * lam k = ∑ j ∈ Iic i, (e j : ℤ) * lam (p j) := by
    rw [← Equiv.sum_comp p, ← sum_subset (subset_univ (Iic i))]
    · exact sum_congr rfl fun j hj => by simp [ε, mem_Iic.1 hj]
    · intro j _ hj; simp [ε, mt mem_Iic.2 hj]
  have := h.2.2 ε (fun k => by
    simp only [ε]; split_ifs
    · rcases Int.units_eq_one_or (e (p.symm k)) with h | h <;> simp [h]
    · simp) (fun h => by simpa [ε] using congrFun h (p i))
  rw [e1] at this
  have h2 : (L : ℝ) ≤ |∑ j ∈ Iic i, ((e j : ℤ) : ℝ) * lam (p j)| := by exact_mod_cast this
  rw [abs_of_neg h0] at h2; linarith

theorem norm_le_rho {n : ℕ} {H : Fin n → ℝ} (hH : InPositiveChamber H) : ‖H‖ ≤ weylVectorEval H := by
  have h1 : ∀ i : Fin n, H i ≤ ((n : ℝ) - i) * H i := fun i => by
    have : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.2
    nlinarith [hH.2 i]
  have h0 : ∀ i : Fin n, 0 ≤ ((n : ℝ) - i) * H i := fun i => (hH.2 i).trans (h1 i)
  refine (pi_norm_le_iff_of_nonneg (sum_nonneg fun i _ => h0 i)).2 fun i => ?_
  rw [Real.norm_of_nonneg (hH.2 i)]
  exact (h1 i).trans (single_le_sum (fun i _ => h0 i) (mem_univ i))

theorem lem13b : DiscreteSeriesCoefficientBound := by
  intro n L lam σ κ hn hK hX ⟨c, hc, hl⟩ hS ⟨N, hN, hB⟩ h0 hκ u u' hu hu'
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set κ₁ : ℝ := 2 * L / (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1)) with hκ₁
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) := by positivity
  have k0 : 0 ≤ κ₁ := by positivity
  have eη : ∀ H : Fin (n + 1) → ℝ, ∑ i : Fin (n + 1), -κ₁ * (((n + 1 : ℕ) : ℝ) - i) * H i = -κ₁ * weylVectorEval H :=
    fun H => by simp only [weylVectorEval, mul_sum, mul_assoc]
  obtain ⟨C, q, hC⟩ := hB (fun i => -κ₁ * (((n + 1 : ℕ) : ℝ) - i)) (fun ν hν H hH => by
    obtain ⟨⟨p, e, rfl⟩, hneg⟩ := hN ν hν
    have := abel_le (fun i => ((e i : ℤ) : ℝ) * lam (p i) + κ₁ * (((n + 1 : ℕ) : ℝ) - i)) H hH fun i => by
      rw [sum_add_distrib, ← mul_sum]
      have a := part_le hS p e i (hneg i)
      have b : ∑ j ∈ Iic i, (((n + 1 : ℕ) : ℝ) - (j : ℕ)) ≤ ∑ j : Fin (n + 1), (((n + 1 : ℕ) : ℝ) - j) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => by
          have : ((j : ℕ) : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast j.2.le
          linarith
      rw [sum_rho] at b
      have c : κ₁ * (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) / 2) = L := by
        rw [hκ₁]; field_simp
      nlinarith [mul_le_mul_of_nonneg_left b k0]
    simp only [add_mul, sum_add_distrib] at this
    simp only [neg_mul, sum_neg_distrib]; linarith) u u' hu hu'
  set δ := κ₁ - κ with hδ
  have δ0 : 0 < δ := by linarith
  refine ⟨|C| * (q.factorial / δ ^ q * Real.exp δ) / c ^ (1 + κ), fun g => ?_⟩
  obtain ⟨k, hk, k', hk', H, h1, h2, rfl⟩ := hK.1 g
  have hH : InPositiveChamber H := ⟨h1, h2⟩
  rw [hX.2.2.2.2.1 k hk k' hk']
  refine (hC H hH k hk k' hk').trans ?_
  rw [eη]
  have a1 : (1 + ‖H‖) ^ q ≤ q.factorial / δ ^ q * Real.exp δ * Real.exp (δ * weylVectorEval H) := by
    have := Real.pow_div_factorial_le_exp (δ * (1 + ‖H‖)) (by positivity) q
    rw [div_le_iff₀ (by positivity), mul_pow] at this
    have b : Real.exp (δ * (1 + ‖H‖)) ≤ Real.exp δ * Real.exp (δ * weylVectorEval H) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith [norm_le_rho hH])
    rw [mul_assoc, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α := ℝ) q.factorial)]
  have a2 : c ^ (1 + κ) * Real.exp (-weylVectorEval H * (1 + κ)) ≤ SymplecticTransfer.HarishChandraXi (SymplecticTransfer.dgR H) ^ (1 + κ) := by
    rw [Real.exp_mul, ← Real.mul_rpow hc.le (Real.exp_pos _).le]
    exact Real.rpow_le_rpow (by positivity) (hl H hH) (by linarith)
  have c0 : 0 < c ^ (1 + κ) := Real.rpow_pos_of_pos hc _
  calc _ ≤ |C| * Real.exp (-κ₁ * weylVectorEval H - weylVectorEval H) *
        (q.factorial / δ ^ q * Real.exp δ * Real.exp (δ * weylVectorEval H)) := by
        gcongr; exact le_abs_self C
    _ = |C| * (q.factorial / δ ^ q * Real.exp δ) / c ^ (1 + κ) *
        (c ^ (1 + κ) * Real.exp (-weylVectorEval H * (1 + κ))) := by
        have : Real.exp (-weylVectorEval H * (1 + κ)) = Real.exp (-κ₁ * weylVectorEval H - weylVectorEval H) * Real.exp (δ * weylVectorEval H) := by
          rw [← Real.exp_add, hδ]; ring_nf
        rw [this]; field_simp
    _ ≤ _ := by gcongr
end AutomorphicComparison
