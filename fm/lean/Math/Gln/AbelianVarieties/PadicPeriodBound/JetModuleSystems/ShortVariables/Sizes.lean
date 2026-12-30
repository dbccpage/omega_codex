import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ShortVariables.Mean

open Filter Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)
namespace Sh
theorem nums (K : ℝ) (c : ℕ) {ε : ℝ} (h : 0 < ε) : ∀ᶠ Q : ℕ in atTop, ∀ t, t = Real.log Q → ∃ n : ℕ, K ≤ Real.log t ∧ Real.log t ^ (c + 1) ≤ n ∧
    n ≤ Real.log t ^ (c + 2) ∧ Real.log t ≤ n ∧ (n : ℝ) ^ 20 ≤ t ∧ ∀ k ≤ n ^ 13, t ^ k ≤ (Q : ℝ) ^ (ε / 2) := by
  have a := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have b := Real.tendsto_log_atTop.comp a
  filter_upwards [a.eventually_gt_atTop 0, b.eventually_ge_atTop K, b.eventually_ge_atTop 2, eventually_gt_atTop 0,
    ((Real.tendsto_exp_div_pow_atTop ((c + 2) * 20)).comp b).eventually_ge_atTop (1 + 2 / ε)] with Q t0 l₁ l₂ Q0 l₃ t e
  simp only [Function.comp, ← e] at t0 l₁ l₂ l₃
  rw [Real.exp_log t0, le_div_iff₀ (by positivity), pow_mul] at l₃
  have c₁ := Nat.le_ceil (Real.log t ^ (c + 1))
  have c₀ : Real.log t ≤ Real.log t ^ (c + 1) := le_self_pow₀ (show 1 ≤ Real.log t by linarith) c.succ_ne_zero
  have c₂ : (⌈Real.log t ^ (c + 1)⌉₊ : ℝ) ≤ Real.log t ^ (c + 2) := (Nat.ceil_lt_add_one (by positivity)).le.trans (by rw [pow_succ _ (c + 1)]; linarith [mul_le_mul_of_nonneg_left l₂ (zero_le_two.trans (l₂.trans c₀))])
  generalize ⌈Real.log t ^ (c + 1)⌉₊ = n at *
  have c₃ := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ n.cast_nonneg c₂ 20) (by positivity)).trans l₃
  have : 0 ≤ 2 / ε * (n : ℝ) ^ 20 := by positivity
  refine ⟨n, l₁, c₁, c₂, c₀.trans c₁, by linarith, fun k l => ?_⟩
  rw [Real.rpow_def_of_pos (by positivity), ← e, ← Real.exp_log (pow_pos t0 k), Real.log_pow, Real.exp_le_exp, ← div_le_iff₀ (by positivity)]
  have n1 : (1 : ℝ) ≤ n := by linarith
  calc _ = 2 / ε * (k * Real.log t) := by field_simp
    _ ≤ 2 / ε * (n ^ 13 * n ^ 7) := by gcongr; exacts [by exact_mod_cast l, (c₀.trans c₁).trans (le_self_pow₀ n1 (by norm_num))]
    _ ≤ _ := by rw [← pow_add]; linarith [pow_pos (zero_lt_one.trans_le n1) 20]
theorem seq {P : Finset Name → Prop} (h : ∀ I', ∃ U, Disjoint U I' ∧ P U) (I₀ : Finset Name) :
    ∃ I : ℕ → Finset Name, I 0 = I₀ ∧ (Pairwise fun i k => Disjoint (I i) (I k)) ∧ ∀ i, P (I (i + 1)) := by
  choose F d p using h
  let S : ℕ → Finset Name := fun n => n.rec I₀ fun _ s => s ∪ F s
  let I : ℕ → Finset Name := fun n => match n with | 0 => I₀ | n + 1 => F (S n)
  have m : Monotone S := monotone_nat_of_le_succ fun _ => Finset.subset_union_left
  have s : ∀ i, I i ⊆ S i := by rintro (_ | i); exacts [subset_rfl, Finset.subset_union_right]
  have k : ∀ i k, i < k → Disjoint (I i) (I k) := by
    rintro i (_ | k) l
    · omega
    · exact ((d _).mono_right ((s i).trans (m (Nat.le_of_lt_succ l)))).symm
  exact ⟨I, rfl, fun a b n => n.lt_or_gt.elim (k a b) fun l => (k b a l).symm, fun _ => p _⟩
theorem cf {β β' l : ℕ} (h : 2 ≤ β) (h' : 2 ≤ β') {I₀ : Finset Name} (m : nm β l ∈ I₀) {Φ Ψ : ℕ → Finset Name → Prop}
    (a : ∀ l' I', ∃ U, Disjoint U I' ∧ Φ l' (insert (nm β' l') U)) (b : ∀ l' I', ∃ U, Disjoint U I' ∧ Ψ l' (insert (nm β' l') U)) :
    ∃ f : CompanionConfiguration β β', f.l = l ∧ f.I 0 = I₀ ∧ ∀ i, (∃ U ⊆ f.I (i + 1), Φ (f.B i).lY U) ∧ ∃ U ⊆ f.I (i + 1), Ψ (f.B i).lY U := by
  obtain ⟨I, rfl, d, p⟩ := seq (P := fun V => ∃ l', nm β' l' ∈ V ∧ (∃ U ⊆ V, Φ l' U) ∧ ∃ U ⊆ V, Ψ l' U) (fun I' => by
    obtain ⟨l', n⟩ := exists_name_notMem β' I'
    obtain ⟨U, u, v⟩ := a l' I'
    obtain ⟨U', u', v'⟩ := b l' I'
    exact ⟨insert (nm β' l') (U ∪ U'), Finset.disjoint_insert_left.2 ⟨n, Finset.disjoint_union_left.2 ⟨u, u'⟩⟩, l', Finset.mem_insert_self _ _,
      ⟨_, Finset.insert_subset_insert _ Finset.subset_union_left, v⟩, _, Finset.insert_subset_insert _ Finset.subset_union_right, v'⟩) I₀
  choose y y1 y2 using p
  choose B b1 b2 using fun i => exists_box h h' (lX := l) (lY := y i) fun e => Finset.disjoint_left.1 (d i.succ_ne_zero) (y1 i) (e ▸ m)
  exact ⟨⟨l, B, b1, I, d, m, fun i => b2 i ▸ y1 i⟩, rfl, rfl, fun i => by simpa only [b2] using y2 i⟩
variable {𝒬 : Finset Nat.Primes} {k : Type} [Fintype k] [Nonempty k] {f : Nat.Primes → k → ℝ} {c : ℝ} (n : (0 : ℝ) < 𝒬.card)
include n
theorem ex_all (h : ∀ a, ∑ q ∈ 𝒬, f q a ≤ c * 𝒬.card) : MeanOverPrimesAndTests 𝒬 f ≤ c := by
  have k0 : (0 : ℝ) < card k := Nat.cast_pos.2 card_pos
  rw [MeanOverPrimesAndTests, Finset.sum_comm, div_le_iff₀ (by positivity)]
  exact (Finset.sum_le_sum fun a _ => h a).trans_eq (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring)
theorem ex_one (k2 : card k ≤ 2) (c0 : 0 ≤ c) (h : MeanOverPrimesAndTests 𝒬 (fun q a => f q a ^ 2) ≤ c) (a) : ∑ q ∈ 𝒬, f q a ^ 2 ≤ 2 * c * 𝒬.card := by
  have k0 : (0 : ℝ) < card k := Nat.cast_pos.2 card_pos
  have k2 : (card k : ℝ) ≤ 2 := by exact_mod_cast k2
  rw [MeanOverPrimesAndTests, div_le_iff₀ (by positivity)] at h
  refine (Finset.sum_le_sum fun q _ => Finset.single_le_sum (f := fun a => f q a ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)).trans (h.trans ?_)
  nlinarith [mul_nonneg c0 n.le]
omit n in
theorem sum_c (c : ℝ) : ∑ _q ∈ 𝒬, c = c * 𝒬.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
omit n in
theorem sizes {Q p κ β j w : ℕ} (κ0 : 0 < κ) (p0 : 0 < p) (h₁ : 2 * κ ≤ Q) (h₂ : p ≤ Q) (h : Q ^ (2 * w + 2 * (j + 1) + 4) ≤ β) : ∃ b, 2 ≤ b ∧
    κ * (p ^ (j + 1) * b) ≤ β ∧ β ≤ 2 * κ * (p ^ (j + 1) * b) ∧ β ≤ Q ^ 2 * (p ^ j * b) ∧ Q ^ (2 * w + 2 * j + 4) ≤ p ^ j * b := by
  have M0 : 0 < κ * p ^ (j + 1) := by positivity
  have a : 2 ≤ β / (κ * p ^ (j + 1)) := (Nat.le_div_iff_mul_le M0).2 (le_trans (by
    calc _ = 2 * κ * p ^ (j + 1) := by ring
      _ ≤ Q * Q ^ (j + 1) := by gcongr
      _ ≤ _ := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) (by omega)) h)
  have b := Nat.mul_div_le β (κ * p ^ (j + 1))
  have c := Nat.lt_mul_div_succ β M0
  generalize β / (κ * p ^ (j + 1)) = x at *
  have d : β ≤ 2 * κ * (p ^ (j + 1) * x) := by nlinarith
  have e : β ≤ Q ^ 2 * (p ^ j * x) := d.trans (by
    calc _ = 2 * κ * p * (p ^ j * x) := by ring
      _ ≤ _ := by rw [sq]; gcongr)
  exact ⟨x, a, mul_assoc κ _ x ▸ b, d, e, Nat.le_of_mul_le_mul_left (le_trans (le_of_eq (by ring)) (h.trans e)) (Nat.pow_pos (by omega))⟩
end Sh
end JetModuleSystems.U
