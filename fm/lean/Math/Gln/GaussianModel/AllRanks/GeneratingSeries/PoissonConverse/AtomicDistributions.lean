import Gln.GaussianModel.AllRanks.GeneratingSeries.PoissonConverse.Lemmas

noncomputable section

namespace Grand.Series.Converse

open Filter Topology Finset

variable {ι B : Type} {b C e : ℕ} {M : ℕ → ℕ} {R N : ℝ} {w : (ι → ℝ) → ℝ} {x : ι → ℝ}

def Den (N : ℝ) (x : ι → ℝ) : Prop := ∃ m : ι → ℤ, x = N⁻¹ • zr m

theorem Den.mono (hb : 2 ≤ b) (h : Den (b ^ e) x) {e' : ℕ} (l : e ≤ e') : Den (b ^ e') x := by
  obtain ⟨⟨m, rfl⟩, f, rfl⟩ := And.intro h (Nat.exists_eq_add_of_le l)
  exact ⟨fun i => b ^ f * m i, by ext; simp [pow_add]; field_simp⟩

theorem Den.add (hb : 2 ≤ b) (h : Den (b ^ e) x) (k : ι → ℤ) : Den (b ^ e) (x + zr k) := by
  obtain ⟨m, rfl⟩ := h
  exact ⟨fun i => m i + b ^ e * k i, by ext; simp; field_simp⟩

theorem pow_smul_intVector (m : ι → ℤ) : (b ^ e : ℝ) • zr m = zr fun i => b ^ e * m i := by ext; simp

theorem exists_level (hb : 2 ≤ b) (h : 1 ≤ N) : ∃ e : ℕ, N ≤ b ^ e ∧ (b : ℝ) ^ e ≤ b * N :=
  let ⟨e, l, u⟩ := exists_nat_pow_near h (Nat.one_lt_cast.2 hb)
  ⟨e + 1, u.le, by rw [pow_succ']; gcongr⟩

theorem tendsto_level (hb : 2 ≤ b) : Tendsto (fun e : ℕ => (b : ℝ) ^ e) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 hb)

variable [Fintype ι] [NormedAddCommGroup B]

theorem exists_den (p : 0 < N) (x : ι → ℝ) : ∃ t, Den N t ∧ N * ‖x - t‖ ≤ 1 := by
  refine ⟨_, ⟨fun i => ⌊N * x i⌋, rfl⟩, ?_⟩
  rw [← norm_smul_of_nonneg p.le, smul_sub, smul_inv_smul₀ p.ne', pi_norm_le_iff_of_nonneg zero_le_one]
  exact fun i => by simpa [Int.abs_fract] using (Int.fract_lt_one (N * x i)).le

structure Weight (R : ℝ) (w : (ι → ℝ) → ℝ) : Prop where
  scale : 1 ≤ R
  one_le : ∀ x, 1 ≤ w x
  norm_le : ∀ x, 2 * ‖x‖ ≤ R * w x
  slow : ∀ {x y}, R * ‖x - y‖ ≤ 1 → w x ≤ 2 * w y

theorem Weight.pos (h : Weight R w) (x) : 0 < w x := one_pos.trans_le (h.one_le x)
theorem Weight.scale_pos (h : Weight R w) : 0 < R := one_pos.trans_le h.scale

theorem Weight.mono (h : Weight R w) (l : R ≤ N) : Weight N w :=
  ⟨h.scale.trans l, h.one_le, fun x => (h.norm_le x).trans (mul_le_mul_of_nonneg_right l (h.pos x).le), fun c => h.slow (le_trans (by gcongr) c)⟩

theorem Weight.far (h : Weight R w) (l : 2 * ‖x‖ ≤ N) {m : ι → ℤ} (n : m ≠ 0) : N ≤ R * w (x + N • zr m) := by
  obtain ⟨i, n⟩ := Function.ne_iff.1 n
  have p : 0 ≤ N := le_trans (by positivity) l
  have o : 1 ≤ ‖zr m‖ := le_trans (by rw [zr_apply_eq_intCast, Real.norm_eq_abs]; exact_mod_cast Int.one_le_abs n) (norm_le_pi_norm _ i)
  have := norm_sub_le (x + N • zr m) x
  rw [add_sub_cancel_left, norm_smul_of_nonneg p] at this
  nlinarith [h.norm_le (x + N • zr m)]

theorem Weight.pow_le (h : Weight R w) {K : ℕ} {v : B} {A : ℝ} (l : w x ^ K * ‖v‖ ≤ A) : (1 + ‖x‖) ^ K * ‖v‖ ≤ (2 * R) ^ K * A := by
  have := h.scale_pos
  calc _ ≤ (2 * R * w x) ^ K * ‖v‖ := by gcongr; nlinarith [h.norm_le x, h.one_le x, h.scale, norm_nonneg x]
    _ ≤ _ := by rw [mul_pow, mul_assoc]; gcongr

def Small (M : ℕ → ℕ) (C : ℕ) (w : (ι → ℝ) → ℝ) (N : ℝ) (x : ι → ℝ) (v : B) : Prop :=
  ∀ K ρ, 1 ≤ ρ → (∀ m, ρ ≤ w (x + N • zr m)) → ρ ^ K * ‖v‖ ≤ M K * N ^ C

def limit (A : ℕ → (ι → ℝ) → B) (x : ι → ℝ) : B := limUnder atTop (A · x)

variable [DecidableEq ι] [CompleteSpace B]

variable (ι B) in
theorem periodisations_converge_rapidly (hb : 2 ≤ b) (C : ℕ) (M : ℕ → ℕ) : ∃ M' : ℕ → ℕ, ∀ (R w x) (A : ℕ → (ι → ℝ) → B), Weight R w →
    (∀ e : ℕ, R ≤ b ^ e → A e x = ∑ c : ι → Fin b, A (e + 1) (x + (b ^ e : ℝ) • zr fun i => c i)) →
    (∀ (e : ℕ) k, R ≤ b ^ e → Small M C w (b ^ e) (x + zr k) (A e (x + zr k))) → ∀ K,
    (∀ e : ℕ, R ^ 2 ≤ b ^ e → 2 * ‖x‖ ≤ b ^ e → (b ^ e : ℝ) ^ (K + 1) * ‖A e x - limit A x‖ ≤ M' K) ∧ w x ^ K * ‖limit A x‖ ≤ M' K * (R ^ 2) ^ C := by
  have : NeZero b := ⟨by omega⟩
  have b2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have up {e e' : ℕ} (l : e ≤ e') : (b : ℝ) ^ e ≤ b ^ e' := pow_le_pow_right₀ (by linarith) l
  obtain ⟨m, hm⟩ : ∃ m : ℕ → ℕ, ∀ K, m K = Fintype.card (ι → Fin b) * (M (2 * (K + 1 + C)) * b ^ C) := ⟨_, fun _ => rfl⟩
  refine ⟨fun K => 2 * m K + M (K + C) * b ^ C, fun R w x A h split small K => ?_⟩
  have p := h.scale_pos
  have sq : R ≤ R ^ 2 := le_self_pow₀ h.scale two_ne_zero
  have step (e : ℕ) (r : R ^ 2 ≤ b ^ e) (l : 2 * ‖x‖ ≤ b ^ e) : (b ^ e : ℝ) ^ (K + 1) * ‖A e x - A (e + 1) x‖ ≤ m K := by
    have one (c : ι → Fin b) (n : c ≠ 0) : (b ^ e : ℝ) ^ (K + 1) * ‖A (e + 1) (x + (b ^ e : ℝ) • zr fun i => c i)‖ ≤ M (2 * (K + 1 + C)) * b ^ C := by
      have s := small (e + 1) (fun i => b ^ e * c i) (sq.trans (r.trans (up e.le_succ))) (2 * (K + 1 + C)) (b ^ e / R) ((one_le_div p).2 (sq.trans r))
      rw [← pow_smul_intVector] at s
      specialize s fun k => (div_le_iff₀' p).2 <| by
        convert h.far l (m := fun i => c i + b * k i) fun z => n (funext fun i => Fin.ext ?_) using 3
        · ext; simp; ring
        · exact Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 ⟨-k i, by linarith [show c i + b * k i = 0 from congrFun z i]⟩) (c i).2
      refine le_of_mul_le_mul_right (a := (b ^ e : ℝ) ^ C) (le_trans ?_ (s.trans_eq (by ring))) (by positivity)
      rw [mul_right_comm, ← pow_add, pow_mul _ 2]
      gcongr ?_ ^ _ * _
      rw [div_pow, le_div_iff₀ (by positivity), pow_two (_ ^ e)]
      gcongr
    have : A e x - A (e + 1) x = ∑ c ∈ univ.erase (0 : ι → Fin b), A (e + 1) (x + (b ^ e : ℝ) • zr fun i => c i) := by
      rw [sum_erase_eq_sub (mem_univ _), ← split e (sq.trans r)]; simp [← Pi.zero_def]
    rw [this]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
    rw [mul_sum, hm]
    refine (sum_le_card_nsmul _ _ _ fun c n => one c (ne_of_mem_erase n)).trans ?_
    rw [nsmul_eq_mul]
    exact_mod_cast Nat.mul_le_mul_right _ (card_le_univ _)
  have tail (e : ℕ) (r : R ^ 2 ≤ b ^ e) (l : 2 * ‖x‖ ≤ b ^ e) : (b ^ e : ℝ) ^ (K + 1) * ‖A e x - limit A x‖ ≤ 2 * m K := by
    have g (n : ℕ) : dist (A (n + e) x) (A (n + 1 + e) x) ≤ 2 * m K / (b ^ e : ℝ) ^ (K + 1) / 2 / 2 ^ n := by
      rw [dist_eq_norm, le_div_iff₀ (by positivity), le_div_iff₀ two_pos, le_div_iff₀ (by positivity), add_right_comm]
      have s := step (n + e) (r.trans (up (by omega))) (l.trans (up (by omega)))
      have t : 2 ^ n * (b ^ e : ℝ) ^ (K + 1) ≤ (b ^ (n + e) : ℝ) ^ (K + 1) := by
        rw [pow_add _ n, mul_pow]
        gcongr ?_ * _
        exact (pow_le_pow_left₀ two_pos.le b2 n).trans (le_self_pow₀ (one_le_pow₀ (by linarith)) K.succ_ne_zero)
      linarith [mul_le_mul_of_nonneg_right t (norm_nonneg (A (n + e) x - A (n + e + 1) x))]
    have c := ((cauchySeq_shift (u := (A · x)) e).1 (cauchySeq_of_le_geometric_two (f := fun n => A (n + e) x) g)).tendsto_limUnder
    have := dist_le_of_le_geometric_two_of_tendsto₀ (f := fun n => A (n + e) x) g (c.comp (tendsto_add_atTop_nat e))
    rwa [le_div_iff₀' (by positivity), zero_add, dist_eq_norm] at this
  push_cast
  refine ⟨fun e r l => le_add_of_le_of_nonneg (tail e r l) (by positivity), ?_⟩
  have q := h.pos x
  have o := h.scale.trans sq
  obtain ⟨e, l, u⟩ := exists_level hb (one_le_mul_of_one_le_of_one_le o (h.one_le x))
  have r : R ^ 2 ≤ b ^ e := (le_mul_of_one_le_right (by positivity) (h.one_le x)).trans l
  have l' : R * w x ≤ b ^ e := le_trans (by gcongr) l
  have s := small e 0 (sq.trans r) (K + C) (w x) (h.one_le x)
  rw [intVector_zero, add_zero] at s
  specialize s fun k => by
    rcases eq_or_ne k 0 with rfl | n
    · simp
    · exact le_of_mul_le_mul_left (l'.trans (h.far ((h.norm_le x).trans l') n)) p
  have a : w x ^ K * ‖A e x‖ ≤ M (K + C) * b ^ C * (R ^ 2) ^ C := le_of_mul_le_mul_right (a := w x ^ C) (by
    calc _ = w x ^ (K + C) * ‖A e x‖ := by ring
      _ ≤ M (K + C) * (b * (R ^ 2 * w x)) ^ C := s.trans (by gcongr _ * ?_ ^ _)
      _ = _ := by ring) (by positivity)
  have t : w x ^ K * ‖A e x - limit A x‖ ≤ 2 * m K * (R ^ 2) ^ C := by
    refine le_trans ?_ ((tail e r ((h.norm_le x).trans l')).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ o)))
    gcongr ?_ * _
    exact (pow_le_pow_left₀ q.le ((le_mul_of_one_le_left q.le h.scale).trans l') K).trans (pow_le_pow_right₀ (o.trans r) K.le_succ)
  linarith [mul_le_mul_of_nonneg_left (norm_le_insert (A e x) (limit A x)) (pow_pos q K).le]

structure Primal (b C : ℕ) (M : ℕ → ℕ) (R : ℝ) (w : (ι → ℝ) → ℝ) (V : ℕ → (ι → ℝ) → B) : Prop where
  base : 2 ≤ b
  weight : Weight R w
  periodic : ∀ {e : ℕ} {x} (m), Den (b ^ e) x → V e (x + (b ^ e : ℝ) • zr m) = V e x
  split : ∀ {e : ℕ} {x} (f L : ℕ), L = b ^ f → Den (b ^ e) x → V e x = ∑ c : ι → Fin L, V (e + f) (x + (b ^ e : ℝ) • zr fun i => c i)
  small : ∀ {e : ℕ} {x}, R ≤ b ^ e → Den (b ^ e) x → Small M C w (b ^ e) x (V e x)

variable {V : ℕ → (ι → ℝ) → B}

variable (ι B) in
theorem atoms_le (hb : 2 ≤ b) (C : ℕ) (M : ℕ → ℕ) : ∃ M' : ℕ → ℕ, ∀ {R w} {V : ℕ → (ι → ℝ) → B}, Primal b C M R w V → ∀ {e : ℕ} {x}, R ≤ b ^ e →
    Den (b ^ e) x → ∀ K, (∀ f : ℕ, (b ^ e : ℝ) ^ 2 ≤ b ^ f → 2 * ‖x‖ ≤ b ^ f → (b ^ f : ℝ) ^ (K + 1) * ‖V f x - limit V x‖ ≤ M' K) ∧
      w x ^ K * ‖limit V x‖ ≤ M' K * ((b ^ e : ℝ) ^ 2) ^ C := by
  refine (periodisations_converge_rapidly ι B hb C M).imp fun M' u R w V h e x r d => ?_
  have d' {f : ℕ} (l : (b : ℝ) ^ e ≤ b ^ f) := d.mono hb ((pow_le_pow_iff_right₀ (Nat.one_lt_cast.2 hb)).1 l)
  exact u _ w x V (h.weight.mono r) (fun f l => h.split 1 b (pow_one b).symm (d' l)) fun f k l => h.small (r.trans l) ((d' l).add hb k)

variable (ι B) in
theorem lattice_le (hb : 2 ≤ b) (C : ℕ) (M : ℕ → ℕ) (K : ℕ) : ∃ A C' : ℕ, ∀ {R w} {V : ℕ → (ι → ℝ) → B}, Primal b C M R w V → ∀ {e : ℕ}, R ≤ b ^ e →
    ∀ m, (1 + ‖zr m‖) ^ K * ‖limit V ((b ^ e : ℝ)⁻¹ • zr m)‖ ≤ A * (b ^ e : ℝ) ^ C' := by
  obtain ⟨M', u⟩ := atoms_le ι B hb C M
  refine ⟨2 ^ K * M' K, 2 * K + 2 * C, fun {R w V} h e r m => ?_⟩
  have t := (h.weight.mono r).pow_le (u h r ⟨m, rfl⟩ K).2
  have o := h.weight.scale.trans r
  generalize (b : ℝ) ^ e = N at *
  have p := one_pos.trans_le o
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left t (pow_pos p K).le).trans_eq (by push_cast; ring))
  rw [← mul_assoc, ← mul_pow, norm_smul_of_nonneg (by positivity), mul_add, mul_inv_cancel_left₀ p.ne', mul_one]
  gcongr

theorem Primal.summable (h : Primal b C M R w V) (e : ℕ) : Summable fun m => ‖limit V ((b ^ e : ℝ)⁻¹ • zr m)‖ := by
  have hb := h.base
  obtain ⟨d, s⟩ := exists_summable ι
  obtain ⟨A, C', l⟩ := lattice_le ι B hb C M d
  obtain ⟨f, r⟩ := (((tendsto_level hb).comp (tendsto_add_atTop_nat e)).eventually_ge_atTop R).exists
  have t := (s.mul_right _).of_nonneg_of_le (fun _ => norm_nonneg _) fun m => (le_inv_mul_iff₀ (by positivity)).2 (l h (e := f + e) r m)
  refine (t.comp_injective (smul_right_injective (ι → ℤ) (r := (b ^ f : ℤ)) (by positivity))).congr fun m => congrArg (‖limit V ·‖) ?_
  ext; simp [pow_add]; field_simp

theorem Primal.hasSum (h : Primal b C M R w V) (d : Den (b ^ e) x) : HasSum (fun m => limit V (x + (b ^ e : ℝ) • zr m)) (V e x) := by
  have hb := h.base
  have p : (0 : ℝ) < b ^ e := by positivity
  have s : Summable fun m => limit V (x + (b ^ e : ℝ) • zr m) := by
    obtain ⟨a, rfl⟩ := d
    refine ((h.summable e).of_norm.comp_injective ((add_right_injective a).comp (smul_right_injective (ι → ℤ) (r := (b ^ e * b ^ e : ℤ))
      (by positivity)))).congr fun m => congrArg (limit V) ?_
    ext; simp; field_simp
  have den (m) : Den (b ^ e) (x + (b ^ e : ℝ) • zr m) := pow_smul_intVector m ▸ d.add hb _
  let o (f : ℕ) (i : ι) : ℤ := ⌈-(b ^ f / 2) - x i / b ^ e⌉
  let box (f : ℕ) := Fintype.piFinset fun i => Ico (o f i) (o f i + (b ^ f : ℕ))
  have mem {f m} : m ∈ box f ↔ ∀ i, -(b ^ f / 2) - x i / b ^ e ≤ m i ∧ m i < -(b ^ f / 2) - x i / b ^ e + b ^ f := by
    simp only [box, o, Fintype.mem_piFinset, mem_Ico, ← Int.ceil_add_natCast, Int.ceil_le, Int.lt_ceil]; simp
  have top : Tendsto box atTop atTop := tendsto_atTop.2 fun t => (t.eventually_all (p := fun m f => m ∈ box f)).2 fun m _ => by
    simp only [mem, eventually_all]
    exact fun i => ((tendsto_level hb).eventually_gt_atTop (2 * |m i + x i / b ^ e|)).mono fun f l => by
      constructor <;> linarith [le_abs_self (m i + x i / b ^ e), neg_abs_le (m i + x i / b ^ e)]
  have eq (f : ℕ) : V e x = ∑ m ∈ box f, V (e + f) (x + (b ^ e : ℝ) • zr m) := by
    rw [← h.periodic (o f) d, h.split f _ rfl (den _)]
    refine sum_bij (fun c _ i => o f i + c i) (fun c _ => Fintype.mem_piFinset.2 fun i => mem_Ico.2 (by omega))
      (fun c _ c' _ q => funext fun i => by have := congrFun q i; omega) (fun m q => ?_) fun c _ => congrArg _ (by ext; simp; ring)
    have q (i) := mem_Ico.1 (Fintype.mem_piFinset.1 q i)
    exact ⟨fun i => ⟨(m i - o f i).toNat, by have := q i; omega⟩, mem_univ _, funext fun i => by have := q i; dsimp only; omega⟩
  obtain ⟨M', u⟩ := atoms_le ι B hb C M
  obtain ⟨e', r, l⟩ := (((tendsto_level hb).eventually_ge_atTop R).and (eventually_ge_atTop e)).exists
  refine s.hasSum_iff.2 (tendsto_nhds_unique (s.hasSum.comp top) (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
    ((tendsto_level hb).const_div_atTop (M' (Fintype.card ι) : ℝ)))))
  filter_upwards [(tendsto_level hb).eventually_ge_atTop ((b ^ e') ^ 2)] with f big
  have up : (b : ℝ) ^ f ≤ b ^ (e + f) := pow_le_pow_right₀ (Nat.one_lt_cast.2 hb).le (by omega)
  rw [Function.comp, norm_sub_rev, eq f, ← sum_sub_distrib]
  refine (norm_sum_le_of_le _ (n := fun _ => M' (Fintype.card ι) / (b ^ f : ℝ) ^ (Fintype.card ι + 1)) fun m q => ?_).trans_eq ?_
  · refine (le_div_iff₀' (by positivity)).2 (le_trans (by gcongr ?_ ^ _ * _) ((u h r ((den m).mono hb l) _).1 (e + f) (big.trans up) ?_))
    rw [← le_div_iff₀' two_pos, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [show (x + (b ^ e : ℝ) • zr m) i = b ^ e * (x i / b ^ e + m i) by simp; field_simp, norm_mul, Real.norm_of_nonneg p.le, pow_add, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (abs_le.2 (by constructor <;> linarith [mem.1 q i])) p.le
  · simp only [box, sum_const, Fintype.card_piFinset, Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast, prod_const, card_univ, nsmul_eq_mul]
    push_cast; field_simp; ring

theorem hasSum_cells [NormedSpace ℂ B] {N : ℕ} (n : N ≠ 0) {P v : (ι → ℝ) → B} (h : ∀ x, Den N x → HasSum (fun m => P (x + (N : ℝ) • zr m)) (v x))
    {H : (ι → ℝ) → ℂ} (per : ∀ x m, Den N x → H (x + (N : ℝ) • zr m) = H x) :
    HasSum (fun m => H ((N : ℝ)⁻¹ • zr m) • P ((N : ℝ)⁻¹ • zr m))
      (∑ a : ι → Fin (N ^ 2), H ((N : ℝ)⁻¹ • zr fun i => a i) • v ((N : ℝ)⁻¹ • zr fun i => a i)) := by
  have : NeZero N := ⟨n⟩
  refine hasSum_residues fun a => ((h _ ⟨_, rfl⟩).const_smul _).congr_fun fun c => ?_
  rw [show (N : ℝ)⁻¹ • zr (fun i => c i * (N ^ 2 : ℕ) + a i) = (N : ℝ)⁻¹ • zr (fun i => a i) + (N : ℝ) • zr c by ext; simp; field_simp; ring, per _ _ ⟨_, rfl⟩]

end Grand.Series.Converse
