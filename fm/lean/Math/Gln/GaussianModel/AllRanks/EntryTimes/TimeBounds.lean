import Gln.GaussianModel.AllRanks.EntryTimes.SmoothedBalls.MassBound
import Gln.GaussianModel.AllRanks.Limit.BoundedFamilies

noncomputable section

namespace Grand.Entry

open 𝔸 Set Real Filter

variable {n : ℕ} {c : Chain n} {N : Window} (A : Atoms c N) {τ t w R : ℝ} {a : A}

theorem eventually_le_pow (f : ℝ → ℝ) (h : ∀ b : ℝ → ℝ, Limit.Bounded (fun R => R) b → Limit.Bounded (fun R => R) fun R => f (b R) := by intro b hb; fun_prop) :
    ∀ᶠ C : ℕ in atTop, ∀ R, 2 ≤ R → f R ≤ R ^ C := by
  obtain ⟨C, H⟩ := (h _ .self).exists_le
  filter_upwards [eventually_ge_atTop C] with C' l R hR
  simpa only [Limit.big_eq hR] using (H R).trans (Limit.big_pow_le R l)

theorem Atoms.misses_of_sharp (s : c.z = 0) : A.Misses τ w 0 ↔
    ∀ t < τ, t ∈ c.times N.mod → ∀ v ∈ c.group N.mod t, finite v ∈ lattice (Fin n) N.mod → ‖real v‖ ≤ w → real v = 0 := by
  refine ⟨fun m t l ht v g mem near => by_contra fun z => ?_, fun H a ne ⟨cell, near⟩ => le_of_not_gt fun l => ne (A.injective s ?_)⟩
  · obtain ⟨a, e, h⟩ := (A.sharp s t ht (real v, 0)).1 ⟨finite v, N.inCell_zero.2 mem, g⟩
    have ne : a ≠ 0 := fun h => z (by simpa [h] using (congrArg Prod.fst e).symm)
    linarith [h ne, m a ne (by simpa [Within, e])]
  obtain ⟨y, m, g⟩ := (A.addr_mem_atoms s (a := a)).2 fun _ => le_rfl
  rw [cell] at m
  rw [map_zero]
  exact Prod.ext (H _ l (A.time_mem a) _ g (N.inCell_zero.1 m) (by simpa using near)) cell

theorem Atoms.misses_of_blurred {j} {b : BlurredBall n j} (p : 0 < c.z) (e : A ≃+ (Fin j → ℤ)) (H : ∀ a, A.addr a = (b.frame N).addr (e a, 0))
    (H' : ∀ a ≠ 0, b.quad (fun i => e a i / N.den) = exp (2 * A.time a / c.z)) :
    A.Misses τ w 0 ↔ ∀ m : Fin j → ℤ, m ≠ 0 → ‖b.pos fun i => N.mod * m i‖ ≤ w → exp (2 * τ / c.z) ≤ b.quad fun i => N.mod * m i := by
  have one (m : Fin j → ℤ) (a : A) (h : ∀ i, e a i = N.size * m i) : (a ≠ 0 → Within w (A.addr a) 0 → τ ≤ A.time a) ↔
      (m ≠ 0 → ‖b.pos fun i => N.mod * m i‖ ≤ w → exp (2 * τ / c.z) ≤ b.quad fun i => N.mod * m i) := by
    have z : a ≠ 0 ↔ m ≠ 0 := by rw [← e.map_ne_zero_iff]; simp only [Function.ne_iff, h]; simp [N.size_ne_zero]
    have : (fun i => N.mod * m i : Fin j → ℝ) = fun i => (e a i / N.den : ℝ) := by ext; simp [h, ← N.den_mul_mod, mul_assoc, NeZero.ne]
    rw [← z, this]
    refine forall_congr' fun ne => imp_congr ?_ (by simp [H' a ne, div_le_div_iff_of_pos_right p])
    rw [H, Within, Prod.snd_zero, (cell_frame_eq_zero b _).2 fun i => ⟨_, h i⟩, Prod.fst_zero, sub_zero]
    exact and_iff_right rfl
  refine ⟨fun h m => (one m (e.symm fun i => N.size * m i) (by simp)).1 (h _), fun h a ne near => ?_⟩
  choose m hm using (cell_frame_eq_zero b (e a)).1 (H a ▸ near.1)
  exact (one m a hm).2 (h m) ne near

theorem Atoms.exists_stop_eq (D) [NeZero D] : ∃ A' : Atoms c (.of D N.mod), ∀ w, A'.stop w = A.stop w := by
  obtain s | p := z_cases c
  · exact ⟨Classical.arbitrary _, fun w => by simp only [stop, misses_of_sharp _ s]⟩
  obtain ⟨j, b, e, h, H, H'⟩ := A.blurred p
  exact ⟨.ofBlurred h _, fun w => by
    simp only [stop, A.misses_of_blurred p e H H', (ofBlurred h (.of D N.mod)).misses_of_blurred (b := b) p (.refl _) (fun _ => rfl) fun _ => quad_eq_exp h _]⟩

variable (n) in
theorem exists_entry_le_of_gauged (k : ℕ) : ∃ C > 0, ∀ {c : Chain n} {N : Window} (A : Atoms c N) {d : ℕ} {h w τ : ℝ} {x}, Gauged c k h →
    (c.z = 0 → d = 1) → 0 < w → w ≤ d → A.Misses τ (2 * w) 0 → A.Entered τ x → ¬Within w x 0 →
    entry c N d w x ≤ cap c w τ + C * c.z + C * (w / d) * (1 + log⁺ (spread c τ / w)) * h := by
  obtain ⟨C, hC, H⟩ := exists_entry_le n
  obtain ⟨K, hK, S⟩ := exists_sparse_of_gauged n k
  refine ⟨max C (C * K), by positivity, fun {c N} A d h w τ x g hd hw wd m ent far => ?_⟩
  have := g.pos
  have := posLog_nonneg (x := spread c τ / w)
  obtain s | p := z_cases c
  · exact le_add_of_le_of_nonneg (by simpa [cap, s, hd s] using A.entry_le_of_sharp s hw m ent far) (by positivity)
  refine (H A p (S g p) hw wd m ent far).trans (add_le_add (by grw [← le_max_left]) ?_)
  grw [← le_max_right, div_mul_cancel₀ _ p.ne']
  linarith

variable (n) in
theorem exists_le_of_entered (k : ℕ) : ∃ C : ℕ, ∀ {c : Chain n} {N : Window} (A : Atoms c N) {h R τ : ℝ} {x}, Gauged c k h → 2 ≤ R → N.size ≤ 6 * R →
    ‖x.1‖ ≤ R → τ ≤ A.stop 1 → A.Entered τ x → ¬Within 4⁻¹ x 0 → -(R ^ C * h) ≤ τ := by
  obtain ⟨C₁, h₁, H₁⟩ := exists_entry_le_of_gauged n k
  obtain ⟨C₂, h₂, H₂⟩ := exists_abs_entry_le n k
  obtain ⟨C₃, h₃, H₃⟩ := exists_z_le n k
  obtain ⟨C, H⟩ := (eventually_le_pow fun R => C₂ * (6 * R) ^ (3 * k) + C₁ * C₃ + C₁ * 4⁻¹ * (1 + log (1 / 4⁻¹))).exists
  refine ⟨C, fun {c N} A h R τ x g hR NR xR l ent far => ?_⟩
  obtain ⟨-, sp, m⟩ := (A.le_stop one_pos).1 l
  have := g.pos
  have up := H₁ A (d := 1) g (fun _ => rfl) (by simp) (by norm_num) (m.mono le_rfl (by norm_num)) ent far
  have low := neg_le_of_abs_le (H₂ (w := 4⁻¹) (R := 6 * R) (x := x) g one_ne_zero (by simp) (by norm_num) (by linarith) (by simpa) (by linarith))
  grw [cap_le, posLog_spread_le (by simp) (by norm_num) sp, H₃ g, Nat.cast_one] at up
  grw [← H R hR]
  linarith

variable (n) in
theorem eventually_early (k : ℕ) : ∀ᶠ C : ℕ in atTop, ∀ {c : Chain n} {N : Window} (A : Atoms c N) {h R : ℝ}, Gauged c k h → 2 ≤ R → N.size ≤ R →
    -(R ^ C * h) < A.stop 1 ∧ ∀ a ≠ 0, ‖(A.addr a).1‖ ≤ R → -(R ^ C * h) ≤ A.time a := by
  obtain ⟨C, H⟩ := exists_le_of_entered n k
  filter_upwards [eventually_gt_atTop C] with C' lt c N A h R g hR NR
  have le : -(R ^ C' * h) < -(R ^ C * h) := neg_lt_neg (mul_lt_mul_of_pos_right (pow_lt_pow_right₀ (by linarith) lt) g.pos)
  obtain ⟨A', e⟩ := A.exists_stop_eq 6
  obtain ⟨x, hx, ent⟩ := A'.exists_entered (dvd_mul_right ..) one_pos
  have mod : (N.mod : ℝ) ≤ N.size := mod_cast Nat.le_of_dvd (NeZero.pos _) (Dvd.intro_left _ N.den_mul_mod)
  have stop := H A' g hR (by simp; linarith) (by linarith [norm_le_of_shell hx]) le_rfl ent (not_within_of_shell hx (by norm_num))
  rw [e] at stop
  refine ⟨le.trans_le stop, fun a ne aR => le.le.trans ((le_or_gt (A.stop 1) (A.time a)).elim stop.trans fun l => ?_)⟩
  exact H A g hR (by linarith) aR l.le (.atom ne le_rfl) fun near => l.not_ge (((A.le_stop one_pos).1 le_rfl).2.2.mono le_rfl (by norm_num) a ne near)

theorem Moderate.le_length (m : Moderate R (c.ball N τ)) (hτ : τ ∈ c.times N.mod) (pr : A.Present τ a) (ne : a ≠ 0) (cell : (A.addr a).2 = 0) :
    R⁻¹ ≤ A.length τ a := ((A.moderate_iff hτ).1 m).2 a pr fun h =>
  ne ((A.isOfFinAddOrder_iff.1 h).elim id fun ⟨s, z⟩ => A.injective s ((Prod.ext z cell).trans (map_zero _).symm))

theorem Moderate.misses (m : Moderate R (c.ball N τ)) (hτ : τ ∈ c.times N.mod) (hR : 0 < R) : A.Misses (τ - c.z * log (2 * R)) (3 / 4 * R⁻¹) 0 := by
  refine fun a ne ⟨cell, near⟩ => le_of_not_gt fun l => ?_
  have h := (le_sqrt' (inv_pos.2 hR)).1 (m.le_length A hτ (fun s _ => by simpa [s] using l.le) ne cell)
  have : A.quad τ a ≤ (2⁻¹ * R⁻¹) ^ 2 := by
    obtain s | p := z_cases c
    · simp [Atoms.quad, s, sq_nonneg]
    grw [A.quad_eq p ne, l, sub_sub_cancel_left, neg_div, mul_div_cancel_left₀ _ p.ne', exp_neg, exp_log (by positivity), mul_inv]
  rw [Prod.fst_zero, sub_zero] at near
  grw [this, near] at h
  linarith [pow_pos (inv_pos.2 hR) 2]

variable (n) in
theorem eventually_moderate_le (k : ℕ) : ∀ᶠ C : ℕ in atTop, ∀ {c : Chain n} {N : Window} {h R τ : ℝ}, Gauged c k h → 2 ≤ R → N.size ≤ R →
    τ ∈ c.times N.mod → Moderate R (c.ball N τ) → τ ≤ R ^ C * h := by
  obtain ⟨C₁, h₁, H₁⟩ := exists_le_entry n
  obtain ⟨C₂, h₂, H₂⟩ := exists_abs_entry_le n k
  obtain ⟨C₃, h₃, H₃⟩ := exists_z_le n k
  filter_upwards [eventually_le_pow fun R => C₂ * (8 * R) ^ (3 * k) + (C₁ + 2 * R + R * (8 * R)) * C₃] with C H c N h R τ g hR NR hτ m
  obtain ⟨A⟩ : Nonempty (Atoms c N) := inferInstance
  have R0 : 0 < R := by linarith
  have i := inv_pos.2 R0
  have := g.pos
  have := c.z_nonneg
  obtain ⟨u, hu⟩ := exists_norm c (w := 2⁻¹ * R⁻¹) (by positivity)
  have miss := m.misses A hτ R0
  have le : τ - c.z * log (2 * R) ≤ τ := sub_le_self _ (mul_nonneg c.z_nonneg (log_nonneg (by linarith)))
  have i1 : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have low := H₁ A (w := 8⁻¹ * R⁻¹) (x := (u, 0)) one_ne_zero (by positivity) (fun t l => c.isLowerSet_times _ (l.le.trans le) hτ)
    (miss.mono le_rfl (by linarith)) (fun a ne ⟨cell, near⟩ => miss a ne ⟨cell, by simp at near ⊢; linarith [norm_le_insert' (A.addr a).1 u]⟩)
    fun ⟨_, near⟩ => by simp at near; linarith
  have up := le_of_abs_le (H₂ (N := N) (w := 8⁻¹ * R⁻¹) (R := 8 * R) (x := (u, 0)) g one_ne_zero (by positivity) (by linarith) (by simp [mul_comm])
    (by simp; linarith) (by simp; linarith))
  grw [← sub_le_cap (by positivity) (by linarith) ((spread_mono c le).trans ((A.moderate_iff hτ).1 m).1), fibreWeight_one, up, ← mul_inv, div_inv_eq_mul,
    log_le_self (by positivity), log_le_self (by positivity)] at low
  grw [← H R hR, add_mul, mul_assoc _ C₃, ← H₃ g]
  linarith

end Grand.Entry
