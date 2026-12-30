import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.Flags.Minors

noncomputable section
namespace FormsAsCovers.Summit.Height
open FormsAsCovers.Graph FormsAsCovers.Infinity Filter Topology Real
open FormsAsCovers.Near (NearConvex Within)
open FormsAsCovers.Near.Copy (slot whole isWhole)
open Grand.Limit (Divisors IsConvex)
open scoped Matrix
variable {k : ℕ} {P : Type} {z W v : P → ℝ} {Z : Set P} {g : P → Matrix (Fin k) (Fin k) ℂ} {u : Thom.Slot k → P → ℝ} {α p : P → Fin k → ℂ} {Y X Y' X' : Fin k → P → ℝ} {c C : ℝ}

theorem within_of (pz : ∀ q, 0 ≤ z q) (C L : ℝ) (h : ∀ q ∈ Z, L * z q < W q → |v q| * W q ≤ C * z q ^ 2) : ∀ ε > 0, Within z W Z ε v := fun ε pos => by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop L, tendsto_natCast_atTop_atTop.eventually_ge_atTop (C / ε)] with l a b q m deep
  have := pz q
  refine le_of_mul_le_mul_right ((h q m (by grw [a]; exact deep)).trans ?_) (deep.trans_le' (by positivity))
  grw [← deep, (div_le_iff₀ pos).1 b]; linarith

variable (z W Z g u α p Y X Y' X' c C) in
structure HasLocalFlagEstimates : Prop where
  pos {q} : q ∈ Z → 0 < W q
  opposite {q} : q ∈ Z → z q = 0 → ∀ i, Y' i q + Y i q = 0 ∧ (u (.inl true) q - X i q < W q → X' i q + X i q = 0)
  finite {q} : q ∈ Z → z q = 0 → IsGreatest (Set.range (Y · q)) (u (.inl false) q) ∧ IsGreatest (Set.range (X · q)) (u (.inl true) q) ∧
    ∀ j, u (.inl false) q - Y j q + (u (.inl true) q - X j q) < W q → ∃ i ≠ j, Y j q + X j q ≤ Y i q + X i q
  slots {q} : q ∈ Z → 0 < z q → IsUnit (g q) ∧ ∀ s, u s q = z q * slot s (Matrix.of.symm (g q), p q, α q)
  entry {q} : q ∈ Z → 0 < z q → ∀ i, α q i ≠ 0 ∧ |Y' i q + Y i q| * W q ≤ C * z q ^ 2 ∧ |Y i q - z q * (log ‖α q i‖ + c)| * max (W q) (z q) ≤ C * z q ^ 2
  exit {q} : q ∈ Z → 0 < z q → ∀ i, letI a := ((g q)⁻¹ *ᵥ p q) i; a ≠ 0 ∧
    (|X' i q + X i q| * W q ≤ C * z q ^ 2 ∧ |X i q - z q * (log ‖a‖ + c)| * W q ≤ C * z q ^ 2 ∨ max (X i q) (z q * log ‖a‖) ≤ u (.inl true) q - W q + C * z q)
  edge {q} : q ∈ Z → 0 < z q → z q < W q →
    ‖α q ⬝ᵥ (g q)⁻¹ *ᵥ p q‖ ≤ exp (C - 2 * (W q / z q)) * min (len (α q) * len ((g q)⁻¹ *ᵥ p q)) (len (α q ᵥ* (g q)⁻¹) * len (p q))
  small (a) : ∃ C, ∀ q, |u (.inr a) q| ≤ C * z q

theorem slot_left (x : Point k) : slot (.inl false) x = log (len (x.2.2 ᵥ* (Matrix.of x.1)⁻¹)) := congrArg (log ∘ len) (funext fun _ => Newton.βC_apply ..)

set_option maxHeartbeats 1000000 in
theorem HasLocalFlagEstimates.nonempty [NeZero k] [Divisors P] (h : HasLocalFlagEstimates z W Z g u α p Y X Y' X' c C) (cz : IsConvex z) (pz : ∀ q, 0 ≤ z q) (du : ∀ s, IsDivisor (u s))
    (convex : ∀ i, IsConvex (Y i) ∧ IsConvex (X i) ∧ IsConvex (Y' i) ∧ IsConvex (X' i))
    (logs : ∀ a b (s : Bool), ∃ V, IsDivisor V ∧ ∀ q ∈ {q ∈ Z | 0 < z q}, exp (V q / z q) = ‖α q a + α q b * if s then 1 else Complex.I‖ ^ 2)
    (leaf : ∃ pt : P → Point k, IsLeaf z W Z pt ∧ ∃ h : Matrix (Fin k) (Fin k) ℂ, IsUnit h ∧ ∀ q, α q = (pt q).2.2 ∧ p q = h *ᵥ (pt q).2.1) :
    HasFlags (2 * c) z W Z g (Thom.thomPoly (Thom.slots fun s => MvPolynomial.X (u s))) (u <| .inl ·) := by
  have dz := cz.isDivisor
  have rays (ι : Finset (Fin k)) : (∃ x, IsDivisor x ∧ ∀ ne : ι.Nonempty, (∀ q, z q = 0 → x q = ι.sup' ne (2 * Y · q)) ∧ ∀ q ∈ {q ∈ Z | 0 < z q}, x q = z q * (log (sqLen (part ι (α q))) + 2 * c)) ∧
      ∀ i j, ∃ f, IsCoord z f ∧ ∀ q ∈ {q ∈ Z | 0 < z q}, f q = ray (part ι (α q)) i j := by
    obtain rfl | ne := ι.eq_empty_or_nonempty
    · exact ⟨⟨z, dz, by simp⟩, fun _ _ => ⟨0, ⟨⟨0, by simp⟩, fun _ => isWhole.div.2 (IsDivisor.zero.congr (by simp))⟩, by simp [ray, part]⟩⟩
    have near q (m : q ∈ Z) (pos : 0 < z q) j : ‖α q j‖ ^ 2 ∈ Set.Icc (exp (2 * Y j q / z q - 2 * (C + |c|))) (exp (2 * Y j q / z q + 2 * (C + |c|))) := by
      obtain ⟨ne, -, le⟩ := h.entry m pos j
      grw [← le_max_right, sq, ← mul_assoc, mul_le_mul_iff_left₀ pos, abs_le] at le
      rw [← exp_log (x := ‖α q j‖ ^ 2) (by positivity), log_pow]
      constructor <;> refine exp_le_exp.2 (le_of_mul_le_mul_right ?_ pos) <;> simp only [sub_mul, add_mul, div_mul_cancel₀ _ pos.ne'] <;> push_cast <;> nlinarith [le_abs_self c, neg_abs_le c]
    refine (exists_rays ⟨cz, pz⟩ (fun _ => And.right) (IsConvex.sup' ne fun i _ => (convex i).1.const_mul zero_le_two).isDivisor (2 * c) (2 * (C + |c|)) logs fun q ⟨m, pos⟩ => ⟨fun j mem => ?_, ?_⟩).imp_left
      (.imp fun _ => .imp_right fun h _ => h)
    · grw [(near q m pos j).2, Finset.le_sup' (2 * Y · q) mem]
    · obtain ⟨j, mem, e⟩ := Finset.exists_mem_eq_sup' ne (2 * Y · q)
      exact ⟨j, mem, e ▸ (near q m pos j).1⟩
  choose x dx finite exact using fun ι => (rays ι).1
  choose M coord eM using fun ι => (rays ι).2
  have slot {q} (m : q ∈ Z) (pos : 0 < z q) s : u s q / z q = slot s (Matrix.of.symm (g q), p q, α q) := by rw [(h.slots m pos).2, mul_div_cancel_left₀ _ pos.ne']
  have time {q} (m : q ∈ Z) j : |2 * Y j q - x {j} q| * W q ≤ 2 * C * z q ^ 2 ∧ |Y' j q + Y j q| * W q ≤ C * z q ^ 2 := by
    obtain e | pos := (pz q).eq_or_lt'
    · simp [finite {j} (by simp) q e, h.opposite m e j, e]
    obtain ⟨-, a, b⟩ := h.entry m pos j
    grw [← le_max_left] at b
    refine ⟨?_, a⟩
    rw [show 2 * Y j q - x {j} q = 2 * (Y j q - z q * (log ‖α q j‖ + c)) by simp [exact {j} (by simp) q ⟨m, pos⟩, sqLen_part]; ring, abs_mul, abs_two]; linarith
  have double {v : P → ℝ} (c : IsConvex v) : (2 * v ·) ∈ (whole P).Convex := c.const_mul zero_le_two
  have minor s := isCoord_decode (u := fun a b => u (.inr (s, a, b))) pz (fun _ _ => du _) fun _ _ => h.small _
  have hp {q} (m : q ∈ Z) (pos : 0 < z q) : p q ≠ 0 := fun e => (h.exit m pos 0).1 (by simp [e])
  have deep (L : ℝ) : ∀ᶠ l : ℕ in atTop, ∀ q, 0 < z q → l * z q < W q → z q < W q ∧ L ≤ W q / z q := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop L, eventually_ge_atTop 1] with l a b q pos lt
    exact ⟨lt.trans_le' (le_mul_of_one_le_left pos.le (mod_cast b)), a.trans ((le_div_iff₀ pos).2 lt.le)⟩
  refine ⟨{
    α, p, x, leaf, X := fun j q => 2 * X j q, ξ := fun q => 2 * u (.inl false) q + 2 * c * z q, η := fun q => 2 * u (.inl true) q + 2 * c * z q, A := fun ι i j => M ι j i
    B := fun i j q => decode (fun a b => u (.inr (true, a, b)) q / z q) i j, E := fun i j q => decode (fun a b => u (.inr (false, a, b)) q / z q) i j
    div_x := fun _ => isWhole.div.2 (dx _), div_X := fun j => Tests.Space.mem_div (double (convex j).2.1), div_ξ := isWhole.div.2 (((du _).const_mul _).add (dz.const_mul _))
    div_η := isWhole.div.2 (((du _).const_mul _).add (dz.const_mul _)), coord_A := fun _ _ _ => coord .., coord_B := minor true, coord_E := minor false
    flat_x := fun j => ⟨⟨_, double (convex j).1, within_of pz _ 0 fun q m _ => (time m j).1⟩, _, double (convex j).2.2.1, within_of pz (4 * C) 0 fun q m _ => ?_⟩
    flat_X := fun j => ⟨⟨_, double (convex j).2.1, within_of pz 0 0 (by simp)⟩, _, double (convex j).2.2.2, within_of pz (2 * C) (2 * (C - c)) fun q ⟨m, lt⟩ far => ?_⟩
    ne := fun m pos => ⟨(h.slots m pos).1, fun j => ⟨(h.entry m pos j).1, (h.exit m pos j).1⟩⟩, x_eq := fun m pos ne => exact _ ne _ ⟨m, pos⟩, A_eq := fun m pos _ _ _ => eM _ _ _ _ ⟨m, pos⟩
    ξ_eq := fun m pos => by simp [(h.slots m pos).2, slot_left, ← len_sq]; ring, η_eq := fun m pos => by simp [(h.slots m pos).2, Near.Copy.slot, ← len_sq]; ring
    B_eq := fun m pos i j => by simp only [slot m pos, decode_right], E_near := fun ε pε => (deep (max C (C - log (ε / 3)) / 2)).mono fun l deep q m pos lt i j => ?_
    X_near := fun j => within_of pz (2 * |C|) (2 * (C + |c|)) fun q ⟨m, pos⟩ far => ?_, edge := (deep (2 * C / 3)).mono fun l deep q m pos lt => ?_
    x_max := fun {q ι} _ e ne => by simp [finite ι ne q e, fun j => finite {j} (by simp) q e], η_max := fun {q} m e => ?_, ξ_max := fun {q} m e => ?_, twice := fun {q} m e j lt => ?_
    thom := ⟨fun s => ⟨u s, isWhole.div.2 (du s)⟩, rfl, fun q => ⟨by simp, by simp, fun i j => ?_⟩⟩
    star_B := fun _ _ _ => Complex.ext (add_comm ..) (neg_sub ..), star_E := fun _ _ _ => Complex.ext (add_comm ..) (neg_sub ..) }, Bool.forall_bool.2 ⟨fun _ => rfl, fun _ => rfl⟩⟩
  · have := (h.pos m).le
    grw [show ((2 * Y' j ·) - -x {j}) q = 2 * (Y' j q + Y j q) - (2 * Y j q - x {j} q) by dsimp; ring, abs_sub, abs_mul, abs_two]; linarith [time m j]
  · rw [show ((2 * X' j ·) - -(2 * X j ·)) q = 2 * (X' j q + X j q) by dsimp; ring, abs_mul, abs_two]
    obtain e | pos := (pz q).eq_or_lt'
    · simp [e, (h.opposite m e j).2 (by rw [e] at lt; linarith [h.pos m])]
    obtain near | low := (h.exit m pos j).2
    exacts [by linarith, by linarith [max_le_iff.1 low]]
  · obtain ⟨a, b⟩ := deep q pos lt
    simp only [slot m pos]
    refine (decode_near (x := (Matrix.of.symm (g q), p q, α q)) (exp_nonneg (C - 2 * (W q / z q))) (exp_le_one_iff.2 (by linarith [le_max_left C (C - log (ε / 3))])) (hp m pos)
      ((h.edge m pos a).trans (by gcongr; exact min_le_right ..)) i j).trans ?_
    rw [← le_div_iff₀' three_pos, ← le_log_iff_exp_le (by positivity)]; linarith [le_max_right C (C - log (ε / 3))]
  · have := len_pos (hp m pos); have := (h.pos m).le
    have value : u (.inl true) q = z q * log (len (p q)) := (h.slots m pos).2 _
    obtain ⟨ne, near | low⟩ := h.exit m pos j <;> rw [← len_sq, log_div (by positivity) (by positivity), log_pow, log_pow, Nat.cast_ofNat]
    · grw [abs_min_sub_min_le_max, sub_self, abs_zero, max_eq_left (abs_nonneg _), ← le_abs_self C, mul_assoc 2 C, ← near.2, ← mul_assoc 2 |_|]
      gcongr; rw [← abs_two (α := ℝ), ← abs_mul, abs_two, ← abs_neg, value]; apply le_of_eq; ring_nf
    · rw [max_le_iff] at low
      rw [min_eq_right (by nlinarith [neg_abs_le c]), min_eq_right (by nlinarith [abs_nonneg c]), sub_self, abs_zero, zero_mul]; positivity
  · obtain ⟨a, b⟩ := deep q pos lt
    grw [(h.edge m pos a).trans (mul_le_mul_of_nonneg_left (min_le_left ..) (exp_nonneg _)), ← len_sq, ← len_sq, mul_pow, mul_pow, ← exp_nat_mul]
    gcongr; push_cast; linarith
  · obtain ⟨⟨i, eq⟩, le⟩ := (h.finite m e).2.1
    exact ⟨⟨i, by simp [e, eq]⟩, Set.forall_mem_range.2 fun j => by simpa [e] using le ⟨j, rfl⟩⟩
  rotate_left 2
  · have eq a : z q * (u (.inr a) q / z q) = u (.inr a) q := mul_div_cancel_of_imp' fun e => by simpa [e] using (h.small a).choose_spec q
    simp only [decode]; exact ⟨by linarith [eq (false, i, j)], by linarith [eq (true, i, j)]⟩
  all_goals
    obtain ⟨⟨⟨i, eq⟩, le⟩, -, twice⟩ := h.finite m e
    have top : x .univ q = 2 * u (.inl false) q := (finite _ Finset.univ_nonempty q e).trans <|
      le_antisymm (Finset.sup'_le _ _ fun j _ => by simpa using le ⟨j, rfl⟩) (eq ▸ Finset.le_sup' (2 * Y · q) (Finset.mem_univ i))
  · simp [top, e]
  · simp only [top, e, fun j => finite {j} (by simp) q e, Finset.sup'_singleton] at lt ⊢
    exact (twice j (by linarith [h.pos m])).imp fun _ => .imp_right fun _ => by linarith

end FormsAsCovers.Summit.Height
