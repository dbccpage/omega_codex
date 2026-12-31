import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open Filter Polynomial Finset V
section
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {a b c d e : K} {r : ℝ}
def eqUpToSmallerTerm (a b : K) : Prop := ‖a - b‖ < ‖b‖
theorem norm_add_le_of_both_le (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) : ‖a + b‖ ≤ r :=
  (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
theorem norm_add_lt_of_both_lt (ha : ‖a‖ < r) (hb : ‖b‖ < r) : ‖a + b‖ < r :=
  (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt ha hb)
theorem norm_sub_le_of_norm_le_of_norm_le₂ (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) : ‖a - b‖ ≤ r := by
  rw [sub_eq_add_neg]; exact norm_add_le_of_both_le ha (by rwa [norm_neg])
theorem norm_sub_lt_of_both_lt (ha : ‖a‖ < r) (hb : ‖b‖ < r) : ‖a - b‖ < r := by
  rw [sub_eq_add_neg]; exact norm_add_lt_of_both_lt ha (by rwa [norm_neg])
theorem eqUpToSmallerTerm.norm (h : eqUpToSmallerTerm a b) : ‖a‖ = ‖b‖ := by
  apply le_antisymm
  · have := norm_add_le_of_both_le (le_of_lt h) (le_refl ‖b‖)
    simpa using this
  · by_contra hn
    have := norm_sub_lt_of_both_lt (not_le.1 hn) h
    simp at this
omit [IsUltrametricDist K] in
theorem eqUpToSmallerTerm.pos (h : eqUpToSmallerTerm a b) : 0 < ‖b‖ := (norm_nonneg _).trans_lt h
omit [IsUltrametricDist K] in
theorem eqUpToSmallerTerm.refl (h : 0 < ‖a‖) : eqUpToSmallerTerm a a := by simpa [eqUpToSmallerTerm] using h
theorem eqUpToSmallerTerm.symm (h : eqUpToSmallerTerm a b) : eqUpToSmallerTerm b a := by
  have := h.norm
  unfold eqUpToSmallerTerm at *; rwa [norm_sub_rev, this]
theorem eqUpToSmallerTerm.trans (h : eqUpToSmallerTerm a b) (g : eqUpToSmallerTerm b c) : eqUpToSmallerTerm a c := by
  have := norm_add_lt_of_both_lt (lt_of_lt_of_eq h g.norm) g
  simpa [eqUpToSmallerTerm] using this
theorem eqUpToSmallerTerm.add (h : eqUpToSmallerTerm a b) (g : ‖e‖ < ‖b‖) : eqUpToSmallerTerm (a + e) b := by
  have := norm_add_lt_of_both_lt h g
  unfold eqUpToSmallerTerm; rwa [show a + e - b = a - b + e by ring]
theorem eqUpToSmallerTerm.mul (h : eqUpToSmallerTerm a b) (g : eqUpToSmallerTerm c d) : eqUpToSmallerTerm (a * c) (b * d) := by
  unfold eqUpToSmallerTerm
  rw [show a * c - b * d = (a - b) * c + b * (c - d) by ring]
  refine norm_add_lt_of_both_lt ?_ ?_
  · rw [norm_mul, norm_mul, g.norm]; exact mul_lt_mul_of_pos_right h g.pos
  · rw [norm_mul, norm_mul]; exact mul_lt_mul_of_pos_left g h.pos
theorem eqUpToSmallerTerm.inv (h : eqUpToSmallerTerm a b) : eqUpToSmallerTerm a⁻¹ b⁻¹ := by
  have hb : b ≠ 0 := norm_pos_iff.1 h.pos
  have ha : a ≠ 0 := norm_pos_iff.1 h.symm.pos
  have := h.symm.mul (eqUpToSmallerTerm.refl (a := a⁻¹ * b⁻¹) (by simp [ha, hb]))
  convert this using 1 <;> field_simp
theorem eqUpToSmallerTerm.div (h : eqUpToSmallerTerm a b) (g : eqUpToSmallerTerm c d) : eqUpToSmallerTerm (a / c) (b / d) := by
  simpa [div_eq_mul_inv] using h.mul g.inv
theorem eqUpToSmallerTerm.pow (h : eqUpToSmallerTerm a b) (n : ℕ) : eqUpToSmallerTerm (a ^ n) (b ^ n) := by
  induction n with
  | zero => simpa using eqUpToSmallerTerm.refl (a := (1 : K)) (by simp)
  | succ n ih => simpa [pow_succ] using ih.mul h
theorem norm_sum_lt_of_forall_lt₃ (s : Finset ℕ) (g : ℕ → K) (hr : 0 < r) (h : ∀ i ∈ s, ‖g i‖ < r) : ‖∑ i ∈ s, g i‖ < r :=
  Finset.sum_induction g (fun a => ‖a‖ < r) (fun _ _ => norm_add_lt_of_both_lt) (by simpa using hr) h
omit [IsUltrametricDist K] in
theorem sum_range_periodic_natCast_add (P : ℕ) (g : ℤ → K) (h : ∀ i, g (i + P) = g i) (k : ℕ) :
    ∑ j ∈ range P, g ((k : ℤ) + j) = ∑ j ∈ range P, g j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := Finset.sum_range_succ (fun j : ℕ => g ((k : ℤ) + j)) P
    rw [Finset.sum_range_succ', h, ih] at h1
    simp only [Nat.cast_zero, add_zero, add_left_inj] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1; push_cast; ring
theorem norm_sum_period_sub_lt (P : ℕ) (hP : P ≠ 0) (g : ℤ → K) (h : ∀ i, g (i + P) = g i) (k : ℕ) (hr : 0 < r)
    (hg : ∀ j : ℕ, 0 < j → j < P → ‖g (k + j)‖ < r) : ‖∑ j ∈ range P, g j - g k‖ < r := by
  obtain ⟨Q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hP
  rw [← sum_range_periodic_natCast_add _ g h k, Finset.sum_range_succ']
  simp only [Nat.cast_zero, add_zero, add_sub_cancel_right]
  exact norm_sum_lt_of_forall_lt₃ _ _ hr fun i hi => hg _ (by omega) (by simp at hi; omega)
theorem exists_lt_periodic_eq_add (P : ℕ) (hP : P ≠ 0) (k i : ℤ) : ∃ j : ℕ, j < P ∧ ∀ {T : Type} (g : ℤ → T), (∀ i, g (i + P) = g i) → g i = g (k + j) := by
  have h0 := Int.emod_nonneg (i - k) (b := P) (by exact_mod_cast hP)
  have h1 := Int.emod_lt_of_pos (i - k) (b := P) (by omega)
  refine ⟨((i - k) % P).toNat, by omega, fun g hg => ?_⟩
  have := (Function.Periodic.int_mul (f := g) hg ((i - k) / P)) (k + ((i - k) % P).toNat)
  rw [← this]; congr 1
  rw [Int.toNat_of_nonneg h0]
  have := Int.emod_add_mul_ediv (i - k) P
  simp only [Int.cast_id]; linarith
variable {f : Cubic K} {X Y u w ξ η ζ : K} {M s σ : ℝ}
omit [IsUltrametricDist K] in
theorem sq_eq_cubic_of_liesOnCubicCurve (h : LiesOnCubicCurve f X Y) : Y ^ 2 = X ^ 3 + f.b * X ^ 2 + f.c * X + f.d := by
  rw [h.2.2]; simp [Cubic.toPoly, h.1]
theorem eqUpToSmallerTerm_sq_cube_of_lt_norm (h : LiesOnCubicCurve f X Y) (hb : ‖f.b‖ ≤ M) (hc : ‖f.c‖ ≤ M) (hd : ‖f.d‖ ≤ M) (hM : 1 ≤ M) (hX : M < ‖X‖) :
    eqUpToSmallerTerm (Y ^ 2) (X ^ 3) ∧ ∃ s : ℝ, 0 < s ∧ ‖X‖ = s ^ 2 ∧ ‖Y‖ = s ^ 3 := by
  have h0 : 0 < ‖X‖ := by linarith
  have h2 : ‖X‖ ≤ ‖X‖ ^ 2 := by nlinarith
  have h3 : M * ‖X‖ ^ 2 < ‖X‖ ^ 3 := by nlinarith
  have H : eqUpToSmallerTerm (Y ^ 2) (X ^ 3) := by
    rw [sq_eq_cubic_of_liesOnCubicCurve h]
    refine (((eqUpToSmallerTerm.refl ?_).add ?_).add ?_).add ?_ <;> simp only [norm_mul, norm_pow]
    · positivity
    · nlinarith
    · nlinarith
    · nlinarith
  refine ⟨H, √‖X‖, by positivity, (Real.sq_sqrt h0.le).symm, ?_⟩
  have := H.norm
  simp only [norm_pow] at this
  rw [← pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero, this, ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt h0.le]
theorem norm_y_le_sq_of_norm_x_le (h : LiesOnCubicCurve f X Y) (hb : ‖f.b‖ ≤ M) (hc : ‖f.c‖ ≤ M) (hd : ‖f.d‖ ≤ M) (hM : 1 ≤ M) (hX : ‖X‖ ≤ M) :
    ‖Y‖ ≤ M ^ 2 := by
  have h0 := norm_nonneg X
  have h1 : M ≤ M ^ 3 := le_self_pow₀ hM (by norm_num)
  have h2 : M ^ 2 ≤ M ^ 3 := pow_le_pow_right₀ hM (by norm_num)
  have h4 : M ^ 3 ≤ M ^ 4 := pow_le_pow_right₀ hM (by norm_num)
  have H : ‖Y ^ 2‖ ≤ M ^ 3 := by
    rw [sq_eq_cubic_of_liesOnCubicCurve h]
    refine norm_add_le_of_both_le (norm_add_le_of_both_le (norm_add_le_of_both_le ?_ ?_) ?_) ?_ <;> try simp only [norm_mul, norm_pow]
    · gcongr
    · calc _ ≤ M * M ^ 2 := by gcongr
        _ = _ := by ring
    · calc _ ≤ M * M := by gcongr
        _ ≤ _ := by nlinarith
    · linarith
  rw [norm_pow] at H
  exact le_of_sq_le_sq (by nlinarith) (by positivity)
omit [IsUltrametricDist K] in
theorem norm_y_div_x_eq (hs : 0 < s) (hX : ‖X‖ = s ^ 2) (hY : ‖Y‖ = s ^ 3) : ‖Y / X‖ = s := by
  rw [norm_div, hX, hY]; field_simp
theorem eqUpToSmallerTerm_ph_add_div (hM : 1 ≤ M) (hs : M < s) (hX : ‖X‖ = s ^ 2) (hY : ‖Y‖ = s ^ 3) (h1 : ‖ξ‖ ≤ M) (h2 : ‖η‖ ≤ M) (h3 : ‖ζ‖ ≤ M) :
    eqUpToSmallerTerm (ph X Y ξ η + ζ) (Y / X) := by
  have h0 : 0 < s := by linarith
  have a2 : s ≤ s ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  have a3 : s ≤ s ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  refine eqUpToSmallerTerm.add (eqUpToSmallerTerm.div ((eqUpToSmallerTerm.refl (by linarith)).add (by linarith)) ?_) (by rw [norm_y_div_x_eq h0 hX hY]; linarith)
  rw [sub_eq_add_neg]
  exact (eqUpToSmallerTerm.refl (by linarith)).add (by rw [norm_neg]; linarith)
theorem norm_slope_sq_sub_lt_inv (h : LiesOnCubicCurve f X Y) (g : LiesOnCubicCurve f ξ η) (hM : 1 ≤ M) (hs : M ^ 2 < s) (hX : ‖X‖ = s ^ 2) (hY : ‖Y‖ = s ^ 3)
    (h1 : ‖ξ‖ ≤ M) (h2 : ‖η‖ ≤ M) (h3 : ‖3 * ξ ^ 2 + 2 * f.b * ξ + f.c‖ ≤ M) :
    ‖ph X Y ξ η ^ 2 - X - ξ - f.b - ξ‖ < M⁻¹ := by
  have hs' : M < s := by nlinarith
  have h0 : 0 < s := by linarith
  have a2 : s ≤ s ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  have hp := (eqUpToSmallerTerm_ph_add_div hM hs' hX hY h1 h2 (ζ := 0) (by simp; linarith)).norm
  rw [add_zero, norm_y_div_x_eq h0 hX hY] at hp
  have hd : ‖X - ξ‖ = s ^ 2 := by
    rw [sub_eq_add_neg, ← hX]
    exact ((eqUpToSmallerTerm.refl (by linarith)).add (by rw [norm_neg]; linarith)).norm
  have hne : X - ξ ≠ 0 := norm_pos_iff.1 (by rw [hd]; positivity)
  have e : ph X Y ξ η ^ 2 - X - ξ - f.b - ξ = (3 * ξ ^ 2 + 2 * f.b * ξ + f.c + (η + η) * ph X Y ξ η) / (X - ξ) := by
    unfold ph; field_simp
    linear_combination sq_eq_cubic_of_liesOnCubicCurve h - sq_eq_cubic_of_liesOnCubicCurve g
  have hn : ‖3 * ξ ^ 2 + 2 * f.b * ξ + f.c + (η + η) * ph X Y ξ η‖ ≤ M * s := by
    refine norm_add_le_of_both_le (by nlinarith) ?_
    rw [norm_mul, hp]; gcongr; exact norm_add_le_of_both_le h2 h2
  rw [e, norm_div, hd, div_lt_iff₀ (by positivity), ← div_eq_inv_mul, lt_div_iff₀ (by linarith)]
  nlinarith
omit [IsUltrametricDist K] in
theorem slope_add_eq_div_add_sub (hu : u ≠ 0) (h : X - u ≠ 0) : ph X Y u w + b = (X * w + u * Y) / (u * (X - u)) + (b - w / u) := by
  unfold ph; field_simp; ring
theorem eqUpToSmallerTerm_slope_add_mul (hM : 1 ≤ M) (hs : M < s) (hσ : s < σ) (hX : ‖X‖ = s ^ 2) (hY : ‖Y‖ = s ^ 3) (hu : ‖u‖ = σ ^ 2)
    (hw : ‖w‖ = σ ^ 3) (H : eqUpToSmallerTerm (w ^ 2) (u ^ 3)) (hb : ‖b - w / u‖ ≤ M / σ) : eqUpToSmallerTerm ((ph X Y u w + b) * (-w / u)) X := by
  have h0 : 0 < s := by linarith
  have h1 : 0 < σ := by linarith
  have hu0 : u ≠ 0 := norm_pos_iff.1 (by rw [hu]; positivity)
  have a : eqUpToSmallerTerm (X - u) (-u) := by
    unfold eqUpToSmallerTerm; simp only [sub_neg_eq_add, sub_add_cancel, norm_neg, hX, hu]; gcongr
  have hne : X - u ≠ 0 := norm_pos_iff.1 a.symm.pos
  have a1 : eqUpToSmallerTerm (X * w + u * Y) (X * w) := by
    refine (eqUpToSmallerTerm.refl ?_).add ?_ <;> simp only [norm_mul, hX, hY, hu, hw]
    · positivity
    · calc _ = s ^ 2 * σ ^ 2 * s := by ring
        _ < s ^ 2 * σ ^ 2 * σ := by gcongr
        _ = _ := by ring
  have a2 : eqUpToSmallerTerm (ph X Y u w + b) (X * w / (u * -u)) := by
    rw [slope_add_eq_div_add_sub hu0 hne]
    refine (a1.div ((eqUpToSmallerTerm.refl (norm_pos_iff.2 hu0)).mul a)).add (hb.trans_lt ?_)
    simp only [norm_mul, norm_div, norm_neg, hX, hu, hw]
    calc _ < s ^ 2 / σ := by gcongr; nlinarith
      _ = _ := by field_simp
  have a3 := a2.mul (eqUpToSmallerTerm.refl (a := -w / u) (by simp only [norm_div, norm_neg, hu, hw]; positivity))
  have a4 := (eqUpToSmallerTerm.refl (a := X) (by rw [hX]; positivity)).mul (H.div (eqUpToSmallerTerm.refl H.pos))
  rw [div_self (pow_ne_zero _ hu0), mul_one] at a4
  refine a3.trans ?_
  convert a4 using 1; field_simp
theorem norm_slope_add_mul_le (hM : 1 ≤ M) (hσ : M < σ) (hX : ‖X‖ ≤ M) (hY : ‖Y‖ ≤ M ^ 2) (hu : ‖u‖ = σ ^ 2)
    (hw : ‖w‖ = σ ^ 3) (hb : ‖b - w / u‖ ≤ M / σ) : ‖(ph X Y u w + b) * (-w / u)‖ ≤ M := by
  have h1 : 0 < σ := by linarith
  have hu0 : u ≠ 0 := norm_pos_iff.1 (by rw [hu]; positivity)
  have a : eqUpToSmallerTerm (X - u) (-u) := by
    unfold eqUpToSmallerTerm; simp only [sub_neg_eq_add, sub_add_cancel, norm_neg, hu]; nlinarith
  have hne : X - u ≠ 0 := norm_pos_iff.1 a.symm.pos
  have a1 : ‖X * w + u * Y‖ ≤ M * σ ^ 3 := by
    refine norm_add_le_of_both_le ?_ ?_ <;> simp only [norm_mul, hu, hw]
    · gcongr
    · calc _ ≤ σ ^ 2 * (M * σ) := by gcongr; nlinarith
        _ = _ := by ring
  have a2 : ‖ph X Y u w + b‖ ≤ M / σ := by
    rw [slope_add_eq_div_add_sub hu0 hne]
    refine norm_add_le_of_both_le ?_ hb
    rw [norm_div, norm_mul, a.norm, norm_neg, hu]
    calc _ ≤ M * σ ^ 3 / (σ ^ 2 * σ ^ 2) := by gcongr
      _ = _ := by field_simp
  rw [norm_mul, neg_div, norm_neg, norm_y_div_x_eq h1 hu hw]
  rwa [le_div_iff₀ h1] at a2
end
theorem cubic_second_statement_holds : V.TranslateNearOrigin := by
  intro p K _ _ _ _ _ _ hp _ _ _ f ξ η ζ c u w b C₁ hu
  have hP : p ^ 2 ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hP1 : 1 < p ^ 2 := Nat.one_lt_pow two_ne_zero hp.one_lt
  obtain ⟨M, ⟨hM, hb, hc, hd, m1, m2, m3, m4⟩, hj⟩ : ∃ M : ℝ, (1 ≤ M ∧ ‖f.b‖ ≤ M ∧ ‖f.c‖ ≤ M ∧ ‖f.d‖ ≤ M ∧ ‖u‖ ≤ M ∧ ‖w‖ ≤ M ∧ ‖b‖ ≤ M ∧ C₁ ≤ M) ∧
      ∀ j ∈ range (p ^ 2), ‖ξ j‖ ≤ M ∧ ‖η j‖ ≤ M ∧ ‖ζ j‖ ≤ M ∧ ‖ξ j - u‖⁻¹ ≤ M ∧ ‖3 * ξ j ^ 2 + 2 * f.b * ξ j + f.c‖ ≤ M := by
    apply Eventually.exists (f := atTop)
    simp only [eventually_and, eventually_all_finset, eventually_ge_atTop, and_self, implies_true]
  filter_upwards [eventually_ge_atTop ((M ^ 3) ^ 2)] with R hR x y z ⟨_, _, _, _, hz, H⟩ hT
  have px : ∀ i, x (i + (p ^ 2 : ℕ)) = x i := fun i => by simpa using (H i).1
  have py : ∀ i, y (i + (p ^ 2 : ℕ)) = y i := fun i => by simpa using (H i).2.1
  have pz : ∀ i, z (i + (p ^ 2 : ℕ)) = z i := fun i => by simpa using (H i).2.2.1
  have on : ∀ i, LiesOnCubicCurve f (x i) (y i) := fun i => (H i).2.2.2.1
  have M0 : 0 < M := by linarith
  have M2 : M ≤ M ^ 2 := le_self_pow₀ hM (by norm_num)
  have M3 : M ^ 2 ≤ M ^ 3 := pow_le_pow_right₀ hM (by norm_num)
  have M6 : M ^ 3 ≤ (M ^ 3) ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ‖tr p 2 x‖ ≤ ‖x k‖ := by
    by_contra hn
    push Not at hn
    exact lt_irrefl _ (norm_sum_lt_of_forall_lt₃ (range (p ^ 2)) (fun i => x i) ((norm_nonneg _).trans_lt (hn 0)) fun i _ => hn i)
  obtain ⟨hxy, s, s0, hX, hY⟩ := eqUpToSmallerTerm_sq_cube_of_lt_norm (on k) hb hc hd hM (by linarith)
  have hs : M ^ 3 < s := lt_of_pow_lt_pow_left₀ 2 s0.le (by linarith)
  have s1 : M < s := by linarith
  have a2 : s ≤ s ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  have a3 : s ≤ s ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have hq := norm_y_div_x_eq s0 hX hY
  have Mi : M⁻¹ ≤ M := (inv_le_one_of_one_le₀ hM).trans hM
  have N : ∀ j : ℕ, 0 < j → j < p ^ 2 → ‖x (k + j)‖ ≤ M ∧ ‖y (k + j)‖ ≤ M ^ 2 ∧ M⁻¹ ≤ ‖x (k + j) - u‖ ∧
      eqUpToSmallerTerm (∑ l ∈ range j, z (k + l)) (y k / x k) := by
    intro j j0 j1
    obtain ⟨b1, b2, b3, b4, b5⟩ := hj j (mem_range.2 j1)
    obtain ⟨c1, -, c2, c3, -⟩ := (H k).2.2.2.2 j _ j0 j1 rfl
    have n := norm_slope_sq_sub_lt_inv (on k) c1 hM (by linarith) hX hY b1 b2 b5
    rw [← c3] at n
    have e1 : ‖x (k + j)‖ ≤ M := by simpa using norm_add_le_of_both_le (n.le.trans Mi) b1
    have e2 : M⁻¹ ≤ ‖ξ j - u‖ := inv_le_of_inv_le₀ (norm_pos_iff.2 (sub_ne_zero.2 (hu j j0 j1).symm)) b4
    refine ⟨e1, norm_y_le_sq_of_norm_x_le (on _) hb hc hd hM e1, ?_, c2 ▸ eqUpToSmallerTerm_ph_add_div hM s1 hX hY b1 b2 b3⟩
    rwa [eqUpToSmallerTerm.norm (b := ξ j - u) (by unfold eqUpToSmallerTerm; simpa using n.trans_le e2)]
  have tx : eqUpToSmallerTerm (tr p 2 x) (x k) := norm_sum_period_sub_lt _ hP x px k (by linarith) fun j j0 j1 => by linarith [(N j j0 j1).1]
  have ty : eqUpToSmallerTerm (tr p 2 y) (y k) := norm_sum_period_sub_lt _ hP y py k (by linarith) fun j j0 j1 => by linarith [(N j j0 j1).2.1]
  have Z : ∀ j : ℕ, j < p ^ 2 → ‖z (k + j)‖ ≤ s := by
    have S : ∀ j : ℕ, j ≤ p ^ 2 → ‖∑ l ∈ range j, z (k + l)‖ ≤ s := by
      intro j j1
      rcases j.eq_zero_or_pos with rfl | j0
      · simpa using s0.le
      rcases j1.eq_or_lt with rfl | j1
      · rw [sum_range_periodic_natCast_add _ z pz, show ∑ j ∈ range (p ^ 2), z j = c from hz]
        linarith [IsUltrametricDist.norm_natCast_le_one K c]
      · rw [(N j j0 j1).2.2.2.norm, hq]
    intro j j1
    simpa [sum_range_succ] using norm_sub_le_of_norm_le_of_norm_le₂ (S (j + 1) j1) (S j j1.le)
  rw [tx.norm, hX]
  refine ⟨fun i => ?_, fun u w b a n on' hU hB n0 => ?_⟩
  · obtain ⟨j, j1, h⟩ := exists_lt_periodic_eq_add _ hP k i
    rw [h x px, h y py, h z pz]
    refine ⟨?_, by gcongr; exact Z j j1, ?_⟩
    · rcases j.eq_zero_or_pos with rfl | j0
      · intro e
        simp only [Nat.cast_zero, add_zero] at e
        rw [e] at hX; linarith
      · exact sub_ne_zero.1 (norm_pos_iff.1 ((inv_pos.2 M0).trans_le (N j j0 j1).2.2.1))
    · gcongr
      rcases j.eq_zero_or_pos with rfl | j0
      · simp only [Nat.cast_zero, add_zero]
        rw [(eqUpToSmallerTerm_ph_add_div hM s1 hX hY m1 m2 m3).norm, hq]
      · obtain ⟨-, c1, c2, -⟩ := N j j0 j1
        refine norm_add_le_of_both_le ?_ (by linarith)
        unfold ph; rw [norm_div]
        calc _ ≤ M ^ 2 / M⁻¹ := by gcongr; exact norm_add_le_of_both_le c1 (by linarith)
          _ = M ^ 3 := by field_simp
          _ ≤ s := hs.le
  obtain ⟨huw, σ, σ0, hU', hW⟩ := eqUpToSmallerTerm_sq_cube_of_lt_norm on' hb hc hd hM (by linarith)
  have hσ : s < σ := lt_of_pow_lt_pow_left₀ 2 σ0.le (by linarith)
  have hB' : ‖b - w / u‖ ≤ M / σ := by
    rw [show ‖u / w‖ = σ⁻¹ by rw [← inv_div, norm_inv, norm_y_div_x_eq σ0 hU' hW]] at hB
    exact hB.trans (by rw [div_eq_mul_inv]; gcongr)
  set S := tr p 2 x / tr p 2 y
  have hS : eqUpToSmallerTerm S (x k / y k) := tx.div ty
  have nS : ‖S‖ = s⁻¹ := by rw [hS.norm, ← inv_div, norm_inv, hq]
  have x0 : x k ≠ 0 := norm_pos_iff.1 tx.pos
  have y0 : y k ≠ 0 := norm_pos_iff.1 ty.pos
  have na : ‖(a : K)‖ < s := by linarith [IsUltrametricDist.norm_intCast_le_one K a]
  let F : ℤ → K := fun i => ((ph (x i) (y i) u w + b) * (-w / u) * S ^ 2) ^ n * ((z i + a) * S)
  have e : tr p 2 (fun i => (ph (x i) (y i) u w + b) ^ n * (z i + a)) * (-w / u) ^ n * S ^ (2 * n + 1) = ∑ i ∈ range (p ^ 2), F i := by
    unfold tr
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    simp only [F, mul_pow]; ring
  have t1 : ‖∑ i ∈ range (p ^ 2), F i - F k‖ < 1 := by
    refine norm_sum_period_sub_lt _ hP F (fun i => by simp only [F, px, py, pz]) k one_pos fun j j0 j1 => ?_
    obtain ⟨c1, c2, -⟩ := N j j0 j1
    have l := norm_slope_add_mul_le hM (by linarith) c1 c2 hU' hW hB'
    simp only [F]
    rw [norm_mul, norm_pow]
    refine mul_lt_one_of_nonneg_of_lt_one_left (by positivity) (pow_lt_one₀ (norm_nonneg _) ?_ n0) ?_
    · rw [norm_mul, norm_pow, nS, inv_pow, ← div_eq_mul_inv, div_lt_one (by positivity)]; linarith
    · rw [norm_mul, nS, ← div_eq_mul_inv, div_le_one s0]; exact norm_add_le_of_both_le (Z j j1) na.le
  have t2 : eqUpToSmallerTerm (F k) 1 := by
    have u1 := (eqUpToSmallerTerm_slope_add_mul hM s1 hσ hX hY hU' hW huw hB').mul (hS.pow 2)
    have u2 := (hxy.symm.div (eqUpToSmallerTerm.refl hxy.symm.pos))
    rw [div_self (pow_ne_zero _ y0)] at u2
    rw [show x k * (x k / y k) ^ 2 = x k ^ 3 / y k ^ 2 by ring] at u1
    have u3 : eqUpToSmallerTerm (z k) (y k / x k) := by simpa using (N 1 one_pos hP1).2.2.2
    have u4 := (u3.add (e := (a : K)) (by rwa [hq])).mul hS
    rw [show y k / x k * (x k / y k) = 1 by field_simp] at u4
    simpa only [one_pow, mul_one] using ((u1.trans u2).pow n).mul u4
  rw [e]
  simpa using norm_add_lt_of_both_lt t1 (show ‖F k - 1‖ < 1 by simpa only [eqUpToSmallerTerm, norm_one] using t2)
end ProPGrothendieck.CurveTowers.U
