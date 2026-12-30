import Gln.GaussianModel.FormsAsCovers.Boundary.UnitHalves.CutDivisor

noncomputable section
namespace FormsAsCovers.Boundary.Half
open Real Grand Grand.Entry Grand.Limit Grand.𝔸 Set Filter Topology
open FormsAsCovers.Infinity.Patch hiding HasUnits exists_stop
variable {n : ℕ} {c : Chain n} {w δ τ R : ℝ}

theorem runs_of_le (B : (atomsOf c 1).Lift) (hR : 0 < R) (l : τ ≤ stopTime c R) (s : spread c τ ≤ δ) : Runs B.toBlurred δ R τ := by
  refine ⟨s, fun m z => ?_⟩
  have := B.apart (w := R / 2) (((le_stopTime hR 1).1 l).2.2.mono le_rfl (by linarith)) one_ne_zero (B.int m)
    ((map_ne_zero_iff _ B.int_injective).2 z) (by rw [map_zero, sub_zero]; exact B.mem_lattice.2 ⟨m, by ext; simp [Blurred.int]⟩)
  simpa [size_int, one_le_div (exp_pos _), mul_div_cancel₀, addr] using this

theorem le_of_runs (B : (atomsOf c 1).Lift) (hδ : 0 < δ) (h : Runs B.toBlurred δ (2 * δ) τ) : τ ≤ stopTime c δ := by
  refine (le_stopTime hδ 1).2 ⟨by simp [c.times_of_z_pos _ B.z_pos], h.1, fun a z near => ?_⟩
  have e := B.norm_root z
  have := h.2.apart 1 (B.emb a) (fun z => (exp_pos _).ne (by simpa [z] using e)) (by simpa [near.1, Window.inCell_zero] using B.inCell a)
  have r := near.2
  simp only [B.size_emb z, one_le_exp_iff, le_div_iff₀ B.z_pos, B.real_eq, map_zero, Prod.fst_zero] at this r
  rcases this with h | h <;> linarith

variable (n) in
structure Late (w : ℝ) (T : Chain n → ℝ) : Prop where
  convex {P : Type} [Divisors P] {c : P → Chain n} : HasUnits c → IsConvex fun p => -T (c p)
  le {P : Type} [Divisors P] {c : P → Chain n} : HasUnits c → ∃ Z, Tiny c Z ∧ ∀ p, stopTime (c p) w ≤ T (c p) + Z p

theorem stopTime_sub_le_cap (hδ : 0 < δ) (l : δ ≤ w) : stopTime c w - c.z * log (w / δ) ≤ cap c δ (stopTime c w) :=
  sub_le_cap hδ l ((le_stopTime (hδ.trans_le l) 1).1 le_rfl).2.1

theorem exists_blurred (hn : n ≠ 0) (hw : 0 < w) : ∃ T, Late n w T ∧ ∃ r > 0, ∃ C, ∀ c, 0 < c.z → T c ≤ stopTime c r + C * c.z := by
  obtain ⟨S⟩ : Nonempty (Stencil (n + n + 2 + 1)) := inferInstance
  obtain ⟨D, hD, hm⟩ : ∃ D : ℕ, 0 < D ∧ ∀ i, |S.m i| < D := ((eventually_gt_atTop 0).and
    (eventually_all.2 fun i => tendsto_natCast_atTop_atTop.eventually_gt_atTop _)).exists
  have : NeZero D := ⟨hD.ne'⟩
  have o : (1 : ℝ) ≤ D := mod_cast hD
  obtain ⟨R, hR, e⟩ : ∃ R > 0, w = (D + 1) * R * D := ⟨w / D / (D + 1), by positivity, by field_simp⟩
  have Rw : R ≤ w := by grw [e, ← o, ← o]; linarith
  obtain ⟨δ, hδ, r, δr, rR, C, H⟩ := exists_stop hn S hD hm hR
  have fin {c : Chain n} (B : (atomsOf c 1).Lift) (R) : ∃ θ > 0, Free (wt B.toBlurred) (addr B.toBlurred) θ R :=
    ⟨_, exp_pos _, (runs_of_le B (R := max R 1) (by positivity) le_rfl le_rfl).2.mono le_rfl (le_max_left ..)⟩
  have mem : ∀ u ∈ S.levelPointsAwayFromOrigin n D δ r, finite u ∈ lattice (Fin n) (D : ℚ)⁻¹ ∧ ‖real u‖ ≤ r := fun u ⟨h, l, _⟩ =>
    ⟨by rwa [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, smul_mem_lattice_iff (NeZero.ne _), mul_one] at h, l⟩
  refine ⟨fun c => sInf (S.time c δ '' S.levelPointsAwayFromOrigin n D δ r), ⟨fun h => (h.gaps S.c S.m _ 1 D mem).1, fun {P _ c} h => ?_⟩, δ, hδ, C, fun c p => ?_⟩
  swap
  · obtain ⟨B⟩ := (atomsOf c 1).nonempty_lift p
    exact sub_le_iff_le_add.1 (le_of_runs B hδ (H c _ (fin B)).2)
  refine ⟨_, ((Tiny.fibre hD.ne').mul D).add (tiny_z.mul (C + log (w / R) + log (R / δ))), fun p => ?_⟩
  have g := isGauged h p
  generalize c p = c at g
  obtain s | p := z_cases c
  swap
  · obtain ⟨B⟩ := (atomsOf c 1).nonempty_lift p
    nlinarith [(H c _ (fin B)).1 _ (runs_of_le B hR (cap_le c δ _) (spread_cap_le hδ _)), stopTime_anti (c := c) hR Rw,
      stopTime_sub_le_cap (c := c) (w := R) hδ (by linarith), fibre_nonneg c D]
  rw [s, mul_zero, add_zero, ← sub_le_iff_le_add]
  obtain ⟨u, hu⟩ := exists_norm c (w := 2 * δ) (by positivity)
  refine le_csInf ⟨_, vec u 0, ⟨by rw [map_nsmul]; simp, by simpa [hu], fun i _ => ?_⟩, rfl⟩ (forall_mem_image.2 fun u hu => ?_)
  · rw [map_zsmul, real_vec, norm_zsmul ℝ, hu]
    exact le_mul_of_one_le_left (by positivity) (by rw [norm_eq_abs]; exact mod_cast Int.one_le_abs (S.ne_zero i))
  refine le_time_of_sharp S (by simp) g s hδ (w := w) (by linarith) (sub_le_self _ (by have := fibre_nonneg c D; positivity)) (mem u hu).1
    fun i a f near => ?_
  have z : a ≠ 0 := by
    rintro rfl
    simp only [site, map_zero, Window.point_zero, zero_sub, map_neg, neg_mem_iff, norm_neg] at f near
    linarith [hu.2.2 i f]
  refine ⟨z, sub_le_iff_le_add.2 (stopTime_le_time hw g z ?_)⟩
  grw [← real_site, ← sub_add_cancel (site a) (S.m i • u), map_add, norm_add_le, near, map_zsmul, norm_zsmul ℝ, hu.2.1, norm_eq_abs,
    show |(S.m i : ℝ)| ≤ D from mod_cast (hm i).le, rR, e, mul_div_cancel_right₀ _ (by positivity)] <;> linarith

theorem exists_sharp (hw : 0 < w) : ∃ T, Late n w T ∧ ∀ c, c.z = 0 → T c ≤ stopTime c (w / 2) := by
  have hδ : 0 < w / 24 := by positivity
  have low {P : Type} [Divisors P] {c : P → Chain n} (h : HasUnits c) : ∃ C, ∀ p, ∀ x ∈ shell n (.of 6 1) (w / 2),
      stopTime (c p) w - C * (c p).z ≤ entry (c p) (.of 6 1) 1 (w / 24) x := by
    obtain ⟨k, K, H⟩ := h.bound
    obtain ⟨C, E⟩ := (eventually_estimates n k K).exists
    refine ⟨C + 2 + log (w / (w / 24)), fun p x m => ?_⟩
    have := (E (c p) _ (majorant_pos p) (H · p)).le_entry_shell (atomsOf _ 6) one_ne_zero hδ (by linarith) m
    rw [mul_div_cancel₀ _ two_ne_zero, stop_atomsOf, fibreWeight_one] at this
    linarith [stopTime_sub_le_cap (c := c p) (w := w) hδ (by linarith)]
  classical
  let T (c : Chain n) := least c (.of 6 1) 1 (w / 24) (shell n _ (w / 2))
  have eq {P : Type} [Divisors P] {c : P → Chain n} (h : HasUnits c) (p : P) :
      (if (c p).z = 0 then min (T (c p)) (stopTime (c p) (w / 2)) else T (c p)) = T (c p) := by
    refine ite_eq_right_iff.2 fun s => min_eq_left ?_
    obtain ⟨C, H⟩ := low h
    obtain ⟨x, m, e⟩ := (atomsOf (c p) 6).exists_entered (by simp) (half_pos hw)
    rw [stop_atomsOf] at e
    exact (csInf_le ⟨_, forall_mem_image.2 (H p)⟩ ⟨x, m, rfl⟩).trans (Atoms.entry_le_of_sharp _ s hδ
      (((le_stopTime (half_pos hw) 6).1 le_rfl).2.2.mono le_rfl (by linarith)) e (not_within_of_shell m (by linarith)))
  refine ⟨fun c => if c.z = 0 then min (T c) (stopTime c (w / 2)) else T c, ⟨fun h => ?_, fun {P _ c} h => ?_⟩, fun c s => by simp [s]⟩ <;>
    simp only [eq h]
  · refine (h.gaps (ι := Unit) 1 1 (round _ (w / 24)) 1 6 (U := (Window.of 6 1).point '' shell n _ (w / 2))
      (forall_mem_image.2 fun x m => ⟨(Window.inCell_lift x.2).mem, norm_le_of_shell m⟩)).1.congr fun p => ?_
    simp [T, least, image_image, entry_one]
  · obtain ⟨C, H⟩ := low h
    exact ⟨_, tiny_z.mul C, fun p => sub_le_iff_le_add.1 (le_csInf ((nonempty_shell (c p) (half_pos hw).le).image _) (forall_mem_image.2 (H p)))⟩

theorem exists_isCut (hn : n ≠ 0) (hw : 0 < w) : ∃ T : Chain n → ℝ, IsCut w T := by
  obtain ⟨S, a, r, hr, C, A⟩ := exists_blurred hn hw
  obtain ⟨T, b, B⟩ := exists_sharp (n := n) hw
  obtain ⟨ρ, hρ, l, l'⟩ : ∃ ρ > 0, ρ ≤ r ∧ ρ ≤ w / 2 := ⟨min r (w / 2), by positivity, min_le_left .., min_le_right ..⟩
  have l'' := l'.trans (half_le_self hw.le)
  have up (c : Chain n) : min (S c) (T c) ≤ stopTime c ρ + (C + log (r / ρ)) * c.z := by
    obtain s | p := z_cases c
    · grw [min_le_right, B c s, stopTime_anti hρ l']; simp [s]
    · grw [min_le_left, A c p, stopTime_anti hρ l]; linarith
  refine ⟨fun c => max (stopTime c w - log (w / ρ) * c.z) (min (min (S c) (T c)) (stopTime c ρ)), ⟨_, fun c => le_max_left ..⟩,
    ⟨ρ, hρ, fun c => max_le (by linarith [stopTime_anti (c := c) hρ l'']) (min_le_right ..)⟩, fun {P _ c} h => ?_⟩
  obtain ⟨Y, y, hY⟩ := a.le h
  obtain ⟨Z, z, hZ⟩ := b.le h
  refine ⟨_, (a.convex h).max (b.convex h), (((y.abs.add z.abs).add (tiny_z.mul (C + log (r / ρ))).abs).add (tiny_z.mul (log (w / ρ))).abs).of_le
    fun p => ?_⟩
  have := hY p
  have := hZ p
  have := up (c p)
  rw [max_neg_neg, abs_le]
  have : stopTime (c p) w ≤ min (S (c p)) (T (c p)) + (|Y p| + |Z p|) := by grind
  have := add_nonneg (abs_nonneg (Y p)) (abs_nonneg (Z p))
  generalize min (S (c p)) (T (c p)) = x, |Y p| + |Z p| = y, (C + log (r / ρ)) * (c p).z = u, log (w / ρ) * (c p).z = v at *
  clear A B up hY hZ
  grind

end FormsAsCovers.Boundary.Half
