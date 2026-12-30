import Gln.GaussianModel.AllRanks.EntryTimes.SmoothedBalls.ApproximateValues
import Gln.GaussianModel.AllRanks.EntryTimes.StoppingTime

noncomputable section

namespace Grand.Entry

open MeasureTheory 𝔸 Set Real
open scoped SchwartzMap

variable {n : ℕ} {c : Chain n}

theorem le_integral_of_growth {m g : ℝ → ℝ} {A τ l r₀ a : ℝ} (hl : 0 < l) (im : IntegrableOn (fun r => m r - 1) (Iic r₀))
    (ig : IntegrableOn g (Ioi τ)) (pos : ∀ r, 0 ≤ g r) (hA : 0 ≤ A) (early : ∀ r ≤ τ, m r ≤ 1 + A) (step : ∀ r, m r ≤ m (r - l) + g r)
    (large : ∀ r ∈ Ioc r₀ (r₀ + l), a ≤ m r) : (a - 1 - A) * l ≤ ∫ r in Ioi τ, g r := by
  have i : Integrable ((Iic r₀).indicator fun r => max (m r - 1 - A) 0) := (integrable_indicator_iff measurableSet_Iic).2 <|
    Integrable.mono im ((im.1.sub aestronglyMeasurable_const).sup aestronglyMeasurable_const) (.of_forall fun r => by simp only [norm_eq_abs]; grind)
  have := ((hasTotal_integral i).add (((hasTotal_step (r₀ + l)).sub (hasTotal_step r₀)).mul (a - 1 - A))).mono
    ((hasTotal_integral (i.comp_sub_right l)).add (hasTotal_integral (ig.integrable_indicator measurableSet_Ioi))) (by simp) fun r => by
      specialize pos r; specialize early r; specialize step r; specialize large r
      simp only [indicator, mem_Iic, mem_Ioi, mem_Ioc, Pi.one_apply] at large ⊢
      split_ifs <;> grind
  rwa [integral_sub_right_eq_self, add_le_add_iff_left, integral_indicator measurableSet_Ioi, add_sub_cancel_left] at this

theorem Blurred.mass_le (B : Blurred c) {φ : Test (Fin n) ℝ} (pos : ∀ x, 0 ≤ φ x) {r r' : ℝ} (l : r ≤ r') (l' : r' ≤ r + c.z * log 2) :
    c.mass 1 r φ ≤ 2 ^ n * c.mass 1 r' φ := by
  refine hasSum_le (fun t => ?_) (B.hasSum r φ) ((B.hasSum r' φ).mul_left _)
  rw [Blurred.share, Blurred.share, mul_left_comm]
  refine mul_le_mul ?_ (smear_le B.z_pos pos l l' _) (smear_nonneg pos _) (exp_nonneg _)
  have := B.z_pos
  simp only [neg_mul, Blurred.size]
  gcongr

theorem mass_double (p : 0 < c.z) (r) : c.mass 1 r (bump (round _ 2) 2 0) = c.mass 1 (r - c.z * log 2) (bump (round _ 1) 1 0) := by
  rw [← mass_of_pos p (2 * 1), c.mass_mul 1 two_ne_zero, c.anomaly_nat two_ne_zero, atom_zp_eq_zero_of_z_pos p]
  congr 1
  · simp [sub_eq_add_neg]
  ext x
  classical simp [Chain.shrink_apply, bump_apply, indicator, smul_mem_lattice_iff, round_apply two_ne_zero, ← Rat.cast_smul_eq_qsmul ℝ]

variable (n) in
theorem exists_mass_le (k : ℕ) : ∃ C ≥ 1, ∀ {c : Chain n} (B : Blurred c) {h τ : ℝ}, Gauged c k h → spread c τ ≤ 3 → B.Apart τ 1 3 1 →
    c.z ≤ h → -τ ≤ h → ∀ r, c.z * c.mass 1 r (bump (round _ 1) 1 0) ≤ C * h := by
  obtain ⟨C, hC, H⟩ := exists_tail n
  obtain ⟨f, even, supp, int, f0, le, cos⟩ := exists_excess (Euc (Fin n))
  have b₁ := isBump_round (E := Euc (Fin n)) one_pos
  have b₂ := isBump_round (E := Euc (Fin n)) two_pos
  have int' : ∫ x, bump f 1 0 x = 0 := by simp [bump_zero, Test.integral_cell, int]
  have pos (ξ) : 0 ≤ Test.mirror (bump f 1 0) ξ := by
    rw [mirror_cell even]
    exact mul_nonneg (by positivity) (by split_ifs; exacts [(cos _).1, le_rfl])
  have pos' (ξ) : 0 ≤ Test.mirror (bump (round _ 2) 2 0 + bump f 1 0 - bump (round _ 1) 1 0) ξ := by
    have := (cos ((-2 * π) • innerSL ℝ (real ξ))).2
    have := b₂.definite ((-2 * π) • innerSL ℝ (real ξ))
    simp only [map_add, map_sub, Test.add_apply, Test.sub_apply, mirror_cell even, mirror_cell b₁.even, mirror_cell b₂.even]
    by_cases m : finite ξ ∈ lattice (Fin n) ((1 : ℕ) : ℚ)⁻¹
    · simp only [ite_eq_left m, ite_eq_left (lattice_inv_le (one_dvd 2) two_ne_zero m)]
      simp only [finrank_euclideanSpace_fin, Nat.cast_one, one_pow, inv_one, Nat.cast_ofNat] at *
      linarith
    · simp only [ite_eq_right m, add_sub_cancel_right]
      positivity
  obtain ⟨K, hK, mean⟩ := exists_mean_sub_le f
  refine ⟨max 1 (2 ^ n * (1 + C + ((bump f 1 0).gauge k + f 0 + (C + K * 3) * 2) / log 2)), le_max_left .., fun {c} B h τ g sp ap zh τh r => ?_⟩
  have p := B.z_pos
  have early {f : 𝓢(Euc (Fin n), ℝ)} (le : ∀ u, |f u| ≤ 1) (supp : ∀ u, 3 ≤ ‖u‖ → f u = 0) {r} (l : r ≤ τ) :
      |c.mass 1 r (bump f 1 0) - ∫ v, f v ∂BallForms.gauss (blur c r)| ≤ C * exp ((r - τ) / c.z) := by
    simpa using H B {0} three_pos (lives_bump le supp 0) sp ap le_rfl (fun t m => ap t (by simpa using m)) l
  have ig := c.integrableOn_Ioi 1 τ int'
  have h₁ := (((hasTotal_step τ).mul (f 0)).add (hasTotal_integral (ig.integrable_indicator measurableSet_Ioi))).le (τ := τ) (K := C + K * 3)
    ((hasTotal_mass c 1 int').congr (fun _ => rfl) (by simp) rfl) p (fun r l => by
      have := mean (blur_nonneg c r) zero_le_one
      grw [← spread, spread_eq c r τ, sp] at this
      simp only [one_smul] at this
      rw [indicator_of_mem (mem_Iic.2 l), indicator_of_notMem (by simpa), Pi.one_apply]
      linarith [neg_le_of_abs_le this, neg_le_of_abs_le (early le supp l)])
    fun r l => by rw [indicator_of_mem (mem_Ioi.2 l), indicator_of_notMem (by simpa)]; simp; positivity
  have h₂ := le_integral_of_growth (m := fun r => c.mass 1 r (bump (round _ 1) 1 0)) (l := c.z * log 2) (r₀ := r)
    (a := c.mass 1 r (bump (round _ 1) 1 0) / 2 ^ n) (by positivity)
    (by simpa [b₁.zero] using c.integrableOn_Iic 1 (τ := r) (by simp [c.times_of_z_pos _ p]) (bump (round _ 1) 1 0)) ig
    (fun r => c.mass_nonneg_of_mirror 1 r pos) hC.le (fun r l => by
      have := le_of_abs_le (early b₁.abs_le (fun u h => b₁.support (by linarith)) l)
      grw [l, b₁.mean_le_one (·)] at this
      simpa [add_comm] using this)
    (fun r => by simpa [mass_double p] using c.mass_nonneg_of_mirror 1 r pos')
    fun r' m => (div_le_iff₀' (by positivity)).2 (B.mass_le (b₁.bump_nonneg 0) m.1.le m.2)
  have : (c.mass 1 r (bump (round _ 1) 1 0) / 2 ^ n - 1 - C) * c.z ≤ ((bump f 1 0).gauge k + f 0 + (C + K * 3) * 2) / log 2 * h := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    grw [integral_indicator measurableSet_Ioi, zh] at h₁
    linarith [le_of_abs_le (g.le (bump f 1 0)), c.tailPart_nonneg int' fun ξ _ => pos ξ, mul_le_mul_of_nonneg_left τh f0]
  have := g.pos
  grw [← le_max_right, mul_assoc, ← div_le_iff₀' (by positivity), mul_div_assoc]
  nlinarith

theorem Sparse.mono {ν ν' : ℝ} (S : Sparse c ν) (l : ν ≤ ν') : Sparse c ν' :=
  ⟨S.one_le.trans l, fun r hw wM h => (S.le r hw wM h).trans (by gcongr)⟩

variable (n) in
theorem exists_sparse_of_gauged (k : ℕ) : ∃ C > 0, ∀ {c : Chain n} {h : ℝ}, Gauged c k h → 0 < c.z → Sparse c (C * h / c.z) := by
  obtain ⟨C₁, h₁, H₁⟩ := exists_mass_le n k
  obtain ⟨C₂, h₂, H₂⟩ := exists_sparse n
  obtain ⟨C₃, h₃, H₃⟩ := exists_entry_le n
  obtain ⟨C₄, h₄, H₄⟩ := exists_abs_entry_le n k
  obtain ⟨C₅, h₅, H₅⟩ := exists_z_le n k
  obtain ⟨d, hd⟩ := exists_nat_ge (max 1 (2 * C₃ * (1 + log (6 / 1)) * C₂ * C₁))
  obtain ⟨d₁, d₂⟩ := max_le_iff.1 hd
  refine ⟨C₂ * C₁ * 2 * (1 + (1 + C₃) * C₅ + C₄ * (d * 6) ^ (3 * k)), by positivity, fun {c h} g p => ?_⟩
  obtain ⟨A⟩ : Nonempty (Atoms c (.of 6 1)) := inferInstance
  obtain ⟨L⟩ := A.nonempty_lift p
  obtain ⟨-, sp, m⟩ := (A.le_stop (w := 6) (by simp)).1 le_rfl
  obtain ⟨x, hx, ent⟩ := A.exists_entered (w := 6) dvd_rfl (by simp)
  have hh := g.pos
  obtain ⟨Y, Y₁, Y₂, e⟩ : ∃ Y, h + c.z ≤ Y ∧ c.z - A.stop 6 ≤ Y ∧ (Y = h + c.z ∨ Y = c.z - A.stop 6) := ⟨_, le_max_left .., le_max_right .., max_choice ..⟩
  have hY : 0 < Y := by linarith
  have l₁ : c.z * log 2⁻¹ ≤ 0 := by simp; positivity
  have l₂ : -c.z ≤ c.z * log 2⁻¹ := by rw [log_inv]; nlinarith only [p, log_two_lt_d9]
  have S := H₂ (S := C₁ * Y / c.z) L.toBlurred ((one_le_div p).2 (by nlinarith only [h₁, Y₁, hh, hY])) fun r => (le_div_iff₀' p).2 <|
    H₁ L.toBlurred (τ := A.stop 6 + c.z * log 2⁻¹) ⟨hY, fun φ => (g.le φ).trans (mul_le_mul_of_nonneg_left (by linarith) (φ.gauge_nonneg k))⟩
      (by rw [spread_add p (by simp)]; linarith) (by simpa using L.apart (τ := A.stop 6 + c.z * log 2⁻¹) (w := 3) (m.mono (by linarith) (by norm_num)) one_ne_zero)
      (by linarith) (by linarith) r
  have up := H₃ A p S one_pos d₁ (m.mono le_rfl (by norm_num)) ent (not_within_of_shell hx (by norm_num))
  have low := neg_le_of_abs_le (H₄ (d := d) (R := d * 6) (x := x) g (by rintro rfl; norm_num at d₁) one_pos le_rfl (by linarith) (by simp)
    (by linarith [norm_le_of_shell hx]))
  have : C₃ * (1 / d) * (1 + log⁺ (spread c (A.stop 6) / 1)) * (C₂ * (C₁ * Y / c.z) * c.z) ≤ Y / 2 := by
    grw [posLog_spread_le one_pos (by simp) sp]
    field_simp at d₂ ⊢
    linarith
  have : Y ≤ 2 * (h + (1 + C₃) * c.z + C₄ * (d * 6) ^ (3 * k) * h) := by
    obtain e | e := e <;> linarith [cap_le c 1 (A.stop 6), mul_pos h₃ p, show 0 ≤ C₄ * (d * 6) ^ (3 * k) * h by positivity]
  refine S.mono ?_
  rw [← mul_div_assoc]
  gcongr ?_ / _
  grw [this, H₅ g]
  exact le_of_eq (by ring)

end Grand.Entry
