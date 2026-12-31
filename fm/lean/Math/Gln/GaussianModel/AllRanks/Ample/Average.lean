import Gln.GaussianModel.AllRanks.Ample.ThinWindow
noncomputable section
namespace Grand.Ample.Inner
open Limit Entry Real 𝔸
open scoped SchwartzMap
variable {n d D : ℕ} {c : Chain n} {N : Window} {κ r t K W w : ℝ} (ψ : 𝓢(Euc (Fin n), ℝ))

theorem le_cap_of_moderate (A : Atoms c N) (m : t ∈ c.times N.mod) (h : Moderate r (c.ball N t)) (p : 0 < r) (K1 : 1 ≤ K) (hW : r * K ≤ W) (hw : W ≤ w)
    {j : ℕ} (dv : 6 ^ j ∣ N.size) (l : r * (K + w) < 2 ^ j) : t + log K * c.z ≤ cap c W (A.stop w) := by
  obtain ⟨d, hd, dv, l⟩ : ∃ d : ℕ, ¬c.leg ∣ d ∧ d ∣ N.size ∧ r * (K + w) < d := by
    by_cases e : c.leg ∣ 2
    · exact ⟨3 ^ j, fun k => c.leg_prime.not_dvd_one (Nat.dvd_sub (c.leg_prime.dvd_of_dvd_pow k) e), (pow_dvd_pow_of_dvd (by simp) j).trans dv,
        l.trans_le (by push_cast; gcongr; norm_num)⟩
    · exact ⟨2 ^ j, mt c.leg_prime.dvd_of_dvd_pow e, (pow_dvd_pow_of_dvd (by simp) j).trans dv, by simpa⟩
  obtain ⟨s, h⟩ := (A.moderate_iff m).1 h
  have W0 : 0 < W := lt_of_lt_of_le (by positivity) hW
  have w0 := W0.trans_le hw
  have d0 : (0 : ℝ) < d := lt_trans (by positivity) l
  replace s : spread c (t + log K * c.z) ≤ W := by
    by_cases e : c.z = 0
    · simp [spread_of_sharp e, W0.le]
    · grw [spread_eq c _ t, add_sub_cancel_left, mul_div_cancel_right₀ _ e, exp_log (by positivity), s, mul_comm, hW]
  have few (a : A) (ne : a ≠ 0) (k : Within w (A.addr a) 0) : t + log K * c.z < A.time a := lt_of_not_ge fun le => by
    obtain ⟨a, rfl, e⟩ := A.exists_smul_eq hd dv ne k.1
    obtain ⟨u, v⟩ := (time_le_iff A (t := t) (a := a) (ρ := K / d) (by positivity)).1 fun _ => by rw [log_div (by positivity) d0.ne']; linarith
    have b : ‖(A.addr a).1‖ ≤ w / d := (le_div_iff₀' d0).2 (by simpa [← Nat.cast_smul_eq_nsmul ℝ, norm_smul] using k.2)
    have := h a u fun f => (A.isOfFinAddOrder_iff.1 (f.nsmul (n := d))).elim ne fun f => ne (A.injective f.1 ((Prod.ext f.2 k.1).trans (map_zero _).symm))
    grw [Atoms.length, v, b, show √((K / d) ^ 2 + (w / d) ^ 2) ≤ K / d + w / d from sqrt_le_iff.2 ⟨by positivity, by linarith [show 0 ≤ K / d * (w / d) by positivity]⟩,
      ← add_div, le_div_iff₀ d0, inv_mul_le_iff₀ p] at this
    linarith
  refine (le_cap W0).2 ⟨(A.le_stop w0).2 ⟨?_, s.trans hw, fun a ne k => (few a ne k).le⟩, s⟩
  rcases c.z_nonneg.eq_or_lt' with e | e
  exacts [fun _ k => c.isLowerSet_times _ (le_of_lt (by simpa [e] using k)) m, by simp [c.times_of_z_pos _ e]]

theorem tsum_age (A : Atoms c N) (p : 0 < w) (l : t + c.z ≤ A.stop w) {F : Euc (Fin n) → ℝ} (h : ∀ u, F u ≠ 0 → 2 * ‖u‖ ≤ w) :
    ∑' a, F (A.addr a).1 * A.age t a = ∑ a, F (spot A w a) * A.age t (first A w a) := by
  have ne {a} (k : F (A.addr a).1 * A.age t a ≠ 0) : a ≠ 0 ∧ A.time a < t := by simpa [Atoms.age] using right_ne_zero_of_mul k
  rw [← tsum_fintype (L := .unconditional _)]
  refine tsum_eq_tsum_of_ne_zero_bij (first A w ·) (fun a b e => Subtype.ext ?_) (fun a k => ?_) fun _ => rfl
  · exact (first_spec A (ne a.2).1).1.symm.trans ((congrArg (fun x => (A.addr x).2) e).trans (first_spec A (ne b.2).1).1)
  · have e := first_eq A p (h _ (left_ne_zero_of_mul k)) fun _ => by linarith [(ne k).2]
    exact ⟨⟨(A.addr a).2, by rwa [Function.mem_support, spot, e]⟩, e⟩

def average (κ : ℝ) (D : ℕ) : Test (Fin n) ℝ := Test.cell (stretch κ ψ) 0 (D : ℚ)⁻¹

open Classical in
theorem average_apply (p : 0 < κ) (ne : D ≠ 0) (x) : average ψ κ D x = if finite x ∈ lattice _ (D : ℚ)⁻¹ then ψ (κ⁻¹ • real x) else 0 := by
  rw [average, Test.cell_apply _ _ (by simpa), stretch_apply p.ne']; simp only [sub_zero]

theorem average_zero (p : 0 < κ) (ne : D ≠ 0) : average ψ κ D 0 = ψ 0 := by simp [average_apply ψ p ne]

theorem average_point (p : 0 < κ) (x : N.Point n) : average ψ κ N.den (N.point x) = ψ (κ⁻¹ • x.1) :=
  (average_apply ψ p (NeZero.ne _) _).trans (ite_eq_left (Window.exists_inCell.1 ⟨_, Window.inCell_lift x.2⟩))

theorem fits_average (p : 0 < κ) (N : Window) : N.Fits (average ψ κ N.den) := by
  classical
  refine ⟨fun k => of_not_not fun e => k ((average_apply ψ p (NeZero.ne _) _).trans (ite_eq_right e)), fun e k => ?_⟩
  have := (lattice _ (N.den : ℚ)⁻¹).add_mem_cancel_left (y := finite ‹_›) (Window.exists_inCell.1 ⟨0, Window.inCell_zero.2 k⟩)
  rw [sub_add_cancel] at this
  simp only [average_apply ψ p (NeZero.ne N.den), e, this]

theorem shrink_average (p : 0 < κ) (ne : D ≠ 0) (hd : d ≠ 0) : Chain.shrink d (average ψ κ D) = average ψ (κ / d) (D * d) := by
  ext x
  rw [Chain.shrink_apply (by simpa), average_apply ψ p ne, average_apply ψ (by positivity) (by positivity), LinearMap.map_smul, LinearMap.map_smul]
  congr 1
  · simp only [mem_lattice, mem_multiples_iff (q := (D : ℚ)⁻¹) (by simpa), mem_multiples_iff (q := ((D * d : ℕ) : ℚ)⁻¹) (by positivity)]; simp [mul_smul]
  · rw [Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_div, inv_mul_eq_div]

variable {ι : Type} {R κ : ι → ℝ}

theorem bounded_average (h : Bounded R κ) (p : ∀ i, 1 ≤ κ i) (D : ι → ℕ) (k) : Bounded R fun i => (average ψ (κ i) (D i)).seminorm k :=
  have := Bounded.inv_of_le (R := R) one_pos p
  Bounded.of_nonneg (by fun_prop) (fun _ => Test.seminorm_nonneg ..) fun i => (Test.seminorm_cell_le ..).trans
    (size_stretch_le (f := ψ) (a := 0) (one_pos.trans_le (p i)) (by simp [stretch_apply (one_pos.trans_le (p i)).ne']) k)

theorem negligible_tail (h : Bounded R κ) (p : ∀ i, 1 ≤ κ i) (C : ℕ) : ∃ η : ι → ℝ, Negligible R η ∧
    ∀ i u, (1 + ‖u‖) ^ C * |ψ ((κ i)⁻¹ • u) - ψ ((κ i)⁻¹ • u) * disc (κ i * big (R i)) u| ≤ η i := by
  obtain ⟨η, hη, pos, H⟩ := exists_negligible (R := R) (Q := fun i η => ∀ u, big (R i) ≤ ‖u‖ → (1 + ‖u‖) ^ C * |ψ u| ≤ η) (fun _ _ _ l h u k => (h u k).trans l)
    fun K => ⟨Schwartz.size (C + K) ψ, fun i u l => by
      have := big_pos (R i)
      grw [le_div_iff₀ (by positivity), ← Schwartz.apply_le_size ψ _ u, pow_add, mul_right_comm, norm_eq_abs]; gcongr; linarith⟩
  refine ⟨_, (h.pow C).mul_negligible hη, fun i u => ?_⟩
  have := p i
  have := pos i
  rcases le_total ‖u‖ (κ i * big (R i)) with l | l
  · simp [disc_eq_one l]; positivity
  have e : ‖u‖ = κ i * ‖(κ i)⁻¹ • u‖ := by rw [norm_smul_of_nonneg (by positivity)]; field_simp
  grw [← H i _ (le_of_mul_le_mul_left (l.trans e.le) (by positivity)), ← mul_assoc, ← mul_pow, ← mul_one_sub, abs_mul, disc,
    abs_of_nonneg (sub_nonneg.2 (hat_le _)), ← hat_nonneg, sub_zero, mul_one]
  gcongr; linarith
end Grand.Ample.Inner
