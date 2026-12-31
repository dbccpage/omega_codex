import Gln.GaussianModel.FormsAsCovers.Boundary.UnitHalves.HigherDifference
import Gln.GaussianModel.AllRanks.EntryTimes.Main
import Gln.GaussianModel.AllRanks.EntryTimes.StoppingTime

noncomputable section
namespace FormsAsCovers.Boundary.Half
open Real Grand Grand.Entry Grand.Limit Grand.𝔸 Set Filter Topology
open FormsAsCovers.Infinity.Patch hiding HasUnits
variable {n : ℕ} {c : Chain n} {w δ τ : ℝ}

theorem exists_stop (hn : n ≠ 0) (S : Stencil (n + n + 2 + 1)) {D : ℕ} (hD : 0 < D) (hm : ∀ i, |S.m i| < D) {R : ℝ} (hR : 0 < R) :
    ∃ w > 0, ∃ r, 2 * w ≤ r ∧ r ≤ R ∧ ∃ C : ℝ, ∀ (c : Chain n) (B : Blurred c), (∀ R, ∃ θ > 0, Free (wt B) (addr B) θ R) →
      (∀ τ, Runs B w R τ → τ - C * c.z ≤ sInf (S.time c w '' S.levelPointsAwayFromOrigin n D w r)) ∧
      Runs B w (2 * w) (sInf (S.time c w '' S.levelPointsAwayFromOrigin n D w r) - C * c.z) := by
  have o : (1 : ℝ) ≤ D := mod_cast hD
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = D * (D + 1) := ⟨_, rfl⟩
  have oκ : 1 ≤ κ := by nlinarith
  obtain ⟨w, hw, rfl⟩ : ∃ w > 0, R = 2 * w * κ ^ (n + 1 + 1) := ⟨R / 2 / κ ^ (n + 1 + 1), by positivity, by field_simp⟩
  have mono : Monotone fun l : ℕ => 2 * w * κ ^ l := fun a b l => by dsimp; gcongr
  have base (l : ℕ) : 2 * w ≤ 2 * w * κ ^ l := by simpa using mono l.zero_le
  obtain ⟨K, oK, scale⟩ := exists_scale (Euc (Fin n)) (n := n) (by simp) _ mono (by simpa)
  obtain ⟨C₁, lower⟩ := S.exists_le_time (by simp) n
  have hn : 1 ≤ √n := one_le_sqrt.2 (mod_cast Nat.pos_of_ne_zero hn)
  obtain ⟨C₂, upper⟩ := S.exists_time_le (L := 2 * (2 * K * D) * √n) (by positivity)
  let U := S.levelPointsAwayFromOrigin n D w (2 * w * κ ^ (n + 1))
  have : NeZero D := ⟨hD.ne'⟩
  refine ⟨w, hw, 2 * w * κ ^ (n + 1), base _, mono (Nat.le_succ _), max (C₁ + log D) C₂, fun c B fin => ?_⟩
  have z := B.z_pos
  have early (R : ℝ) : ∃ τ, Runs B w R τ := by
    obtain ⟨θ, pθ, h⟩ := fin R
    obtain ⟨t, e⟩ := exists_spread_eq z hw
    refine ⟨min t (c.z * log θ), e ▸ spread_mono c (min_le_left ..), h.mono ?_ le_rfl⟩
    grw [min_le_right, mul_div_cancel_left₀ _ z.ne', exp_log pθ]
  have low (τ) (h : Runs B w (2 * w * κ ^ (n + 1 + 1)) τ) : ∀ u ∈ U, τ - (C₁ + log D) * c.z ≤ S.time c w u := by
    intro u hu
    have := lower (Free.clear S (B := B) (τ := τ - c.z * log D) hD hm hw (base _) (h.2.mono ?_ (le_of_eq (by rw [← hκ]; ring)))
      (h.mono (sub_le_self _ (by positivity))).1 hu)
    · linarith
    · rw [sub_div, exp_sub, mul_div_cancel_left₀ _ z.ne', exp_log (by positivity), mul_div_cancel₀ _ (by positivity)]
  have bdd : BddBelow (S.time c w '' U) := (early _).elim fun τ h => ⟨_, forall_mem_image.2 (low τ h)⟩
  have sub {l} (hl : l ≤ n + 1) : S.levelPointsAwayFromOrigin n D w (2 * w * κ ^ l) ⊆ U := fun u h => ⟨h.1, h.2.1.trans (mono hl), h.2.2⟩
  constructor
  · intro τ h
    obtain ⟨t, e⟩ := exists_spread_eq z hw
    obtain ⟨u, hu, -⟩ := exists_enters S (D := D) B hw (L := 1) (τ := t) (by simp [e])
    grw [← le_max_left]
    exact le_csInf ⟨_, u, sub (l := 0) (by simp) (by simpa), rfl⟩ (forall_mem_image.2 (low τ h))
  have step (τ) (h : Runs B w (2 * w) τ) (stop : ¬Runs B w (2 * w) (τ + c.z * log 2)) :
      sInf (S.time c w '' U) ≤ τ + C₂ * c.z := by
    have use {l} (hl : l ≤ n + 1) {θ r : ℝ} (le : θ ≤ exp (τ / c.z)) (e : θ = K * D * exp (r / c.z))
        (free : Free (wt B) (addr B) (θ / K) (2 * w * κ ^ (l + 1))) {u} (hu : u ∈ S.levelPointsAwayFromOrigin n D w (2 * w * κ ^ l))
        (en : Enters B (2 * (2 * K * D) * √n) r u) : sInf (S.time c w '' U) ≤ τ + C₂ * c.z := by
      have : r ≤ τ := by
        rw [← div_le_div_iff_of_pos_right z, ← exp_le_exp]; grw [← le, e, ← o]
        exact le_mul_of_one_le_left (exp_nonneg _) (by simpa)
      grw [← this, csInf_le bdd ⟨u, sub hl hu, rfl⟩]
      exact upper (Free.clear S hD hm hw (base l) (free.mono (le_of_eq (by rw [e]; field_simp))
        (le_of_eq (by rw [← hκ]; ring))) (h.mono this).1 hu) en
    have when {θ : ℝ} (p : 0 < θ) : ∃ r, θ = K * D * exp (r / c.z) :=
      ⟨c.z * log (θ / (K * D)), by rw [mul_div_cancel_left₀ _ z.ne', exp_log (by positivity)]; field_simp⟩
    have atom {l} (hl : l ≤ n + 1) {θ : ℝ} (p : 0 < θ) (le : θ ≤ exp (τ / c.z))
        (free : Free (wt B) (addr B) (θ / K) (2 * w * κ ^ (l + 1))) {a} (ne : a ≠ 0)
        (h₁ : ‖addr B a‖ ≤ 2 * w * κ ^ l) (h₂ : ‖wt B a‖ ≤ 2 * θ) : sInf (S.time c w '' U) ≤ τ + C₂ * c.z := by
      obtain ⟨r, e⟩ := when p
      obtain ⟨d, a, pd, prim, rfl⟩ := exists_primitive ne
      rw [map_nsmul, RCLike.norm_nsmul ℝ, nsmul_eq_mul] at h₁ h₂
      replace h₁ := (le_mul_of_one_le_left (norm_nonneg _) (mod_cast pd)).trans h₁
      replace h₂ := (le_mul_of_one_le_left (norm_nonneg _) (mod_cast pd)).trans h₂
      obtain ⟨t, ht⟩ : ∃ t, D • t = B.int a := ⟨(D : ℚ)⁻¹ • B.int a, by simp [← Nat.cast_smul_eq_nsmul ℚ, hD.ne']⟩
      refine use hl le e free (u := B.atom t) ⟨?_, le_trans ?_ h₁, fun i m => ?_⟩ (.atom ?_)
      · rw [← map_nsmul, ht]; exact B.mem_lattice.2 ⟨a, by ext; simp [Blurred.int]⟩
      · change _ ≤ ‖real (B.atom (B.int a))‖
        rw [← ht, map_nsmul, map_nsmul, RCLike.norm_nsmul ℝ, nsmul_eq_mul]
        exact le_mul_of_one_le_left (norm_nonneg _) o
      · rw [← map_zsmul, B.mem_lattice] at m
        obtain ⟨m, hm'⟩ := m
        have := prim.dvd (a := (S.m i).natAbs) (k := D) fun j => by
          have e₁ := congrFun ht j
          have e₂ := congrFun hm' j
          simp [Blurred.int] at e₁ e₂
          have : (D : ℤ) ∣ S.m i * a j := ⟨m j, Int.cast_injective (α := ℚ) (by push_cast; rw [← e₁, ← e₂]; ring)⟩
          exact this.trans (mul_dvd_mul_right (Int.dvd_natAbs.2 dvd_rfl) _)
        have := Nat.le_of_dvd (Int.natAbs_pos.2 (S.ne_zero i)) this
        have := abs_lt.1 (hm i)
        omega
      · have : D * B.size r t ≤ 2 * K * D := by
          rw [← B.size_nsmul, ht, size_int, div_le_iff₀ (exp_pos _)]; linarith
        grw [← hn]; nlinarith [B.size_nonneg r t]
    obtain free | ⟨l, hl, a, ne, h₁, h₂, free⟩ := scale (wt B) (addr B) _ (by simpa using h.2)
    · obtain sp | sp := le_or_gt (spread c (τ + c.z * log 2)) w
      · have := not_and.1 stop sp
        simp only [Free, not_forall, not_or, not_le] at this
        obtain ⟨a, ne, h₁, h₂⟩ := this
        rw [add_div, exp_add, mul_div_cancel_left₀ _ z.ne', exp_log two_pos] at h₁
        exact atom (l := 0) (by simp) (exp_pos _) le_rfl free ne (by simpa using h₂.le) (by linarith)
      obtain ⟨r, e⟩ := when (exp_pos (τ / c.z))
      obtain ⟨u, hu, en⟩ := exists_enters S (D := D) B hw (L := 2 * K * D) (τ := r) (sp.le.trans_eq (by
        rw [spread_eq c _ τ, Stencil.exp_double z, spread_eq c τ r, sub_div, exp_sub, e]; field_simp))
      exact use (l := 0) (by simp) le_rfl e free (by simpa) en
    · obtain ⟨θ, pθ, f⟩ := fin (‖addr B a‖ + 1)
      have := pθ.trans_le ((f a ne).resolve_right (by simp))
      exact atom hl this h₂ free ne h₁ (by linarith)
  by_contra stop
  obtain ⟨τ, h⟩ := early (2 * w)
  have all (i : ℕ) : Runs B w (2 * w) (τ + i * (c.z * log 2)) := by
    induction i with
    | zero => simpa
    | succ i ih =>
      by_contra no
      refine stop (ih.mono ?_)
      grw [← le_max_right, step _ ih (by simpa [add_mul, add_assoc] using no)]; simp
  obtain ⟨i, hi⟩ := Archimedean.arch (sInf (S.time c w '' U) - max (C₁ + log D) C₂ * c.z - τ)
    (show 0 < c.z * log 2 by positivity)
  exact stop ((all i).mono (by rw [nsmul_eq_mul] at hi; linarith))

theorem stopTime_anti (hδ : 0 < δ) (l : δ ≤ w) : stopTime c w ≤ stopTime c δ + c.z * log (w / δ) := by
  obtain ⟨i, s, m⟩ := (le_stopTime (c := c) (hδ.trans_le l) 1).1 le_rfl
  have := (le_stopTime hδ 1).2 ⟨(Iio_subset_Iio (cap_le c δ _)).trans i, spread_cap_le hδ _, m.mono (cap_le ..) l⟩
  linarith [sub_le_cap hδ l s]

end FormsAsCovers.Boundary.Half
