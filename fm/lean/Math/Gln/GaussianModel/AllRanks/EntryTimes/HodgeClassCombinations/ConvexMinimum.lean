import Gln.GaussianModel.AllRanks.EntryTimes.HodgeClassCombinations.GreedySelection

noncomputable section

namespace Grand.Entry

open Limit Real Filter 𝔸

variable {n : ℕ} (P : Type) [Places n P]

theorem exists_stoppingTime : ∃ C : ℕ, 1 ≤ C ∧ ∀ (N : Window) {X : ℝ}, 96 ≤ X → N.size ≤ X → ∃ y₀ : P → ℝ, (IsConvex fun p => -y₀ p) ∧
    ∀ p (A : Atoms (chain p) N), ∃ y ∈ (chain p).times N.mod, y ≤ y₀ p ∧ y₀ p ≤ y + X ^ C * (z p + exp (-X) * majorant p) ∧ spread (chain p) y ≤ exp (-X) ∧
      Moderate (X ^ C) ((chain p).ball N y) ∧ A.AtomsSeparated y (4 * exp (-X)) ∧
      ∀ t ∈ (chain p).times N.mod, Moderate X ((chain p).ball N t) → t ≤ y + X ^ C * (z p + exp (-X) * majorant p) := by
  obtain ⟨K, E⟩ := (estimates P).exists
  obtain ⟨C, C1, H₁, H₂⟩ := ((eventually_ge_atTop 1).and <| (eventually_le_pow fun X => X * (4 * X)).and
    (eventually_le_pow fun X => (K + 1) * (1 + X) + (K + 2 + 4 * X))).exists
  refine ⟨C, C1, fun N X hX NX => ⟨_, isConvex_neg_least one_ne_zero (exp (-X)) (isCompact_shell (N := .of 6 N.mod) (4⁻¹ * X⁻¹)), fun p A => ?_⟩⟩
  have X0 : 0 < X := by linarith
  have i0 := inv_pos.2 X0
  have i1 : X⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hδ := exp_pos (-X)
  have hh := majorant_pos p
  have hz := (chain p).z_nonneg
  have small : 48 * exp (-X) ≤ X⁻¹ := by
    rw [exp_neg]; field_simp
    nlinarith only [quadratic_le_exp_of_nonneg X0.le, hX]
  have logs {x} (h : 0 < x) : log (x / exp (-X)) ≤ x - 1 + X := by rw [log_div h.ne' hδ.ne', log_exp]; linarith [log_le_sub_one_of_pos h]
  obtain ⟨A', e⟩ := A.exists_stop_eq 6
  have up := (E p).least_le A' (d := 1) (w := 4⁻¹ * X⁻¹) (dvd_mul_right ..) (fun _ => rfl) hδ (by linarith) (by simp [X0.le])
  have low := (E p).le_least A' (w := 4⁻¹ * X⁻¹) one_ne_zero hδ (by linarith)
  grw [e, (logs (by positivity)).trans (c := X) (by linarith), Nat.cast_one] at up
  rw [e, fibreWeight_one] at low
  generalize least (chain p) _ _ _ _ = y₀ at up low ⊢
  obtain ⟨y, hy⟩ : ∃ y, y = y₀ - (K + 1) * (1 + X) * ((chain p).z + exp (-X) * majorant p) := ⟨_, rfl⟩
  have lt : y + (chain p).z < cap (chain p) (exp (-X)) (A.stop (4⁻¹ * X⁻¹)) := by
    linarith [show 0 < (K + 1) * X * (chain p).z + (1 + X) * (exp (-X) * majorant p) by positivity]
  have sp := ((le_cap (t := y) hδ).1 (le_trans (by linarith) lt.le)).2
  grw [cap_le] at lt
  obtain ⟨sub, -, m⟩ := (A.le_stop (w := 4⁻¹ * X⁻¹) (by positivity)).1 le_rfl
  have mem : y ∈ (chain p).times N.mod := sub (Set.mem_Iio.2 (by linarith))
  have XC : X ≤ X ^ C := le_self_pow₀ (by linarith) (by omega)
  have err : y₀ + (K + 2 + 4 * X) * (chain p).z ≤ y + X ^ C * (z p + exp (-X) * majorant p) := by
    grw [← H₂ X (by linarith)]
    linarith [show 0 ≤ (K + 2 + 4 * X) * (exp (-X) * majorant p) by positivity]
  refine ⟨y, mem, hy.trans_le (sub_le_self _ (by positivity)), (le_add_of_nonneg_right (by positivity)).trans err, sp,
    m.moderate mem (by linarith) (by linarith) (by linarith) (by grw [← H₁ X (by linarith), NX]; exact le_of_eq (by field_simp)),
    fun a a' h h' near => m.eq (fun ne => by linarith [h ne]) (fun ne => by linarith [h' ne]) ⟨near.1, by linarith [near.2]⟩, fun t ht mod => le_trans ?_ err⟩
  have le : t - (chain p).z * log (2 * X) ≤ t := sub_le_self _ (mul_nonneg hz (log_nonneg (by linarith)))
  have sp := spread_cap_le (c := chain p) hδ (t - (chain p).z * log (2 * X))
  have := (le_cap hδ).2 ⟨(A.le_stop (w := 2 * (4⁻¹ * X⁻¹)) (by positivity)).2 ⟨fun r l => (chain p).isLowerSet_times _ (l.le.trans ((cap_le ..).trans le)) ht,
    sp.trans (by linarith), (mod.misses A ht X0).mono (cap_le ..) (by linarith)⟩, sp⟩
  replace this := (sub_le_cap hδ (by linarith) ((spread_mono _ le).trans ((A.moderate_iff ht).1 mod).1)).trans this
  grw [logs X0, log_le_self (by positivity)] at this
  linarith

theorem Moderate.of_le {c : Chain n} {N : Window} {R R' t τ : ℝ} (m : Moderate R (c.ball N τ)) (hτ : τ ∈ c.times N.mod) (l : t ≤ τ) (hR : 0 < R) (l' : R ≤ R') :
    Moderate R' (c.ball N t) := by
  obtain ⟨A⟩ : Nonempty (Atoms c N) := inferInstance
  obtain ⟨sp, H⟩ := (A.moderate_iff hτ).1 m
  refine (A.moderate_iff (c.isLowerSet_times _ l hτ)).2 ⟨by linarith [spread_mono c l], fun a pr inf => ?_⟩
  have := c.z_nonneg
  grw [← l', H a (fun s ne => (pr s ne).trans l) inf]
  simp only [Atoms.length, Atoms.quad]
  split_ifs <;> gcongr

theorem abs_sub_le_seminorm {N : Window} (φ : Test (Fin n) ℝ) {w} {x y : N.Point n} (h : Within w x y) : |φ (N.point x) - φ (N.point y)| ≤ φ.seminorm 1 * w := by
  have := φ.seminorm_nonneg 1
  grw [Window.point, Window.point, h.1, ← h.2]
  refine convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun _ _ => (φ.slice (N.lift y.2)).differentiableAt) (fun u _ => ?_) trivial trivial
  grw [← φ.size_le_seminorm 1 (N.lift y.2), ← Schwartz.le_size _ le_rfl u, norm_iteratedFDeriv_one]
  exact le_mul_of_one_le_left (norm_nonneg _) (by simp)

structure IsMinimum (c : Chain n) (N : Window) (φ : Test (Fin n) ℝ) (X k e H y : ℝ) : Prop where
  mem : y ∈ c.times N.mod
  spread_le : spread c y ≤ 1
  late : ∀ t ∈ c.times N.mod, Moderate X (c.ball N t) → t ≤ y + e
  le : ∀ s ≤ y, H ≤ c.before N.mod s φ - k * s + e
  ge : ∃ s ≤ y, c.before N.mod s φ - k * s ≤ H + e

theorem exists_minimum : ∃ C : ℕ, ∀ (N : Window) {X η k : ℝ} {φ : Test (Fin n) ℝ}, 96 ≤ X → N.size ≤ X → exp (-X) ≤ η → N.Fits φ → (∀ x, 0 ≤ φ x) →
    φ.seminorm C ≤ X → (∀ x, X ≤ ‖real x‖ → (1 + ‖real x‖) ^ C * φ x ≤ η) → φ 0 < k → k ≤ X → ∃ H : P → ℝ, IsConvex H ∧
    ∀ p, ∃ y, Moderate (X ^ C) ((chain p).ball N y) ∧ IsMinimum (chain p) N φ X k (X ^ C * (z p + η * majorant p)) (H p) y := by
  classical
  obtain ⟨K, E⟩ := (estimates P).exists
  obtain ⟨D, D1, S⟩ := exists_stoppingTime P
  obtain ⟨C, le, pow⟩ := ((eventually_ge_atTop (K + D)).and
    (eventually_le_pow fun X => (X ^ D) ^ K * ((1 + X) ^ K * (X * 2)) + X * K + X * X ^ D)).exists
  refine ⟨C, fun N X η k φ hX NX hη fits pos semi tail hk kX => ?_⟩
  obtain ⟨y₀, cvx, S⟩ := S N hX NX
  have k0 := sub_pos.2 hk
  obtain ⟨H, cvx, sup⟩ := exists_sup_combs N cvx k0 (fun x => pos (N.point x)) (exp (-X)) X
  refine ⟨H, cvx, fun p => ?_⟩
  obtain ⟨A⟩ : Nonempty (Atoms (chain p) N) := inferInstance
  obtain ⟨y, hy, l₁, l₂, sp, mod, L, late⟩ := S p A
  have X1 : 1 ≤ X := by linarith
  have hδ := exp_pos (-X)
  have δ1 : exp (-X) ≤ 1 := by simp; linarith
  have η0 := hδ.trans_le hη
  have hh := majorant_pos p
  have hz := (chain p).z_nonneg
  have XD : X ≤ X ^ D := le_self_pow₀ X1 (by omega)
  have kX : k - φ 0 ≤ X := by linarith [pos 0]
  have large : X ≤ (1 + X) ^ K * (X * 2) := by grw [← one_le_pow₀ (by linarith)]; linarith
  have before {s} (l : s ≤ y) (F : N.Point n → ℝ) (h : ∀ x, (1 + ‖x.1‖) ^ K * |φ (N.point x) - F x| ≤ (1 + X) ^ K * (X * 2) * η) :
      |(chain p).before N.mod s φ - φ 0 * s - ∑' a, F (A.addr a) * A.age s a| + (k - φ 0) * (K * (z p + exp (-X) * majorant p)) + (k - φ 0) * (y₀ p - y) ≤
        X ^ C * (z p + η * majorant p) := by
    grw [(E p).before_sub_le A (by linarith) (by linarith) ((chain p).isLowerSet_times _ l hy) (mod.of_le hy l (by positivity) le_rfl) fits h,
      ((φ.seminorm_mono (by omega)).trans semi).trans large, sub_le_iff_le_add'.2 l₂, kX, hη, ← pow X (by linarith)]
    linarith
  refine ⟨y, mod.of_le hy le_rfl (by positivity) (by gcongr; omega), hy, sp.trans δ1, fun t ht m => (late t ht m).trans (by gcongr; omega), fun s l => ?_, ?_⟩
  · refine (sup p _).2 fun α _ x ν comb _ => ?_
    have hs := (chain p).isLowerSet_times _ l hy
    have h₁ := (E p).comb_le A comb hδ hs ((spread_mono _ l).trans sp) (L.misses l)
      ((E p).summable A (by linarith) (by linarith) hs (mod.of_le hy l (by positivity) le_rfl) φ) (l.trans l₁)
    have h₂ := before l (fun x => φ (N.point x)) fun x => by simp; positivity
    grw [← neg_le_abs] at h₂
    linarith [mul_nonneg k0.le (sub_nonneg.2 l₁), show 0 ≤ (k - φ 0) * (K * (exp (-X) * majorant p)) by positivity]
  let F (x : N.Point n) := if ‖x.1‖ ≤ X then max (φ (N.point x) - X * (2 * exp (-X))) 0 else 0
  obtain ⟨α, _, x, ν, comb, mem, s, l, h₁⟩ := (E p).exists_comb A (F := F) (Φ := fun x => φ (N.point x)) (X := X) hδ δ1 hy sp L k0.le (fun x => by positivity)
    (fun x z => (ite_ne_right_iff.1 z).1) fun u x near => by
      have := abs_sub_le_seminorm φ near
      grw [(φ.seminorm_mono (by omega)).trans semi] at this
      have := pos (N.point u)
      grind
  have h₂ := before l F fun x => by
    simp only [F]
    split_ifs with h
    · have : 0 ≤ X * (2 * exp (-X)) := by positivity
      have := pos (N.point x)
      grw [show |_ - max (φ (N.point x) - X * (2 * exp (-X))) 0| ≤ X * (2 * exp (-X)) by grind, h, hη]
      linarith
    have := pos (N.point x)
    grw [← large, ← X1, one_mul, ← tail (N.point x) (le_of_not_ge h), sub_zero, abs_of_nonneg this]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by simp) (by omega)) this
  have h₃ := (sup p _).1 le_rfl α x ν comb mem
  have h₄ : ∑ i, ν i * (y - entry (chain p) N 1 (exp (-X)) (x i)) ≤ ∑ i, ν i * (y₀ p - entry (chain p) N 1 (exp (-X)) (x i)) := by gcongr; exact comb.1 _
  grw [← le_abs_self] at h₂
  exact ⟨s, l, by linarith⟩

end Grand.Entry
