import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.ApproximateIndicators.SeparatedDiscs

namespace AbsoluteGrothendieck.DiscClassDeformation.ApproximateIndicators
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] {W : Type} [AddCommGroup W] [Module CC W]

structure isDiscPartSeminormFamily (n : Seminorm CC W) (m : CC → Seminorm CC W) (A : Module.End CC W) (Γ : Finset CC)
    (μ κ : ℝ) : Prop where
  ult : ∀ (g : CC) (x y : W), m g (x + y) ≤ max (m g x) (m g y)
  le : ∀ g ∈ Γ, ∀ x : W, m g x ≤ n x
  step : ∀ g ∈ Γ, ∀ x : W, m g (A x - g • x) ≤ max (μ * m g x) (κ * μ * n x)
  sup : ∀ (x : W) (t : ℝ), 0 ≤ t → (∀ g ∈ Γ, m g x ≤ t) → n x ≤ t

variable {n : Seminorm CC W} {m : CC → Seminorm CC W} {A : Module.End CC W} {Γ : Finset CC} {μ κ : ℝ}

theorem discPart_sub_smul_le_max (F : isDiscPartSeminormFamily n m A Γ μ κ) {y g : CC} (hg : g ∈ Γ) {x x' : W}
    (h : n (x' - (A x - y • x)) ≤ κ * μ * n x) :
    m g (x' - (g - y) • x) ≤ max (μ * m g x) (κ * μ * n x) := by
  have e : x' - (g - y) • x = (x' - (A x - y • x)) + (A x - g • x) := by
    rw [sub_smul]; abel
  rw [e]
  exact (F.ult g _ _).trans (max_le (le_max_of_le_right ((F.le g hg _).trans h)) (F.step g hg x))

theorem discPart_le_of_near (F : isDiscPartSeminormFamily n m A Γ μ κ) (hμ : 0 < μ) (hκ : κ ≤ 1) {y g : CC} (hg : g ∈ Γ)
    (hy : ‖g - y‖ ≤ μ) {x x' : W} (h : n (x' - (A x - y • x)) ≤ κ * μ * n x) : m g x' ≤ μ * n x := by
  have h1 := discPart_sub_smul_le_max F hg h
  have h2 := F.le g hg x
  have h3 := apply_nonneg n x
  have h4 := apply_nonneg (m g) x
  have e : x' = (x' - (g - y) • x) + (g - y) • x := by abel
  rw [e]
  refine (F.ult g _ _).trans (max_le (h1.trans (max_le ?_ ?_)) ?_)
  · gcongr
  · nlinarith [mul_nonneg hμ.le h3]
  · rw [map_smul_eq_mul]
    exact mul_le_mul hy h2 h4 hμ.le

theorem mul_discPart_le_of_far (F : isDiscPartSeminormFamily n m A Γ μ κ) (hμ : 0 < μ) (hκ : 0 < κ) {y g : CC} (hg : g ∈ Γ) {ν : ℝ}
    (hν : μ < ν) (hy : ν ≤ ‖g - y‖) {x x' : W} (h : n (x' - (A x - y • x)) ≤ κ * μ * n x)
    (hx : κ * n x < m g x) : ν * m g x ≤ m g x' := by
  have h1 := discPart_sub_smul_le_max F hg h
  have h3 := apply_nonneg n x
  have h4 : 0 < m g x := lt_of_le_of_lt (mul_nonneg hκ.le h3) hx
  have e : (g - y) • x = x' + -(x' - (g - y) • x) := by abel
  have h5 := F.ult g x' (-(x' - (g - y) • x))
  rw [← e, map_smul_eq_mul, map_neg_eq_map] at h5
  have h6 : ν * m g x ≤ ‖g - y‖ * m g x := by gcongr
  have h7 : max (μ * m g x) (κ * μ * n x) < ν * m g x := max_lt (by nlinarith) (by nlinarith)
  rcases le_max_iff.1 (h6.trans h5) with h8 | h8
  · exact h8
  · linarith

theorem discPart_le_of_approximate_orbit (F : isDiscPartSeminormFamily n m A Γ μ κ) (hμ : 0 < μ) (hκ : 0 < κ) (hκ1 : κ < 1) (y : CC) (z : ℕ → W)
    (hz : ∀ k, n (z (k + 1) - (A (z k) - y • z k)) ≤ κ * μ * n (z k)) (K : ℝ)
    (hK : ∀ k, n (z k) ≤ K * μ ^ k) {g : CC} (hg : g ∈ Γ) (hy : μ < ‖g - y‖) :
    m g (z 0) ≤ κ * n (z 0) := by
  classical
  by_contra hc
  rw [not_le] at hc
  obtain ⟨g0, hg0, hmin⟩ := Finset.exists_min_image (Γ.filter fun g => μ < ‖g - y‖) (fun g => ‖g - y‖)
    ⟨g, Finset.mem_filter.2 ⟨hg, hy⟩⟩
  set ν := ‖g0 - y‖ with hν
  have hμν : μ < ν := (Finset.mem_filter.1 hg0).2
  set a := m g (z 0) with ha
  have ha0 : 0 < a := lt_of_le_of_lt (mul_nonneg hκ.le (apply_nonneg n _)) hc
  have key : ∀ k : ℕ, ∃ g ∈ Γ, μ < ‖g - y‖ ∧ κ * n (z k) < m g (z k) ∧ a * ν ^ k ≤ m g (z k) := by
    intro k
    induction k with
    | zero => exact ⟨g, hg, hy, hc, by simp [ha]⟩
    | succ k ih =>
      obtain ⟨g1, hg1, hy1, h1, h2⟩ := ih
      have h3 := mul_discPart_le_of_far F hμ hκ hg1 hμν (hmin g1 (Finset.mem_filter.2 ⟨hg1, hy1⟩)) (hz k) h1
      have h0 := apply_nonneg n (z k)
      have h4 : a * ν ^ (k + 1) ≤ m g1 (z (k + 1)) := by
        rw [pow_succ]; nlinarith
      have h5 : 0 < m g1 (z k) := lt_of_le_of_lt (mul_nonneg hκ.le h0) h1
      by_contra hn
      have hn' : ∀ g ∈ Γ, μ < ‖g - y‖ → a * ν ^ (k + 1) ≤ m g (z (k + 1)) →
          m g (z (k + 1)) ≤ κ * n (z (k + 1)) := fun g hg hy h =>
        not_lt.1 fun h' => hn ⟨g, hg, hy, h', h⟩
      have h6 := hn' g1 hg1 hy1 h4
      have h7 : 0 < κ * n (z (k + 1)) := by nlinarith
      have h8 : 0 < n (z (k + 1)) := by nlinarith [apply_nonneg n (z (k + 1))]
      have h9 : μ * n (z k) < n (z (k + 1)) := by
        have : κ * (μ * n (z k)) < κ * n (z (k + 1)) := by nlinarith
        exact lt_of_mul_lt_mul_left this hκ.le
      have h10 := F.sup (z (k + 1)) (max (κ * n (z (k + 1))) (μ * n (z k))) (le_max_of_le_left h7.le)
        fun g hg => by
          rcases lt_or_ge μ ‖g - y‖ with hy | hy
          · refine le_max_of_le_left ?_
            rcases le_or_gt (a * ν ^ (k + 1)) (m g (z (k + 1))) with h | h
            · exact hn' g hg hy h
            · linarith
          · exact le_max_of_le_right (discPart_le_of_near F hμ hκ1.le hg hy (hz k))
      exact absurd h10 (not_le.2 (max_lt (by nlinarith) h9))
  have h1 : 1 < ν / μ := (one_lt_div hμ).2 hμν
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (K / a) h1
  obtain ⟨g1, hg1, -, -, h2⟩ := key k
  have h3 := (h2.trans (F.le g1 hg1 _)).trans (hK k)
  rw [div_pow, div_lt_div_iff₀ ha0 (pow_pos hμ k)] at hk
  nlinarith

end
end AbsoluteGrothendieck.DiscClassDeformation.ApproximateIndicators
