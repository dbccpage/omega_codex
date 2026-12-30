import Mathlib.Topology.Ultrafilter
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Topology.Order.Compact

open Filter Topology

namespace ExactProducts

universe u w

theorem exists_tendsto_of_mem_Icc (𝒰 : Ultrafilter ℕ) {x : ℕ → ℝ} {a b : ℝ}
    (mem : ∀ i, x i ∈ Set.Icc a b) : ∃ y ∈ Set.Icc a b, Tendsto x 𝒰 (𝓝 y) :=
  isCompact_Icc.ultrafilter_le_nhds (𝒰.map x) (tendsto_principal.2 (.of_forall mem))

theorem exists_bound_of_limit {Z : Type u} {h : Z → ℝ}
    (limit : ∀ (𝒰 : Ultrafilter ℕ) (X : ℕ → Z), ∃ y, Tendsto (fun i => h (X i)) 𝒰 (𝓝 y)) :
    ∃ B, ∀ X, h X ≤ B := by
  by_contra! unbounded
  choose X hX using fun n : ℕ => unbounded n
  obtain ⟨y, hy⟩ := limit (Ultrafilter.of atTop) X
  have top : Tendsto (fun i => h (X i)) atTop atTop :=
    tendsto_atTop_mono (fun n => (hX n).le) tendsto_natCast_atTop_atTop
  exact not_tendsto_nhds_of_tendsto_atTop (top.mono_left (Ultrafilter.of_le _)) y hy

theorem exists_max_ratio {Z : Type u} {T : Type w} (h : Z → ℝ) (d : Z → T → ℝ) (ρ r s : T → ℝ)
    (limit : ∀ (𝒰 : Ultrafilter ℕ) (X : ℕ → Z), ∃ Y, Tendsto (fun i => h (X i)) 𝒰 (𝓝 (h Y)) ∧
      ∀ t, Tendsto (fun i => d (X i) t) 𝒰 (𝓝 (d Y t)))
    {L : ℕ} (hL : 1 ≤ L) {X₀ : Z} {l₀ C₀ : ℝ} (hl₀ : 1 ≤ l₀) (hC₀ : 0 ≤ C₀)
    (tame : ∀ t, d X₀ t ≤ s t + l₀ * ρ t + C₀ * r t) (pos : 0 < h X₀) :
    ∃ X l C, 1 ≤ l ∧ 0 ≤ C ∧ (∀ t, d X t ≤ s t + l * ρ t + C * r t) ∧ 0 < h X ∧
      ∀ X' l' C', 1 ≤ l' → 0 ≤ C' → (∀ t, d X' t ≤ s t + l' * ρ t + C' * r t) →
        max (h X') 0 ^ (L + 1) / (l' + L * C') ≤ max (h X) 0 ^ (L + 1) / (l + L * C) := by
  obtain ⟨B, hB⟩ := exists_bound_of_limit fun 𝒰 X => (limit 𝒰 X).elim fun Y hY => ⟨_, hY.1⟩
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  let R (X : Z) (l C : ℝ) : ℝ := max (h X) 0 ^ (L + 1) / (l + L * C)
  have up (X) : max (h X) 0 ^ (L + 1) ≤ max B 0 ^ (L + 1) :=
    pow_le_pow_left₀ (le_max_right ..) (max_le_max (hB X) le_rfl) _
  have R₀ : 0 < R X₀ l₀ C₀ := div_pos (pow_pos (lt_max_of_lt_left pos) _) (by positivity)
  let A : Set ℝ := {y | ∃ X l C, 1 ≤ l ∧ 0 ≤ C ∧ (∀ t, d X t ≤ s t + l * ρ t + C * r t) ∧
    R X₀ l₀ C₀ ≤ R X l C ∧ y = R X l C}
  have mem₀ : R X₀ l₀ C₀ ∈ A := ⟨X₀, l₀, C₀, hl₀, hC₀, tame, le_rfl, rfl⟩
  have bdd : BddAbove A := by
    refine ⟨max B 0 ^ (L + 1), ?_⟩
    rintro _ ⟨X, l, C, hl, hC, -, -, rfl⟩
    exact (div_le_self (by positivity) (by nlinarith)).trans (up X)
  obtain ⟨u, -, hu, mem⟩ := exists_seq_tendsto_sSup ⟨_, mem₀⟩ bdd
  choose X l C hl hC hd large eq using mem
  have bound (i) : l i + L * C i ≤ max B 0 ^ (L + 1) / R X₀ l₀ C₀ := by
    have hpos : 0 < l i + L * C i := by nlinarith [hl i, hC i]
    rw [le_div_iff₀' R₀]
    exact ((le_div_iff₀ hpos).1 (large i)).trans (up _)
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  obtain ⟨l', ⟨hl', -⟩, tl⟩ := exists_tendsto_of_mem_Icc 𝒰 (x := l)
    fun i => ⟨hl i, le_trans (by nlinarith [hC i]) (bound i)⟩
  obtain ⟨C', ⟨hC', -⟩, tC⟩ := exists_tendsto_of_mem_Icc 𝒰 (x := C)
    fun i => ⟨hC i, le_trans (by nlinarith [hC i, hl i]) (bound i)⟩
  obtain ⟨Y, th, td⟩ := limit 𝒰 X
  have hpos : 0 < l' + L * C' := by positivity
  have sup : R Y l' C' = sSup A := by
    refine tendsto_nhds_unique (l := (𝒰 : Filter ℕ)) ?_ (hu.mono_left (Ultrafilter.of_le _))
    rw [funext eq]
    exact ((th.max tendsto_const_nhds).pow _).div (tl.add (tC.const_mul _)) hpos.ne'
  have ge : R X₀ l₀ C₀ ≤ R Y l' C' := sup ▸ le_csSup bdd mem₀
  refine ⟨Y, l', C', hl', hC', fun t => ?_, ?_, fun X' l'' C'' h₁ h₂ h₃ => ?_⟩
  · exact le_of_tendsto_of_tendsto' (td t)
      ((tendsto_const_nhds.add (tl.mul_const _)).add (tC.mul_const _)) fun i => hd i t
  · by_contra! neg
    have : R Y l' C' = 0 := by simp [R, max_eq_right neg]
    linarith
  · change R X' l'' C'' ≤ R Y l' C'
    rcases le_total (R X₀ l₀ C₀) (R X' l'' C'') with le | le
    · exact sup ▸ le_csSup bdd ⟨X', l'', C'', h₁, h₂, h₃, le, rfl⟩
    · exact le.trans ge

theorem ratio_bound {L : ℕ} {x y z l C ρ r s d : ℝ} (hx : 0 < x) (hl : 1 ≤ l) (hC : 0 ≤ C)
    (hρ : 0 < ρ) (hr : 0 < r) (mean : (ρ + r) * x ≤ ρ * y + r * z)
    (pos : 0 < l + (s + l * ρ) / r + L * (C + (s + l * ρ) / r - d / r))
    (le : max z 0 ^ (L + 1) / (l + (s + l * ρ) / r + L * (C + (s + l * ρ) / r - d / r)) ≤
      max x 0 ^ (L + 1) / (l + L * C)) :
    L * d - (L + 1) * s ≤ (L + 1) * ((l + L * C) / x) * y * ρ := by
  set Φ' := l + (s + l * ρ) / r + L * (C + (s + l * ρ) / r - d / r) with hΦ'
  set Φ := l + L * C with hΦ
  have hΦpos : 0 < Φ := by positivity
  have hlΦ : l ≤ Φ := le_add_of_nonneg_right (by positivity)
  rw [max_eq_left hx.le, div_le_div_iff₀ pos hΦpos] at le
  have nonneg : 0 ≤ max z 0 / x := by positivity
  have bernoulli := one_add_mul_le_pow (a := max z 0 / x - 1) (by linarith) (L + 1)
  rw [add_sub_cancel, div_pow] at bernoulli
  have quot : max z 0 ^ (L + 1) / x ^ (L + 1) ≤ Φ' / Φ := by
    rw [div_le_div_iff₀ (by positivity) hΦpos]
    linarith
  have first := (le_div_iff₀ hΦpos).1 (bernoulli.trans quot)
  have slope : ρ * (1 - y / x) ≤ r * (max z 0 / x - 1) := by
    have : r * z ≤ r * max z 0 := mul_le_mul_of_nonneg_left (le_max_left ..) hr.le
    rw [← mul_le_mul_iff_left₀ hx]
    field_simp
    linarith
  have expand : r * Φ' = r * Φ + (L + 1) * s + (L + 1) * l * ρ - L * d := by
    rw [hΦ', hΦ]
    field_simp
    ring
  push_cast at first
  have h₁ := mul_le_mul_of_nonneg_left first hr.le
  have h₂ := mul_le_mul_of_nonneg_left slope (by positivity : 0 ≤ ((L : ℝ) + 1) * Φ)
  have h₃ := mul_le_mul_of_nonneg_left hlΦ (by positivity : 0 ≤ ((L : ℝ) + 1) * ρ)
  have h₄ : (L + 1) * (Φ / x) * y * ρ = (L + 1) * Φ * (ρ * (y / x)) := by ring
  rw [h₄]
  linarith

theorem repair_step {Z : Type u} {T : Type w} (h : Z → ℝ) (d : Z → T → ℝ) (ρ r s : T → ℝ)
    (test : T → Prop) (hρ : ∀ t, 0 ≤ ρ t) (hr : ∀ t, 0 ≤ r t) (hs : ∀ t, 0 ≤ s t)
    (degenerate : ∀ X t, test t → ρ t = 0 ∨ r t = 0 → d X t ≤ 0)
    (limit : ∀ (𝒰 : Ultrafilter ℕ) (X : ℕ → Z), ∃ Y, Tendsto (fun i => h (X i)) 𝒰 (𝓝 (h Y)) ∧
      ∀ t, Tendsto (fun i => d (X i) t) 𝒰 (𝓝 (d Y t)))
    (twist : ∀ X (l C : ℝ), (∀ t, d X t ≤ s t + l * ρ t + C * r t) → ∀ m, test m → 0 < ρ m →
      0 < r m → ∃ Q K, (ρ m + r m) * h X ≤ ρ m * h Q + r m * h K ∧
        (∀ α c : ℝ, 0 ≤ α → (∀ t, test t → d X t ≤ α * s t + c * ρ t) →
          ∀ t, test t → d Q t ≤ α * s t + (c - (d X m - α * s m) / ρ m) * ρ t) ∧
        ∀ t, d K t ≤ s t + (l + (s m + l * ρ m) / r m) * ρ t +
          (C + (s m + l * ρ m) / r m - d X m / r m) * r t)
    (X₀ : Z) {l C : ℝ} (tame : ∀ t, d X₀ t ≤ s t + l * ρ t + C * r t)
    (pos : 0 < h X₀) {L : ℕ} (hL : 1 ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y, 0 < h Y ∧ ∀ t, test t → d Y t ≤ (1 + 1 / L) * s t + ε * ρ t := by
  obtain ⟨B, hB⟩ := exists_bound_of_limit fun 𝒰 X => (limit 𝒰 X).elim fun Y hY => ⟨_, hY.1⟩
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  obtain ⟨X, l, C, hl, hC, hd, hX, maximal⟩ := exists_max_ratio h d ρ r s limit hL
    (le_max_right l 1) (le_max_right C 0) (X₀ := X₀) (fun t => (tame t).trans (by
      linarith [mul_le_mul_of_nonneg_right (le_max_left l 1) (hρ t),
        mul_le_mul_of_nonneg_right (le_max_left C 0) (hr t)])) pos
  set α : ℝ := 1 + 1 / L with hα
  have αpos : 0 < α := by positivity
  have Epos : 0 < α * ((l + L * C) / h X) := by positivity
  set E := α * ((l + L * C) / h X) with hE
  have key (m) (hm : test m) (big : 0 < d X m - α * s m) : 0 < ρ m ∧ ∃ Q,
      d X m - α * s m ≤ E * h Q * ρ m ∧ ∀ c : ℝ, (∀ t, test t → d X t ≤ α * s t + c * ρ t) →
        ∀ t, test t → d Q t ≤ α * s t + (c - (d X m - α * s m) / ρ m) * ρ t := by
    have dpos : 0 < d X m := by nlinarith [hs m]
    have ρpos : 0 < ρ m := (hρ m).lt_of_ne' fun z => (degenerate X m hm (.inl z)).not_gt dpos
    have rpos : 0 < r m := (hr m).lt_of_ne' fun z => (degenerate X m hm (.inr z)).not_gt dpos
    obtain ⟨Q, K, mean, hQ, hK⟩ := twist X l C hd m hm ρpos rpos
    have hsm := hs m
    have hu : 0 ≤ (s m + l * ρ m) / r m := by positivity
    have hC' : 0 ≤ C + (s m + l * ρ m) / r m - d X m / r m := by
      have : d X m / r m ≤ (s m + l * ρ m + C * r m) / r m := by
        gcongr
        exact hd m
      rw [add_div, mul_div_cancel_right₀ _ rpos.ne'] at this
      linarith
    have bound := ratio_bound hX hl hC ρpos rpos mean (by positivity)
      (maximal K _ _ (by linarith) hC' hK)
    refine ⟨ρpos, Q, ?_, fun c => hQ α c αpos.le⟩
    have hLα : L * α = L + 1 := by
      rw [hα]
      field_simp
    rw [← mul_le_mul_iff_right₀ hL']
    rw [← hLα] at bound
    rw [hE]
    linarith
  have induct (n : ℕ) : (∀ t, test t → d X t ≤ α * s t + n * ε * ρ t) →
      ∃ Y, 0 < h Y ∧ ∀ t, test t → d Y t ≤ α * s t + ε * ρ t := by
    induction n with
    | zero =>
      refine fun le => ⟨X, hX, fun t ht => (le t ht).trans ?_⟩
      simpa using mul_nonneg hε.le (hρ t)
    | succ n ih =>
      intro le
      by_cases small : ∀ t, test t → d X t ≤ α * s t + n * ε * ρ t
      · exact ih small
      push Not at small
      obtain ⟨m, hm, big⟩ := small
      have nonneg : 0 ≤ n * ε * ρ m := mul_nonneg (by positivity) (hρ m)
      obtain ⟨ρpos, Q, hQ, bound⟩ := key m hm (by linarith)
      refine ⟨Q, ?_, fun t ht => (bound _ le t ht).trans ?_⟩
      · have : 0 < E * h Q * ρ m := by linarith
        exact (mul_pos_iff_of_pos_left Epos).1 ((mul_pos_iff_of_pos_right ρpos).1 this)
      · have : n * ε ≤ (d X m - α * s m) / ρ m := (le_div_iff₀ ρpos).2 (by linarith)
        push_cast
        nlinarith [hρ t]
  obtain ⟨n, hn⟩ := exists_nat_ge (E * B / ε)
  refine induct n fun t ht => ?_
  have nonneg : 0 ≤ n * ε * ρ t := mul_nonneg (by positivity) (hρ t)
  by_contra! big
  obtain ⟨ρpos, Q, hQ, -⟩ := key t ht (by linarith)
  have h₁ : E * h Q ≤ n * ε :=
    (mul_le_mul_of_nonneg_left (hB Q) Epos.le).trans ((div_le_iff₀ hε).1 hn)
  linarith [mul_le_mul_of_nonneg_right h₁ ρpos.le]

theorem repair_abstract {Z : Type u} {T : Type w} (h : Z → ℝ) (d : Z → T → ℝ) (ρ r s : T → ℝ)
    (test : T → Prop) (hρ : ∀ t, 0 ≤ ρ t) (hr : ∀ t, 0 ≤ r t) (hs : ∀ t, 0 ≤ s t)
    (degenerate : ∀ X t, test t → ρ t = 0 ∨ r t = 0 → d X t ≤ 0)
    (limit : ∀ (𝒰 : Ultrafilter ℕ) (X : ℕ → Z), ∃ Y, Tendsto (fun i => h (X i)) 𝒰 (𝓝 (h Y)) ∧
      ∀ t, Tendsto (fun i => d (X i) t) 𝒰 (𝓝 (d Y t)))
    (twist : ∀ X (l C : ℝ), (∀ t, d X t ≤ s t + l * ρ t + C * r t) → ∀ m, test m → 0 < ρ m →
      0 < r m → ∃ Q K, (ρ m + r m) * h X ≤ ρ m * h Q + r m * h K ∧
        (∀ α c : ℝ, 0 ≤ α → (∀ t, test t → d X t ≤ α * s t + c * ρ t) →
          ∀ t, test t → d Q t ≤ α * s t + (c - (d X m - α * s m) / ρ m) * ρ t) ∧
        ∀ t, d K t ≤ s t + (l + (s m + l * ρ m) / r m) * ρ t +
          (C + (s m + l * ρ m) / r m - d X m / r m) * r t)
    (X₀ : Z) {l C : ℝ} (tame : ∀ t, d X₀ t ≤ s t + l * ρ t + C * r t) :
    ∃ Y, h X₀ ≤ h Y ∧ ∀ t, test t → d Y t ≤ s t := by
  have step (n : ℕ) : ∃ Y, h X₀ - 1 / ((n : ℝ) + 1) < h Y ∧
      ∀ t, test t → d Y t ≤ (1 + 1 / ((n : ℝ) + 1)) * s t + 1 / ((n : ℝ) + 1) * ρ t := by
    have pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨Y, hY, le⟩ := repair_step (fun X => h X - (h X₀ - 1 / ((n : ℝ) + 1))) d ρ r s test
      hρ hr hs degenerate
      (fun 𝒰 X => (limit 𝒰 X).imp fun Y hY => ⟨hY.1.sub_const _, hY.2⟩)
      (fun X l C hd m hm h₁ h₂ => (twist X l C hd m hm h₁ h₂).imp fun Q hQ => hQ.imp fun K hK =>
        ⟨by linarith [hK.1], hK.2⟩) X₀ tame (by linarith) (Nat.le_add_left 1 n) pos
    exact ⟨Y, by linarith, by simpa only [Nat.cast_add, Nat.cast_one] using le⟩
  choose Y hY le using step
  obtain ⟨W, th, td⟩ := limit (Ultrafilter.of atTop) Y
  have zero : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ)
      (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)
  refine ⟨W, ?_, fun t ht => ?_⟩
  · simpa using le_of_tendsto_of_tendsto' (zero.const_sub (h X₀)) th fun n => (hY n).le
  · simpa using le_of_tendsto_of_tendsto' (td t)
      (((zero.const_add 1).mul_const (s t)).add (zero.mul_const (ρ t))) fun n => le n t ht

end ExactProducts
