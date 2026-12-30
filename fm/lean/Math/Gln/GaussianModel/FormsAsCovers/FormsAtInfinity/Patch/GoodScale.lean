import Gln.GaussianModel.AllRanks.EntryTimes.Analysis.LatticePackingSums

namespace FormsAsCovers.Infinity.Patch

open Finset Module Filter

variable {A E F : Type} [AddCommGroup A] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def Free (ρ : A →+ F) (x : A →+ E) (θ R : ℝ) : Prop := ∀ a ≠ 0, θ ≤ ‖ρ a‖ ∨ R ≤ ‖x a‖

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem Free.mono {ρ : A →+ F} {x : A →+ E} {θ R θ' R' : ℝ} (h : Free ρ x θ R) (l : θ' ≤ θ)
    (l' : R' ≤ R) : Free ρ x θ' R' := fun a ne => (h a ne).imp l.trans l'.trans

theorem exists_many (ρ : A →+ F) (x : A →+ E) (R : ℕ → ℝ) (mono : Monotone R) (N B : ℕ)
    (hB : 1 ≤ B) (θ : ℝ)
    (H : ∀ l ≤ N, ∀ a ≠ 0, ‖x a‖ ≤ R l → ‖ρ a‖ ≤ θ → ¬Free ρ x (‖ρ a‖ / (2 * B)) (R (l + 1))) (i : ℕ) :
    ∀ l, l + i ≤ N + 1 → ∀ a ≠ 0, ‖x a‖ ≤ R l → ‖ρ a‖ ≤ θ →
      ∃ S : Finset A, #S = B ^ i ∧ ∀ s ∈ S, ‖ρ s‖ ≤ B * ‖ρ a‖ ∧ ‖x s‖ ≤ i * (B * R N) := by
  classical
  have hB' : (1 : ℝ) ≤ B := mod_cast hB
  induction i with
  | zero => exact fun l _ a _ _ _ => ⟨{0}, by simp, by simp; positivity⟩
  | succ i ih =>
    intro l hl a ne hx hρ
    have := H l (by omega) a ne hx hρ
    simp only [Free, not_forall, not_or, not_le] at this
    obtain ⟨a', ne', h₁, h₂⟩ := this
    rw [lt_div_iff₀ (by positivity)] at h₁
    obtain ⟨S, hS, P⟩ := ih (l + 1) (by omega) a' ne' h₂.le (by nlinarith [norm_nonneg (ρ a')])
    refine ⟨(S ×ˢ range B).image fun p => p.1 + p.2 • a, ?_, ?_⟩
    · rw [card_image_of_injOn, card_product, hS, card_range, pow_succ]
      rintro ⟨s, m⟩ h ⟨s', m'⟩ h' e
      simp only [coe_product, Set.mem_prod, mem_coe] at h h' e
      suffices m = m' by subst this; simpa using e
      by_contra d
      have e' : ((m : ℝ) - m') • ρ a = ρ s' - ρ s := by
        have := congrArg ρ e
        simp only [map_add, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ] at this
        rw [sub_smul, sub_eq_sub_iff_add_eq_add, add_comm, this]
      have o : (1 : ℝ) ≤ |(m : ℝ) - m'| := mod_cast Int.one_le_abs (z := (m : ℤ) - m') (by omega)
      have := norm_sub_le (ρ s') (ρ s)
      rw [← e', norm_smul, Real.norm_eq_abs] at this
      nlinarith [(P s h.1).1, (P s' h'.1).1, norm_nonneg (ρ a)]
    · simp only [mem_image, mem_product, mem_range]
      rintro _ ⟨⟨s, m⟩, ⟨h, hm⟩, rfl⟩
      have hm' : (m : ℝ) + 1 ≤ B := mod_cast hm
      have := hx.trans (mono (show l ≤ N by omega))
      simp only [map_add, map_nsmul]
      constructor <;> refine (norm_add_le _ _).trans ?_ <;> rw [RCLike.norm_nsmul ℝ, nsmul_eq_mul]
      · nlinarith [(P s h).1, norm_nonneg (ρ a)]
      · push_cast
        nlinarith [(P s h).2, norm_nonneg (x a)]

variable (E) in
theorem exists_scale [FiniteDimensional ℝ E] {n : ℕ} (hn : finrank ℝ E ≤ n) (R : ℕ → ℝ)
    (mono : Monotone R) (pos : 0 < R 0) : ∃ K ≥ (1 : ℝ), ∀ {A F : Type} [AddCommGroup A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (ρ : A →+ F) (x : A →+ E) (θ : ℝ), Free ρ x θ (R 0) →
    Free ρ x (θ / K) (R 1) ∨
      ∃ l ≤ n + 1, ∃ a ≠ 0, ‖x a‖ ≤ R l ∧ ‖ρ a‖ ≤ θ ∧ Free ρ x (‖ρ a‖ / K) (R (l + 1)) := by
  have pN := pos.trans_le (mono (n + 1).zero_le)
  obtain ⟨B, hB⟩ := exists_nat_gt ((2 * ((n + 1) * R (n + 1)) / R 0 + 1) ^ n)
  have pB : (0 : ℝ) < B := lt_trans (by positivity) hB
  have oB : 1 ≤ B := Nat.cast_pos.1 pB
  have oB' : (1 : ℝ) ≤ B := mod_cast oB
  refine ⟨2 * B, by linarith, fun {A F} _ _ _ ρ x θ free => ?_⟩
  by_contra! H
  obtain ⟨h, H⟩ := H
  simp only [Free, not_forall, not_or, not_le] at h
  obtain ⟨a, ne, h₁, h₂⟩ := h
  rw [lt_div_iff₀ (by positivity)] at h₁
  obtain ⟨S, hS, P⟩ := exists_many ρ x R mono (n + 1) B oB θ H (n + 1) 1 (by omega) a ne h₂.le
    (by nlinarith [norm_nonneg (ρ a)])
  have := Grand.Entry.card_le_of_apart (s := S) (p := x) (x := 0) (ρ := (n + 1) * (B * R (n + 1))) hn pos
    (by positivity) (fun s h s' h' d => by
      simpa using (free _ (sub_ne_zero.2 d)).resolve_left <| not_le.2 <| by
        rw [map_sub]; linarith [norm_sub_le (ρ s) (ρ s'), (P s h).1, (P s' h').1])
    fun s h => by simpa using (P s h).2
  have l : 2 * ((n + 1) * (B * R (n + 1))) / R 0 + 1 ≤ B * (2 * ((n + 1) * R (n + 1)) / R 0 + 1) := by
    rw [mul_add]; exact add_le_add (le_of_eq (by ring)) (by linarith)
  grw [l, hS, mul_pow] at this
  push_cast at this
  rw [pow_succ] at this
  exact hB.not_ge (le_of_mul_le_mul_left this (by positivity))

end FormsAsCovers.Infinity.Patch
