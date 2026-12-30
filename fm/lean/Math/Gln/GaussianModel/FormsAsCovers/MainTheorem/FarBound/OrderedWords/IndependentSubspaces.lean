import Mathlib

namespace FormsAsCovers.Summit.Far.Orders

open Finset

variable {α : Type*} [Lattice α] {τ v w : α → ℝ}

def IsValuation (μ : α → ℝ) : Prop := ∀ a b, μ (a ⊔ b) = μ a + μ b - μ (a ⊓ b)

theorem variance_mono (mono : Monotone τ) (hτ : IsValuation τ) (hv : IsValuation v) (hw : IsValuation w)
    (late : ∀ a b, ∃ k, (τ (a ⊓ k) = v a ∧ v (a ⊓ k) = w a) ∧ τ (b ⊓ k) = v b ∧ v (b ⊓ k) = w b) (t : ℝ) :
    Monotone fun a => w a - 2 * t * v a + t ^ 2 * τ a := by
  have key (N : ℕ) : ∀ s : ℝ, Monotone fun a => N * (N - 1) * w a + N * (1 + 2 * s) * v a + s ^ 2 * τ a := by
    induction N with
    | zero => exact fun s a b l => by simpa using mul_le_mul_of_nonneg_left (mono l) (sq_nonneg s)
    | succ N h =>
      intro s a b l
      obtain ⟨k, ⟨a₁, a₂⟩, b₁, b₂⟩ := late a b
      have p := h (s + 1) (inf_le_inf_right k l)
      have q := h s (sup_le l (inf_le_left (b := k)))
      simp only [hτ _ _, hv _ _, hw _ _, ← inf_assoc, inf_of_le_left l, a₁, a₂, b₁, b₂] at p q
      push_cast; linarith
  refine fun a b l => not_lt.1 fun lt => ?_
  obtain ⟨N, big⟩ := exists_lt_nsmul (sub_pos.2 lt) (v b - v a - (w b - w a))
  have := key (N + 1) (-(N + 1) * t) l
  simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at this big lt
  linarith [mul_lt_mul_of_pos_left (add_lt_add big lt) (N.cast_add_one_pos (α := ℝ))]

variable [BoundedOrder α]

structure IsTail (τ v w : α → ℝ) : Prop where
  mono : Monotone τ
  val : IsValuation τ ∧ IsValuation v ∧ IsValuation w
  bot : τ ⊥ = 0 ∧ v ⊥ = 0 ∧ w ⊥ = 0
  top : τ ⊤ ≤ 1
  variance (t : ℝ) : Monotone fun a => w a - 2 * t * v a + t ^ 2 * τ a

namespace IsTail

variable (h : IsTail τ v w) {V : α} {c : ℝ} {K : ℕ → α} {P : ℕ → Sublattice α}
include h

theorem chain_le {F : ℕ → α} (anti : Antitone F) (top : F 0 = ⊤) {n : ℕ} (bot : F (n + 1) = ⊥) (V : α) (δ s : ℝ) :
    2 * δ * (s * ∑ j ∈ range n, τ (V ⊓ F (j + 1)) - v V) ≤
      δ ^ 2 * τ V + w ⊤ - 2 * s * ∑ j ∈ range n, v (F (j + 1)) + s ^ 2 * ∑ j ∈ range n, (2 * j + 1) * τ (F (j + 1)) := by
  have key (n : ℕ) : 2 * δ * (s * ∑ j ∈ range n, τ (V ⊓ F (j + 1)) - v V) + (w (F n) - 2 * (n * s) * v (F n) + (n * s) ^ 2 * τ (F n)) +
      2 * δ * (v (V ⊓ F n) - n * s * τ (V ⊓ F n)) + δ ^ 2 * τ (V ⊓ F n) ≤
      δ ^ 2 * τ V + w ⊤ - 2 * s * ∑ j ∈ range n, v (F (j + 1)) + s ^ 2 * ∑ j ∈ range n, (2 * j + 1) * τ (F (j + 1)) := by
    induction n with
    | zero => simp [top]; linarith
    | succ n k =>
      have l := anti (n.le_add_right 1)
      have p := h.variance (n * s - δ) (inf_le_inf_left V l)
      have q := h.variance (n * s) (sup_le (inf_le_right (a := V)) l)
      simp only [h.val.1 _ _, h.val.2.1 _ _, h.val.2.2 _ _, inf_assoc, inf_of_le_right l] at p q
      simp only [sum_range_succ]; push_cast; linarith
  simpa [sum_range_succ, bot, h.bot] using key (n + 1)

variable (mono : Monotone P) (ends : ⊥ ∈ P 0 ∧ ⊤ ∈ P 0) (mem : ∀ n, K n ∈ P (n + 1)) (free : ∀ n, ∀ U ∈ P n, τ (U ⊓ K n) ≤ v U) (mean : ∀ n, v (K n) = w ⊤)
  (leans : ∀ n, c ≤ τ (V ⊓ K n))
include mono ends mem free mean leans

theorem exists_chain (n : ℕ) : ∃ F : ℕ → α, Antitone F ∧ F 0 = ⊤ ∧ F (n + 1) = ⊥ ∧ (∀ j, F j ∈ P n) ∧ n * c ≤ ∑ j ∈ range n, τ (V ⊓ F (j + 1)) ∧
    ∑ j ∈ range n, v (F (j + 1)) = n * w ⊤ ∧ ∑ j ∈ range n, (2 * j + 1) * τ (F (j + 1)) ≤ n + n ^ 2 * w ⊤ := by
  induction n with
  | zero => exact ⟨(·.casesOn ⊤ fun _ => ⊥), antitone_nat_of_succ_le fun _ => bot_le, rfl, rfl, (·.casesOn ends.2 fun _ => ends.1), by simp⟩
  | succ n k =>
    obtain ⟨F, anti, top, bot, m, a, b, d⟩ := k
    obtain ⟨G, G0, hG⟩ : ∃ G : ℕ → α, G 0 = ⊤ ∧ ∀ j, G (j + 1) = F (j + 1) ⊔ F j ⊓ K n := ⟨(·.casesOn ⊤ fun j => F (j + 1) ⊔ F j ⊓ K n), rfl, fun _ => rfl⟩
    have step (j) := anti (Nat.le_add_right j 1)
    have key (N : ℕ) : ∑ j ∈ range N, τ (V ⊓ F (j + 1)) + τ (V ⊓ K n) ≤ ∑ j ∈ range N, τ (V ⊓ G (j + 1)) + τ (V ⊓ (F N ⊓ K n)) ∧
        ∑ j ∈ range N, v (G (j + 1)) + v (F N ⊓ K n) = ∑ j ∈ range N, v (F (j + 1)) + w ⊤ ∧
        ∑ j ∈ range N, (2 * j + 1) * τ (G (j + 1)) + (2 * N + 1) * τ (F N ⊓ K n) ≤ ∑ j ∈ range N, (2 * j + 1) * τ (F (j + 1)) + 1 + 2 * ∑ j ∈ range N, v (F (j + 1)) := by
      induction N with
      | zero => simpa [top, mean] using (h.mono le_top).trans h.top
      | succ N k =>
        have e : F (N + 1) ⊓ (F N ⊓ K n) = F (N + 1) ⊓ K n := by rw [← inf_assoc, inf_of_le_left (step N)]
        have p := h.mono (le_inf_sup (a := V) (b := F (N + 1)) (c := F N ⊓ K n))
        rw [h.val.1, ← inf_inf_distrib_left, e] at p
        simp only [sum_range_succ, hG N, h.val.1 (F _) _, h.val.2.1 _ _, e]; push_cast
        exact ⟨by linarith [k.1], by linarith [k.2.1], by linarith [k.2.2, free n _ (m (N + 1))]⟩
    obtain ⟨p, q, r⟩ := key (n + 1)
    have w0 : 0 ≤ w ⊤ := by simpa [h.bot] using h.variance 0 (bot_le (a := ⊤))
    have up := mono n.le_succ
    refine ⟨G, antitone_nat_of_succ_le ?_, G0, by simp [hG, bot, bot_unique ((step _).trans bot.le)], ?_, ?_⟩
    · rintro (_ | j)
      exacts [G0 ▸ le_top, by rw [hG, hG]; exact sup_le_sup (step _) (inf_le_inf_right _ (step _))]
    · rintro (_ | j)
      exacts [G0 ▸ top ▸ up (m 0), hG j ▸ Sublattice.sup_mem (up (m _)) (Sublattice.inf_mem (up (m _)) (mem n))]
    · simp only [sum_range_succ, bot, bot_inf_eq, inf_bot_eq, h.bot] at p q r ⊢; push_cast
      exact ⟨by linarith [leans n], by linarith, by linarith⟩

theorem le_subspace_value : c ≤ v V := by
  refine le_of_forall_pos_le_add fun δ pos => ?_
  obtain ⟨n, n0, small⟩ := Real.exists_nat_pos_inv_lt (pow_pos pos 2)
  obtain ⟨F, anti, top, bot, -, a, b, d⟩ := h.exists_chain mono ends mem free mean leans n
  have := h.chain_le anti top bot V δ (n : ℝ)⁻¹
  grw [← a, b, d, (h.mono le_top).trans h.top] at this
  rw [show ((n : ℝ)⁻¹) ^ 2 * (n + n ^ 2 * w ⊤) = (n : ℝ)⁻¹ + w ⊤ by field_simp, mul_assoc 2 (n : ℝ)⁻¹] at this
  simp only [inv_mul_cancel_left₀ (show (n : ℝ) ≠ 0 by positivity)] at this
  nlinarith

end IsTail

end FormsAsCovers.Summit.Far.Orders
