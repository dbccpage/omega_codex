import Gln.GaussianModel.FiniteCovers.Entropy.Shannon
import Gln.GaussianModel.Foundations.Motives.Readings.Values.TypicalRegisters

noncomputable section
namespace FiniteCoverTheory.Entropy.Hash
open Finset Filter Topology Real GaussianFoundations.Motives.Readings Classical
open Fintype (card)
open scoped BigOperators

variable {Ω α β A B : Type} [Fintype Ω] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

theorem values_prob_eq_prob (E : Ω → Prop) : Values.pr E = pr E := by simp [prob_eq_card, Values.pr]

theorem expect_collide [Fintype α] [DecidableEq α] (a b : α) :
    𝔼 ψ : α → A, (if ψ a = ψ b then (Fintype.card A : ℝ) else 0) = 1 + if a = b then (Fintype.card A - 1 : ℝ) else 0 := by
  obtain rfl | n := eq_or_ne a b
  · simp
  · rw [(Lens.apply (A := fun _ => A) a).expect_eq]; simp [n, n.symm, NNRat.smul_def]

variable [Nonempty Ω]

theorem exists_uniform (d : Fintype.card A ∣ Fintype.card Ω) (f : Ω → A) (G : Ω → Prop) : ∃ u, Uniform u ∧
    pr (fun x => u x ≠ f x) ^ 2 ≤ 𝔼 x, (if G x then pr (f · = f x) * Fintype.card A else 0) + 1 - 2 * pr G := by
  obtain ⟨n, d⟩ := d
  obtain ⟨e, h⟩ := Values.exists_coupling (Ω' := A × Fin n) (by simpa) f Prod.fst
  have : Nonempty (Fin n) := .map (fun x => (e x).2) ‹_›
  have u : Uniform fun x => (e x).1 := fun g => (uniform_equiv e (g ·.1)).trans (uniform_fst g)
  simp only [values_prob_eq_prob] at h
  have l a : pr (fun x => (e x).1 = a ∧ (e x).1 ≠ f x) ≤ |(Fintype.card A : ℝ)⁻¹ - pr fun x => f x = a ∧ G x| := by
    obtain l | l := le_total (pr (f · = a)) (pr fun y : A × Fin n => y.1 = a)
    · grw [← le_abs_self, le_sub_iff_add_le, ← uniform_iff.1 u a, pr, pr, pr, ← expect_add_distrib]
      exact expect_le_expect fun x _ => by have := (h a x).1 l; grind
    · exact (prob_mono₇ fun x k => k.2 (k.1.trans ((h a x).2 l k.1).symm)).trans (by simp)
  refine ⟨_, u, ?_⟩
  rw [← sum_prob (k := fun x => (e x).1) fun _ _ => mem_univ _, ← sum_prob (k := f) (E := G) fun _ _ => mem_univ _,
    ← sum_prob_mul (k := f) (fun _ _ => mem_univ _) fun a => pr (f · = a) * Fintype.card A,
    show (1 : ℝ) = ∑ _a : A, (Fintype.card A : ℝ)⁻¹ by simp]
  grw [sq_sum_le_card_mul_sum_sq]; simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib, card_univ]; gcongr 1 with a
  have := prob_nonneg₆ fun x => f x = a ∧ G x
  grw [pow_le_pow_left₀ (prob_nonneg₆ _) (l a), sq_abs, ← prob_mono₇ (E := fun x => f x = a ∧ G x) (F := (f · = a)) fun _ => And.left]
  apply le_of_eq; field_simp; ring

def Spread (k : Ω → α) (N δ : ℝ) : Prop := pr (fun x => δ < pr (k · = k x) * (N - 1)) ≤ δ

theorem leftover (d : Fintype.card (A × B) ∣ Fintype.card Ω) {k : Ω → α} {k' : Ω → β} {δ : ℝ} (a : Spread k (Fintype.card A) δ)
    (b : Spread k' (Fintype.card B) δ) (c : Spread (fun x => (k x, k' x)) (Fintype.card A * Fintype.card B) δ) :
    ∃ (f : Ω → A) (f' : Ω → B) (u : Ω → A × B), f.FactorsThrough k ∧ f'.FactorsThrough k' ∧ Uniform u ∧ pr (fun x => u x ≠ (f x, f' x)) ^ 2 ≤ 9 * δ := by
  have p : 0 ≤ δ := (prob_nonneg₆ _).trans a
  have M1 : (1 : ℝ) ≤ Fintype.card A := mod_cast Fintype.card_pos
  have N1 : (1 : ℝ) ≤ Fintype.card B := mod_cast Fintype.card_pos
  obtain ⟨G, usual, good⟩ : ∃ G : Ω → Prop, 1 - (δ + (δ + δ)) ≤ pr G ∧ ∀ x, G x → ¬(δ < pr (k · = k x) * (Fintype.card A - 1) ∨
      δ < pr (k' · = k' x) * (Fintype.card B - 1) ∨ δ < pr (fun y => (k y, k' y) = (k x, k' x)) * (Fintype.card A * Fintype.card B - 1)) :=
    ⟨_, by rw [prob_not₃]; gcongr 1; exact (prob_or_le₃ ..).trans (add_le_add a ((prob_or_le₃ ..).trans (add_le_add b c))), fun _ => id⟩
  have fin {α} (k : Ω → α) : ∃ K : Ω → Ω, ∀ x y, K x = K y ↔ k x = k y :=
    ⟨fun x => k.invFun (k x), fun x y => ⟨fun e => Function.apply_invFun_apply.symm.trans ((congrArg k e).trans Function.apply_invFun_apply), congrArg _⟩⟩
  obtain ⟨K, e⟩ := fin k; obtain ⟨K', e'⟩ := fin k'
  obtain ⟨ψ, -, l⟩ := exists_le_of_expect_le (s := univ) (a := 1 + 3 * δ) (f := fun ψ : (Ω → A) × (Ω → B) =>
      𝔼 x, if G x then pr (fun y => (ψ.1 (K y), ψ.2 (K' y)) = (ψ.1 (K x), ψ.2 (K' x))) * Fintype.card (A × B) else 0) univ_nonempty <| by
    rw [expect_comm]; refine expect_le univ_nonempty fun x _ => ?_
    by_cases g : G x; swap
    · simp [g]; positivity
    calc _ = 𝔼 y, (𝔼 ψ : Ω → A, if ψ (K y) = ψ (K x) then (Fintype.card A : ℝ) else 0) *
            𝔼 ψ : Ω → B, if ψ (K' y) = ψ (K' x) then (Fintype.card B : ℝ) else 0 := by
          simp only [g, ↓reduceIte, prob_mul_eq_expect]; rw [expect_comm]
          simp only [expect_mul_expect, ← univ_product_univ, expect_product, ite_zero_mul_ite_zero, Prod.mk.injEq, Fintype.card_prod, Nat.cast_mul]
      _ ≤ 𝔼 _y : Ω, 1 + pr (k · = k x) * (Fintype.card A - 1) + pr (k' · = k' x) * (Fintype.card B - 1) +
            pr (fun y => (k y, k' y) = (k x, k' x)) * (Fintype.card A * Fintype.card B - 1) := by
          simp only [expect_collide, prob_mul_eq_expect, ← expect_add_distrib, e, e']
          exact expect_le_expect fun y _ => by by_cases i : k y = k x <;> by_cases j : k' y = k' x <;> simp [i, j]; linarith
      _ ≤ _ := by have := good x g; push Not at this; rw [Fintype.expect_const]; linarith
  obtain ⟨u, v, m⟩ := exists_uniform d (fun x => (ψ.1 (K x), ψ.2 (K' x))) G
  exact ⟨ψ.1 ∘ K, ψ.2 ∘ K', u, fun x y h => congrArg ψ.1 ((e ..).2 h), fun x y h => congrArg ψ.2 ((e' ..).2 h), v, m.trans (by linarith)⟩

theorem eventually_spread (k : Ω → α) {t δ : ℝ} (l : t < 1) (p : 0 < δ) :
    ∀ᶠ s : ℕ in atTop, ∀ N > 0, logb 2 N ≤ t * ent k * s → Spread (fun (x : Fin s → Ω) i => k (x i)) N δ := by
  obtain z | q := (ent_nonneg k).eq_or_lt'
  · refine .of_forall fun s N n h => (prob_mono₇ fun x e => e.not_ge (p.le.trans' ?_)).trans (prob_false.trans_le p.le)
    exact mul_nonpos_of_nonneg_of_nonpos (prob_nonneg₆ _) (by simpa [z, logb_nonpos_iff one_lt_two n] using h)
  have η : 0 < (1 - t) * ent k / 2 := by have := sub_pos.2 l; positivity
  filter_upwards [(Values.large_numbers (fun x => logb 2 (pr (k · = k x))) η).eventually_le_const p,
    (tendsto_natCast_atTop_atTop.const_mul_atTop η).eventually_ge_atTop (-logb 2 δ)] with s rare big N n h
  refine (prob_mono₇ fun x e => ?_).trans ((values_prob_eq_prob _).ge.trans rare)
  have q i : 0 < pr (k · = k (x i)) := prob_pos₄ (x i) rfl
  have r := prod_pos (s := univ) fun i _ => q i
  simp only [funext_iff, prob_pi₂ fun i y => k y = k (x i)] at e
  have := logb_lt_logb one_lt_two p (e.trans (mul_lt_mul_of_pos_left (sub_one_lt N) r))
  rw [logb_mul r.ne' n.ne', logb_prod _ _ fun i _ => (q i).ne'] at this
  rw [show 𝔼 x, logb 2 (pr (k · = k x)) = -ent k by simp [ent, expect_neg_distrib]]; linarith

end FiniteCoverTheory.Entropy.Hash
