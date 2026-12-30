import Gln.ForMathlib.Probability.Uniform

open Real
open scoped BigOperators

namespace Finset

variable {Ω α β : Type*} (s : Finset Ω)

noncomputable def surprisal (X : Ω → α) (a : α) : ℝ := -log (s.prob (X · = a))

protected noncomputable def entropy (X : Ω → α) : ℝ := 𝔼 ω ∈ s, s.surprisal X (X ω)

noncomputable abbrev condSurprisal (X : Ω → α) (Y : Ω → β) (ω : Ω) : ℝ :=
  (s.fibre Y ω).surprisal X (X ω)

noncomputable def condEntropy (X : Ω → α) (Y : Ω → β) : ℝ := 𝔼 ω ∈ s, s.condSurprisal X Y ω

variable {s} {X : Ω → α} {Y : Ω → β} {E : Ω → Prop} {ω : Ω}

theorem surprisal_nonneg (a : α) : 0 ≤ s.surprisal X a :=
  neg_nonneg.2 (log_nonpos prob_nonneg prob_le_one)

@[simp] theorem surprisal_const (a : α) : s.surprisal (fun _ ↦ a) a = 0 := by simp [surprisal, prob]

theorem surprisal_eq_log_sub (hω : ω ∈ s) : s.surprisal X (X ω) = log #s - log #(s.fibre X ω) := by
  rw [surprisal, prob, ← fibre, log_div, neg_sub]
  · exact mod_cast (fibre_nonempty hω).card_ne_zero
  · exact mod_cast card_ne_zero_of_mem hω

theorem sum_exp_neg_surprisal [DecidableEq α] (hs : s.Nonempty) :
    ∑ a ∈ s.image X, exp (-s.surprisal X a) = 1 :=
  calc _ = ∑ a ∈ s.image X, s.prob (X · = a) * 1 := sum_congr rfl <| forall_mem_image.2 fun ω hω => by
        simp [surprisal, exp_log (prob_pos (E := (X · = X ω)) hω rfl)]
    _ = 1 := by simp [← expect_comp_eq_sum fun _ => mem_image_of_mem X, hs, -mul_one]

theorem entropy_le_expect (hs : s.Nonempty) {t : Finset α} (ht : ∀ ω ∈ s, X ω ∈ t) (ℓ : α → ℝ)
    (sum_le : ∑ a ∈ t, exp (-ℓ a) ≤ 1) : s.entropy X ≤ 𝔼 ω ∈ s, ℓ (X ω) := by
  let p (a : α) := s.prob (X · = a)
  have term_le (a : α) : p a * (exp (-ℓ a) / p a) ≤ exp (-ℓ a) := by
    grw [mul_div_left_comm, div_self_le_one, mul_one]
  calc s.entropy X ≤ 𝔼 ω ∈ s, (ℓ (X ω) + (exp (-ℓ (X ω)) / p (X ω) - 1)) := expect_le_expect fun ω hω => by
        have pos : 0 < p (X ω) := prob_pos hω rfl
        grw [← log_le_sub_one_of_pos (by positivity)]
        simp [log_div _ pos.ne', p, surprisal, sub_eq_add_neg]
    _ = 𝔼 ω ∈ s, ℓ (X ω) + (∑ a ∈ t, p a * (exp (-ℓ a) / p a) - 1) := by
        simp [expect_add_distrib, expect_sub_distrib, p, ← expect_comp_eq_sum ht, hs]
    _ ≤ _ := by grw [term_le, sum_le, sub_self, add_zero]

theorem entropy_le_log_card (hs : s.Nonempty) {t : Finset α} (ht : ∀ ω ∈ s, X ω ∈ t) :
    s.entropy X ≤ log #t := by
  have pos : (0 : ℝ) < #t := mod_cast card_pos.2 ⟨_, ht _ hs.choose_spec⟩
  simpa [hs] using
    entropy_le_expect hs ht (fun _ ↦ log #t) (by simp [exp_neg, exp_log pos, pos.ne'])

theorem entropy_prod_le (hs : s.Nonempty) :
    s.entropy (fun ω ↦ (X ω, Y ω)) ≤ s.entropy X + s.entropy Y := by
  classical
  have product : ∑ x ∈ s.image X ×ˢ s.image Y,
      exp (-(s.surprisal X x.1 + s.surprisal Y x.2)) ≤ 1 := by
    simp [sum_product, exp_add, ← sum_mul, sum_exp_neg_surprisal hs]
  exact (entropy_le_expect hs (by grind) _ product).trans_eq (expect_add_distrib ..)

theorem condEntropy_eq_expect : s.condEntropy X Y = 𝔼 ω ∈ s, (s.fibre Y ω).entropy X :=
  (expect_expect_fibre_self Y fun t χ ↦ t.surprisal X (X χ)).symm

theorem entropy_eq_add_condEntropy (h : Y.FactorsThrough X) :
    s.entropy X = s.entropy Y + s.condEntropy X Y := by
  refine (expect_congr rfl fun ω hω ↦ ?_).trans (expect_add_distrib ..)
  have nested : (s.fibre Y ω).fibre X ω = s.fibre X ω := by grind [mem_fibre, @h _ ω]
  simp [surprisal_eq_log_sub, hω, nested]

theorem entropy_prod_add_le {γ : Type*} {Z : Ω → γ} (hX : Z.FactorsThrough X)
    (hY : Z.FactorsThrough Y) :
    s.entropy (fun ω ↦ (X ω, Y ω)) + s.entropy Z ≤ s.entropy X + s.entropy Y := by
  have conditional : s.condEntropy (fun ω ↦ (X ω, Y ω)) Z ≤
      s.condEntropy X Z + s.condEntropy Y Z := by
    simp only [condEntropy_eq_expect, ← expect_add_distrib]
    exact expect_le_expect fun ω hω ↦ entropy_prod_le (fibre_nonempty hω)
  have pair : Z.FactorsThrough fun ω ↦ (X ω, Y ω) := fun _ _ eq ↦ hX (congrArg Prod.fst eq)
  rw [entropy_eq_add_condEntropy pair, entropy_eq_add_condEntropy hX, entropy_eq_add_condEntropy hY]
  linarith

theorem condEntropy_le_prob_add_of_determines (hs : s.Nonempty) {T D : Ω → Prop}
    (known : Determines s Y T)
    (tells : Determines {ω | ω ∈ s ∧ ¬T ω ∧ ¬D ω} Y E) {r : ℝ} (hr : 1 ≤ r) :
    s.condEntropy E Y ≤ s.prob T + (r⁻¹ + log r * s.prob D) := by
  suffices le : ∀ ω ∈ s, (s.fibre Y ω).entropy E ≤
      (s.fibre Y ω).prob T + (r⁻¹ + log r * (s.fibre Y ω).prob D) by
    calc s.condEntropy E Y = 𝔼 ω ∈ s, (s.fibre Y ω).entropy E := condEntropy_eq_expect
      _ ≤ 𝔼 ω ∈ s, ((s.fibre Y ω).prob T + (r⁻¹ + log r * (s.fibre Y ω).prob D)) :=
          expect_le_expect le
      _ = s.prob T + (r⁻¹ + log r * s.prob D) := by
          simp only [expect_add_distrib, ← mul_expect, expect_const hs, expect_prob_fibre]
  intro ω hω
  classical
  set t := s.fibre Y ω
  have ht : t.Nonempty := fibre_nonempty hω
  have gibbs (b : Prop) {r : ℝ} (hr : 1 ≤ r) : t.entropy E ≤ r⁻¹ + log r * t.prob (E · = b) := by
    let ℓ (a : Prop) := r⁻¹ + log r * if a = b then 1 else 0
    have total : ∑ a ∈ {b, ¬b}, exp (-ℓ a) ≤ 1 := calc
      _ = (r⁻¹ + 1) / exp r⁻¹ := by
        simp [ℓ, exp_add, exp_neg, exp_log (one_pos.trans_le hr), add_one_mul, div_eq_mul_inv]
      _ ≤ 1 := by grw [add_one_le_exp, div_self_le_one]
    calc t.entropy E ≤ 𝔼 χ ∈ t, ℓ (E χ) := entropy_le_expect ht (by grind) ℓ total
      _ = r⁻¹ + log r * t.prob (E · = b) := by
        simp only [ℓ, expect_add_distrib, expect_const ht, ← mul_expect, expect_ite_eq_prob]
  have log_nonneg := log_nonneg hr
  obtain all | ⟨b, le⟩ : (∀ χ ∈ t, T χ) ∨ ∃ b, ∀ χ ∈ t, E χ = b → D χ := by
    rw [Prop.exists]
    grind [Determines, mem_fibre]
  · calc t.entropy E ≤ 1 := by simpa using gibbs True le_rfl
      _ ≤ t.prob T + (r⁻¹ + log r * t.prob D) := by
        grw [prob_eq_one ht all, ← prob_nonneg (E := D)]
        simpa using by positivity
  · calc t.entropy E ≤ r⁻¹ + log r * t.prob D := by grw [gibbs b hr, prob_mono le]
      _ ≤ t.prob T + (r⁻¹ + log r * t.prob D) := le_add_of_nonneg_left prob_nonneg

end Finset
