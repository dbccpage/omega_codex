import Gln.ForMathlib.Combinatorics.Setoid

open Real
open scoped BigOperators

namespace Finset

variable {Ω Ω' α β γ : Type*} (s : Finset Ω)

open Classical in
noncomputable def fibre (X : Ω → α) (ω : Ω) : Finset Ω := {ω' ∈ s | X ω' = X ω}

open Classical in
noncomputable def prob (E : Ω → Prop) : ℝ := #{ω ∈ s | E ω} / #s

variable {s} {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {E F : Ω → Prop}

theorem expect_le_expect_of_subset {t : Finset Ω} {f g : Ω → ℝ} (subset : t ⊆ s)
    (outside : ∀ ω ∈ s, ω ∉ t → g ω ≤ f ω) (le : 𝔼 ω ∈ s, f ω ≤ 𝔼 ω ∈ s, g ω) :
    𝔼 ω ∈ t, f ω ≤ 𝔼 ω ∈ t, g ω := by
  classical
  have whole : ∑ ω ∈ s, f ω ≤ ∑ ω ∈ s, g ω := by grw [← card_mul_expect, le, card_mul_expect]
  have rest : ∑ ω ∈ s \ t, g ω ≤ ∑ ω ∈ s \ t, f ω := sum_le_sum (by simpa)
  have part : ∑ ω ∈ t, f ω ≤ ∑ ω ∈ t, g ω := by
    linarith [sum_sdiff subset (f := f), sum_sdiff subset (f := g)]
  grw [expect_eq_sum_div_card, part, expect_eq_sum_div_card]

theorem log_card_le_log_card {t : Finset Ω} (subset : t ⊆ s) : log #t ≤ log #s := by
  obtain rfl | nonempty := t.eq_empty_or_nonempty
  · simpa using log_natCast_nonneg #s
  · exact log_le_log (mod_cast nonempty.card_pos) (mod_cast card_le_card subset)

@[simp] theorem mem_fibre {ω ω' : Ω} : ω' ∈ s.fibre X ω ↔ ω' ∈ s ∧ X ω' = X ω := by
  simp [fibre]

theorem fibre_subset (ω : Ω) : s.fibre X ω ⊆ s := fun _ h ↦ (mem_fibre.1 h).1

theorem fibre_nonempty {ω : Ω} (hω : ω ∈ s) : (s.fibre X ω).Nonempty := ⟨ω, by simp [hω]⟩

theorem fibre_congr {ω ω' : Ω} (h : X ω = X ω') : s.fibre X ω = s.fibre X ω' := by
  rw [fibre, fibre, h]

theorem fibre_prod (ω : Ω) : s.fibre (fun ω ↦ (X ω, Y ω)) ω = (s.fibre X ω).fibre Y ω := by
  ext
  simp [and_assoc]

theorem fibre_product_fst (t : Finset Ω') (ω : Ω × Ω') :
    (s ×ˢ t).fibre (fun ω ↦ Y ω.1) ω = s.fibre Y ω.1 ×ˢ t := by
  ext
  simp only [mem_fibre, mem_product]
  tauto

variable (s X) in
theorem exists_finpartition [DecidableEq Ω] :
    ∃ P : Finpartition s, ∀ ω ∈ s, ∀ ω' ∈ s, P.part ω = P.part ω' ↔ X ω = X ω' := by
  classical
  refine ⟨.ofSetSetoid (.ker X) s, fun ω hω ω' hω' ↦ ?_⟩
  simp [← Finpartition.mem_part_iff_part_eq_part _ hω hω',
    Finpartition.mem_part_ofSetSetoid_iff_rel, Setoid.ker_def, eq_comm, *]

theorem expect_expect_fibre_const (Y : Ω → β) (f : Ω → ℝ) :
    𝔼 ω ∈ s, 𝔼 _ ∈ s.fibre Y ω, f ω = 𝔼 ω ∈ s, f ω :=
  expect_congr rfl fun _ hω ↦ expect_const (fibre_nonempty hω) _

theorem expect_expect_fibre (Y : Ω → β) (f : Ω → ℝ) :
    𝔼 ω ∈ s, 𝔼 ω' ∈ s.fibre Y ω, f ω' = 𝔼 ω ∈ s, f ω := by
  rw [← expect_expect_fibre_const Y f]
  simp only [expect_eq_sum_div_card, sum_div _ _ (#(s.fibre Y _) : ℝ)]
  rw [sum_comm' (s' := s.fibre Y) (t' := s) (by grind [mem_fibre])]
  congr 1
  exact sum_congr rfl fun ω _ ↦ sum_congr rfl fun ω' hω' ↦ by rw [fibre_congr (mem_fibre.1 hω').2]

theorem expect_expect_fibre_self (Y : Ω → β) (f : Finset Ω → Ω → ℝ) :
    𝔼 ω ∈ s, 𝔼 ω' ∈ s.fibre Y ω, f (s.fibre Y ω) ω' = 𝔼 ω ∈ s, f (s.fibre Y ω) ω := by
  rw [← expect_expect_fibre Y fun ω ↦ f (s.fibre Y ω) ω]
  congr! 2 with ω _ ω' hω'
  rw [fibre_congr (mem_fibre.1 hω').2]

theorem prob_nonneg : 0 ≤ s.prob E := by
  unfold prob
  positivity

theorem prob_le_one : s.prob E ≤ 1 := by
  classical
  exact div_le_one_of_le₀ (mod_cast card_filter_le s E) (Nat.cast_nonneg _)

open Classical in
theorem prob_eq_expect : s.prob E = 𝔼 ω ∈ s, if E ω then (1 : ℝ) else 0 := by
  rw [prob, expect_eq_sum_div_card, sum_boole]

theorem expect_ite_eq_prob [DecidablePred E] :
    𝔼 ω ∈ s, (if E ω then 1 else 0 : ℝ) = s.prob E := by
  rw [prob_eq_expect]
  congr!

theorem expect_comp_eq_sum {t : Finset α} (maps : ∀ ω ∈ s, X ω ∈ t) (f : α → ℝ) :
    𝔼 ω ∈ s, f (X ω) = ∑ a ∈ t, s.prob (X · = a) * f a := by
  classical
  simp only [← expect_ite_eq_prob, expect_mul, ← expect_sum_comm]
  exact expect_congr rfl (by simp +contextual [maps])

theorem expect_prob_fibre (Y : Ω → β) : 𝔼 ω ∈ s, (s.fibre Y ω).prob E = s.prob E := by
  simp only [prob_eq_expect, expect_expect_fibre]

theorem prob_mono (h : ∀ ω ∈ s, E ω → F ω) : s.prob E ≤ s.prob F := by
  classical
  exact div_le_div_of_nonneg_right (mod_cast card_le_card (monotone_filter_right s h))
    (Nat.cast_nonneg _)

theorem prob_congr (h : ∀ ω ∈ s, E ω ↔ F ω) : s.prob E = s.prob F :=
  (prob_mono fun ω hω ↦ (h ω hω).mp).antisymm (prob_mono fun ω hω ↦ (h ω hω).mpr)

theorem prob_eq_zero_iff : s.prob E = 0 ↔ ∀ ω ∈ s, ¬ E ω := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [prob]
  · simp [prob, hs.ne_empty]

theorem prob_pos {ω : Ω} (hω : ω ∈ s) (hE : E ω) : 0 < s.prob E :=
  prob_nonneg.lt_of_ne' fun zero ↦ prob_eq_zero_iff.1 zero ω hω hE

theorem prob_eq_one (hs : s.Nonempty) (h : ∀ ω ∈ s, E ω) : s.prob E = 1 := by
  classical
  rw [prob, filter_true_of_mem h, div_self (mod_cast hs.card_ne_zero)]

theorem prob_not (hs : s.Nonempty) : s.prob (fun ω ↦ ¬ E ω) = 1 - s.prob E := by
  rw [eq_sub_iff_add_eq, prob_eq_expect, prob_eq_expect, ← expect_add_distrib]
  refine (expect_congr rfl fun ω _ ↦ ?_).trans (expect_const hs 1)
  by_cases hE : E ω <;> simp [hE]

theorem prob_or_le : s.prob (fun ω ↦ E ω ∨ F ω) ≤ s.prob E + s.prob F := by
  simp only [prob_eq_expect, ← expect_add_distrib]
  refine expect_le_expect fun ω _ ↦ ?_
  by_cases hE : E ω <;> by_cases hF : F ω <;> simp [hE, hF]

theorem prob_product (s : Finset Ω) (t : Finset Ω') (E : Ω → Prop) (G : Ω' → Prop) :
    (s ×ˢ t).prob (fun ω ↦ E ω.1 ∧ G ω.2) = s.prob E * t.prob G := by
  classical
  simp only [prob, div_mul_div_comm, ← Nat.cast_mul, ← card_product, ← filter_product]

theorem prob_product_fst {t : Finset Ω'} (ht : t.Nonempty) (E : Ω → Prop) :
    (s ×ˢ t).prob (fun ω ↦ E ω.1) = s.prob E := by
  simpa [prob_eq_one ht] using prob_product s t E fun _ ↦ True

theorem prob_product_snd (hs : s.Nonempty) {t : Finset Ω'} (G : Ω' → Prop) :
    (s ×ˢ t).prob (fun ω ↦ G ω.2) = t.prob G := by
  simpa [prob_eq_one hs] using prob_product s t (fun _ ↦ True) G

theorem prob_product_and {t : Finset Ω'} (E : Ω → Prop) (G : Ω' → Prop) :
    (s ×ˢ t).prob (fun ω ↦ E ω.1 ∧ G ω.2) = (s ×ˢ t).prob (E ·.1) * (s ×ˢ t).prob (G ·.2) := by
  obtain empty | nonempty := (s ×ˢ t).eq_empty_or_nonempty
  · simp [empty, prob]
  · rw [prob_product, prob_product_fst nonempty.snd, prob_product_snd nonempty.fst]

theorem mul_prob_le_expect {f : Ω → ℝ} {L : ℝ} (hf : ∀ ω ∈ s, 0 ≤ f ω)
    (hE : ∀ ω ∈ s, E ω → L ≤ f ω) : L * s.prob E ≤ 𝔼 ω ∈ s, f ω := by
  rw [prob_eq_expect, mul_expect]
  refine expect_le_expect fun ω hω ↦ ?_
  split_ifs with h
  · simpa using hE ω hω h
  · simpa using hf ω hω

end Finset
