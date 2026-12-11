import Aleph.«1.2.0.0.8.BinaryLawDistinction»
import Aleph.«1.2.0.0.3.AcceptanceLawCollision»

/-!
# Aleph.«1.2.0.0.9.BinaryVariation»

Absorbed from `fm/lean/AnomalonCosmos/loose_files/BinaryVariation.lean`.
Declarations keep their source statements and namespaces.
Terms are the hypotheses of each declaration.
The reading address `1.2.0.0.9.BinaryVariation` is a filing address.
-/


/-! Binary total variation, stochastic inversion, and one observed outcome.
The channel parameters and input laws use rational probabilities. -/

namespace OmegaCodex.Cosmos.BinaryVariation
private theorem rat_abs_mul (a b : _root_.Rat) : (a*b).abs = a.abs*b.abs := by
  rcases (Rat.le_total (a := 0) (b := a)) with ha | ha <;>
    rcases (Rat.le_total (a := 0) (b := b)) with hb | hb
  · rw [Rat.abs_of_nonneg ha, Rat.abs_of_nonneg hb,
      Rat.abs_of_nonneg (Rat.mul_nonneg ha hb)]
  · have hm : a*b ≤ 0 := by
      have h := Rat.mul_le_mul_of_nonneg_left hb ha
      grind
    rw [Rat.abs_of_nonneg ha, Rat.abs_of_nonpos hb, Rat.abs_of_nonpos hm]
    grind
  · have hm : a*b ≤ 0 := by
      have h := Rat.mul_le_mul_of_nonneg_left ha hb
      grind
    rw [Rat.abs_of_nonpos ha, Rat.abs_of_nonneg hb, Rat.abs_of_nonpos hm]
    grind
  · have hm : 0 ≤ a*b := by
      have hna : 0 ≤ -a := by grind
      have hnb : 0 ≤ -b := by grind
      have h := Rat.mul_nonneg hna hnb
      grind
    rw [Rat.abs_of_nonpos ha, Rat.abs_of_nonpos hb, Rat.abs_of_nonneg hm]
    grind


open OmegaCodex.Cosmos.BinaryChannel
open OmegaCodex.Cosmos.AcceptanceLawCollision (binaryTV)

def bernoulli (p : _root_.Rat) : Bool → _root_.Rat :=
  fun b => if b then p else 1-p

def bernoulliVariation (p q : _root_.Rat) : Rat :=
  binaryTV (bernoulli p) (bernoulli q)

theorem binaryTV_eq (p q : _root_.Rat) : bernoulliVariation p q = (p-q).abs := by
  unfold bernoulliVariation binaryTV bernoulli
  simp only [Bool.false_eq_true, if_false, if_true]
  have hx : (1-p)-(1-q) = -(p-q) := by grind
  rw [hx, Rat.abs_neg]
  grind

theorem variation_factor (r s p q : _root_.Rat) :
    bernoulliVariation (output r s p) (output r s q) = (s-r).abs * (p-q).abs := by
  rw [binaryTV_eq, OmegaCodex.Cosmos.BinaryLawDistinction.output_difference, rat_abs_mul]

/-- A decoder of the observed bit would have to recover either input on
every outcome in that input's positive support. -/
theorem no_one_observation (decode : Bool → Bool) :
    ¬ ∀ input observed : Bool,
      0 < bernoulli (output (1/4) (3/4) (if input then 1 else 0)) observed →
        decode observed = input := by
  intro correct
  have low := correct false false (by decide +kernel)
  have high := correct true false (by decide +kernel)
  exact Bool.false_ne_true (low.symm.trans high)

theorem overlap_channel_injective (p q : _root_.Rat)
    (h : output (1/4) (3/4) p = output (1/4) (3/4) q) : p = q := by
  unfold output at h
  grind

theorem no_stochastic_inverse_for_interior_false
    (r s t u : _root_.Rat)
    (hr0 : 0 < r) (hr1 : r < 1)
    (ht : 0 ≤ t) (hu : 0 ≤ u)
    (h0 : output t u r = 0)
    (h1 : output t u s = 1) : False := by
  have ha : 0 ≤ 1-r := by grind
  have hr : 0 ≤ r := by grind
  have ha0 : 1-r ≠ 0 := by grind
  have hr0' : r ≠ 0 := by grind
  have hta : 0 ≤ (1-r)*t := Rat.mul_nonneg ha ht
  have hub : 0 ≤ r*u := Rat.mul_nonneg hr hu
  have hsum : (1-r)*t + r*u = 0 := h0
  have hx : (1-r)*t = 0 := by grind
  have hy : r*u = 0 := by grind
  have ht0 : t = 0 := (Rat.mul_eq_zero.mp hx).resolve_left ha0
  have hu0 : u = 0 := (Rat.mul_eq_zero.mp hy).resolve_left hr0'
  simp [output, ht0, hu0] at h1
  grind

theorem stochastic_inverse_only (r s t u : _root_.Rat)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (h0 : output t u r = 0) (h1 : output t u s = 1) :
    (r=0 ∧ s=1 ∧ t=0 ∧ u=1) ∨ (r=1 ∧ s=0 ∧ t=1 ∧ u=0) := by
  have rend : r = 0 ∨ r = 1 := by
    by_cases h : r = 0 ∨ r = 1
    · exact h
    have rpos : 0 < r := by grind
    have rlt : r < 1 := by grind
    exact False.elim (no_stochastic_inverse_for_interior_false r s t u rpos rlt ht0 hu0 h0 h1)
  have send : s = 0 ∨ s = 1 := by
    by_cases h : s = 0 ∨ s = 1
    · exact h
    have spos : 0 < s := by grind
    have slt : s < 1 := by grind
    have ht : 0 ≤ 1-t := by grind
    have hu : 0 ≤ 1-u := by grind
    have h'0 : output (1-t) (1-u) s = 0 := by unfold output at *; grind
    have h'1 : output (1-t) (1-u) r = 1 := by unfold output at *; grind
    exact False.elim (no_stochastic_inverse_for_interior_false s r (1-t) (1-u) spos slt ht hu h'0 h'1)
  rcases rend with hr | hr <;> rcases send with hs | hs <;>
    simp [hr, hs, output] at h0 h1 <;> grind

theorem stochastic_inverse_identity (p : _root_.Rat) : output 0 1 (output 0 1 p) = p := by
  unfold output
  grind

theorem stochastic_inverse_flip (p : _root_.Rat) : output 1 0 (output 1 0 p) = p := by
  unfold output
  grind



theorem stochastic_inverse_iff (r s t u : _root_.Rat)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (∀ p, 0 ≤ p → p ≤ 1 → output t u (output r s p) = p) ↔
      (r=0 ∧ s=1 ∧ t=0 ∧ u=1) ∨ (r=1 ∧ s=0 ∧ t=1 ∧ u=0) := by
  constructor
  · intro h
    have h0 := h 0 (by grind) (by grind)
    have h1 := h 1 (by grind) (by grind)
    have hx : output r s 0 = r := by unfold output; grind
    have hy : output r s 1 = s := by unfold output; grind
    rw [hx] at h0
    rw [hy] at h1
    exact stochastic_inverse_only r s t u hr0 hr1 hs0 hs1 ht0 ht1 hu0 hu1 h0 h1
  · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩) p _ _
    · exact stochastic_inverse_identity p
    · exact stochastic_inverse_flip p

end OmegaCodex.Cosmos.BinaryVariation
