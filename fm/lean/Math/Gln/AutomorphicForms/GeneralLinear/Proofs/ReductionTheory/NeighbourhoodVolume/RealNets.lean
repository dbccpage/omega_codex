import Mathlib

open MeasureTheory Metric Module
open scoped ENNReal Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.NeighbourhoodVolumeLowerBound

section net
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

def Sep (δ : ℝ) (F : Finset V) : Prop := ∀ p ∈ F, ∀ q ∈ F, p ≠ q → δ ≤ ‖p - q‖

theorem sep_card {R δ : ℝ} (hδ : 0 < δ) (hδR : δ ≤ R) (F : Finset V) (hF : ∀ p ∈ F, ‖p‖ ≤ R) (hs : Sep δ F) :
    (F.card : ℝ) ≤ (3 * R / δ) ^ finrank ℝ V := by
  let _ : MeasurableSpace V := borel V
  have _ : BorelSpace V := ⟨rfl⟩
  have hR : 0 < R := hδ.trans_le hδR
  rcases subsingleton_or_nontrivial V with hV | hV
  · have : F.card ≤ 1 := Finset.card_le_one.2 fun a _ b _ => Subsingleton.elim a b
    have h1 : (1 : ℝ) ≤ (3 * R / δ) ^ finrank ℝ V := one_le_pow₀ (by rw [le_div_iff₀ hδ]; linarith)
    exact le_trans (by exact_mod_cast this) h1
  set μ : Measure V := Measure.addHaar
  set d := finrank ℝ V
  have hdisj : Set.PairwiseDisjoint (F : Set V) fun p => ball p (δ / 2) := by
    intro p hp q hq hpq
    exact ball_disjoint_ball (by rw [dist_eq_norm]; have := hs p hp q hq hpq; linarith)
  have hsub : (⋃ p ∈ F, ball p (δ / 2)) ⊆ ball (0 : V) (R + δ / 2) := by
    intro z hz
    simp only [Set.mem_iUnion, mem_ball, dist_eq_norm] at hz
    obtain ⟨p, hp, hz⟩ := hz
    rw [mem_ball, dist_zero_right]
    have := norm_le_insert' z p
    have := hF p hp
    linarith
  have hU := measure_mono (μ := μ) hsub
  rw [measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)] at hU
  simp only [Measure.addHaar_ball μ _ (by linarith : (0 : ℝ) ≤ δ / 2), Finset.sum_const, nsmul_eq_mul,
    Measure.addHaar_ball μ _ (by linarith : (0 : ℝ) ≤ R + δ / 2)] at hU
  have h0 : μ (ball 0 1) ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have h1 : μ (ball 0 1) ≠ ⊤ := measure_ball_lt_top.ne
  rw [← mul_assoc] at hU
  have hU' := (ENNReal.mul_le_mul_iff_left h0 h1).1 hU
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hU'
  have hpos : 0 < (δ / 2) ^ d := by positivity
  have hc : (F.card : ℝ) ≤ ((R + δ / 2) / (δ / 2)) ^ d := by
    rw [div_pow, le_div_iff₀ hpos]; exact hU'
  refine hc.trans (pow_le_pow_left₀ (by positivity) ?_ d)
  rw [div_le_div_iff₀ (by positivity) hδ]
  nlinarith

theorem net {R δ : ℝ} (hδ : 0 < δ) (hδR : δ ≤ R) (X : Set V) (hX : ∀ x ∈ X, ‖x‖ ≤ R) :
    ∃ F : Finset V, (∀ p ∈ F, p ∈ X) ∧ (F.card : ℝ) ≤ (3 * R / δ) ^ finrank ℝ V ∧ ∀ x ∈ X, ∃ p ∈ F, ‖x - p‖ < δ := by
  set S : Set ℕ := {m | ∃ F : Finset V, (∀ p ∈ F, p ∈ X) ∧ Sep δ F ∧ F.card = m}
  have hb : BddAbove S := ⟨⌊(3 * R / δ) ^ finrank ℝ V⌋₊, by
    rintro m ⟨F, hFX, hs, rfl⟩
    exact Nat.le_floor (sep_card hδ hδR F (fun p hp => hX p (hFX p hp)) hs)⟩
  have hne : S.Nonempty := ⟨0, ∅, by simp, by simp [Sep], rfl⟩
  obtain ⟨F, hFX, hs, hc⟩ := Nat.sSup_mem hne hb
  refine ⟨F, hFX, sep_card hδ hδR F (fun p hp => hX p (hFX p hp)) hs, fun x hx => ?_⟩
  by_contra hno
  push Not at hno
  have hxF : x ∉ F := fun h => by have := hno x h; simp at this; linarith
  have hs' : Sep δ (insert x F) := by
    intro p hp q hq hpq
    rw [Finset.mem_insert] at hp hq
    rcases hp with rfl | hp <;> rcases hq with rfl | hq
    · exact absurd rfl hpq
    · exact hno q hq
    · rw [norm_sub_rev]; exact hno p hp
    · exact hs p hp q hq hpq
  have hm : (insert x F).card ∈ S := ⟨_, fun p hp => by
    rw [Finset.mem_insert] at hp; rcases hp with rfl | hp; exacts [hx, hFX p hp], hs', rfl⟩
  have := le_csSup hb hm
  rw [Finset.card_insert_of_notMem hxF, ← hc] at this
  omega

end net

end GeneralLinearForms.Proofs₂.NeighbourhoodVolumeLowerBound
