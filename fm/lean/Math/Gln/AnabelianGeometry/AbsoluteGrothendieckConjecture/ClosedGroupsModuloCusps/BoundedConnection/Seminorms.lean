import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Group
import Mathlib.Data.Real.Pointwise

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.BoundedConnection
open Finset

structure boundedOperatorSeminorm (Ψ : Type) [NormedField Ψ] {V : Type} [AddCommGroup V] [Module Ψ V] (N : V →+ V) (la : ℝ)
    (ν : V → ℝ) : Prop where
  nn : ∀ v, 0 ≤ ν v
  add : ∀ v w, ν (v + w) ≤ ν v + ν w
  smul : ∀ (a : Ψ) v, ν (a • v) ≤ ‖a‖ * ν v
  bd : ∀ v, ν (N v) ≤ la * ν v

section
variable {Ψ : Type} [NormedField Ψ] {V : Type} [AddCommGroup V] [Module Ψ V] {N : V →+ V} {la : ℝ} {ν : V → ℝ}

theorem boundedSeminorm_smul (H : boundedOperatorSeminorm Ψ N la ν) (a : Ψ) (v : V) : ν (a • v) = ‖a‖ * ν v := by
  refine le_antisymm (H.smul a v) ?_
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using H.nn _
  · have h := H.smul a⁻¹ (a • v)
    rw [inv_smul_smul₀ ha, norm_inv, ← div_eq_inv_mul, le_div_iff₀ (norm_pos_iff.2 ha)] at h
    rwa [mul_comm]

theorem boundedSeminorm_sub_le (H : boundedOperatorSeminorm Ψ N la ν) (v w : V) : ν (v - w) ≤ ν v + ν w := by
  have h := H.add v ((-1 : Ψ) • w)
  rw [boundedSeminorm_smul H, neg_one_smul, ← sub_eq_add_neg] at h
  simpa using h

noncomputable def lineQuotientSeminorm (Ψ : Type) [NormedField Ψ] [Module Ψ V] (ν : V → ℝ) (e v : V) : ℝ := ⨅ a : Ψ, ν (v + a • e)

theorem lineQuotientSeminorm_le (H : boundedOperatorSeminorm Ψ N la ν) (e v : V) (a : Ψ) : lineQuotientSeminorm Ψ ν e v ≤ ν (v + a • e) :=
  ciInf_le ⟨0, fun _ ⟨_, h⟩ => h ▸ H.nn _⟩ a

theorem le_mul_lineQuotientSeminorm {e v : V} {x c : ℝ} (hc : 0 ≤ c) (h : ∀ a : Ψ, x ≤ c * ν (v + a • e)) : x ≤ c * lineQuotientSeminorm Ψ ν e v := by
  rw [lineQuotientSeminorm, Real.mul_iInf_of_nonneg hc]
  exact le_ciInf h

theorem boundedSeminorm_lineQuotient (H : boundedOperatorSeminorm Ψ N la ν) (hla : 0 ≤ la) {e : V} (he : ∀ a : Ψ, ∃ b : Ψ, N (a • e) = b • e) :
    boundedOperatorSeminorm Ψ N la (lineQuotientSeminorm Ψ ν e) where
  nn v := le_ciInf fun _ => H.nn _
  add v w := le_ciInf_add_ciInf fun a b => (lineQuotientSeminorm_le H e _ (a + b)).trans (by
    rw [add_smul, add_add_add_comm]; exact H.add _ _)
  smul a v := le_mul_lineQuotientSeminorm (norm_nonneg a) fun b => (lineQuotientSeminorm_le H e _ (a * b)).trans (by
    rw [mul_smul, ← smul_add]; exact H.smul _ _)
  bd v := le_mul_lineQuotientSeminorm hla fun a => by
    obtain ⟨b, hb⟩ := he a
    refine (lineQuotientSeminorm_le H e _ b).trans ?_
    rw [← hb, ← map_add]
    exact H.bd _
end

theorem seminorm_sum_le_mul_seminorm_map (la c : ℝ) (hla : 0 ≤ la) (hc : 0 < c) (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ψ : Type) [NormedField Ψ]
    (V : Type) [AddCommGroup V] [Module Ψ V] (N : V →+ V) (ι : Type) (ε : ι → V) (T : Finset ι), T.card ≤ n →
    (∀ j ∈ T, ∀ a : Ψ, ∃ b : Ψ, N (a • ε j) = b • ε j ∧ c * ‖a‖ ≤ ‖b‖) → ∀ ν, boundedOperatorSeminorm Ψ N la ν → ∀ a : ι → Ψ,
    ν (∑ j ∈ T, a j • ε j) ≤ C * ν (N (∑ j ∈ T, a j • ε j)) := by
  classical
  induction n with
  | zero =>
    refine ⟨0, le_rfl, fun Ψ _ V _ _ N ι ε T hT _ ν H a => ?_⟩
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hT)]
    simpa using H.smul 0 0
  | succ n ih =>
    obtain ⟨C, hC, ih⟩ := ih
    have h1 : 0 ≤ 1 + la / c := by positivity
    refine ⟨(1 + la / c) * C + 1 / c, by positivity, fun Ψ _ V _ _ N ι ε T hT hε ν H a => ?_⟩
    rcases T.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · have := H.smul 0 0
      simp only [Finset.sum_empty, map_zero, smul_zero, norm_zero, zero_mul] at this ⊢
      rw [le_antisymm this (H.nn 0), mul_zero]
    have Hq := boundedSeminorm_lineQuotient H hla fun a => (hε j hj a).imp fun _ h => h.1
    have h2 := ih Ψ V N ι ε (T.erase j) (by rw [Finset.card_erase_of_mem hj]; omega)
      (fun i hi => hε i (Finset.mem_of_mem_erase hi)) _ Hq a
    rw [← Finset.sum_erase_add T _ hj]
    generalize ∑ i ∈ T.erase j, a i • ε i = v at h2 ⊢
    obtain ⟨b, hb, -⟩ := hε j hj (a j)
    have h3 := lineQuotientSeminorm_le H (ε j) (N v) b
    rw [← hb, ← map_add] at h3
    have h4 : ν (v + a j • ε j) - 1 / c * ν (N (v + a j • ε j)) ≤ (1 + la / c) * lineQuotientSeminorm Ψ ν (ε j) v := by
      refine le_mul_lineQuotientSeminorm h1 fun t => ?_
      obtain ⟨b', hb', hb2⟩ := hε j hj (a j - t)
      have e : (a j - t) • ε j = v + a j • ε j - (v + t • ε j) := by rw [sub_smul]; abel
      have h5 : c * ν ((a j - t) • ε j) ≤ ν (N (v + a j • ε j)) + la * ν (v + t • ε j) := by
        calc _ ≤ ν (N ((a j - t) • ε j)) := by
              rw [hb', boundedSeminorm_smul H, boundedSeminorm_smul H, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hb2 (H.nn _)
          _ ≤ _ := by
              rw [e, map_sub]; exact (boundedSeminorm_sub_le H _ _).trans (add_le_add le_rfl (H.bd _))
      have h6 := H.add (v + t • ε j) ((a j - t) • ε j)
      rw [show v + t • ε j + (a j - t) • ε j = v + a j • ε j by rw [e]; abel] at h6
      rw [← le_div_iff₀' hc, add_div] at h5
      have e2 : la * ν (v + t • ε j) / c = la / c * ν (v + t • ε j) := by ring
      have e3 : ν (N (v + a j • ε j)) / c = 1 / c * ν (N (v + a j • ε j)) := by ring
      linarith
    have h7 := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 hC)) h1
    linarith

theorem seminorm_sum_le_mul_seminorm_add (la C0 : ℝ) (hla : 0 ≤ la) (hC0 : 0 ≤ C0) (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ψ : Type) [NormedField Ψ]
    (V : Type) [AddCommGroup V] [Module Ψ V] (N : V →+ V) (ι : Type) (ε : ι → V) (S : Finset ι) (w : V), S.card ≤ n →
    (∀ j ∈ S, N (ε j) = 0 ∧ ∀ a : Ψ, ∃ b : Ψ, N (a • ε j) = b • ε j) →
    (∀ ν, boundedOperatorSeminorm Ψ N la ν → ∀ t : Ψ, ν (t • w) ≤ C0 * ν (N (t • w))) → ∀ ν, boundedOperatorSeminorm Ψ N la ν → ∀ a : ι → Ψ,
    ν (∑ j ∈ S, a j • ε j) ≤ C * ν (∑ j ∈ S, a j • ε j + w) := by
  classical
  induction n with
  | zero =>
    refine ⟨0, le_rfl, fun Ψ _ V _ _ N ι ε T w hT _ _ ν H a => ?_⟩
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hT)]
    simpa using H.smul 0 0
  | succ n ih =>
    obtain ⟨C, hC, ih⟩ := ih
    have h0 : 0 ≤ 1 + C0 * la := by positivity
    have h1 : 0 ≤ 2 + C0 * la := by positivity
    refine ⟨(2 + C0 * la) * C + (1 + C0 * la), by positivity, fun Ψ _ V _ _ N ι ε T w hT hε hw ν H a => ?_⟩
    rcases T.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · have := H.smul 0 0
      simp only [Finset.sum_empty, smul_zero, norm_zero, zero_mul] at this ⊢
      exact this.trans (mul_nonneg (by positivity) (H.nn _))
    have Hq := boundedSeminorm_lineQuotient H hla (hε j hj).2
    have h2 := ih Ψ V N ι ε (T.erase j) w (by rw [Finset.card_erase_of_mem hj]; omega)
      (fun i hi => hε i (Finset.mem_of_mem_erase hi)) hw _ Hq a
    rw [← Finset.sum_erase_add T _ hj]
    generalize ∑ i ∈ T.erase j, a i • ε i = v at h2 ⊢
    have h3 := lineQuotientSeminorm_le H (ε j) (v + w) (a j)
    rw [add_right_comm] at h3
    have one : ∀ t : Ψ, ν (t • ε j) ≤ (1 + C0 * la) * ν (t • ε j + w) := fun t => by
      rcases eq_or_ne t 0 with rfl | ht
      · rw [boundedSeminorm_smul H, norm_zero, zero_mul]; exact mul_nonneg h0 (H.nn _)
      have h5 := hw ν H t⁻¹
      have h6 := H.bd (ε j + t⁻¹ • w)
      rw [map_add, (hε j hj).1, zero_add] at h6
      have h7 := boundedSeminorm_sub_le H (ε j + t⁻¹ • w) (t⁻¹ • w)
      rw [add_sub_cancel_right] at h7
      have h8 := mul_le_mul_of_nonneg_left h6 hC0
      rw [show t • ε j + w = t • (ε j + t⁻¹ • w) by rw [smul_add, smul_inv_smul₀ ht], boundedSeminorm_smul H, boundedSeminorm_smul H,
        mul_left_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg t)
    have h4 : ν (v + a j • ε j) - (1 + C0 * la) * ν (v + a j • ε j + w) ≤ (2 + C0 * la) * lineQuotientSeminorm Ψ ν (ε j) v := by
      refine le_mul_lineQuotientSeminorm h1 fun t => ?_
      have h5 := one (a j - t)
      have h6 := H.add (v + t • ε j) ((a j - t) • ε j)
      rw [show v + t • ε j + (a j - t) • ε j = v + a j • ε j by rw [sub_smul]; abel] at h6
      have h7 := mul_le_mul_of_nonneg_left (boundedSeminorm_sub_le H (v + a j • ε j + w) (v + t • ε j)) h0
      rw [show v + a j • ε j + w - (v + t • ε j) = (a j - t) • ε j + w by rw [sub_smul]; abel] at h7
      linarith
    have h7 := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 hC)) h1
    linarith

end AbsoluteGrothendieck.ClosedSurfaceClasses.BoundedConnection
