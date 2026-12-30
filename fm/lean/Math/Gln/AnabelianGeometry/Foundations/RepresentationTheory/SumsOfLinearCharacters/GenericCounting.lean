import Mathlib

namespace PadicSections.G.FreeT1Gen

open Finset

theorem kerBound {r k : ℕ} (hr : r.Prime) {P : Type} [Group P] [Fintype P]
    (hcard : Fintype.card P = r ^ k) (ψ : P → ℂ) (hmul : ∀ a b, ψ (a * b) = ψ a * ψ b)
    (h1 : ψ 1 = 1) (hne : ∃ x, ψ x ≠ 1) :
    (univ.filter fun y => ψ y = 1).card * r ≤ Fintype.card P := by
  classical
  let K : Subgroup P :=
    { carrier := {y | ψ y = 1}
      mul_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq] at *
        rw [hmul, ha, hb, one_mul]
      one_mem' := h1
      inv_mem' := by
        intro a ha
        simp only [Set.mem_ofPred_eq] at *
        have := hmul a⁻¹ a
        rw [inv_mul_cancel, h1, ha, mul_one] at this
        exact this.symm }
  have hK : (univ.filter fun y => ψ y = 1).card = Nat.card K := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
    rfl
  have hdvd : Nat.card K ∣ r ^ k := by
    rw [← hcard, ← Nat.card_eq_fintype_card]
    exact Subgroup.card_subgroup_dvd_card K
  obtain ⟨j, hj, hjeq⟩ := (Nat.dvd_prime_pow hr).1 hdvd
  have hjk : j < k := by
    rcases lt_or_eq_of_le hj with h | h
    · exact h
    · exfalso
      obtain ⟨x, hx⟩ := hne
      have htop : K = ⊤ := by
        apply Subgroup.eq_top_of_card_eq
        rw [hjeq, h, Nat.card_eq_fintype_card, hcard]
      have : x ∈ K := by rw [htop]; exact Subgroup.mem_top x
      exact hx this
  rw [hK, hjeq, hcard, ← pow_succ]
  exact Nat.pow_le_pow_right hr.pos hjk

theorem generic {r : ℕ} {P ι : Type} [Fintype P] [Nonempty P] (C : Finset ι) (bad : ι → P → Prop)
    [∀ c y, Decidable (bad c y)]
    (hbad : ∀ c ∈ C, (univ.filter fun y => bad c y).card * r ≤ Fintype.card P)
    (hC : C.card < r) : ∃ y, ∀ c ∈ C, ¬ bad c y := by
  classical
  have hsum : (C.biUnion fun c => univ.filter fun y => bad c y).card < Fintype.card P := by
    have h1 := Finset.card_biUnion_le (s := C) (t := fun c => univ.filter fun y => bad c y)
    have h2 : (∑ c ∈ C, (univ.filter fun y => bad c y).card) * r ≤ C.card * Fintype.card P := by
      rw [Finset.sum_mul, Finset.card_eq_sum_ones, Finset.sum_mul]
      exact Finset.sum_le_sum fun c hc => by rw [one_mul]; exact hbad c hc
    have h3 : C.card * Fintype.card P < r * Fintype.card P :=
      Nat.mul_lt_mul_of_pos_right hC Fintype.card_pos
    have h4 : (∑ c ∈ C, (univ.filter fun y => bad c y).card) < Fintype.card P := by
      by_contra h
      push Not at h
      have : Fintype.card P * r ≤ (∑ c ∈ C, (univ.filter fun y => bad c y).card) * r :=
        Nat.mul_le_mul_right _ h
      rw [mul_comm (Fintype.card P)] at this
      omega
    omega
  obtain ⟨y, hy⟩ : ∃ y, y ∉ C.biUnion fun c => univ.filter fun y => bad c y := by
    by_contra h
    push Not at h
    have : C.biUnion (fun c => univ.filter fun y => bad c y) = univ := Finset.eq_univ_of_forall h
    rw [this, Finset.card_univ] at hsum
    exact lt_irrefl _ hsum
  refine ⟨y, fun c hc hb => hy ?_⟩
  rw [Finset.mem_biUnion]
  exact ⟨c, hc, by simp [hb]⟩

end PadicSections.G.FreeT1Gen
