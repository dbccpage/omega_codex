import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.WhittakerGrowth

open Finset
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.PieriDominantUniqueness
open GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.SatakeSystemBackground

variable {N : ℕ}

def id1 (I : Finset (Fin N)) : Fin N → ℕ := fun j => if j ∈ I then 1 else 0
theorem sum_id1 (I : Finset (Fin N)) : ∑ j, id1 I j = I.card := by simp [id1]

theorem uq0 (e : ℕ → ℂ) (s : (Fin N → ℕ) → ℂ) (zero : ∀ l, ¬ Antitone l → s l = 0)
    (rule : ∀ l, Antitone l → ∀ i ≤ N, ∑ I ∈ powersetCard i (univ : Finset (Fin N)), s (l + id1 I) = e i * s l) (h0 : s 0 = 0) (l) : s l = 0 := by
  induction hd : ∑ j, l j using Nat.strong_induction_on generalizing l with | _ d ih =>
  induction hc : (univ.filter fun j => l j = 0).card using Nat.strong_induction_on generalizing l with | _ c ih2 =>
  by_cases an : Antitone l
  swap; · exact zero l an
  by_cases l0 : l = 0
  · rw [l0, h0]
  let J := univ.filter fun j => l j ≠ 0
  have e' : (fun j => l j - 1) + id1 J = l := funext fun j => by
    simp only [Pi.add_apply, id1, J, mem_filter, mem_univ, true_and]; split_ifs <;> omega
  have sm : ∀ I : Finset (Fin N), ∑ j, ((fun j => l j - 1) + id1 I) j = ∑ j, (l j - 1) + I.card := fun I => by
    simp only [Pi.add_apply, sum_add_distrib, sum_id1]
  have s1 := sm J
  rw [e', hd] at s1
  have J0 : 0 < J.card := card_pos.2 ((Function.ne_iff.1 l0).imp fun j hj => by simpa [J] using hj)
  have r := rule (fun j => l j - 1) (fun a b hab => Nat.sub_le_sub_right (an hab) 1) J.card (by simpa using card_le_univ J)
  simp only [ih _ (by omega : ∑ j, (l j - 1) < d) _ rfl, mul_zero] at r
  rwa [sum_eq_single_of_mem J (by simp) fun I hI n => ?_, e'] at r
  have cI : I.card = J.card := (mem_powersetCard.1 hI).2
  by_contra ne
  have a2 : Antitone ((fun j => l j - 1) + id1 I) := by_contra fun x => ne (zero _ x)
  obtain ⟨j, j1, j2⟩ := not_subset.1 fun x => n (eq_of_subset_of_card_le x cI.ge)
  have j3 : l j = 0 := by simpa [J] using j2
  refine ne (ih2 _ (hc ▸ card_lt_card ⟨fun x hx => ?_, fun x => by simpa [j3, id1, j1] using @x j⟩) _ (by rw [sm, cI, s1]) rfl)
  simp only [mem_filter, mem_univ, true_and] at hx ⊢
  rcases le_total x j with b | b
  · have := a2 b
    rw [hx] at this
    simp [id1, j1] at this
  · have := an b
    omega

theorem main : PieriSequenceVanishes := by
  intro J e T hz hr h0 l
  by_cases hl : Antitone l ∧ 0 ≤ l
  swap; · exact hz l hl
  have key := uq0 e (fun m : Fin J → ℕ => T fun j => (m j : ℤ))
    (fun m hm => hz _ fun h => hm fun a b hab => Int.ofNat_le.1 (h.1 hab))
    (fun m hm i hi => by
      have := hr (fun j => (m j : ℤ)) (fun a b hab => Int.ofNat_le.2 (hm hab)) (fun j => Int.natCast_nonneg _) i hi
      rw [← this]
      refine sum_congr rfl fun I _ => congrArg T (funext fun j => ?_)
      simp only [Pi.add_apply, id1]; split_ifs <;> simp)
    (by
      have : (fun j : Fin J => (((0 : Fin J → ℕ) j : ℕ) : ℤ)) = 0 := funext fun j => by simp
      show T (fun j : Fin J => (((0 : Fin J → ℕ) j : ℕ) : ℤ)) = 0
      rw [this]; exact h0) (fun j => (l j).toNat)
  have e1 : (fun j => (((l j).toNat : ℕ) : ℤ)) = l := funext fun j => Int.toNat_of_nonneg (hl.2 j)
  simp only [e1] at key
  exact key

end GeneralLinearForms.Proofs₂.PieriDominantUniqueness
