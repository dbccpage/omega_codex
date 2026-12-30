import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoverPairing.Part01
import Gln.AnabelianGeometry.Foundations.Curves.CoverOrdinarity.CharacterFibres

noncomputable section
open Classical
namespace PadicSections.G.Mv

theorem sum_ker_character_orthogonality {Ω G : Type} [Field Ω] [Group G] [Fintype G] (ψ : G →* Ωˣ) (c : G → Ω)
    (hc : ∀ a b, c (a * b) = c a * c b) :
    (∑ g : G, if ψ g = 1 then c g else 0) =
      if (∀ g, ψ g = 1 → c g = 1) then ((Finset.univ.filter (fun g => ψ g = 1)).card : Ω) else 0 := by
  split_ifs with hall
  · rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    split_ifs with h
    · simp [hall g h]
    · simp
  · push Not at hall
    obtain ⟨h₀, hh₀, hc₀⟩ := hall
    set S := ∑ g : G, if ψ g = 1 then c g else 0 with hS
    have hre : c h₀ * S = S := by
      rw [hS, Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft h₀) _ _ (fun g => ?_)
      simp only [Equiv.coe_mulLeft, map_mul, hh₀, one_mul, hc]
      split_ifs <;> first | rfl | simp | simp_all
    have : (1 - c h₀) * S = 0 := by rw [sub_mul, one_mul, hre, sub_self]
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm hc₀))

theorem trivial_on_ker_of_ramanujan_sum_eq_card {Ω : Type} [Field Ω] (l : ℕ) [Fact l.Prime] (s : ℕ) {G : Type} [CommGroup G]
    [Fintype G] (χ : G →* Ωˣ) (hs : 1 ≤ s) (ho : orderOf χ = l ^ s) (c : G → Ω)
    (hc : ∀ a b, c (a * b) = c a * c b) (hG0 : ((Fintype.card G : ℕ) : Ω) ≠ 0)
    (hsum : ∑ g : G, (rm l s χ g : Ω) * c g = (Fintype.card G : Ω)) :
    (∀ g, χ g = 1 → c g = 1) ∧ ∃ h, χ h ^ l = 1 ∧ c h ≠ 1 := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have hl : 0 < l := (Fact.out : l.Prime).pos
  have hol : orderOf (χ ^ l) = l ^ t := by
    rw [orderOf_pow_of_dvd (by omega) (by rw [ho]; exact dvd_pow_self l (by omega)), ho, pow_succ,
      Nat.mul_div_cancel _ hl]
  have c0 := card_ker_mul_orderOf χ
  have c1 := card_ker_mul_orderOf (χ ^ l)
  rw [ho] at c0
  rw [hol] at c1
  have o0 := sum_ker_character_orthogonality χ c hc
  have o1 := sum_ker_character_orthogonality (χ ^ l) c hc
  simp only [MonoidHom.pow_apply] at o1 c1
  have hsplit : ∑ g : G, (rm l (t + 1) χ g : Ω) * c g =
      (l : Ω) ^ (t + 1) * (∑ g : G, if χ g = 1 then c g else 0) -
        (l : Ω) ^ t * (∑ g : G, if χ g ^ l = 1 then c g else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [rm, Nat.add_sub_cancel]
    split_ifs <;> push_cast <;> ring
  rw [hsplit, o0, o1] at hsum
  have hN0 : ((Fintype.card G : ℕ) : Ω) = (((Finset.univ.filter (fun g => χ g = 1)).card : ℕ) : Ω) * (l : Ω) ^ (t + 1) := by
    rw [← c0]; push_cast; ring
  have hN1 : ((Fintype.card G : ℕ) : Ω) = (((Finset.univ.filter (fun g => χ g ^ l = 1)).card : ℕ) : Ω) * (l : Ω) ^ t := by
    rw [← c1]; push_cast; ring
  have hsub : ∀ g, χ g = 1 → χ g ^ l = 1 := fun g h => by rw [h, one_pow]
  by_cases hA : ∀ g, χ g = 1 → c g = 1
  · refine ⟨hA, ?_⟩
    by_contra hB
    push Not at hB
    rw [if_pos hA, if_pos hB] at hsum
    apply hG0
    linear_combination (-1 : Ω) * hsum - hN0 + hN1
  · exfalso
    rw [if_neg hA] at hsum
    by_cases hB : ∀ g, χ g ^ l = 1 → c g = 1
    · exact hA fun g h => hB g (hsub g h)
    · rw [if_neg hB] at hsum
      apply hG0
      linear_combination (-1 : Ω) * hsum

end PadicSections.G.Mv
