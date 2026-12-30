import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.NormalityGenus.UniquePole

noncomputable section

universe u

namespace PadicSections
namespace V

open B

theorem normalityGenus_lemma2 {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {X Y S : Γ}
    (hS : S ≠ 0) (h : X * S ≤ Y * S) : X ≤ Y := by
  have := mul_le_mul' h (le_refl S⁻¹)
  rwa [mul_assoc, mul_inv_cancel₀ hS, mul_one, mul_assoc, mul_inv_cancel₀ hS, mul_one] at this

section
variable {K F : Type u} [Field K] [Field F] [Algebra K F] {m : ℕ} {d : Fin (m + 1) → ℕ}
  {c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial K} {x : F} {om : Fin (m + 1) → F}

theorem normalityGenus_lemma3 (P : HPlace K F) (hd : MulTableDegreeCondition m d c)
    (hrel : SatisfiesMulTable (algebraMap K F) c x om)
    (hg : IntermediateField.adjoin K (insert x (Set.range om)) = ⊤) (hx : x ∉ P.1) {t : F}
    (ht : P.1.valuation t ^ (m + 1) * P.1.valuation x = 1) : IsUnif P t := by
  have hK := P.2.1
  have hs : 1 < P.1.valuation x := lt_of_not_ge fun h => hx ((P.1.valuation_le_one_iff _).1 h)
  have hs0 : P.1.valuation x ≠ 0 := ne_of_gt (lt_trans zero_lt_one hs)
  have ht1 : P.1.valuation t < 1 := by
    by_contra h
    push Not at h
    have h2 : 1 < P.1.valuation t ^ (m + 1) * P.1.valuation x :=
      one_lt_mul_of_le_of_lt (one_le_pow₀ h) hs
    rw [ht] at h2
    exact lt_irrefl _ h2
  refine ⟨ht1, fun a ha => ?_⟩
  obtain ⟨la, lb, rfl⟩ := exists_eq_div_linearCombination_tableMonomial hrel hg a
  by_cases hb : lb = 0
  · subst hb; simp
  by_cases hla : la = 0
  · subst hla; simp
  have hb0 := linearCombination_tableMonomial_ne_zero P.1 hK hd hrel hx hb
  have ha0 := linearCombination_tableMonomial_ne_zero P.1 hK hd hrel hx hla
  have hWlt : TableMaxSupportWeight d la < TableMaxSupportWeight d lb := by
    by_contra h
    push Not at h
    have hmem := (div_mem_iff_tableMaxSupportWeight_le P.1 hK hd hrel hx lb la hla).2 h
    rw [← P.1.valuation_le_one_iff] at hmem
    have h1 := mul_lt_one_of_lt_of_le ha hmem
    rw [← map_mul, div_mul_div_comm, mul_comm (Finsupp.linearCombination K (TableMonomial x om) la),
      div_self (mul_ne_zero hb0 ha0), map_one] at h1
    exact lt_irrefl _ h1
  have ea := v_ev P.1 hK hd hrel hx la hla
  have eb := v_ev P.1 hK hd hrel hx lb hb
  have key : P.1.valuation (Finsupp.linearCombination K (TableMonomial x om) la /
      Finsupp.linearCombination K (TableMonomial x om) lb) ^ (m + 1) *
        P.1.valuation x ^ TableMaxSupportWeight d lb = P.1.valuation x ^ TableMaxSupportWeight d la := by
    rw [map_div₀, div_pow, ea, eb, div_mul_cancel₀ _ (pow_ne_zero _ hs0)]
  obtain ⟨j, hj⟩ : ∃ j, TableMaxSupportWeight d lb = j + 1 := ⟨TableMaxSupportWeight d lb - 1, by omega⟩
  have key2 : P.1.valuation t ^ (m + 1) * P.1.valuation x ^ TableMaxSupportWeight d lb =
      P.1.valuation x ^ j := by
    rw [hj, pow_succ' (P.1.valuation x) j, ← mul_assoc, ht, one_mul]
  have hle := normalityGenus_lemma2 (pow_ne_zero (TableMaxSupportWeight d lb) hs0)
    (show _ ≤ P.1.valuation t ^ (m + 1) * P.1.valuation x ^ TableMaxSupportWeight d lb by
      rw [key, key2]; exact pow_le_pow_right₀ hs.le (by omega))
  exact (pow_le_pow_iff_left₀ zero_le zero_le (Nat.succ_ne_zero m)).1 hle

theorem normalityGenus_lemma1 (P : HPlace K F) (hd : MulTableDegreeCondition m d c)
    (hrel : SatisfiesMulTable (algebraMap K F) c x om)
    (hg : IntermediateField.adjoin K (insert x (Set.range om)) = ⊤) (hx : x ∉ P.1) :
    ∃ t, IsUnif P t ∧ P.1.valuation t ^ (m + 1) * P.1.valuation x = 1 := by
  have hx0 : x ≠ 0 := fun h => hx (h ▸ P.1.zero_mem)
  have hs0 : P.1.valuation x ≠ 0 := (Valuation.ne_zero_iff _).2 hx0
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have key : P.1.valuation x⁻¹ ^ (0 + 1) * P.1.valuation x = 1 := by
      rw [zero_add, pow_one, ← map_mul, inv_mul_cancel₀ hx0, map_one]
    exact ⟨x⁻¹, normalityGenus_lemma3 P hd hrel hg hx key, key⟩
  · let i1 : Fin (m + 1) := ⟨1, by omega⟩
    have h2 : d i1 % (m + 1) = 1 := hd.2.1 i1
    set q := d i1 / (m + 1) with hq
    have hdq : d i1 = q * (m + 1) + 1 := by
      have h1 := Nat.div_add_mod (d i1) (m + 1)
      rw [h2] at h1
      rw [← hq] at h1
      linarith
    have key : P.1.valuation (x ^ q / om i1) ^ (m + 1) * P.1.valuation x = 1 := by
      rw [map_div₀, div_pow, map_pow, ← pow_mul, valuation_tableBasis_pow_eq P.1 P.2.1 hd hrel hx i1, hdq,
      div_mul_eq_mul_div, ← pow_succ, div_self (pow_ne_zero _ hs0)]
    exact ⟨_, normalityGenus_lemma3 P hd hrel hg hx key, key⟩

end

end V
end PadicSections
