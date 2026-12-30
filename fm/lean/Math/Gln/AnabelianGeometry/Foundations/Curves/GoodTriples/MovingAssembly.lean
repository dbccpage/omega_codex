import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodTriples.SufficiencyStatements
import Gln.AnabelianGeometry.Foundations.Curves.DivisorModification.ReducedPartStatements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.GeometricInstance
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PrincipalDegreeZero

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

def FirstSlotMove (p l n : ℕ) : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F], IsOddCharFunctionField p k F →
    ∀ g : ℤ, IsGenus k F g → ∀ (P Q D G : HDiv k F) (S : Finset (HPlace k F)),
      0 ≤ G → 2 * g + 1 ≤ G.deg → NoExactFormTriple p l n (P + G) Q D →
      ∃ E : HDiv k F, E - G ∈ Prin k F ∧ (∀ V, E V = 0 ∨ E V = 1) ∧ (∀ V ∈ S, E V = 0) ∧
        NoExactFormTriple p l n (P + E) Q D

def SecondSlotMove (p l n : ℕ) : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F], IsOddCharFunctionField p k F →
    ∀ g : ℤ, IsGenus k F g → ∀ (P Q D G : HDiv k F) (S : Finset (HPlace k F)),
      0 ≤ G → 2 * g + 1 ≤ G.deg → NoExactFormTriple p l n P (Q + G) D →
      ∃ E : HDiv k F, E - G ∈ Prin k F ∧ (∀ V, E V = 0 ∨ E V = 1) ∧ (∀ V ∈ S, E V = 0) ∧
        NoExactFormTriple p l n P (Q + E) D

def ExistsLongReducedDivisor (p : ℕ) : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F], IsOddCharFunctionField p k F →
    ∀ (S : Finset (HPlace k F)) (N : ℤ), ∃ C : HDiv k F,
      (∀ V, C V = 0 ∨ (C V = 1 ∧ V ∉ S)) ∧ N ≤ C.deg

theorem divisor_deg_add₁₄ {k F : Type} [Field k] [Field F] [Algebra k F] (A B : HDiv k F) :
    (A + B).deg = A.deg + B.deg := (degHom k F).map_add A B

theorem divisor_deg_nonneg_of_effective {k F : Type} [Field k] [Field F] [Algebra k F] {A : HDiv k F}
    (hA : 0 ≤ A) : 0 ≤ A.deg := by
  unfold HDiv.deg
  exact Finsupp.sum_nonneg fun V _ => mul_nonneg (hA V) (Int.natCast_nonneg _)

theorem divisor_deg_sub₁₂ {k F : Type} [Field k] [Field F] [Algebra k F] (A B : HDiv k F) :
    (A - B).deg = A.deg - B.deg := (degHom k F).map_sub A B

theorem divisor_ne_zero_of_deg_pos {k F : Type} [Field k] [Field F] [Algebra k F] {A : HDiv k F}
    (h : 0 < A.deg) : A ≠ 0 := by
  rintro rfl
  have : (0 : HDiv k F).deg = 0 := (degHom k F).map_zero
  omega

theorem divisor_apply_eq_zero_of_not_mem_of_support_subset {k F : Type} [Field k] [Field F] [Algebra k F] {A : HDiv k F} {V : HPlace k F}
    {T : Finset (HPlace k F)} (hA : A.support ⊆ T) (hV : V ∉ T) : A V = 0 :=
  Finsupp.notMem_support_iff.1 fun h => hV (hA h)

theorem good_pair_moving_of_slot_moves (p l n : ℕ) (hA : FirstSlotMove p l n) (hB : SecondSlotMove p l n)
    (hL : ExistsLongReducedDivisor p) (hW7 : GoodPairDeleteCommonPart p l n) : GoodPairMoving p l n := by
  intro k F _ _ _ hS D Qa Qb A₁ B₁ S hQ hG hA0 hB0 hAB
  classical
  obtain ⟨hk, -, -, -, hF⟩ := id hS
  have := hk
  obtain ⟨g, hg⟩ := PadicSections.K.exists_isGenus_of_isFunField k F hF
  have hDP := PadicSections.K.deg_principal_eq_zero k F hF
  have hg0 : (0 : ℤ) ≤ g := Int.natCast_nonneg g
  let T := A₁.support ∪ B₁.support ∪ S ∪ Qa.support ∪ Qb.support
  obtain ⟨C, hC, hCd⟩ := hL k F hS T (2 * g + 1)
  have hC0 : 0 ≤ C := fun V => by rcases hC V with h | ⟨h, -⟩ <;> simp [h]
  have hQa0 : 0 ≤ Qa := hQ.1
  have hQb0 : 0 ≤ Qb := hQ.2.1
  have h2 : NoExactFormTriple p l n (Qa + C) (Qb + C) D := by
    refine (hW7 k F hS Qa Qb C D fun V => ?_).2 hG
    rcases hC V with h | ⟨h, hV⟩
    · exact Or.inl h
    · refine Or.inr ⟨h, divisor_apply_eq_zero_of_not_mem_of_support_subset (T := T) ?_ hV, divisor_apply_eq_zero_of_not_mem_of_support_subset (T := T) ?_ hV⟩
      · intro x hx; simp [T, hx]
      · intro x hx; simp [T, hx]
  have hdQa := divisor_deg_nonneg_of_effective hQa0
  have hdQb := divisor_deg_nonneg_of_effective hQb0
  have hdA := divisor_deg_nonneg_of_effective hA0
  have hdB := divisor_deg_nonneg_of_effective hB0
  obtain ⟨Qa', hQa'p, hQa'r, hQa'o, hQa'g⟩ := hA k F hS g hg 0 (Qb + C) D (Qa + C)
    (A₁.support ∪ B₁.support) (add_nonneg hQa0 hC0)
    (by rw [divisor_deg_add₁₄]; omega) (by simpa using h2)
  rw [zero_add] at hQa'g
  obtain ⟨Qb', hQb'p, hQb'r, hQb'o, hQb'g⟩ := hB k F hS g hg Qa' 0 D (Qb + C)
    (A₁.support ∪ B₁.support) (add_nonneg hQb0 hC0)
    (by rw [divisor_deg_add₁₄]; omega) (by simpa using hQa'g)
  rw [zero_add] at hQb'g
  have hQa'0 : 0 ≤ Qa' := fun V => by rcases hQa'r V with h | h <;> simp [h]
  have hQb'0 : 0 ≤ Qb' := fun V => by rcases hQb'r V with h | h <;> simp [h]
  have hdQa' : Qa'.deg = Qa.deg + C.deg := by
    have := hDP _ hQa'p; rw [divisor_deg_sub₁₂, divisor_deg_add₁₄] at this; omega
  have hdQb' : Qb'.deg = Qb.deg + C.deg := by
    have := hDP _ hQb'p; rw [divisor_deg_sub₁₂, divisor_deg_add₁₄] at this; omega
  have h5 : NoExactFormTriple p l n (Qa' + (A₁ + B₁)) (Qb' + (A₁ + B₁)) D := by
    refine (hW7 k F hS Qa' Qb' (A₁ + B₁) D fun V => ?_).2 hQb'g
    have h1 := hAB V
    have ha : (0 : ℤ) ≤ A₁ V := by simpa using hA0 V
    have hb : (0 : ℤ) ≤ B₁ V := by simpa using hB0 V
    simp only [Finsupp.add_apply] at h1 ⊢
    by_cases h : A₁ V + B₁ V = 0
    · exact Or.inl h
    · have hmem : V ∈ A₁.support ∪ B₁.support := by
        by_cases hav : A₁ V = 0
        · have : B₁ V ≠ 0 := by omega
          simp [this]
        · simp [hav]
      exact Or.inr ⟨by omega, hQa'o V hmem, hQb'o V hmem⟩
  have e6 : Qa' + (A₁ + B₁) = A₁ + (Qa' + B₁) := by abel
  rw [e6] at h5
  obtain ⟨Za, hZap, hZar, hZao, hZag⟩ := hA k F hS g hg A₁ (Qb' + (A₁ + B₁)) D (Qa' + B₁)
    (A₁.support ∪ B₁.support ∪ S) (add_nonneg hQa'0 hB0)
    (by rw [divisor_deg_add₁₄]; omega) h5
  have e7 : Qb' + (A₁ + B₁) = B₁ + (Qb' + A₁) := by abel
  rw [e7] at hZag
  obtain ⟨Zb, hZbp, hZbr, hZbo, hZbg⟩ := hB k F hS g hg (A₁ + Za) B₁ D (Qb' + A₁)
    (A₁.support ∪ B₁.support ∪ S ∪ Za.support) (add_nonneg hQb'0 hA0)
    (by rw [divisor_deg_add₁₄]; omega) hZag
  have hdZa : Za.deg = Qa'.deg + B₁.deg := by
    have := hDP _ hZap; rw [divisor_deg_sub₁₂, divisor_deg_add₁₄] at this; omega
  have hdZb : Zb.deg = Qb'.deg + A₁.deg := by
    have := hDP _ hZbp; rw [divisor_deg_sub₁₂, divisor_deg_add₁₄] at this; omega
  refine ⟨Za, Zb, ⟨fun V => by rcases hZar V with h | h <;> simp [h],
      fun V => by rcases hZbr V with h | h <;> simp [h], fun V => ?_,
      divisor_ne_zero_of_deg_pos (by omega)⟩, divisor_ne_zero_of_deg_pos (by omega), fun V hV => ?_, ?_, hZbg⟩
  · simp only [Finsupp.add_apply]
    by_cases hz : Za V = 0
    · rcases hZbr V with h | h <;> simp [hz, h]
    · have : Zb V = 0 := hZbo V (by simp [hz])
      rcases hZar V with h | h <;> simp [this, h]
  · have key : ∀ W ∈ A₁.support ∪ B₁.support ∪ S, W ∈ A₁.support ∪ B₁.support ∪ S := fun _ h => h
    by_contra hcon
    have hVm : V ∈ A₁.support ∪ B₁.support ∪ S := by
      by_cases ha : A₁ V = 0
      · by_cases hb : B₁ V = 0
        · have hs : V ∈ S := by
            by_contra hs; exact hcon ⟨ha, hb, hs⟩
          simp [hs]
        · simp [hb]
      · simp [ha]
    rcases hV with hV | hV
    · exact hV (hZao V hVm)
    · exact hV (hZbo V (by simp at hVm ⊢; tauto))
  · have e : Za - Zb - (Qa + B₁ - Qb - A₁) =
        (Za - (Qa' + B₁)) - (Zb - (Qb' + A₁)) + (Qa' - (Qa + C)) - (Qb' - (Qb + C)) := by abel
    rw [e]
    exact sub_mem (add_mem (sub_mem hZap hZbp) hQa'p) hQb'p

end G
end PadicSections

end
