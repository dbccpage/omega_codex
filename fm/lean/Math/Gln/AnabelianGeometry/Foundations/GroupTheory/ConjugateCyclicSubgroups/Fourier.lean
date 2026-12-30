import Mathlib
import Gln.AnabelianGeometry.Foundations.GroupTheory.ConjugateCyclicSubgroups.Statement

noncomputable section

namespace PadicSections
namespace G

open Classical

private lemma neZero_exponent_complex (A : Type) [Group A] [Finite A] :
    NeZero ((Monoid.exponent A : ℕ) : ℂ) :=
  ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩

private lemma sum_characters_apply_eq_ite₃ (A : Type) [CommGroup A] [Finite A]
    [HasEnoughRootsOfUnity ℂ (Monoid.exponent A)] [Fintype (A →* ℂˣ)] (a : A) :
    (∑ ψ : A →* ℂˣ, ((ψ a : ℂˣ) : ℂ)) =
      if a = 1 then (Fintype.card (A →* ℂˣ) : ℂ) else 0 := by
  split_ifs with ha
  · subst ha; simp
  · obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity A ℂ ha
    have hs : (∑ ψ : A →* ℂˣ, ((ψ a : ℂˣ) : ℂ)) =
        ((φ a : ℂˣ) : ℂ) * ∑ ψ : A →* ℂˣ, ((ψ a : ℂˣ) : ℂ) := by
      rw [Finset.mul_sum]
      exact (Fintype.sum_equiv (Equiv.mulLeft φ) _ _ (fun ψ => by simp)).symm
    have h1 : ((φ a : ℂˣ) : ℂ) ≠ 1 := by
      intro h; apply hφ; exact Units.ext h
    have : (((φ a : ℂˣ) : ℂ) - 1) * ∑ ψ : A →* ℂˣ, ((ψ a : ℂˣ) : ℂ) = 0 := by
      rw [sub_mul, one_mul, ← hs, sub_self]
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) h1
    · exact h


theorem fourierConjugateOfInducedCharacters_holds : FourierConjugateOfInducedCharacters := by
  intro Ga _ _ x y hxy
  letI : Fintype Ga := Fintype.ofFinite _
  letI : CommGroup (Subgroup.zpowers x) := IsCyclic.commGroup
  have := neZero_exponent_complex (Subgroup.zpowers x)
  letI : Fintype (Subgroup.zpowers x →* ℂˣ) := Fintype.ofFinite _
  let xH : Subgroup.zpowers x := ⟨x, Subgroup.mem_zpowers x⟩
  have key : ∀ z : Ga, (∑ ψ : Subgroup.zpowers x →* ℂˣ,
      (((ψ xH)⁻¹ : ℂˣ) : ℂ) * inducedCharacterFromCyclic x ψ z) = ∑ g : Ga,
        if g * z * g⁻¹ = x then (Fintype.card (Subgroup.zpowers x →* ℂˣ) : ℂ) else 0 := by
    intro z
    simp only [inducedCharacterFromCyclic, finsum_eq_sum_of_fintype, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun g _ => ?_)
    by_cases hg : g * z * g⁻¹ ∈ Subgroup.zpowers x
    · simp only [dif_pos hg]
      have horth := sum_characters_apply_eq_ite₃ (Subgroup.zpowers x) (xH⁻¹ * ⟨_, hg⟩)
      simp only [map_mul, map_inv, Units.val_mul] at horth
      have e : (xH⁻¹ * ⟨_, hg⟩ = 1) ↔ g * z * g⁻¹ = x := by
        rw [inv_mul_eq_one, Subtype.ext_iff]; exact eq_comm
      rw [horth]
      by_cases h : g * z * g⁻¹ = x
      · rw [if_pos (e.mpr h), if_pos h]
      · rw [if_neg (mt e.mp h), if_neg h]
    · simp only [dif_neg hg, mul_zero, Finset.sum_const_zero]
      rw [if_neg (fun h => hg (by rw [h]; exact Subgroup.mem_zpowers x))]
  have hx : (∑ g : Ga, if g * x * g⁻¹ = x then
      (Fintype.card (Subgroup.zpowers x →* ℂˣ) : ℂ) else 0) ≠ 0 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    apply mul_ne_zero
    · exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨1, by simp⟩)
    · exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hy : ∃ g : Ga, g * y * g⁻¹ = x := by
    by_contra hne
    simp only [not_exists] at hne
    apply hx
    rw [← key x, Finset.sum_congr rfl (fun ψ _ => by rw [hxy ψ]), key y]
    exact Finset.sum_eq_zero (fun g _ => if_neg (hne g))
  obtain ⟨g, hg⟩ := hy
  exact isConj_iff.mpr ⟨g⁻¹, by rw [← hg]; group⟩

end G
end PadicSections

end
