import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierCompatibility.ThreeClauses
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierGenerators.Roots
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.TopCoefficient
import Gln.AnabelianGeometry.Foundations.Curves.DerivationProperties.Main
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.Main

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem derOn_pow {R : Type} [Field R] {S : Subfield R} {δ : R → R} (hd : DerOn S δ)
    {a : R} (ha : a ∈ S) : ∀ n : ℕ, δ (a ^ n) = (n : R) * a ^ (n - 1) * δ a := by
  have h1 : δ 1 = 0 := by
    have := (hd 1 S.one_mem 1 S.one_mem).2.2
    simp only [mul_one, one_mul] at this
    linear_combination -this
  intro n
  induction n with
  | zero => simp [h1]
  | succ n ih =>
    rw [pow_succ, (hd _ (S.pow_mem ha n) a ha).2.2, ih]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
      ring

theorem derOn_sum_mem_and_eq_zero {R : Type} [Field R] {S : Subfield R} {δ : R → R} (hd : DerOn S δ)
    {ι : Type} (s : Finset ι) (g : ι → R) (hg : ∀ i ∈ s, g i ∈ S) (h0 : ∀ i ∈ s, δ (g i) = 0) :
    (∑ i ∈ s, g i) ∈ S ∧ δ (∑ i ∈ s, g i) = 0 := by
  have hz : δ 0 = 0 := by
    have := (hd 0 S.zero_mem 0 S.zero_mem).2.1
    simp only [add_zero] at this
    linear_combination -this
  induction s using Finset.induction_on with
  | empty => simp [hz, S.zero_mem]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    have ih' := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
      (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
    have hgj := hg j (Finset.mem_insert_self j s)
    refine ⟨S.add_mem hgj ih'.1, ?_⟩
    rw [(hd _ hgj _ ih'.1).2.1, h0 j (Finset.mem_insert_self j s), ih'.2, add_zero]

end PadicSections.G.Mv
