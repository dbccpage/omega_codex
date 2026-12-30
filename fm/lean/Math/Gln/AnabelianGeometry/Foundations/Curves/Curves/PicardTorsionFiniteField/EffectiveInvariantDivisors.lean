import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.EffectiveDivisorCountStatement
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.FixedEffectiveDivisorCount
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.ModelPowers
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceLemmas.PushforwardPower
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

namespace PadicSections
namespace K

open AbsoluteGrothendieck.ClassGroupPTorsion PadicSections.B PadicSections.O

theorem placePermOfAut_pow_eq_push_pow {k F : Type} [Field k] [Field F] [Algebra k F] (s : ConstantPreservingAut₃ k F) (r : ℕ)
    (V : HPlace k F) : (PlacePermOfAut s ^ r) V = HPlace.push (ConstantPreservingAutPowers.pow s r) V := by
  rw [Equiv.Perm.coe_pow, place_push_pow_eq_iterate]
  rfl

theorem invariant_placePermOfAut_pow_iff_push_eq {k F : Type} [Field k] [Field F] [Algebra k F] (s : ConstantPreservingAut₃ k F) (r : ℕ)
    (E : HDiv k F) : Inv (PlacePermOfAut s ^ r) E ↔ HDiv.push (ConstantPreservingAutPowers.pow s r) E = E := by
  constructor
  · intro h
    ext W
    rw [← HPlace.push_inv (ConstantPreservingAutPowers.pow s r) W, HDiv.push_apply, ← placePermOfAut_pow_eq_push_pow]
    exact (h _).symm
  · intro h V
    have e := HDiv.push_apply (ConstantPreservingAutPowers.pow s r) E V
    rw [h] at e
    rw [placePermOfAut_pow_eq_push_pow]
    exact e

theorem invariantEffectiveDivisorsAsLines_holds : InvariantEffectiveDivisorsAsLines := by
  intro p k F _ _ _ _ hp hch _ hF m r hr D hD hfd
  have := hch
  have := hfd
  obtain ⟨-, hU, hDiv, hL0, -, -, -⟩ := PadicSections.V.CBaseT_base k F hF
  have hr0 : 0 < r := hr
  have hset : {E : HDiv k F | 0 ≤ E ∧ Inv (PlacePermOfAut m.pi ^ r) E ∧ E - D ∈ Prin k F} =
      {E : HDiv k F | (m.pow r hr0).IsRat E ∧ (∀ V, 0 ≤ E V) ∧ E - D ∈ Prin k F} := by
    ext E
    simp only [Set.mem_ofPred_eq]
    rw [invariant_placePermOfAut_pow_iff_push_eq, Finsupp.le_def]
    exact ⟨fun ⟨a, b, c⟩ => ⟨b, a, c⟩, fun ⟨a, b, c⟩ => ⟨b, a, c⟩⟩
  rw [hset]
  by_cases hL : LSp D = ⊥
  · have hemp : {E : HDiv k F | (m.pow r hr0).IsRat E ∧ (∀ V, 0 ≤ E V) ∧ E - D ∈ Prin k F} =
        ∅ := by
      ext E
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨-, hE0, f, hf0, hf⟩
      have hfL : f ∈ LSp D := mem_lSp_iff_inL.2 (inL_of_isDivOf_of_add_nonneg₂ hf fun V => by
        rw [Finsupp.sub_apply]; linarith [hE0 V])
      rw [hL] at hfL
      exact hf0 ((Submodule.mem_bot k).1 hfL)
    rw [hemp, hL, finrank_bot]
    simp
  · have hDp : HDiv.push (m.pow r hr0).pi D - D ∈ Prin k F := by
      rw [show HDiv.push (m.pow r hr0).pi D = D from (invariant_placePermOfAut_pow_iff_push_eq m.pi r D).1 hD, sub_self]
      exact zero_mem _
    obtain ⟨-, hA⟩ := card_rational_effective_divisors_in_class p hp hU hDiv hL0 (m.pow r hr0) D hDp hL
    have hs : (m.pow r hr0).s = m.s * r := rfl
    rw [hs] at hA
    have h1 : 1 ≤ p ^ (m.s * r) := Nat.one_le_pow _ _ hp.pos
    have h2 : 1 ≤ (p ^ (m.s * r)) ^ Module.finrank k (LSp D) := Nat.one_le_pow _ _ (by omega)
    have h := congrArg (Nat.cast : ℕ → ℤ) hA
    rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_sub h2] at h
    push_cast at h ⊢
    simp only [pow_mul] at h ⊢
    rw [← Nat.card_coe_set_eq]
    exact h

end K
end PadicSections
