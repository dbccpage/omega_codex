import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldGaloisGroup.Statements

namespace PadicSections
namespace G

variable {E A : Type} [Field E] [Field A] [Algebra E A]

theorem valuation_lt_one_iff_mem_and_eq_zero_or (W : ValuationSubring A) (z : A) :
    W.valuation z < 1 ↔ z ∈ W ∧ (z = 0 ∨ z⁻¹ ∉ W) := by
  rcases eq_or_ne z 0 with hz | hz
  · subst hz; simp [W.zero_mem]
  · have hv : W.valuation z ≠ 0 := by simpa using hz
    rw [← W.valuation_le_one_iff, ← W.valuation_le_one_iff, map_inv₀]
    constructor
    · intro h
      refine ⟨h.le, Or.inr ?_⟩
      rw [not_le]
      exact one_lt_inv_iff₀.mpr ⟨zero_lt_iff.mpr hv, h⟩
    · rintro ⟨h1, h2⟩
      rcases h2 with h2 | h2
      · exact absurd h2 hz
      · rw [not_le] at h2
        exact (one_lt_inv_iff₀.mp h2).2

theorem fixesValuationSubring_inv {g : GaloisClosureAutGroup E A} {W : ValuationSubring A} (h : FixesValuationSubring g W) :
    FixesValuationSubring g⁻¹ W := by
  unfold FixesValuationSubring at *
  conv_lhs => rw [← h]
  rw [valuationSubringImage_mul, inv_mul_cancel, valuationSubringImage_one]

def ClosureInertiaSubgroup (W : ValuationSubring A) : Subgroup (GaloisClosureAutGroup E A) where
  carrier := {g | IsInertiaElement g W}
  one_mem' := by
    refine ⟨valuationSubringImage_one W, fun a _ => ?_⟩
    simp
  mul_mem' := by
    rintro g h ⟨hg1, hg2⟩ ⟨hh1, hh2⟩
    refine ⟨?_, fun a ha => ?_⟩
    · unfold FixesValuationSubring at *
      rw [← valuationSubringImage_mul, hh1, hg1]
    · have hha : h a ∈ W := (fixesValuationSubring_iff.mp hh1 a).mpr ha
      have e : (g * h) a - a = (g (h a) - h a) + (h a - a) := by
        rw [AlgEquiv.mul_apply]; ring
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (hg2 _ hha) (hh2 a ha))
  inv_mem' := by
    rintro g ⟨hg1, hg2⟩
    refine ⟨fixesValuationSubring_inv hg1, fun a ha => ?_⟩
    have hb : g⁻¹ a ∈ W := (fixesValuationSubring_iff.mp (fixesValuationSubring_inv hg1) a).mpr ha
    have e : g⁻¹ a - a = -(g (g⁻¹ a) - g⁻¹ a) := by
      have : g (g⁻¹ a) = a := g.apply_symm_apply a
      rw [this]; ring
    rw [e, Valuation.map_neg]
    exact hg2 _ hb

theorem mem_IGrp {g : GaloisClosureAutGroup E A} {W : ValuationSubring A} :
    g ∈ ClosureInertiaSubgroup W ↔ IsInertiaElement g W := Iff.rfl

end G
end PadicSections
