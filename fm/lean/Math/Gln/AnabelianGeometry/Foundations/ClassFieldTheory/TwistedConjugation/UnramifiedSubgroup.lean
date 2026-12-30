import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.InertiaNormal
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterBound.Statements

namespace PadicSections
namespace G

variable {E A : Type} [Field E] [Field A] [Algebra E A]

theorem mem_valuationSubringImage_iff (s : GaloisClosureAutGroup E A) (W : ValuationSubring A) (a : A) :
    a ∈ ValuationSubringImage s W ↔ s.symm a ∈ W := by
  simp only [ValuationSubringImage, ValuationSubring.mem_comap]; rfl

theorem move_ne_top (s : GaloisClosureAutGroup E A) {W : ValuationSubring A} (hW : W ≠ ⊤) :
    ValuationSubringImage s W ≠ ⊤ := by
  intro h
  apply hW
  ext y
  simp only [ValuationSubring.mem_top, iff_true]
  have : s y ∈ ValuationSubringImage s W := by rw [h]; trivial
  rw [mem_valuationSubringImage_iff] at this
  simpa using this

theorem valuationSubringImage_valuation_lt_one_iff (s : GaloisClosureAutGroup E A) (W : ValuationSubring A) (x : A) :
    (ValuationSubringImage s W).valuation x < 1 ↔ W.valuation (s.symm x) < 1 := by
  by_cases hx : x = 0
  · simp [hx]
  have hx' : s.symm x ≠ 0 := by simpa using hx
  rw [valuation_lt_one_iff_mem_and_inv_not_mem₂ _ _ hx, valuation_lt_one_iff_mem_and_inv_not_mem₂ _ _ hx', mem_valuationSubringImage_iff, mem_valuationSubringImage_iff,
    map_inv₀]

theorem isInertiaElement_conj_valuationSubringImage (s : GaloisClosureAutGroup E A) {g : GaloisClosureAutGroup E A} {W : ValuationSubring A}
    (hg : IsInertiaElement g W) : IsInertiaElement (s * g * s⁻¹) (ValuationSubringImage s W) := by
  refine ⟨?_, ?_⟩
  · unfold FixesValuationSubring
    rw [valuationSubringImage_mul, show s * g * s⁻¹ * s = s * g by group, ← valuationSubringImage_mul, hg.1]
  · intro a ha
    rw [mem_valuationSubringImage_iff] at ha
    rw [valuationSubringImage_valuation_lt_one_iff]
    have e : s.symm ((s * g * s⁻¹) a - a) = g (s.symm a) - s.symm a := by
      rw [map_sub]
      show s.symm (s (g (s.symm a))) - s.symm a = _
      rw [s.symm_apply_apply]
    rw [e]
    exact hg.2 _ ha

end G
end PadicSections
