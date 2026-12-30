import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldGaloisGroup.Statements

namespace PadicSections
namespace G

variable {E A : Type} [Field E] [Field A] [Algebra E A]

theorem fixesValuationSubring_inv_of_fixes {g : GaloisClosureAutGroup E A} {W : ValuationSubring A} (h : FixesValuationSubring g W) :
    FixesValuationSubring g⁻¹ W := by
  rw [fixesValuationSubring_iff] at *
  intro a
  rw [← h (g⁻¹ a)]
  show g (g.symm a) ∈ W ↔ _
  rw [g.apply_symm_apply]

theorem valuation_lt_one_iff_mem_and_inv_not_mem₂ (W : ValuationSubring A) (x : A) (hx : x ≠ 0) :
    W.valuation x < 1 ↔ x ∈ W ∧ x⁻¹ ∉ W := by
  rw [← ValuationSubring.valuation_le_one_iff, ← ValuationSubring.valuation_le_one_iff,
    map_inv₀]
  have h0 : W.valuation x ≠ 0 := by simpa using hx
  constructor
  · intro h
    refine ⟨h.le, fun h2 => ?_⟩
    rw [inv_le_one₀ (pos_iff_ne_zero.mpr h0)] at h2
    exact absurd h (not_lt.mpr h2)
  · rintro ⟨h1, h2⟩
    refine lt_of_le_of_ne h1 fun he => h2 ?_
    rw [he, inv_one]

theorem val_lt_map {h : GaloisClosureAutGroup E A} {W : ValuationSubring A} (hf : FixesValuationSubring h W) (x : A) :
    W.valuation (h x) < 1 ↔ W.valuation x < 1 := by
  by_cases hx : x = 0
  · simp [hx]
  have hx' : h x ≠ 0 := by simpa using hx
  rw [valuation_lt_one_iff_mem_and_inv_not_mem₂ W _ hx, valuation_lt_one_iff_mem_and_inv_not_mem₂ W _ hx', ← map_inv₀, fixesValuationSubring_iff.mp hf,
    fixesValuationSubring_iff.mp hf]

theorem isInertiaElement_conj_of_fixes {g h : GaloisClosureAutGroup E A} {W : ValuationSubring A} (hg : IsInertiaElement g W)
    (hh : FixesValuationSubring h W) : IsInertiaElement (h * g * h⁻¹) W := by
  refine ⟨?_, ?_⟩
  · unfold FixesValuationSubring at *
    have hi := fixesValuationSubring_inv_of_fixes hh
    unfold FixesValuationSubring at hi
    rw [← valuationSubringImage_mul, ← valuationSubringImage_mul, hi, hg.1, hh]
  · intro a ha
    have hb : h⁻¹ a ∈ W := (fixesValuationSubring_iff.mp (fixesValuationSubring_inv_of_fixes hh) a).mpr ha
    have e : (h * g * h⁻¹) a - a = h (g (h⁻¹ a) - h⁻¹ a) := by
      rw [map_sub]
      show h (g (h⁻¹ a)) - a = h (g (h⁻¹ a)) - h (h.symm a)
      rw [h.apply_symm_apply]
    rw [e, val_lt_map hh]
    exact hg.2 _ hb

theorem isInertiaElement_inv {g : GaloisClosureAutGroup E A} {W : ValuationSubring A} (hg : IsInertiaElement g W) :
    IsInertiaElement g⁻¹ W := by
  refine ⟨fixesValuationSubring_inv_of_fixes hg.1, ?_⟩
  intro a ha
  have hb : g⁻¹ a ∈ W := (fixesValuationSubring_iff.mp (fixesValuationSubring_inv_of_fixes hg.1) a).mpr ha
  have e : g⁻¹ a - a = -(g (g⁻¹ a) - g⁻¹ a) := by
    show g.symm a - a = -(g (g.symm a) - g.symm a)
    rw [g.apply_symm_apply]; ring
  rw [e, Valuation.map_neg]
  exact hg.2 _ hb

end G
end PadicSections
