import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldGaloisGroup.Statements

namespace PadicSections
namespace G

section FieldIsoConjugation
variable {E A A' : Type} [Field E] [Field A] [Field A'] [Algebra E A] [Algebra E A']
variable (φ : A ≃ₐ[E] A')

abbrev ConjByFieldIso : GaloisClosureAutGroup E A ≃* GaloisClosureAutGroup E A' := AlgEquiv.autCongr φ

theorem conjByFieldIso_app (g : GaloisClosureAutGroup E A) (a : A) : ConjByFieldIso φ g (φ a) = φ (g a) := by
  simp [ConjByFieldIso, AlgEquiv.autCongr_apply]

theorem conjByFieldIso_symm_app (g : GaloisClosureAutGroup E A) (a : A) : (ConjByFieldIso φ g).symm (φ a) = φ (g.symm a) := by
  simp [ConjByFieldIso, AlgEquiv.autCongr_apply]

theorem conjByFieldIso_pow_app (g : GaloisClosureAutGroup E A) (n : ℕ) (a : A) :
    (ConjByFieldIso φ g ^ n) (φ a) = φ ((g ^ n) a) := by
  rw [← map_pow, conjByFieldIso_app]

theorem conjByFieldIso_zpow_app (g : GaloisClosureAutGroup E A) (n : ℤ) (a : A) :
    (ConjByFieldIso φ g ^ n) (φ a) = φ ((g ^ n) a) := by
  rw [← map_zpow, conjByFieldIso_app]

theorem conjByFieldIso_surj (g' : GaloisClosureAutGroup E A') : ∃ g, ConjByFieldIso φ g = g' := (ConjByFieldIso φ).surjective g'

def ValuationSubringImageUnderIso (W : ValuationSubring A) : ValuationSubring A' := W.comap (φ.symm : A' →+* A)

theorem valuationSubringImageUnderIso_mem (W : ValuationSubring A) (a : A) : φ a ∈ ValuationSubringImageUnderIso φ W ↔ a ∈ W := by
  simp [ValuationSubringImageUnderIso, ValuationSubring.mem_comap]

theorem valuationSubringImageUnderIso_inj {W W₁ : ValuationSubring A} : ValuationSubringImageUnderIso φ W = ValuationSubringImageUnderIso φ W₁ ↔ W = W₁ := by
  constructor
  · intro h
    ext a
    rw [← valuationSubringImageUnderIso_mem φ W, ← valuationSubringImageUnderIso_mem φ W₁, h]
  · rintro rfl; rfl

theorem valuationSubringImageUnderIso_top (W : ValuationSubring A) : ValuationSubringImageUnderIso φ W = ⊤ ↔ W = ⊤ := by
  constructor
  · intro h
    ext a
    simp only [ValuationSubring.mem_top, iff_true]
    rw [← valuationSubringImageUnderIso_mem φ W, h]; exact ValuationSubring.mem_top _
  · rintro rfl
    ext a; simp [ValuationSubringImageUnderIso]

theorem valuationSubringImageUnderIso_surj (W' : ValuationSubring A') : ∃ W, ValuationSubringImageUnderIso φ W = W' := by
  refine ⟨W'.comap (φ : A →+* A'), ?_⟩
  ext a'
  obtain ⟨a, rfl⟩ := φ.surjective a'
  rw [valuationSubringImageUnderIso_mem]
  simp [ValuationSubring.mem_comap]

theorem valuationSubringImageUnderIso_le (W : ValuationSubring A) (x y : A) :
    (ValuationSubringImageUnderIso φ W).valuation (φ x) ≤ (ValuationSubringImageUnderIso φ W).valuation (φ y) ↔
      W.valuation x ≤ W.valuation y := by
  have h : ((ValuationSubringImageUnderIso φ W).valuation.comap (φ : A →+* A')).IsEquiv W.valuation := by
    rw [Valuation.isEquiv_iff_valuationSubring, ValuationSubring.valuationSubring_valuation]
    ext a
    rw [Valuation.mem_valuationSubring_iff, Valuation.comap_apply]
    show (ValuationSubringImageUnderIso φ W).valuation (φ a) ≤ 1 ↔ a ∈ W
    rw [ValuationSubring.valuation_le_one_iff, valuationSubringImageUnderIso_mem]
  exact h x y

theorem valuationSubringImageUnderIso_eq (W : ValuationSubring A) (x y : A) :
    (ValuationSubringImageUnderIso φ W).valuation (φ x) = (ValuationSubringImageUnderIso φ W).valuation (φ y) ↔
      W.valuation x = W.valuation y := by
  rw [le_antisymm_iff, le_antisymm_iff, valuationSubringImageUnderIso_le, valuationSubringImageUnderIso_le]

theorem valuationSubringImageUnderIso_lt (W : ValuationSubring A) (x y : A) :
    (ValuationSubringImageUnderIso φ W).valuation (φ x) < (ValuationSubringImageUnderIso φ W).valuation (φ y) ↔
      W.valuation x < W.valuation y := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, valuationSubringImageUnderIso_le, valuationSubringImageUnderIso_le]

theorem valuationSubringImageUnderIso_lt_one (W : ValuationSubring A) (x : A) :
    (ValuationSubringImageUnderIso φ W).valuation (φ x) < 1 ↔ W.valuation x < 1 := by
  have := valuationSubringImageUnderIso_lt φ W x 1
  simpa using this

end FieldIsoConjugation

end G
end PadicSections
