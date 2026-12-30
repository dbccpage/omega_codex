import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RegularDifferentials.ValueAtPlace
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaRestriction.Supports

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem pointField_inf_le_baseField (hPv : PlaceDivisorSecondStatement) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) :
    C.ptF (k0 K k Ω) C.inf ≤ k0 K k Ω := by
  have hV : C.IsRationalPointOver (k0 K k Ω) C.inf :=
    RationalSupport.pt_mono ⊥ _ bot_le (hPv p K k Ω hp hU C hC) _ hC.2.2.2.2.2.2.2.1
  unfold Cv.ptF
  rw [IntermediateField.adjoin_le_iff]
  rintro x (hx | ⟨f, hf, hfV, rfl⟩)
  · exact hx
  · obtain ⟨a, ha, hlt⟩ := hV.2 f hf hfV
    rw [PlaceValueBasics.value_eq_of_valuation_sub_lt_one₂ C.inf hlt]
    exact ha

end PadicSections.G.Mv
