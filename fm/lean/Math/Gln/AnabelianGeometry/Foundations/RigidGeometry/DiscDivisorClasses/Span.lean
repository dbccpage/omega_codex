import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscDivisorClasses.Defs
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
def DiscPointDifferenceSpan : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ,
  Ac b.j k τ → (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) → ∃ k₀ : FinitePadicSubfield l, ∀ k' : FinitePadicSubfield l, k₀.1 ≤ k'.1 →
    ∀ r (X : DiscExpansionDatum M k' τ r) Q, IsDiscPlaceParametrization X Q → ∀ (D : PolarGapData r (IntegerSubring₃ k')) fn, IsGapPolarFunctionDatum X D fn →
      ∀ (P P' : HPlace Ω F) (w : M.SpecialFibrePlace), M.Gd w → M.PlaceReducesTo₂ P w → M.PlaceReducesTo₂ P' w →
        df P P' ∈ AddSubgroup.closure {x | ∃ j z, ‖b.j z‖ < 1 ∧ x = df (Q j z) (Q j 0)}
theorem discClassesSpan_isAwayFromConstantTerms : DiscPointDifferenceSpan → DiscClassesSpan := by
  intro hg l _ Ω κ F _ _ _ _ b M k τ hA hG
  obtain ⟨k0, h0⟩ := hg l Ω κ F b M k τ hA hG
  refine ⟨k0, fun k' hk r X Q hQ D fn hD => ?_⟩
  apply le_antisymm
  · rw [GaussModel.SameDiscClasses, AddSubgroup.closure_le]
    rintro x ⟨P, P', w, hw, hP, hP', rfl⟩
    exact h0 k' hk r X Q hQ D fn hD P P' w hw hP hP'
  · rw [AddSubgroup.closure_le]
    rintro x ⟨j, z, hz, rfl⟩
    have h00 : ‖b.j 0‖ < 1 := by simp
    have hw : M.Gd (X.w j) := (X.pl.2.2.2 j).1
    have o1 : M.PlaceReducesTo₂ (Q j z) (X.w j) := (((hQ j z hz).1 (Q j z)).1 rfl).1
    have o0 : M.PlaceReducesTo₂ (Q j 0) (X.w j) := (((hQ j 0 h00).1 (Q j 0)).1 rfl).1
    exact AddSubgroup.subset_closure ⟨Q j z, Q j 0, X.w j, hw, o1, o0, rfl⟩
end PadicSections.G.LocalCurveModels
