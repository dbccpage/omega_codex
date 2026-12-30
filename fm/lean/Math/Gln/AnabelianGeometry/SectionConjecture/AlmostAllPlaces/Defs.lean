import Gln.AnabelianGeometry.SectionConjecture.Statement.FundamentalGroups

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂
open scoped IntermediateField Classical Cardinal
open Filter Module NumberField IsDedekindDomain

def PAe : Prop := ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F], IsCurve K F → 2 ≤ genus K F →
  ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, ∀ (F' : Type) [Field F'] [Algebra (v.adicCompletion K) F'] (i : F →+* F'),
    IsConstExt K F (v.adicCompletion K) F' i → IsCurve (v.adicCompletion K) F' → NonAb (v.adicCompletion K) F' ∅ →
      Fixes (v.adicCompletion K) F'

def OncePuncturedCaseAlmostEverywhere : Prop := ∀ (K : Type) [Field K] [NumberField K] (X : Ext K) (g : ℕ), 2 ≤ g → X.HasType g 1 →
  (∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, ∀ (j : AlgebraicClosure K →ₐ[K] AlgebraicClosure (v.adicCompletion K)) (res), IsRes j res →
    ∃ (F : Type) (_ : Field F) (_ : Algebra (v.adicCompletion K) F) (S : _), X.Realises res F S) → X.FinRam →
  ∃ (Y : Type) (_ : Field Y) (_ : Algebra K Y) (S : _), X.Realises (.id _) Y S

def PtAe : Prop := All fun K _ _ _ _ _ ι s => ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite,
  ∀ (j : AlgebraicClosure K →ₐ[K] AlgebraicClosure (v.adicCompletion K)) (res), IsRes j res → (∃ z, IsPoint ι s j res z) ∧
    ∀ w w', IsPlace K w → IsPlace K w' → (∀ σ x, s σ x ∈ w ↔ x ∈ w) → (∀ σ x, s σ x ∈ w' ↔ x ∈ w') → w = w'

end SectionsAndComplements.FunctionField₂
