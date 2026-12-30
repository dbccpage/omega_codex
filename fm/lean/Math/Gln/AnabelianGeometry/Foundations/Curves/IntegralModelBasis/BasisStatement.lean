import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.IntegralModelBasis.Statement
noncomputable section
open Classical IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

def ResiduesIndependent (M : GaussModel b F) {N : ℕ} (e : Fin N → F) : Prop :=
  ∀ p : Fin N → Polynomial κ, (∀ i, ∑ s, Polynomial.aeval (M.red i M.t) (p s) * M.red i (e s) = 0) → p = 0

def ResiduesSpanning (M : GaussModel b F) {N : ℕ} (e : Fin N → F) : Prop :=
  ∀ a ∈ IntegralOverChart b M.t, ∃ q : Fin N → Polynomial κ, ∀ i, M.red i a = ∑ s, Polynomial.aeval (M.red i M.t) (q s) * M.red i (e s)

end

def ResiduesFreeModule : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F), ∃ (N : ℕ) (e : Fin N → F), (∀ s, e s ∈ IntegralOverChart b M.t) ∧ ResiduesIndependent M e ∧ ResiduesSpanning M e

def ResidueDegreeSumLeRank : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (N : ℕ) (e : Fin N → F), (∀ s, e s ∈ IntegralOverChart b M.t) → ResiduesIndependent M e → ResiduesSpanning M e →
    ∑ i, Module.finrank κ⟮M.red i M.t⟯ (M.Fb i) ≤ N

def ResidueLiftsIndependent : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (N : ℕ) (e : Fin N → F), (∀ s i, e s ∈ M.V i) → ResiduesIndependent M e →
    LinearIndependent Ω⟮M.t⟯ e

def IntegralCoeffsUpToUnitDenominator : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (N : ℕ) (e : Fin N → F), (∀ s i, e s ∈ M.V i) → ResiduesIndependent M e →
    ∀ a : F, (∀ i, a ∈ M.V i) → a ∈ Submodule.span Ω⟮M.t⟯ (Set.range e) →
      ∃ (p : Fin N → Polynomial b.O) (D : Polynomial b.O), D.map b.r ≠ 0 ∧
        D.eval₂ (ArtinSchreierPicard.up b.O) M.t * a = ∑ s, (p s).eval₂ (ArtinSchreierPicard.up b.O) M.t * e s

def DenominatorResidueOne : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (N : ℕ) (e : Fin N → F), (∀ s, e s ∈ IntegralOverChart b M.t) → ResiduesIndependent M e → ResiduesSpanning M e →
    ∀ a ∈ IntegralOverChart b M.t, ∀ (p : Fin N → Polynomial b.O) (D : Polynomial b.O), D.map b.r ≠ 0 →
      D.eval₂ (ArtinSchreierPicard.up b.O) M.t * a = ∑ s, (p s).eval₂ (ArtinSchreierPicard.up b.O) M.t * e s →
      ∃ (p' : Fin N → Polynomial b.O) (d : Polynomial b.O), d.map b.r = 1 ∧
        d.eval₂ (ArtinSchreierPicard.up b.O) M.t * a = ∑ s, (p' s).eval₂ (ArtinSchreierPicard.up b.O) M.t * e s

end PadicSections.G.LocalCurveModels
