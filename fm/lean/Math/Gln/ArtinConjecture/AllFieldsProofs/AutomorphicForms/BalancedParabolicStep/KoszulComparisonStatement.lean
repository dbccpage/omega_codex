import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.UnipotentRadicalCohomology.KoszulComplexDefs
import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KoszulComplexModel.LeviDataDefs
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.P3_11
open scoped Classical
open ArithmeticGroupCohomology KosQ

def wr {n : ℕ} (l : Fin n → ℤ) (c : ℤ) (x : Fin n) : ℤ := l x + ((n - 1 - (x : ℕ) : ℕ) : ℤ) + c

def KosGlue : Prop :=
  ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [NumberField.IsTotallyComplex E] (a b : ℕ) (l : ArtinGalois.RCt.WeightWithModels E (a + b))
    (κ : Type) [Fintype κ] [LinearOrder κ] (U : (κ → ℝ) → Matrix l.δ l.δ ℂ)
    (W' : GLq E a × GLq E b →* Matrix (Finset κ × l.δ) (Finset κ × l.δ) ℂ), LeviExplicitStructureOfWeight l U W' →
    ∀ (i : ℕ) (δ'' : Type) [Fintype δ''] [DecidableEq δ''] (W'' : GLq E a × GLq E b →* Matrix δ'' δ'' ℂ)
      (z : (Finset κ × l.δ → ℂ) →ₗ[ℂ] (δ'' → ℂ)), Model U W' i W'' z →
    ∀ (l₁ : ArtinGalois.RCt.WeightWithModels E a) (l₂ : ArtinGalois.RCt.WeightWithModels E b) (P : Matrix (l₁.δ × l₂.δ) δ'' ℂ)
      (P' : Matrix δ'' (l₁.δ × l₂.δ) ℂ), P * P' = 1 →
      (∀ g, P * W'' g = Matrix.kroneckerMap (· * ·)
        (Matrix.of (l₁.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) g.1))
        (Matrix.of (l₂.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) g.2)) * P) →
      (∀ τ : E →+* ℂ, Multiset.map (wr (l.a τ) 0) Finset.univ.val =
        Multiset.map (wr (l₁.a τ) b) Finset.univ.val + Multiset.map (wr (l₂.a τ) 0) Finset.univ.val) ∧
      i = ∑ τ : E →+* ℂ, (Finset.univ.filter fun q : Fin a × Fin b =>
        wr (l₁.a τ) b q.1 < wr (l₂.a τ) 0 q.2).card

end ArtinAllFieldsProofs.P3_11
