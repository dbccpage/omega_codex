import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Statement
import Gln.AnabelianGeometry.CoveringTowers.Forms.Statement

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP
open CategoryTheory AlgebraicGeometry Tower

variable {K : Type} [Field K] [NumberField K] {p g : ℕ} [Fact p.Prime]

def HasTateModule (C : Over (Spec (.of K))) (ρ : FullRepresentation p g (galoisGroup K)) : Prop :=
  ∃ Φ : GaloisAction K p g, IsGroupOf p Φ.toLaw C ∧ Φ.LiesOver ρ

def Produces {ι : PadicAlgCl p ≃+* ℂ} {ρ : FullRepresentation p g (galoisGroup K)} (T : FormTower ι ρ)
    (C : Over (Spec (.of K))) : Prop :=
  ∃ Φ : GaloisAction K p g, IsGroupOf p Φ.toLaw C ∧ Φ.IsLimit T

def EigenformsAreCurves : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p g : ℕ) [Fact p.Prime] (ι : PadicAlgCl p ≃+* ℂ)
    (ρ : FullRepresentation p g (galoisGroup K)), 2 ≤ g → 4 * g - 1 ≤ p → ρ.IsCyclotomic →
    (∀ T : FormTower ι ρ, T.IsNormalised → ∃ C, HasTateModule C ρ ∧ Produces T C) ∧
    (∀ C, HasTateModule C ρ → ∃ T : FormTower ι ρ, T.IsNormalised ∧ Produces T C) ∧
    ∀ (T T' : FormTower ι ρ) C C', T.IsNormalised → T'.IsNormalised → Produces T C → Produces T' C' →
      (T.Isomorphic T' ↔ Nonempty (C ≅ C'))

end MainClauses.AnabelianReciprocity.ProP
