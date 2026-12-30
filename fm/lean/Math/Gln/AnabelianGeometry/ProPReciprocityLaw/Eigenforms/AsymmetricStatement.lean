import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.TowerStatement
import Gln.AnabelianGeometry.CoveringTowers.Exact.Forms.Statement

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP
open CategoryTheory AlgebraicGeometry Tower

def IsAsymmetricCurve {K : Type} [Field K] [NumberField K] {p g : ℕ} [Fact p.Prime] (C : Over (Spec (.of K)))
    (ρ : FullRepresentation p g (galoisGroup K)) : Prop :=
  ∃ Φ : GaloisAction K p g, IsGroupOf p Φ.toLaw C ∧ Φ.LiesOver ρ ∧ Φ.IsAsymmetric ρ

def AsymmetricEigenformsAreCurves : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p g : ℕ) [Fact p.Prime] (ι : PadicAlgCl p ≃+* ℂ)
    (ρ : FullRepresentation p g (galoisGroup K)), 3 ≤ g → 4 * g - 1 ≤ p → ρ.IsCyclotomic →
    (∀ T : FormTower ι ρ, T.IsAsymmetric → ∃ C, IsAsymmetricCurve C ρ ∧ Produces T C) ∧
    (∀ C, IsAsymmetricCurve C ρ → ∃ T : FormTower ι ρ, T.IsAsymmetric ∧ Produces T C) ∧
    ∀ (T T' : FormTower ι ρ) C C', T.IsAsymmetric → T'.IsAsymmetric → Produces T C → Produces T' C' →
      (T.Isomorphic T' ↔ Nonempty (C ≅ C'))

end MainClauses.AnabelianReciprocity.ProP
