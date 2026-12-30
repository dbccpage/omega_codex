import Gln.AnabelianGeometry.CoveringTowers.Exact.Forms.Statement

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower

def AsymmetricCurveTheorem : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p g : ℕ) [Fact p.Prime], 3 ≤ g → 4 * g - 1 ≤ p →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (Y : AnabelianReciprocityLaw.Extension L)
      (Φ : GaloisAction L p g) (ρ : FullRepresentation p g (galoisGroup L)),
      ρ.IsCyclotomic ∧ Y.HasType g 0 ∧ Y.IsCurve ∧ Φ.IsQuotient Y ∧ Φ.LiesOver ρ ∧ Φ.IsAsymmetric ρ

def AsymmetricTowerTheorem : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p g : ℕ) [Fact p.Prime], 3 ≤ g → 4 * g - 1 ≤ p →
    Nonempty (PadicAlgCl p ≃+* ℂ) ∧ ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L)
      (ρ : FullRepresentation p g (galoisGroup L)), ρ.IsCyclotomic ∧
      ∀ ι : PadicAlgCl p ≃+* ℂ, ∃ T : FormTower ι ρ, T.IsAsymmetric

end MainClauses.AnabelianReciprocity.Tower
