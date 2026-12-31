import Gln.AnabelianGeometry.CoveringTowers.Forms.Statement

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower

def FullCurveTheorem : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p g : ℕ) [Fact p.Prime], 2 ≤ g → 5 ≤ p →
    ∃ (Y : AnabelianReciprocityLaw.Extension K) (Φ : GaloisAction K p g) (ρ : FullRepresentation p g (galoisGroup K)),
      Y.HasType g 0 ∧ Y.IsCurve ∧ Φ.IsQuotient Y ∧ Φ.LiesOver ρ

def MultiplierTheorem : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p g : ℕ) [Fact p.Prime] (Y : AnabelianReciprocityLaw.Extension K)
    (Φ : GaloisAction K p g) (ρ : FullRepresentation p g (galoisGroup K)),
    2 ≤ g → Y.HasType g 0 → Y.IsCurve → Φ.IsQuotient Y → Φ.LiesOver ρ → ρ.IsCyclotomic

def TowerExistenceTheorem : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p g : ℕ) [Fact p.Prime], 2 ≤ g → 4 * g - 1 ≤ p →
    Nonempty (PadicAlgCl p ≃+* ℂ) ∧ ∃ ρ : FullRepresentation p g (galoisGroup K), ρ.IsCyclotomic ∧
      ∀ ι : PadicAlgCl p ≃+* ℂ, ∃ T : FormTower ι ρ, T.IsNormalised

end MainClauses.AnabelianReciprocity.Tower
