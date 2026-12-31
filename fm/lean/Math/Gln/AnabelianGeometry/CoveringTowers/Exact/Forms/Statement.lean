import Gln.AnabelianGeometry.CoveringTowers.Exact.Statement
import Gln.AnabelianGeometry.CoveringTowers.Forms.Statement

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower

def FormTower.IsAsymmetric {K : Type} [Field K] [NumberField K] {p g : ℕ} [Fact p.Prime]
    {ι : PadicAlgCl p ≃+* ℂ} {ρ : FullRepresentation p g (galoisGroup K)} (T : FormTower ι ρ) : Prop :=
  (T.chain.level 1).IsAsymmetric ρ

def ExactMatchingTheorem : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p g : ℕ) [Fact p.Prime] (ι : PadicAlgCl p ≃+* ℂ)
    (ρ : FullRepresentation p g (galoisGroup K)) (T : FormTower ι ρ),
    3 ≤ g → 4 * g - 1 ≤ p → ρ.IsCyclotomic → T.IsAsymmetric →
    T.IsNormalised ∧ ∀ (Φ : GaloisAction K p g) (c : T.chain.Cone Φ),
      (∀ k, (T.form k).Matches ι ((c.toLevel k).family p)) ∧
      ∀ (N : Subgroup Φ.group) [N.Normal], IsOpenIn N Φ.kernel →
        ∃ (k : ℕ) (M : Subgroup (T.chain.level k).group), M.Normal ∧
          IsOpenIn M (T.chain.level k).kernel ∧ M.comap (c.toLevel k).hom.toMonoidHom = N

def ExactTowerTheorem : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p g : ℕ) [Fact p.Prime] (ι : PadicAlgCl p ≃+* ℂ)
    (ρ : FullRepresentation p g (galoisGroup K)), 3 ≤ g → 4 * g - 1 ≤ p → ρ.IsCyclotomic →
    (∀ T : FormTower ι ρ, (∃ Φ : GaloisAction K p g, Φ.IsLimit T) ∧
      ∀ Φ : GaloisAction K p g, Φ.IsLimit T → (Φ.IsAsymmetric ρ ↔ T.IsAsymmetric)) ∧
    (∀ Φ : GaloisAction K p g, (∃ T : FormTower ι ρ, T.IsAsymmetric ∧ Φ.IsLimit T) ↔
      Φ.IsAsymmetric ρ ∧ Φ.LiesOver ρ ∧ Φ.HasUnimodularFamily ρ ∧ Φ.HasWeilLayers) ∧
    ∀ (T T' : FormTower ι ρ) (Φ Φ' : GaloisAction K p g), T.IsAsymmetric → T'.IsAsymmetric →
      Φ.IsLimit T → Φ'.IsLimit T' → (T.Isomorphic T' ↔ Φ.Isomorphic Φ')

def ExactCurveTheorem : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p g : ℕ) [Fact p.Prime] (ι : PadicAlgCl p ≃+* ℂ)
    (ρ : FullRepresentation p g (galoisGroup K)) (Y : AnabelianReciprocityLaw.Extension K) (Φ : GaloisAction K p g),
    3 ≤ g → 4 * g - 1 ≤ p → ρ.IsCyclotomic → Y.HasType g 0 → Y.IsCurve → Φ.IsQuotient Y →
    Φ.LiesOver ρ → Φ.IsAsymmetric ρ →
    ∃ T : FormTower ι ρ, Φ.IsLimit T ∧ ∀ (T' : FormTower ι ρ) (Φ' : GaloisAction K p g),
      Φ'.IsQuotient Y → Φ'.IsLimit T' → T.Isomorphic T'

end MainClauses.AnabelianReciprocity.Tower
