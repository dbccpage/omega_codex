import Gln.AnabelianGeometry.CoveringTowers.Exact.Statement

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower

def NormalisationExampleTheorem : Prop :=
  ∀ (p g : ℕ) [Fact p.Prime], 3 ≤ g → 4 * g - 1 ≤ p →
    ∃ (G : ProfiniteGrp.{0}) (ρ : FullRepresentation p g G), (∃ γ, ¬ IsOfFinOrder (ρ.multiplier γ)) ∧
      (∃ Φ : Extension (SurfaceGroup p g) G,
        Φ.LiesOver ρ ∧ Φ.IsAsymmetric ρ ∧ HasNonzeroWeights Φ (homologyTrace p)) ∧
      ∃ (C : Chain p g G) (V : ∀ k, Family p (C.level k).group),
        (C.level 0).LiesOver ρ ∧ (C.level 1).IsAsymmetric ρ ∧
        (∀ k, IsIntegralFamily ρ (C.level k) (V k) ∧ HasNonzeroWeights (C.level k) (V k) ∧
          IsGenericTwist (C.level k) (V k) ((C.down k).family p)) ∧
        ∀ k (N : Subgroup (C.level k).group) [N.Normal], IsOpenIn N (C.level k).kernel →
          ∀ e, V (k + 1) (N.comap (C.down k).hom.toMonoidHom) e = V k N ((C.down k).hom e)

end MainClauses.AnabelianReciprocity.Tower
