import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WildInertia.Defs
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.Defs

noncomputable section

namespace PadicSections
namespace G

open B V

def IsTameAndUnramifiedOffInfinity (p : ℕ) (k : Type) [Field k] (F' : Type) [Field F'] [Algebra k F']
    [Algebra (RatFunc k) F'] : Prop :=
  ∀ V' : HPlace k F', ∃ (V : HPlace k (RatFunc k)) (e : ℕ), LiesOverWithRamificationIndex V' V e ∧ ¬ p ∣ e ∧
    (V.1.valuation (RatFunc.X : RatFunc k) ≤ 1 → e = 1)

def TameCoverAffineLineTrivial : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p]
    (F' : Type) [Field F'] [Algebra k F'] [Algebra (RatFunc k) F'] [IsScalarTower k (RatFunc k) F']
    [FiniteDimensional (RatFunc k) F'] [Algebra.IsSeparable (RatFunc k) F'],
    IsTameAndUnramifiedOffInfinity p k F' → Module.finrank (RatFunc k) F' = 1

def TameCoverFiniteReduction : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (F : Type) [Field F] [Finite F] [CharP F p]
    (N : Subgroup (HE.GK (RatFunc F))), IsClosed (N : Set (HE.GK (RatFunc F))) → N.Normal →
    (∀ w : ValuationSubring (HE.Cl (RatFunc F)), w ≠ ⊤ → ¬ 1 < w.valuation (HE.ratFuncVariableInClosure (F := F)) →
      ∀ g, HE.InertAt g w → g ∈ N) →
    (∃ w : ValuationSubring (HE.Cl (RatFunc F)), w ≠ ⊤ ∧ 1 < w.valuation (HE.ratFuncVariableInClosure (F := F)) ∧
      ∀ g, IsWildInertia g w → g ∈ N) →
    ∀ g : HE.GK (RatFunc F), (∀ x ∈ HE.kSet (K := RatFunc F) p, g x = x) → g ∉ N →
    ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (_ : CharP k p) (F' : Type) (_ : Field F')
      (_ : Algebra k F') (_ : Algebra (RatFunc k) F') (_ : IsScalarTower k (RatFunc k) F')
      (_ : FiniteDimensional (RatFunc k) F') (_ : Algebra.IsSeparable (RatFunc k) F'),
      IsTameAndUnramifiedOffInfinity p k F' ∧ 1 < Module.finrank (RatFunc k) F'

theorem affineLine_tame_trivial_of_finite_cover (hB : TameCoverFiniteReduction) (hG : TameCoverAffineLineTrivial) : HurwitzAffineLineTameCoversTrivial := by
  intro p hp F _ _ _ N hN hNn hI hW g hg
  by_contra hgN
  obtain ⟨k, _, _, _, F', _, _, _, _, _, _, hR, h1⟩ := hB p hp F N hN hNn hI hW g hg hgN
  have := hG p hp k F' hR
  omega

end G
end PadicSections
