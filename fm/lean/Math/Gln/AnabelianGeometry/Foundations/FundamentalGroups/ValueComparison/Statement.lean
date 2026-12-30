import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProjectiveLineHomomorphism.PointCounts
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CompatibleCharacters.Statements

noncomputable section

namespace PadicSections
namespace G

def UnitValuesOfCompatibleCharacters : Prop :=
  EquivariantCharSystemTrivial → InertialPairOfNontrivialImage →
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger),
    IsGaloisHomToRatFuncDatum p l K' th a → ∀ h : HE.Cl (RatFunc (ZMod p)), h ≠ 0 →
    (∀ g : HE.GK K', (∀ c ∈ HE.kSet (K := K') p, g c = c) → th g h = h) →
    (∀ s W, IsInertialPair p th l s W → W.valuation h = 1) →
    (∀ g : HE.GK K', (∀ c ∈ HE.kSet (K := K') p, g c = c) → ∀ (c : ℕ) (w : HE.Cl (RatFunc (ZMod p))),
      w ^ (l ^ c) = h → th g w = w) ∧
    ∀ s W s' W' (c c' : HE.Cl (RatFunc (ZMod p))), IsInertialPair p th l s W → IsInertialPair p th l s' W' →
      c ∈ HE.kSet (K := RatFunc (ZMod p)) p → c' ∈ HE.kSet (K := RatFunc (ZMod p)) p →
      W.valuation (h - c) < 1 → W'.valuation (h - c') < 1 → HE.COneLPart l c c'

theorem unitValuesAtInertialPairs_of_inertialPair (hV : UnitValuesOfCompatibleCharacters) (h3 : EquivariantCharSystemTrivial) (h1 : InertialPairOfNontrivialImage) : UnitValuesAtInertialPairs := by
  intro p l _ hl hpl F K' _ _ _ _ _ hK th a hin h h0 hfix hunit
  exact hV h3 h1 p l hl hpl F K' hK th a hin h h0 hfix hunit

end G
end PadicSections
