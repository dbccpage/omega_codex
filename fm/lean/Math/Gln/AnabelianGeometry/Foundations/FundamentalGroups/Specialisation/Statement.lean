import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.Defs

noncomputable section

namespace PadicSections
namespace G

open GenusZeroSpecialisation HR

def ExistsSpecialisationIsomorphism : Prop :=
  ∀ (K : Type) [Field K] (p l n : ℕ) (a : Fin n → Option (HE.Cl K)) (u : ValuationSubring (HE.Cl K)),
    l.Prime → 3 ≤ n → PtNorm a → Good p l u a →
    ∃ sp : MarkedLineGaloisGroup l a ≃ₜ* MarkedLineGaloisGroup l (abar u a),
      (∀ (i : Fin n) (W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a)),
        Over l a (a i) W →
        ∃ Wb : towerPlace (ClosureResidueField u) (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u))) l (ptS (abar u a)),
          Over l (abar u a) (abar u a i) Wb ∧
          (twStab W).map sp.toMulEquiv.toMonoidHom = twStab Wb ∧
          ∀ (b : ℕ) (ze : HE.Cl K) (hz : ze ∈ u) (si : MarkedLineGaloisGroup l a), ze ^ (l ^ b) = 1 →
            (FrattiniFrame.IsCanonicalGeneratorAtLevel l b ze W si ↔ FrattiniFrame.IsCanonicalGeneratorAtLevel l b (res u ze hz) Wb (sp si))) ∧
      ∀ e : TowerAutPairGroup l a, HE.act (towerPairProj l a e) u = u →
        ∃ ph : MarkedLineTower l (abar u a) ≃+* MarkedLineTower l (abar u a), FixesLineCoordinate l (abar u a) ph ∧
          (∀ (c : HE.Cl K) (hc : c ∈ u) (hgc : towerPairProj l a e c ∈ u),
            ph (cM l (abar u a) (res u c hc)) = cM l (abar u a) (res u _ hgc)) ∧
          ∀ f f' : MarkedLineGaloisGroup l a, twIsConj e.1.2 f f' → twIsConj ph (sp f) (sp f')

end G
end PadicSections
