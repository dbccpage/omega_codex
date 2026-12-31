import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.Basic
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GroupOfPairs.Existence

noncomputable section

namespace PadicSections
namespace G
namespace GenusZeroSpecialisation

open B HR

variable {K : Type} [Field K]

abbrev ClosureResidueField (u : ValuationSubring (HE.Cl K)) : Type := IsLocalRing.ResidueField u

open Classical in
def redPt (u : ValuationSubring (HE.Cl K)) : Option (HE.Cl K) → Option (ClosureResidueField u)
  | none => none
  | some c => if h : c ∈ u then some (IsLocalRing.residue u ⟨c, h⟩) else none

def abar (u : ValuationSubring (HE.Cl K)) {n : ℕ} (a : Fin n → Option (HE.Cl K)) :
    Fin n → Option (ClosureResidueField u) := fun i => redPt u (a i)

def res (u : ValuationSubring (HE.Cl K)) (c : HE.Cl K) (h : c ∈ u) : ClosureResidueField u :=
  IsLocalRing.residue u ⟨c, h⟩

def Good (p l : ℕ) (u : ValuationSubring (HE.Cl K)) {n : ℕ} (a : Fin n → Option (HE.Cl K)) : Prop :=
  u ≠ ⊤ ∧ p.Prime ∧ p ≠ l ∧ CharP (ClosureResidueField u) p ∧ (∀ x : ClosureResidueField u, ∃ m : ℕ, 1 ≤ m ∧ x ^ (p ^ m) = x) ∧
    Function.Injective (abar u a)

open Classical in
def resOr (u : ValuationSubring (HE.Cl K)) (c : HE.Cl K) : ClosureResidueField u :=
  if h : c ∈ u then res u c h else 0

def IsCompatiblePrimitiveRootsOfUnity (l : ℕ) (ze : ℕ → HE.Cl K) : Prop :=
  ∀ b, IsPrimitiveRoot (ze b) (l ^ b) ∧ ze (b + 1) ^ l = ze b

def Over {k' : Type} [Field k'] (l : ℕ) {n : ℕ} (a : Fin n → Option k') (x : Option k')
    (W : towerPlace k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (ptS a)) : Prop :=
  twOverSet k' (RatFunc k') {V | OverPt x V} _ W.1

end GenusZeroSpecialisation

open GenusZeroSpecialisation HR

def GoodPlaceSpecialization : Prop :=
  ∀ (K : Type) [Field K] (p l n : ℕ) (a : Fin n → Option (HE.Cl K)) (u : ValuationSubring (HE.Cl K)),
    l.Prime → 3 ≤ n → PtNorm a → Good p l u a →
    ∃ sp : MarkedLineGaloisGroup l a ≃ₜ* MarkedLineGaloisGroup l (abar u a),
      (∀ (i : Fin n) (W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a)),
        Over l a (a i) W →
        ∃ Wb : towerPlace (ClosureResidueField u) (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u))) l (ptS (abar u a)),
          Over l (abar u a) (abar u a i) Wb ∧
          (twStab W).map sp.toMulEquiv.toMonoidHom = twStab Wb ∧
          ∀ (b : ℕ) (ze : HE.Cl K) (hz : ze ∈ u) (si : MarkedLineGaloisGroup l a), ze ^ (l ^ b) = 1 →
            FrattiniFrame.IsCanonicalGeneratorAtLevel l b ze W si ↔ FrattiniFrame.IsCanonicalGeneratorAtLevel l b (res u ze hz) Wb (sp si)) ∧
      ∀ e : TowerAutPairGroup l a, HE.act (towerPairProj l a e) u = u →
        ∃ ph : MarkedLineTower l (abar u a) ≃+* MarkedLineTower l (abar u a), FixesLineCoordinate l (abar u a) ph ∧
          (∀ (c : HE.Cl K) (hc : c ∈ u) (hgc : towerPairProj l a e c ∈ u),
            ph (cM l (abar u a) (res u c hc)) = cM l (abar u a) (res u _ hgc)) ∧
          ∀ f f' : MarkedLineGaloisGroup l a, twIsConj e.1.2 f f' → twIsConj ph (sp f) (sp f')

namespace GenusZeroSpecialisation

variable {K : Type} [Field K]

def ExtensionInertiaGroup (l : ℕ) {n : ℕ} (a : Fin n → Option (HE.Cl K))
    (W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a)) :
    Set (TowerAutPairGroup l a) :=
  {e | towerPairProj l a e = 1 ∧ ∀ x, e.1.2 x ∈ W.1 ↔ x ∈ W.1}

def Fixed {n : ℕ} (a : Fin n → Option (HE.Cl K)) : Prop :=
  ∀ (g : HE.GK K) (i : Fin n), Option.map (⇑g) (a i) = a i

end GenusZeroSpecialisation

def GenusZeroProLWeakGrothendieckConjecture : Prop :=
  ∀ (l n : ℕ), l.Prime → 3 ≤ n → ∀ (K : Type) [Field K] [NumberField K]
    (a a' : Fin n → Option (HE.Cl K)), PtNorm a → PtNorm a' → GenusZeroSpecialisation.Fixed a → GenusZeroSpecialisation.Fixed a' →
    ∀ Ps : TowerAutPairGroup l a ≃* TowerAutPairGroup l a', Continuous Ps → Continuous Ps.symm →
    (∀ e, towerPairProj l a' (Ps e) = towerPairProj l a e) →
    (∀ (i : Fin n) (W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a)),
      GenusZeroSpecialisation.Over l a (a i) W →
      ∃ (W' : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a'))
        (f : TowerAutPairGroup l a'), GenusZeroSpecialisation.Over l a' (a' i) W' ∧ towerPairProj l a' f = 1 ∧
        Ps '' GenusZeroSpecialisation.ExtensionInertiaGroup l a W = (fun x => f * x * f⁻¹) '' GenusZeroSpecialisation.ExtensionInertiaGroup l a' W') →
    a = a'

end G
end PadicSections
