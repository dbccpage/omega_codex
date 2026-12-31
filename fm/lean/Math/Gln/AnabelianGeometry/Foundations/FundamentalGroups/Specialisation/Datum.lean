import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Specialisation.Statement

noncomputable section

namespace PadicSections
namespace G
namespace SpecialisationDatum

open GenusZeroSpecialisation HR

variable {K : Type} [Field K]

def Gauss (u : ValuationSubring (HE.Cl K)) (Ot : ValuationSubring (RatFunc (HE.Cl K))) : Prop :=
  ∀ f : Polynomial (HE.Cl K),
    algebraMap (Polynomial (HE.Cl K)) (RatFunc (HE.Cl K)) f ∈ Ot ↔ ∀ m, f.coeff m ∈ u

structure Dat (l : ℕ) {n : ℕ} (a : Fin n → Option (HE.Cl K)) (u : ValuationSubring (HE.Cl K)) where
  Ot : ValuationSubring (RatFunc (HE.Cl K))
  gauss : Gauss u Ot
  w : ValuationSubring (MarkedLineTower l a)
  wOver : w.comap (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a)) = Ot
  keep : ∀ (σ : MarkedLineGaloisGroup l a) (x : MarkedLineTower l a), σ x ∈ w ↔ x ∈ w
  j : IsLocalRing.ResidueField w →+* AlgebraicClosure (RatFunc (ClosureResidueField u))
  jC : ∀ (c : HE.Cl K) (hc : c ∈ u) (h : cM l a c ∈ w),
    j (IsLocalRing.residue w ⟨_, h⟩) =
      algebraMap (RatFunc (ClosureResidueField u)) _ (algebraMap (ClosureResidueField u) (RatFunc (ClosureResidueField u)) (res u c hc))
  jT : ∀ h : tM l a ∈ w, j (IsLocalRing.residue w ⟨_, h⟩) = algebraMap (RatFunc (ClosureResidueField u)) _ RatFunc.X
  onto : ∀ y : MarkedLineTower l (abar u a), ∃ m, j m = y
  sp : MarkedLineGaloisGroup l a ≃ₜ* MarkedLineGaloisGroup l (abar u a)
  comp : ∀ (σ : MarkedLineGaloisGroup l a) (x : MarkedLineTower l a) (hx : x ∈ w) (y : MarkedLineTower l (abar u a)),
    (y : AlgebraicClosure (RatFunc (ClosureResidueField u))) = j (IsLocalRing.residue w ⟨x, hx⟩) →
      ((sp σ y : MarkedLineTower l (abar u a)) : AlgebraicClosure (RatFunc (ClosureResidueField u))) =
        j (IsLocalRing.residue w ⟨σ x, (keep σ x).2 hx⟩)

def InClause (l : ℕ) {n : ℕ} (a : Fin n → Option (HE.Cl K)) (u : ValuationSubring (HE.Cl K))
    (sp : MarkedLineGaloisGroup l a ≃ₜ* MarkedLineGaloisGroup l (abar u a)) : Prop :=
  ∀ (i : Fin n) (W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a)),
    Over l a (a i) W →
    ∃ Wb : towerPlace (ClosureResidueField u) (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u))) l (ptS (abar u a)),
      Over l (abar u a) (abar u a i) Wb ∧
      (twStab W).map sp.toMulEquiv.toMonoidHom = twStab Wb ∧
      ∀ (b : ℕ) (ze : HE.Cl K) (hz : ze ∈ u) (si : MarkedLineGaloisGroup l a), ze ^ (l ^ b) = 1 →
        (FrattiniFrame.IsCanonicalGeneratorAtLevel l b ze W si ↔ FrattiniFrame.IsCanonicalGeneratorAtLevel l b (res u ze hz) Wb (sp si))

def SpecialisationReductionCompatible (l : ℕ) {n : ℕ} (a : Fin n → Option (HE.Cl K)) (u : ValuationSubring (HE.Cl K))
    (sp : MarkedLineGaloisGroup l a ≃ₜ* MarkedLineGaloisGroup l (abar u a)) : Prop :=
  ∀ e : TowerAutPairGroup l a, HE.act (towerPairProj l a e) u = u →
    ∃ ph : MarkedLineTower l (abar u a) ≃+* MarkedLineTower l (abar u a), FixesLineCoordinate l (abar u a) ph ∧
      (∀ (c : HE.Cl K) (hc : c ∈ u) (hgc : towerPairProj l a e c ∈ u),
        ph (cM l (abar u a) (res u c hc)) = cM l (abar u a) (res u _ hgc)) ∧
      ∀ f f' : MarkedLineGaloisGroup l a, twIsConj e.1.2 f f' → twIsConj ph (sp f) (sp f')

end SpecialisationDatum

open SpecialisationDatum GenusZeroSpecialisation HR

def ExistsSpecialisationDatum : Prop :=
  ∀ (K : Type) [Field K] (p l n : ℕ) (a : Fin n → Option (HE.Cl K)) (u : ValuationSubring (HE.Cl K)),
    l.Prime → 3 ≤ n → PtNorm a → Good p l u a → Nonempty (Dat l a u)

def SpecialisationRespectsInertia : Prop :=
  ∀ (K : Type) [Field K] (p l n : ℕ) (a : Fin n → Option (HE.Cl K)) (u : ValuationSubring (HE.Cl K)),
    l.Prime → 3 ≤ n → PtNorm a → Good p l u a → ∀ D : Dat l a u, InClause l a u D.sp

def SpecialisationRespectsReduction : Prop :=
  ∀ (K : Type) [Field K] (p l n : ℕ) (a : Fin n → Option (HE.Cl K)) (u : ValuationSubring (HE.Cl K)),
    l.Prime → 3 ≤ n → PtNorm a → Good p l u a → ∀ D : Dat l a u, SpecialisationReductionCompatible l a u D.sp

theorem existsSpecialisationIsomorphism_of (hE : ExistsSpecialisationDatum) (hC : SpecialisationRespectsInertia) (hR : SpecialisationRespectsReduction) : ExistsSpecialisationIsomorphism := by
  intro K _ p l n a u hl hn ha hu
  obtain ⟨D⟩ := hE K p l n a u hl hn ha hu
  exact ⟨D.sp, hC K p l n a u hl hn ha hu D, hR K p l n a u hl hn ha hu D⟩

end G
end PadicSections
