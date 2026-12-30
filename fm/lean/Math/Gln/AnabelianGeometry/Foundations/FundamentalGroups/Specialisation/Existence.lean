import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Specialisation.Datum

noncomputable section

namespace PadicSections
namespace G
namespace SpecialisationGaussData

open GenusZeroSpecialisation HR SpecialisationDatum

variable {K : Type} [Field K]

structure Pre (l : ℕ) {n : ℕ} (a : Fin n → Option (HE.Cl K)) (u : ValuationSubring (HE.Cl K)) where
  Ot : ValuationSubring (RatFunc (HE.Cl K))
  gauss : Gauss u Ot
  w : ValuationSubring (MarkedLineTower l a)
  wOver : w.comap (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a)) = Ot
  j : IsLocalRing.ResidueField w →+* AlgebraicClosure (RatFunc (ClosureResidueField u))
  jC : ∀ (c : HE.Cl K) (hc : c ∈ u) (h : cM l a c ∈ w),
    j (IsLocalRing.residue w ⟨_, h⟩) =
      algebraMap (RatFunc (ClosureResidueField u)) _ (algebraMap (ClosureResidueField u) (RatFunc (ClosureResidueField u)) (res u c hc))
  jT : ∀ h : tM l a ∈ w, j (IsLocalRing.residue w ⟨_, h⟩) = algebraMap (RatFunc (ClosureResidueField u)) _ RatFunc.X

def Keep (l : ℕ) {n : ℕ} {a : Fin n → Option (HE.Cl K)} {u : ValuationSubring (HE.Cl K)}
    (P : Pre l a u) : Prop :=
  ∀ (σ : MarkedLineGaloisGroup l a) (x : MarkedLineTower l a), σ x ∈ P.w ↔ x ∈ P.w

def Comp (l : ℕ) {n : ℕ} {a : Fin n → Option (HE.Cl K)} {u : ValuationSubring (HE.Cl K)}
    (P : Pre l a u) (hk : Keep l P) (r : MarkedLineGaloisGroup l a → MarkedLineGaloisGroup l (abar u a)) : Prop :=
  ∀ (σ : MarkedLineGaloisGroup l a) (x : MarkedLineTower l a) (hx : x ∈ P.w) (y : MarkedLineTower l (abar u a)),
    (y : AlgebraicClosure (RatFunc (ClosureResidueField u))) = P.j (IsLocalRing.residue P.w ⟨x, hx⟩) →
      ((r σ y : MarkedLineTower l (abar u a)) : AlgebraicClosure (RatFunc (ClosureResidueField u))) =
        P.j (IsLocalRing.residue P.w ⟨σ x, (hk σ x).2 hx⟩)

end SpecialisationGaussData

open SpecialisationGaussData SpecialisationDatum GenusZeroSpecialisation HR

def ExistsGaussData : Prop :=
  ∀ (K : Type) [Field K] (p l n : ℕ) (a : Fin n → Option (HE.Cl K)) (u : ValuationSubring (HE.Cl K)),
    l.Prime → 3 ≤ n → PtNorm a → Good p l u a → Nonempty (Pre l a u)

def ReducedTowerLeResidueRange : Prop :=
  ∀ (K : Type) [Field K] (p l n : ℕ) (a : Fin n → Option (HE.Cl K)) (u : ValuationSubring (HE.Cl K)),
    l.Prime → 3 ≤ n → PtNorm a → Good p l u a → ∀ P : Pre l a u,
      ∀ y : MarkedLineTower l (abar u a), ∃ m, P.j m = y

def DecompositionGroupEqTop : Prop :=
  ∀ (K : Type) [Field K] (p l n : ℕ) (a : Fin n → Option (HE.Cl K)) (u : ValuationSubring (HE.Cl K)),
    l.Prime → 3 ≤ n → PtNorm a → Good p l u a → ∀ P : Pre l a u, Keep l P

def ReductionContinuousSurjective : Prop :=
  ∀ (K : Type) [Field K] (p l n : ℕ) (a : Fin n → Option (HE.Cl K)) (u : ValuationSubring (HE.Cl K)),
    l.Prime → 3 ≤ n → PtNorm a → Good p l u a → ∀ (P : Pre l a u) (hk : Keep l P),
      (∀ y : MarkedLineTower l (abar u a), ∃ m, P.j m = y) →
      ∃ r : MarkedLineGaloisGroup l a →* MarkedLineGaloisGroup l (abar u a), Continuous r ∧ Function.Surjective r ∧ Comp l P hk r

def SurjectiveReductionIsIsomorphism : Prop :=
  ∀ (K : Type) [Field K] (p l n : ℕ) (a : Fin n → Option (HE.Cl K)) (u : ValuationSubring (HE.Cl K)),
    l.Prime → 3 ≤ n → PtNorm a → Good p l u a → ∀ r : MarkedLineGaloisGroup l a →* MarkedLineGaloisGroup l (abar u a),
      Continuous r → Function.Surjective r → ∃ e : MarkedLineGaloisGroup l a ≃ₜ* MarkedLineGaloisGroup l (abar u a), ⇑e = ⇑r

theorem existsSpecialisationDatum_of (hG : ExistsGaussData) (hL : ReducedTowerLeResidueRange) (hA : DecompositionGroupEqTop) (hO : ReductionContinuousSurjective)
    (hH : SurjectiveReductionIsIsomorphism) : ExistsSpecialisationDatum := by
  intro K _ p l n a u hl hn ha hu
  obtain ⟨P⟩ := hG K p l n a u hl hn ha hu
  have hk := hA K p l n a u hl hn ha hu P
  have ho := hL K p l n a u hl hn ha hu P
  obtain ⟨r, hrc, hrs, hrC⟩ := hO K p l n a u hl hn ha hu P hk ho
  obtain ⟨e, he⟩ := hH K p l n a u hl hn ha hu r hrc hrs
  refine ⟨⟨P.Ot, P.gauss, P.w, P.wOver, hk, P.j, P.jC, P.jT, ho, e, ?_⟩⟩
  intro σ x hx y hy
  have := hrC σ x hx y hy
  rw [he]
  exact this

end G
end PadicSections
