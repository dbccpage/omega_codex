import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerInstance.GroupForms
import Gln.AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.CyclotomicCharacter
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.EigenvalueFunctions.RingMembership

noncomputable section

namespace PadicSections
namespace G
namespace CcGEightA

open B HR

variable {p l n : ℕ} {K : Type} [Field K] {E0 : Type} [Group E0] [TopologicalSpace E0]
  [IsTopologicalGroup E0] {π : E0 →* HE.GK K} {c0 : Fin n → π.ker} {S : Set (ValuationSubring K)}
  {PL : Set (ValuationSubring (HE.Cl K))} {C : CurveFamilyAnyGenus p l n K π} {Gla : ℕ → ℕ → Subgroup (HE.GK K)}

variable (T : VcTowG p l n K E0 π c0 S PL C (Gla 1 1)) [Fact l.Prime]
  (io : Qb →+* PadicAlgCl l) (PP : ValuationSubring Qb)

def triv {G : Type} [Group G] : G →* Matrix.GeneralLinearGroup (Fin 1) (PadicAlgCl l) := 1

def H1L : Prop :=
  ∀ r (Hs : Subgroup (T.E r)), IsOpen (Hs : Set (T.E r)) →
  ∃ g : VirtualEigenvalueFunctions₂.SubgroupData (ccDat T r) Hs → UnitsGroupRing₂, VirtualEigenvalueFunctions₂.isRealisedByRep l (ccDat T r) Hs io g ∧
    (∀ h, ∀ y ∈ (g h).coeff.support, (y : Qb) ∈ PP) ∧
    (∃ N : ℕ, 1 ≤ N ∧ ∀ h, groupRingSumHom (g h) ∈ IntermediateField.adjoin ℚ {z : Qb | z ^ N = 1}) ∧
    (2 ≤ n + r → ∀ h, uMap PP (g h) ≠ 0) ∧
    ∀ x al ph e, T.Wt r x al ph e → ∀ (he : T.pr r e ∈ Hs) (hd : T.pr r e ∈ ccDat T r),
      ∃ T' : PadicSections.G.FreeProLEulerCharacteristic.ContragredientContinuousCocycles (triv (l := l) (G := Hs.comap (T.pr r)))
          (CyclotomicCharacterTraceFormula.Fin' T r (Hs.comap (T.pr r))) →ₗ[PadicAlgCl l]
        PadicSections.G.FreeProLEulerCharacteristic.ContragredientContinuousCocycles (triv (l := l) (G := Hs.comap (T.pr r))) (CyclotomicCharacterTraceFormula.Fin' T r (Hs.comap (T.pr r))),
      (∀ z (f : CyclotomicCharacterTraceFormula.Fin' T r (Hs.comap (T.pr r))),
        (T' z).1 ⟨(⟨e, he⟩ : Hs.comap (T.pr r)) * f * (⟨e, he⟩ : Hs.comap (T.pr r))⁻¹,
          (inferInstance : (CyclotomicCharacterTraceFormula.Fin' T r (Hs.comap (T.pr r))).Normal).conj_mem _ f.2 _⟩ =
          PadicSections.G.FreeProLEulerCharacteristic.dualAct (triv (l := l) (G := Hs.comap (T.pr r))) ⟨e, he⟩ (z.1 f)) ∧
      io (groupRingSumHom (g ⟨⟨T.pr r e, he⟩, hd⟩)) = (p : PadicAlgCl l) ^ x.2.1 * LinearMap.trace _ _ T'

def IndL : Prop :=
  n = 1 → ∀ (Hs : Subgroup (T.E 0)), IsOpen (Hs : Set (T.E 0)) →
  ∃ U : Subgroup (T.E 1), U ≤ Hs.comap (T.pr 0) ∧ IsOpen (U : Set (T.E 1)) ∧
    (U.subgroupOf (Hs.comap (T.pr 0))).FiniteIndex ∧ ∃ B : ℕ,
  ∃ f' ∈ VirtualEigenvalueFunctions₂.VirtualEigenvalueFunctions l (ccDat T 0) Hs io PP,
    (∀ x al ph e, T.Wt 0 x al ph e → T.pr 0 e ∈ Hs → ∀ th, isFrobeniusTransport C (Gla 1 1) x.1 x.2.1 th →
      vcOverTh C x.1 x.2.2 th ph →
      ∀ ga : HPlace (kF (K := K) p) (C.L x.1) → puncturedTowerGaloisGroup (l := l) C x.1 x.2.2,
        (∀ y ∈ ccFix x th, familyCompKeepsPlaceOver x.1 x.2.2 ph (ga y) y) →
        groupRingSumHom (ccEv f' (T.pr 0 e)) =
          ∑ᶠ y ∈ ccFix x th, groupRingSumHom (ccEv (VirtualEigenvalueFunctions₂.IndF (ccDat T 1) (Hs.comap (T.pr 0)) U (fun _ => 1))
            (((al (ga y) : (T.pr 0).ker) : T.E 1) * e))) ∧
    ∀ h, ∃ e, uMap PP (f' h) = -e ∧ EffLe e B

end CcGEightA
end G
end PadicSections

end
