import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerInstance.Defs
import Gln.AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.VirtualCohomology
import Gln.AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.Statement

noncomputable section

namespace PadicSections
namespace G
namespace CyclotomicCharacterTraceFormula

open B HR VirtualEigenvalueFunctions₂

variable {p l n : ℕ} {K : Type} [Field K] {E0 : Type} [Group E0] [TopologicalSpace E0]
  [IsTopologicalGroup E0] {π : E0 →* HE.GK K} {c0 : Fin n → π.ker} {S : Set (ValuationSubring K)}
  {PL : Set (ValuationSubring (HE.Cl K))} {C : CurveFamilyAnyGenus p l n K π} {Gp : Subgroup (HE.GK K)}

def K1L [Fact l.Prime] (T : VcTowG p l n K E0 π c0 S PL C Gp) : Prop :=
  ∃ ρc : T.E 0 →* Matrix.GeneralLinearGroup (Fin 1) (PadicAlgCl l),
    IsRep l ⊤ (ρc.comp (⊤ : Subgroup (T.E 0)).subtype) ∧
    ∀ (r : ℕ) (x : PlaceTuplePoints C r) (h : T.E r), hasAdmittedFamilyWitness T r x h →
      (ρc (vcDownG T r h)⁻¹ : Matrix (Fin 1) (Fin 1) (PadicAlgCl l)) 0 0 = (p : PadicAlgCl l) ^ x.2.1

abbrev Fin' [Fact l.Prime] (T : VcTowG p l n K E0 π c0 S PL C Gp) (r : ℕ) (Hs' : Subgroup (T.E (r + 1))) :
    Subgroup Hs' := (T.pr r).ker.subgroupOf Hs'

def I5W [Fact l.Prime] [CharP K p] (Gla : ℕ → ℕ → Subgroup (HE.GK K))
    (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p) (T : VcTowG p l n K E0 π c0 S PL C (Gla 1 1)) :
    Prop :=
  1 ≤ n → IsCurveFamily p l n π c0 PL C Gla ze → VcTowOutG T → p.Prime → l ≠ p →
  ∀ (r : ℕ) (x : PlaceTuplePoints C r) al ph e, T.Wt r x al ph e →
  ∀ (Hs' : Subgroup (T.E (r + 1))) (hker : (T.pr r).ker ≤ Hs') (he : e ∈ Hs') (k : ℕ)
    (ρ : Hs' →* Matrix.GeneralLinearGroup (Fin k) (PadicAlgCl l)),
    IsRep l ⊤ (ρ.comp (⊤ : Subgroup Hs').subtype) →
  ∀ (T' : PadicSections.G.FreeProLEulerCharacteristic.ContragredientContinuousCocycles ρ (Fin' T r Hs') →ₗ[PadicAlgCl l] PadicSections.G.FreeProLEulerCharacteristic.ContragredientContinuousCocycles ρ (Fin' T r Hs')),
    (∀ z (f : Fin' T r Hs'),
      (T' z).1 ⟨(⟨e, he⟩ : Hs') * f * (⟨e, he⟩ : Hs')⁻¹,
        (inferInstance : (Fin' T r Hs').Normal).conj_mem _ f.2 _⟩ =
        PadicSections.G.FreeProLEulerCharacteristic.dualAct ρ ⟨e, he⟩ (z.1 f)) →
  ∀ ga : HPlace (kF (K := K) p) (C.L x.1) → puncturedTowerGaloisGroup (l := l) C x.1 x.2.2,
    (∀ y, y ∉ FrattiniFrame.labelledPlaces (C.S x.1) x.2.2 → PadicSections.G.CurveTraceFormula.phFix ph y → familyCompKeepsPlaceOver x.1 x.2.2 ph (ga y) y) →
    ∑ᶠ y ∈ {y : HPlace (kF (K := K) p) (C.L x.1) | y ∉ FrattiniFrame.labelledPlaces (C.S x.1) x.2.2 ∧ PadicSections.G.CurveTraceFormula.phFix ph y},
        (ρ (⟨(al (ga y) : T.E (r + 1)) * e, Hs'.mul_mem (hker (al (ga y)).2) he⟩ : Hs')⁻¹ :
          Matrix (Fin k) (Fin k) (PadicAlgCl l)).trace =
      (p : PadicAlgCl l) ^ x.2.1 *
        ((ρ (⟨e, he⟩ : Hs')⁻¹ : Matrix (Fin k) (Fin k) (PadicAlgCl l)).trace - LinearMap.trace _ _ T')

end CyclotomicCharacterTraceFormula
end G
end PadicSections
