import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.Regulators.GeometricSubgroup
import Gln.AnabelianGeometry.Foundations.Statements.Places.Basic
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusElements.ConstantFrobeniusStatement
import Gln.AnabelianGeometry.Foundations.Statements.Correspondences.FrobeniusAtPointOrCusp
import Gln.AnabelianGeometry.Foundations.Statements.KummerTheory.CommonFrobenius
import Gln.AnabelianGeometry.Foundations.Statements.ProLTower.MeasuresOnFreeOrbits
import Gln.AnabelianGeometry.Foundations.Statements.ProLTower.GenusAtLeastTwo
import Gln.AnabelianGeometry.Foundations.Statements.ProLTower.Residues

noncomputable section

namespace PadicSections
namespace G
namespace ProLTower

def Γs (p : ℕ) [Fact p.Prime] (E : IntermediateField (FermatCoverSystems.K0 p) (FermatCoverSystems.Ω0 p)) : Subgroup (FermatCoverSystems.G0 p) where
  carrier := TowerRegulators.Γ p E
  one_mem' := ⟨E.fixingSubgroup.one_mem, fun _ => rfl⟩
  mul_mem' := fun ha hb => ⟨E.fixingSubgroup.mul_mem ha.1 hb.1, fun c => by rw [AlgEquiv.mul_apply, hb.2 c, ha.2 c]⟩
  inv_mem' := fun ha => ⟨E.fixingSubgroup.inv_mem ha.1, fun c => by rw [AlgEquiv.aut_inv]; exact (AlgEquiv.symm_apply_eq _).2 (ha.2 c).symm⟩
def CurveGeometricGroup : Prop := ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime], l ≠ p → ∀ E : IntermediateField (FermatCoverSystems.K0 p) (FermatCoverSystems.Ω0 p), FiniteDimensional (FermatCoverSystems.K0 p) E → G3l p l E →
  ∀ (c : FermatCoverSystems.G0 p) (n : ℕ), c ∈ E.fixingSubgroup → 1 ≤ n → AffineCurveCorrespondences.HasFrobeniusDegree₃ p c n →
  ∃ (H F : Type) (_ : Group H) (_ : TopologicalSpace H) (_ : IsTopologicalGroup H) (_ : CompactSpace H) (_ : T2Space H) (_ : TotallyDisconnectedSpace H)
    (_ : Group F) (_ : TopologicalSpace F) (_ : IsTopologicalGroup F) (_ : CompactSpace F) (_ : T2Space F) (_ : TotallyDisconnectedSpace F)
    (r : Γs p E →* H) (q : F →* H) (δ : F) (ψ : H ≃ₜ* H) (m : ℕ), CgProL l H ∧ Continuous r ∧ Function.Surjective r ∧
    (∀ g : Γs p E, r g = 1 ↔ (g : FermatCoverSystems.G0 p) ∈ AffineCurveCorrespondences.GeometricProLKernelSet p l (⟨E, ∅⟩ : AffineCurveCorrespondences.Cv (FermatCoverSystems.K0 p))) ∧ 1 ≤ m ∧
    (∀ g g' : Γs p E, (g' : FermatCoverSystems.G0 p) = c ^ m * g * (c ^ m)⁻¹ → r g' = ψ (r g)) ∧ IsPuncturedTower l q δ ψ (p ^ (n * m)) ∧ Ax0 l ψ (p ^ (n * m))
def GeometricSubgroupStatement : Prop := ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime], l ≠ p → ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [CharP K p] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : IntermediateField (FermatCoverSystems.K0 p) (FermatCoverSystems.Ω0 p)) (C : Subgroup (HE.GK K × FermatCoverSystems.G0 p)), FiniteDimensional (FermatCoverSystems.K0 p) E → G3l p l E → Opc p K (AffineCurveCorrespondences.GeometricProLKernelSet p l (⟨E, ∅⟩ : AffineCurveCorrespondences.Cv (FermatCoverSystems.K0 p))) C →
  (∀ q ∈ C, q.2 ∈ E.fixingSubgroup) → ∀ q ∈ C, ∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → HE.InertAt q.1 w → q.2 ∈ AffineCurveCorrespondences.GeometricProLKernelSet p l (⟨E, ∅⟩ : AffineCurveCorrespondences.Cv (FermatCoverSystems.K0 p))
def GeometricGroupFinitelyGenerated : Prop := AffineCurveCorrespondences.ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ X : AffineCurveCorrespondences.Cv K, FiniteDimensional K X.F → ∃ T : Finset (HE.GK K), (T : Set (HE.GK K)) ⊆ AffineCurveCorrespondences.GeometricGaloisSubgroup₃ p X ∧
  (Subgroup.closure ((T : Set (HE.GK K)) ∪ AffineCurveCorrespondences.GeometricProLKernelSet p l (⟨X.F, ∅⟩ : AffineCurveCorrespondences.Cv K))).topologicalClosure = AffineCurveCorrespondences.GeometricGaloisSubgroup₃ p X
def ProLGeometricSubgroupImplication : Prop := AffineCurveCorrespondences.PlacesBasicProperties → TripodCharacterSums.FrobeniusInertiaRelation → CurveGeometricGroup → U1 → GeometricSubgroupStatement
def GeometricSubgroupOfGoodLevel : Prop := AffineCurveCorrespondences.CoversAndCorrespondences → AffineCurveCorrespondences.FrC → AffineCurveCorrespondences.MoreConstantsStatement → CurveGeometricGroup → GeometricSubgroupStatement → GeometricGroupFinitelyGenerated → U1 → U4 → ProLGoodLevelStatement → GenusAtLeastTwoStatement

end ProLTower
end G
end PadicSections
