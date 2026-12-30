import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.Reconstruction.FieldMaps
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProjectiveLineHomomorphism.InertiaCorrespondence
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProjectiveLineHomomorphism.GraphMembership

noncomputable section

namespace PadicSections
namespace G

def RatFuncRigidityLevelTransport : Prop :=
  GaloisHomToRatFuncRigidity → LocalFieldExtensionStatement → UnramifiedRankTwoRepExists → FiniteFieldElementStatement → WeakChebotarevFunctionField →
  ∀ (p l : ℕ) [Fact p.Prime] (hl : l.Prime), p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → ∀ e1 MD, HE.IsCorrespondenceDatum p l D io ch t m e1 MD →
    HE.InertiaSylowAlternative p l D ch t m e1 → ¬ HE.PlacesMeetInOnePlace p l D e1 t m →
    InfinitelyManyDecompositionGroupsLe (ValuationSubring (RatFunc (ZMod p))) (HE.ActivePlaces p l D e1 t m) (HE.DecompositionGroupsClosure p)
      (HE.psiOf p l D e1 t m) →
    ∀ th : (D.Km m).fixingSubgroup →* HE.GK (RatFunc (ZMod p)), Continuous th →
      DegreeCompCongrModuli (HE.abOf p l D) MD th → ∀ a, IsDegreeScaledSection MD th a →
      (∀ k : ℕ, a.1 ⟨l ^ k, pow_pos hl.pos k⟩ = 1) →
      (∀ n : ℕ+, a.1 n = 1) ∧ KummerClassesPullBack p (D.Km m).fixingSubgroup th

theorem ratFunc_rigidity_of_abstract_of_transport (hA : GaloisHomToRatFuncRigidity) (hT : RatFuncRigidityLevelTransport) : BlockL := by
  intro hN hH h0 hC p l _ hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m t htm htk e1 MD hCo hHo hd hM
    th hc h6 a hf ha
  obtain ⟨ha1, tail⟩ := hT hA hN hH h0 hC p l hl hpl ka K hK D hR io ch hKo m t htm htk e1 MD hCo
    hHo hd hM th hc h6 a hf ha
  have h01 : IsGoodCorrespondenceDatum MD := hCo.2.1.2.1
  have hcc := graphMemOfExponentOne_holds _ _ MD h01 th a hf ha1
  exact ⟨hcc, fun g => h01.deg_eq g (th g) (hcc g), tail⟩

end G
end PadicSections
