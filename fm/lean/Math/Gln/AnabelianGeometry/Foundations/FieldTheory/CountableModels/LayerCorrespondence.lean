import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.CountableModels.LayerStatements
import Gln.AnabelianGeometry.Foundations.FieldTheory.CountableModels.LinearDisjointnessStatement
import Gln.AnabelianGeometry.Foundations.FieldTheory.CountableModels.RestrictionIsomorphism
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Transport.Automorphisms
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Descent.FrattiniImage

noncomputable section

namespace PadicSections
namespace G
namespace ConstantExtensionProof

open B FrattiniFrame LabelledGroupData UltralimitFunctionField LevelPointProjections CountableModels ConstantExtensionRestriction ConstantExtensionFixedFields

variable {K L A : Type} [Field K] [Field L] [Algebra K L] [Field A] [Algebra L A]

@[reducible] def modelCompAlgebra (Md : Mod K L A) : Algebra Md.L1 A :=
  ((algebraMap L A).comp (algebraMap Md.L1 L)).toAlgebra

theorem isScalarTower_modelCompAlgebra (Md : Mod K L A) : @IsScalarTower Md.L1 L A _ _ (modelCompAlgebra Md).toSMul :=
  letI := modelCompAlgebra Md
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

def jH (Md : Mod K L A) : @AlgHom Md.L1 Md.A1 A _ _ _ _ (modelCompAlgebra Md) :=
  letI := modelCompAlgebra Md
  { Md.jA with commutes' := fun x => Md.jOver x }

theorem layerCorrespondence_jH_apply (Md : Mod K L A) (y : Md.A1) : letI := modelCompAlgebra Md; jH Md y = Md.jA y := rfl

theorem mem_range_algebraMap_of_model_image_mem (hLD : ConstantExtensionTower.LinearDisjointnessDegreeEq) (p l : ℕ) (hH : CountableModelHypotheses K L A p l) (Md : Mod K L A)
    (y : Md.A1) (hy : IsIntegral Md.L1 y) (hjy : Md.jA y ∈ Set.range (algebraMap L A)) :
    y ∈ Set.range (algebraMap Md.L1 Md.A1) := by
  letI := modelCompAlgebra Md
  letI := isScalarTower_modelCompAlgebra Md
  set E1 := IntermediateField.adjoin Md.L1 ({y} : Set Md.A1) with hE1
  haveI hfd : FiniteDimensional Md.L1 E1 := IntermediateField.adjoin.finiteDimensional hy
  obtain ⟨_, hr⟩ := hLD K L A p l hH Md E1 hfd
  have hle : E1 ≤ ((⊥ : IntermediateField L A).restrictScalars Md.L1).comap (jH Md) := by
    rw [hE1, IntermediateField.adjoin_simple_le_iff]
    show jH Md y ∈ ((⊥ : IntermediateField L A).restrictScalars Md.L1)
    rw [IntermediateField.mem_restrictScalars, IntermediateField.mem_bot]
    exact hjy
  have hbot : IntermediateField.adjoin L (Md.jA '' (E1 : Set Md.A1)) = ⊥ := by
    rw [eq_bot_iff, IntermediateField.adjoin_le_iff]
    rintro _ ⟨z, hz, rfl⟩
    have := hle hz
    exact this
  rw [hbot, IntermediateField.finrank_bot] at hr
  have hE : E1 = ⊥ := IntermediateField.finrank_eq_one_iff.mp hr.symm
  have : y ∈ E1 := IntermediateField.mem_adjoin_simple_self _ _
  rw [hE, IntermediateField.mem_bot] at this
  exact this


theorem m1_of (hLD : ConstantExtensionTower.LinearDisjointnessDegreeEq) (hMT : ConstantExtensionTower.TowerUnderConstantExtension) : ConstantExtensionModels.ConstantExtensionRestrictionIso := by
  intro K L A _ _ _ _ _ p l hH Md T T' hT hT'
  letI := modelCompAlgebra Md
  letI := isScalarTower_modelCompAlgebra Md
  obtain ⟨ha, hb⟩ := hMT K L A p l hH Md T T' hT hT'
  haveI : IsGalois Md.L1 (twT Md.k1 Md.L1 Md.A1 l T) := isGalois_proLTower _ _ _ l T
  haveI : IsGalois L (twT K L A l T') := isGalois_proLTower _ _ _ l T'
  have hjM : ∀ y ∈ twT Md.k1 Md.L1 Md.A1 l T, jH Md y ∈ twT K L A l T' := fun y hy => ha ⟨y, hy⟩
  have hM : ((twT K L A l T' : IntermediateField L A) : Set A) ⊆
      IntermediateField.adjoin L (jH Md '' ((twT Md.k1 Md.L1 Md.A1 l T : IntermediateField Md.L1 Md.A1) : Set Md.A1)) := hb
  have hLD1 : ∀ y : twT Md.k1 Md.L1 Md.A1 l T, jH Md (y : Md.A1) ∈ Set.range (algebraMap L A) →
      (y : Md.A1) ∈ Set.range (algebraMap Md.L1 Md.A1) := fun y h =>
    mem_range_algebraMap_of_model_image_mem hLD p l hH Md y ((Algebra.IsIntegral.isIntegral y).map (IntermediateField.val _)) h
  have hc := continuous_galoisRestrictionMulEquiv (jH Md) _ _ hjM hM hLD1
  refine ⟨fun y => ⟨⟨jH Md y, hjM y y.2⟩, rfl⟩, galoisRestrictionMulEquiv (jH Md) _ _ hjM hM hLD1, hc.1, hc.2, ?_⟩
  intro g y y' hy'
  have : y' = ⟨jH Md y, hjM y y.2⟩ := Subtype.ext hy'
  subst this
  exact galois_apply_eq_map_restriction_rh (jH Md) _ _ hjM g y

theorem m0_of (hLD : ConstantExtensionTower.LinearDisjointnessDegreeEq) (hMT : ConstantExtensionTower.TowerUnderConstantExtension) : ConstantExtensionModels.ConstantExtensionLayersCorrespond := by
  intro K L A _ _ _ _ _ p l hH Md
  refine ⟨fun E1 hE1 => hLD K L A p l hH Md E1 hE1, ?_⟩
  intro T T' hT hT' j0
  letI := modelCompAlgebra Md
  letI := isScalarTower_modelCompAlgebra Md
  obtain ⟨ha, hb⟩ := hMT K L A p l hH Md T T' hT hT'
  haveI : IsGalois Md.L1 (twT Md.k1 Md.L1 Md.A1 l T) := isGalois_proLTower _ _ _ l T
  haveI : IsGalois L (twT K L A l T') := isGalois_proLTower _ _ _ l T'
  have hjM : ∀ y ∈ twT Md.k1 Md.L1 Md.A1 l T, jH Md y ∈ twT K L A l T' := fun y hy => ha ⟨y, hy⟩
  have hM : ((twT K L A l T' : IntermediateField L A) : Set A) ⊆
      IntermediateField.adjoin L (jH Md '' ((twT Md.k1 Md.L1 Md.A1 l T : IntermediateField Md.L1 Md.A1) : Set Md.A1)) := hb
  have hLD1 : ∀ y : twT Md.k1 Md.L1 Md.A1 l T, jH Md (y : Md.A1) ∈ Set.range (algebraMap L A) →
      (y : Md.A1) ∈ Set.range (algebraMap Md.L1 Md.A1) := fun y h =>
    mem_range_algebraMap_of_model_image_mem hLD p l hH Md y ((Algebra.IsIntegral.isIntegral y).map (IntermediateField.val _)) h
  have hc := continuous_galoisRestrictionMulEquiv (jH Md) _ _ hjM hM hLD1
  have hfr := CompatibleAutomorphismTransport.frattiniSeries_map_of_homeomorphic_equiv (galoisRestrictionMulEquiv (jH Md) _ _ hjM hM hLD1) hc.1 hc.2 l j0
  have hcomap : (frattiniSeries₂ (towerGaloisGroup₂ Md.k1 Md.L1 Md.A1 l T) l j0).comap (rh (jH Md) _ _ hjM) =
      frattiniSeries₂ (towerGaloisGroup₂ K L A l T') l j0 := by
    rw [← hfr]
    exact Subgroup.comap_map_eq_self_of_injective (galoisRestrictionMulEquiv (jH Md) _ _ hjM hM hLD1).injective _
  have hcorr := fixedField_comap_rh_eq_adjoin_image (jH Md) _ _ hjM (frattiniSeries₂ (towerGaloisGroup₂ Md.k1 Md.L1 Md.A1 l T) l j0)
    (FrattiniSeriesMap.isClosed_frattiniSeries₂ l j0)
  rw [hcomap] at hcorr
  show (fun y : twT K L A l T' => (y : A)) ''
      (IntermediateField.fixedField (frattiniSeries₂ (towerGaloisGroup₂ K L A l T') l j0) : Set (twT K L A l T')) = _
  rw [hcorr]
  have h1 : ((fun y : twT K L A l T' => (y : A)) ''
      (IntermediateField.adjoin L (iota (jH Md) _ _ hjM ''
        (IntermediateField.fixedField (frattiniSeries₂ (towerGaloisGroup₂ Md.k1 Md.L1 Md.A1 l T) l j0) : Set _)) : Set _)) =
      ((IntermediateField.adjoin L (iota (jH Md) _ _ hjM ''
        (IntermediateField.fixedField (frattiniSeries₂ (towerGaloisGroup₂ Md.k1 Md.L1 Md.A1 l T) l j0) : Set _))).map
          (twT K L A l T').val : Set A) := by
    rw [IntermediateField.coe_map]; rfl
  rw [h1, IntermediateField.adjoin_map, Set.image_image, Set.image_image]
  rfl

end ConstantExtensionProof
end G
end PadicSections
