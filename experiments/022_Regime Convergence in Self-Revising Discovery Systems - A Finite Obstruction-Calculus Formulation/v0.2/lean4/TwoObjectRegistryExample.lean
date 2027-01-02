import Paper022.FiniteCategoryLaws

namespace Paper022.TwoObjectRegistryExample

open Paper022.FiniteArtifactCategory
open Paper022.FiniteCategoryLaws

inductive TwoObj
| source
| target
deriving DecidableEq

inductive TwoHom
| idSource
| idTarget
| arrow
deriving DecidableEq

inductive TwoArtifact
| sourcePacket
| targetPacket
deriving DecidableEq

def twoSrc : TwoHom -> TwoObj
| TwoHom.idSource => TwoObj.source
| TwoHom.idTarget => TwoObj.target
| TwoHom.arrow => TwoObj.source

def twoTgt : TwoHom -> TwoObj
| TwoHom.idSource => TwoObj.source
| TwoHom.idTarget => TwoObj.target
| TwoHom.arrow => TwoObj.target

def twoId : TwoObj -> TwoHom
| TwoObj.source => TwoHom.idSource
| TwoObj.target => TwoHom.idTarget

def twoComp : TwoHom -> TwoHom -> Option TwoHom
| TwoHom.idSource, TwoHom.idSource => some TwoHom.idSource
| TwoHom.idSource, TwoHom.arrow => some TwoHom.arrow
| TwoHom.arrow, TwoHom.idTarget => some TwoHom.arrow
| TwoHom.idTarget, TwoHom.idTarget => some TwoHom.idTarget
| _, _ => none

def twoObjectCarrier : FiniteArtifactCarrier :=
  { Obj := TwoObj
    Hom := TwoHom
    Artifact := TwoArtifact
    objects := [TwoObj.source, TwoObj.target]
    morphisms := [TwoHom.idSource, TwoHom.idTarget, TwoHom.arrow]
    artifacts := [TwoArtifact.sourcePacket, TwoArtifact.targetPacket]
    src := twoSrc
    tgt := twoTgt
    idOf := twoId
    comp := twoComp }

theorem source_object_listed :
    List.Mem TwoObj.source twoObjectCarrier.objects := by
  change List.Mem TwoObj.source [TwoObj.source, TwoObj.target]
  exact List.Mem.head [TwoObj.target]

theorem target_object_listed :
    List.Mem TwoObj.target twoObjectCarrier.objects := by
  change List.Mem TwoObj.target [TwoObj.source, TwoObj.target]
  exact List.Mem.tail TwoObj.source (List.Mem.head [])

theorem id_source_morphism_listed :
    List.Mem TwoHom.idSource twoObjectCarrier.morphisms := by
  change List.Mem TwoHom.idSource
    [TwoHom.idSource, TwoHom.idTarget, TwoHom.arrow]
  exact List.Mem.head [TwoHom.idTarget, TwoHom.arrow]

theorem id_target_morphism_listed :
    List.Mem TwoHom.idTarget twoObjectCarrier.morphisms := by
  change List.Mem TwoHom.idTarget
    [TwoHom.idSource, TwoHom.idTarget, TwoHom.arrow]
  exact List.Mem.tail TwoHom.idSource (List.Mem.head [TwoHom.arrow])

theorem arrow_morphism_listed :
    List.Mem TwoHom.arrow twoObjectCarrier.morphisms := by
  change List.Mem TwoHom.arrow
    [TwoHom.idSource, TwoHom.idTarget, TwoHom.arrow]
  exact List.Mem.tail TwoHom.idSource
    (List.Mem.tail TwoHom.idTarget (List.Mem.head []))

def twoObjectRegistryCertificate :
    RegistryCertificate twoObjectCarrier :=
  { objects_nodup := by
      simp [twoObjectCarrier]
    morphisms_nodup := by
      simp [twoObjectCarrier]
    artifacts_nodup := by
      simp [twoObjectCarrier]
    homs_have_listed_endpoints := by
      intro h hm
      cases h
      case idSource =>
        exact And.intro source_object_listed source_object_listed
      case idTarget =>
        exact And.intro target_object_listed target_object_listed
      case arrow =>
        exact And.intro source_object_listed target_object_listed
    ids_are_listed := by
      intro x hx
      cases x
      case source =>
        exact id_source_morphism_listed
      case target =>
        exact id_target_morphism_listed
    comp_is_listed := by
      intro f g h hcomp hf hg
      cases f <;> cases g <;> cases h <;>
        simp [twoObjectCarrier, twoComp] at hcomp
      all_goals first
        | exact id_source_morphism_listed
        | exact id_target_morphism_listed
        | exact arrow_morphism_listed }

def twoObjectCategoryLawCertificate :
    CategoryLawCertificate twoObjectCarrier :=
  { id_src := by
      intro x
      cases x <;> rfl
    id_tgt := by
      intro x
      cases x <;> rfl
    comp_src := by
      intro f g h hcomp
      cases f <;> cases g <;> cases h <;>
        simp [twoObjectCarrier, twoComp] at hcomp <;>
        simp [twoObjectCarrier, twoSrc]
    comp_tgt := by
      intro f g h hcomp
      cases f <;> cases g <;> cases h <;>
        simp [twoObjectCarrier, twoComp] at hcomp <;>
        simp [twoObjectCarrier, twoTgt]
    comp_requires_match := by
      intro f g h hcomp
      cases f <;> cases g <;> cases h <;>
        simp [twoObjectCarrier, twoComp] at hcomp <;>
        simp [twoObjectCarrier, twoSrc, twoTgt]
    left_id := by
      intro f
      cases f <;> rfl
    right_id := by
      intro f
      cases f <;> rfl
    assoc := by
      intro f g h fg gh hfg hgh
      cases f <;> cases g <;> cases h <;> cases fg <;> cases gh <;>
        simp [twoObjectCarrier, twoComp] at hfg hgh <;>
        simp [twoObjectCarrier, twoComp] }

theorem two_object_registry_has_two_objects :
    objectCount twoObjectCarrier = 2 := by
  rfl

theorem two_object_registry_has_three_morphisms :
    morphismCount twoObjectCarrier = 3 := by
  rfl

theorem two_object_registry_has_two_artifacts :
    artifactCount twoObjectCarrier = 2 := by
  rfl

theorem two_object_arrow_source_listed :
    List.Mem (twoObjectCarrier.src TwoHom.arrow)
      twoObjectCarrier.objects := by
  exact certified_morphism_source_listed
    twoObjectCarrier
    twoObjectRegistryCertificate
    TwoHom.arrow
    arrow_morphism_listed

theorem two_object_arrow_target_listed :
    List.Mem (twoObjectCarrier.tgt TwoHom.arrow)
      twoObjectCarrier.objects := by
  exact certified_morphism_target_listed
    twoObjectCarrier
    twoObjectRegistryCertificate
    TwoHom.arrow
    arrow_morphism_listed

theorem two_object_arrow_left_identity :
    twoObjectCarrier.comp
        (twoObjectCarrier.idOf (twoObjectCarrier.src TwoHom.arrow))
        TwoHom.arrow =
      some TwoHom.arrow := by
  exact certified_left_identity
    twoObjectCarrier
    twoObjectCategoryLawCertificate
    TwoHom.arrow

theorem two_object_arrow_right_identity :
    twoObjectCarrier.comp
        TwoHom.arrow
        (twoObjectCarrier.idOf (twoObjectCarrier.tgt TwoHom.arrow)) =
      some TwoHom.arrow := by
  exact certified_right_identity
    twoObjectCarrier
    twoObjectCategoryLawCertificate
    TwoHom.arrow

theorem two_object_arrow_composition_listed :
    List.Mem TwoHom.arrow twoObjectCarrier.morphisms := by
  exact certified_composition_listed
    twoObjectCarrier
    twoObjectRegistryCertificate
    TwoHom.idSource
    TwoHom.arrow
    TwoHom.arrow
    rfl
    id_source_morphism_listed
    arrow_morphism_listed

theorem two_object_associativity_on_arrow :
    twoObjectCarrier.comp TwoHom.arrow TwoHom.idTarget =
      twoObjectCarrier.comp TwoHom.idSource TwoHom.arrow := by
  exact certified_associativity
    twoObjectCarrier
    twoObjectCategoryLawCertificate
    TwoHom.idSource
    TwoHom.arrow
    TwoHom.idTarget
    TwoHom.arrow
    TwoHom.arrow
    rfl
    rfl

end Paper022.TwoObjectRegistryExample
