import Paper022.FiniteCategoryLaws

namespace Paper022.ConcreteRegistryExample

open Paper022.FiniteArtifactCategory
open Paper022.FiniteCategoryLaws

inductive TinyObj
| root
deriving DecidableEq

inductive TinyHom
| idRoot
deriving DecidableEq

inductive TinyArtifact
| packet
deriving DecidableEq

def tinyCarrier : FiniteArtifactCarrier :=
  { Obj := TinyObj
    Hom := TinyHom
    Artifact := TinyArtifact
    objects := [TinyObj.root]
    morphisms := [TinyHom.idRoot]
    artifacts := [TinyArtifact.packet]
    src := fun _ => TinyObj.root
    tgt := fun _ => TinyObj.root
    idOf := fun _ => TinyHom.idRoot
    comp := fun _ _ => some TinyHom.idRoot }

def tinyRegistryCertificate : RegistryCertificate tinyCarrier :=
  { objects_nodup := by
      simp [tinyCarrier]
    morphisms_nodup := by
      simp [tinyCarrier]
    artifacts_nodup := by
      simp [tinyCarrier]
    homs_have_listed_endpoints := by
      intro h hm
      cases h
      exact And.intro (List.Mem.head []) (List.Mem.head [])
    ids_are_listed := by
      intro x hx
      cases x
      exact List.Mem.head []
    comp_is_listed := by
      intro f g h hcomp hf hg
      cases f
      cases g
      cases h
      exact List.Mem.head [] }

def tinyCategoryLawCertificate : CategoryLawCertificate tinyCarrier :=
  { id_src := by
      intro x
      cases x
      rfl
    id_tgt := by
      intro x
      cases x
      rfl
    comp_src := by
      intro f g h hcomp
      cases f
      cases g
      cases h
      rfl
    comp_tgt := by
      intro f g h hcomp
      cases f
      cases g
      cases h
      rfl
    comp_requires_match := by
      intro f g h hcomp
      cases f
      cases g
      cases h
      rfl
    left_id := by
      intro f
      cases f
      rfl
    right_id := by
      intro f
      cases f
      rfl
    assoc := by
      intro f g h fg gh hfg hgh
      cases f
      cases g
      cases h
      cases fg
      cases gh
      rfl }

theorem tiny_registry_has_one_object :
    objectCount tinyCarrier = 1 := by
  rfl

theorem tiny_registry_has_one_morphism :
    morphismCount tinyCarrier = 1 := by
  rfl

theorem tiny_registry_has_one_artifact :
    artifactCount tinyCarrier = 1 := by
  rfl

theorem tiny_registry_composition_is_listed :
    List.Mem TinyHom.idRoot tinyCarrier.morphisms := by
  exact certified_composition_listed tinyCarrier tinyRegistryCertificate
    TinyHom.idRoot TinyHom.idRoot TinyHom.idRoot rfl
    (List.Mem.head []) (List.Mem.head [])

theorem tiny_registry_left_identity :
    tinyCarrier.comp
        (tinyCarrier.idOf (tinyCarrier.src TinyHom.idRoot))
        TinyHom.idRoot =
      some TinyHom.idRoot := by
  exact certified_left_identity tinyCarrier tinyCategoryLawCertificate
    TinyHom.idRoot

theorem tiny_registry_right_identity :
    tinyCarrier.comp
        TinyHom.idRoot
        (tinyCarrier.idOf (tinyCarrier.tgt TinyHom.idRoot)) =
      some TinyHom.idRoot := by
  exact certified_right_identity tinyCarrier tinyCategoryLawCertificate
    TinyHom.idRoot

theorem tiny_registry_associative :
    tinyCarrier.comp TinyHom.idRoot TinyHom.idRoot =
      tinyCarrier.comp TinyHom.idRoot TinyHom.idRoot := by
  exact certified_associativity tinyCarrier tinyCategoryLawCertificate
    TinyHom.idRoot TinyHom.idRoot TinyHom.idRoot
    TinyHom.idRoot TinyHom.idRoot rfl rfl

end Paper022.ConcreteRegistryExample
