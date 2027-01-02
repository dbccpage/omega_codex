namespace Paper022.FiniteArtifactCategory

universe u

-- Finite payload for an implemented artifact category.  This is a carrier
-- contract, not a proof of any external category-theoretic theorem.
structure FiniteArtifactCarrier where
  Obj : Type u
  Hom : Type u
  Artifact : Type u
  objects : List Obj
  morphisms : List Hom
  artifacts : List Artifact
  src : Hom -> Obj
  tgt : Hom -> Obj
  idOf : Obj -> Hom
  comp : Hom -> Hom -> Option Hom

def objectCount (C : FiniteArtifactCarrier) : Nat :=
  C.objects.length

def morphismCount (C : FiniteArtifactCarrier) : Nat :=
  C.morphisms.length

def artifactCount (C : FiniteArtifactCarrier) : Nat :=
  C.artifacts.length

theorem object_count_is_list_length (C : FiniteArtifactCarrier) :
    objectCount C = C.objects.length := by
  rfl

theorem morphism_count_is_list_length (C : FiniteArtifactCarrier) :
    morphismCount C = C.morphisms.length := by
  rfl

theorem artifact_count_is_list_length (C : FiniteArtifactCarrier) :
    artifactCount C = C.artifacts.length := by
  rfl

theorem finite_payload_has_object_count (C : FiniteArtifactCarrier) :
    Exists fun n => objectCount C = n := by
  exact Exists.intro (objectCount C) rfl

theorem finite_payload_has_morphism_count (C : FiniteArtifactCarrier) :
    Exists fun n => morphismCount C = n := by
  exact Exists.intro (morphismCount C) rfl

theorem finite_payload_has_artifact_count (C : FiniteArtifactCarrier) :
    Exists fun n => artifactCount C = n := by
  exact Exists.intro (artifactCount C) rfl

-- Optional certificate for production registries: the finite lists are not just
-- present, but are duplicate-free and closed under the declared operations.
structure RegistryCertificate (C : FiniteArtifactCarrier) where
  objects_nodup : C.objects.Nodup
  morphisms_nodup : C.morphisms.Nodup
  artifacts_nodup : C.artifacts.Nodup
  homs_have_listed_endpoints :
    (h : C.Hom) -> List.Mem h C.morphisms ->
      And (List.Mem (C.src h) C.objects) (List.Mem (C.tgt h) C.objects)
  ids_are_listed :
    (x : C.Obj) -> List.Mem x C.objects -> List.Mem (C.idOf x) C.morphisms
  comp_is_listed :
    (f g h : C.Hom) ->
      C.comp f g = some h ->
      List.Mem f C.morphisms ->
      List.Mem g C.morphisms ->
      List.Mem h C.morphisms

theorem certified_registry_has_no_duplicate_objects
    (C : FiniteArtifactCarrier)
    (cert : RegistryCertificate C) :
    C.objects.Nodup := by
  exact cert.objects_nodup

theorem certified_registry_has_no_duplicate_morphisms
    (C : FiniteArtifactCarrier)
    (cert : RegistryCertificate C) :
    C.morphisms.Nodup := by
  exact cert.morphisms_nodup

theorem certified_morphism_source_listed
    (C : FiniteArtifactCarrier)
    (cert : RegistryCertificate C)
    (h : C.Hom)
    (hm : List.Mem h C.morphisms) :
    List.Mem (C.src h) C.objects := by
  exact (cert.homs_have_listed_endpoints h hm).left

theorem certified_morphism_target_listed
    (C : FiniteArtifactCarrier)
    (cert : RegistryCertificate C)
    (h : C.Hom)
    (hm : List.Mem h C.morphisms) :
    List.Mem (C.tgt h) C.objects := by
  exact (cert.homs_have_listed_endpoints h hm).right

theorem certified_identity_listed
    (C : FiniteArtifactCarrier)
    (cert : RegistryCertificate C)
    (x : C.Obj)
    (hx : List.Mem x C.objects) :
    List.Mem (C.idOf x) C.morphisms := by
  exact cert.ids_are_listed x hx

theorem certified_composition_listed
    (C : FiniteArtifactCarrier)
    (cert : RegistryCertificate C)
    (f g h : C.Hom)
    (hcomp : C.comp f g = some h)
    (hf : List.Mem f C.morphisms)
    (hg : List.Mem g C.morphisms) :
    List.Mem h C.morphisms := by
  exact cert.comp_is_listed f g h hcomp hf hg

end Paper022.FiniteArtifactCategory
