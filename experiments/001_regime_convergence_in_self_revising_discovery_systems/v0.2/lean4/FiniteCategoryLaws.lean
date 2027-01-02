import Paper022.FiniteArtifactCategory

namespace Paper022.FiniteCategoryLaws

open Paper022.FiniteArtifactCategory

universe u

-- Law certificate for treating a finite artifact carrier as a concrete category.
-- Composition is read left-to-right: comp f g is g after f.
structure CategoryLawCertificate (C : FiniteArtifactCarrier.{u}) where
  id_src : (x : C.Obj) -> C.src (C.idOf x) = x
  id_tgt : (x : C.Obj) -> C.tgt (C.idOf x) = x
  comp_src :
    (f g h : C.Hom) -> C.comp f g = some h -> C.src h = C.src f
  comp_tgt :
    (f g h : C.Hom) -> C.comp f g = some h -> C.tgt h = C.tgt g
  comp_requires_match :
    (f g h : C.Hom) -> C.comp f g = some h -> C.tgt f = C.src g
  left_id :
    (f : C.Hom) -> C.comp (C.idOf (C.src f)) f = some f
  right_id :
    (f : C.Hom) -> C.comp f (C.idOf (C.tgt f)) = some f
  assoc :
    (f g h fg gh : C.Hom) ->
      C.comp f g = some fg ->
      C.comp g h = some gh ->
      C.comp fg h = C.comp f gh

theorem certified_identity_source
    (C : FiniteArtifactCarrier)
    (laws : CategoryLawCertificate C)
    (x : C.Obj) :
    C.src (C.idOf x) = x := by
  exact laws.id_src x

theorem certified_identity_target
    (C : FiniteArtifactCarrier)
    (laws : CategoryLawCertificate C)
    (x : C.Obj) :
    C.tgt (C.idOf x) = x := by
  exact laws.id_tgt x

theorem certified_composition_source
    (C : FiniteArtifactCarrier)
    (laws : CategoryLawCertificate C)
    (f g h : C.Hom)
    (hcomp : C.comp f g = some h) :
    C.src h = C.src f := by
  exact laws.comp_src f g h hcomp

theorem certified_composition_target
    (C : FiniteArtifactCarrier)
    (laws : CategoryLawCertificate C)
    (f g h : C.Hom)
    (hcomp : C.comp f g = some h) :
    C.tgt h = C.tgt g := by
  exact laws.comp_tgt f g h hcomp

theorem certified_composition_requires_match
    (C : FiniteArtifactCarrier)
    (laws : CategoryLawCertificate C)
    (f g h : C.Hom)
    (hcomp : C.comp f g = some h) :
    C.tgt f = C.src g := by
  exact laws.comp_requires_match f g h hcomp

theorem certified_left_identity
    (C : FiniteArtifactCarrier)
    (laws : CategoryLawCertificate C)
    (f : C.Hom) :
    C.comp (C.idOf (C.src f)) f = some f := by
  exact laws.left_id f

theorem certified_right_identity
    (C : FiniteArtifactCarrier)
    (laws : CategoryLawCertificate C)
    (f : C.Hom) :
    C.comp f (C.idOf (C.tgt f)) = some f := by
  exact laws.right_id f

theorem certified_associativity
    (C : FiniteArtifactCarrier)
    (laws : CategoryLawCertificate C)
    (f g h fg gh : C.Hom)
    (hfg : C.comp f g = some fg)
    (hgh : C.comp g h = some gh) :
    C.comp fg h = C.comp f gh := by
  exact laws.assoc f g h fg gh hfg hgh

end Paper022.FiniteCategoryLaws
