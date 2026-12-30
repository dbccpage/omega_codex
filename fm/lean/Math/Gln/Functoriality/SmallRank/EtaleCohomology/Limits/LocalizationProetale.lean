import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
namespace EtaleCohomologyTheory
variable {R : Type} [CommRing R]

def SubmonoidDvdIndex (M : Submonoid R) : Type := M
namespace SubmonoidDvdIndex
variable {M : Submonoid R}
def v (a : SubmonoidDvdIndex M) : R := (show M from a).1
lemma mem (a : SubmonoidDvdIndex M) : a.v ∈ M := (show M from a).2
def mk (r : R) (h : r ∈ M) : SubmonoidDvdIndex M := show M from ⟨r, h⟩
@[simp] lemma mk_v (r : R) (h : r ∈ M) : (mk r h).v = r := rfl
instance : Preorder (SubmonoidDvdIndex M) where
  le a b := ∃ c ∈ M, a.v = b.v * c
  le_refl a := ⟨1, M.one_mem, (mul_one _).symm⟩
  le_trans a b d := fun ⟨c, hc, e⟩ ⟨c', hc', e'⟩ => ⟨c' * c, M.mul_mem hc' hc, by rw [e, e', mul_assoc]⟩
lemma le_def {a b : SubmonoidDvdIndex M} : a ≤ b ↔ ∃ c ∈ M, a.v = b.v * c := Iff.rfl
instance : IsCodirectedOrder (SubmonoidDvdIndex M) :=
  ⟨fun a b => ⟨mk (a.v * b.v) (M.mul_mem a.mem b.mem), le_def.2 ⟨b.v, b.mem, rfl⟩, le_def.2 ⟨a.v, a.mem, mul_comm _ _⟩⟩⟩
def one : SubmonoidDvdIndex M := mk 1 M.one_mem
instance instNonempty : Nonempty (SubmonoidDvdIndex M) := ⟨one⟩
lemma le_one (a : SubmonoidDvdIndex M) : a ≤ one := le_def.2 ⟨a.v, a.mem, (one_mul _).symm⟩
end SubmonoidDvdIndex

variable {M : Submonoid R}
abbrev AwayLocalization (a : SubmonoidDvdIndex M) := Localization.Away a.v
lemma isUnit_algebraMap_awayLocalization_of_le {a b : SubmonoidDvdIndex M} (h : a ≤ b) : IsUnit (algebraMap R (AwayLocalization a) b.v) := by
  obtain ⟨c, -, e⟩ := SubmonoidDvdIndex.le_def.1 h
  have : IsUnit (algebraMap R (AwayLocalization a) (b.v * c)) := by
    rw [← e]; exact IsLocalization.Away.algebraMap_isUnit a.v
  rw [map_mul] at this; exact isUnit_of_mul_isUnit_left this
def awayTransition {a b : SubmonoidDvdIndex M} (h : a ≤ b) : AwayLocalization b →+* AwayLocalization a := IsLocalization.Away.lift b.v (isUnit_algebraMap_awayLocalization_of_le h)
@[simp] lemma awayTransition_algebraMap {a b : SubmonoidDvdIndex M} (h : a ≤ b) (r : R) : awayTransition h (algebraMap R (AwayLocalization b) r) = algebraMap R (AwayLocalization a) r :=
  IsLocalization.Away.lift_eq _ _ _
lemma tr_comp4d {a b : SubmonoidDvdIndex M} (h : a ≤ b) : (awayTransition h).comp (algebraMap R (AwayLocalization b)) = algebraMap R (AwayLocalization a) :=
  IsLocalization.Away.lift_comp _ _
def awayToLocalization (a : SubmonoidDvdIndex M) : AwayLocalization a →+* Localization M :=
  IsLocalization.Away.lift a.v (IsLocalization.map_units (Localization M) ⟨a.v, a.mem⟩)
@[simp] lemma awayToLocalization_algebraMap (a : SubmonoidDvdIndex M) (r : R) : awayToLocalization a (algebraMap R (AwayLocalization a) r) = algebraMap R (Localization M) r :=
  IsLocalization.Away.lift_eq _ _ _
lemma awayToLocalization_comp_algebraMap (a : SubmonoidDvdIndex M) : (awayToLocalization a).comp (algebraMap R (AwayLocalization a)) = algebraMap R (Localization M) :=
  IsLocalization.Away.lift_comp _ _

variable (M) in
def AwayRingDiagram : SubmonoidDvdIndex M ⥤ CommRingCat.{0}ᵒᵖ where
  obj a := op (CommRingCat.of (AwayLocalization a))
  map h := (CommRingCat.ofHom (awayTransition (leOfHom h))).op
  map_id a := by
    apply Quiver.Hom.unop_inj
    apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (Submonoid.powers a.v)
    ext r; simp
  map_comp {a b d} f g := by
    apply Quiver.Hom.unop_inj
    apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (Submonoid.powers d.v)
    ext r; simp

lemma awayToLocalization_comp_awayTransition {a b : SubmonoidDvdIndex M} (h : a ≤ b) : (awayToLocalization a).comp (awayTransition h) = awayToLocalization b := by
  apply IsLocalization.ringHom_ext (Submonoid.powers b.v)
  ext r; simp

variable (M) in
def AwayRingCocone : Cocone (AwayRingDiagram M).leftOp where
  pt := CommRingCat.of (Localization M)
  ι := { app a := CommRingCat.ofHom (awayToLocalization a.unop)
         naturality a b h := by
           apply CommRingCat.hom_ext
           change (awayToLocalization b.unop).comp (awayTransition (leOfHom h.unop)) = awayToLocalization a.unop
           exact awayToLocalization_comp_awayTransition _ }

lemma awayCocone_algebraMap_eq (s : Cocone (AwayRingDiagram M).leftOp) {a b : SubmonoidDvdIndex M} (h : a ≤ b) (r : R) :
    (s.ι.app (op b)).hom (algebraMap R (AwayLocalization b) r) = (s.ι.app (op a)).hom (algebraMap R (AwayLocalization a) r) := by
  have := congrArg (fun f => f.hom (algebraMap R (AwayLocalization b) r)) (s.w (homOfLE h).op)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at this
  have e : ((AwayRingDiagram M).leftOp.map (homOfLE h).op).hom (algebraMap R (AwayLocalization b) r) = algebraMap R (AwayLocalization a) r := awayTransition_algebraMap h r
  rw [e] at this
  exact this.symm

def AwayCoconeBaseHom (s : Cocone (AwayRingDiagram M).leftOp) : R →+* s.pt := (s.ι.app (op SubmonoidDvdIndex.one)).hom.comp (algebraMap R (AwayLocalization SubmonoidDvdIndex.one))

lemma isUnit_awayCoconeBaseHom (s : Cocone (AwayRingDiagram M).leftOp) (y : M) : IsUnit (AwayCoconeBaseHom s y) := by
  let m : SubmonoidDvdIndex M := SubmonoidDvdIndex.mk y.1 y.2
  have : AwayCoconeBaseHom s y = (s.ι.app (op m)).hom (algebraMap R (AwayLocalization m) m.v) := awayCocone_algebraMap_eq s (SubmonoidDvdIndex.le_one m) y.1
  rw [this]
  exact IsUnit.map (s.ι.app (op m)).hom (IsLocalization.Away.algebraMap_isUnit (S := AwayLocalization m) m.v)

lemma awayCocone_lift_fac (s : Cocone (AwayRingDiagram M).leftOp) (a : SubmonoidDvdIndex M) :
    (IsLocalization.lift (M := M) (S := Localization M) (isUnit_awayCoconeBaseHom s)).comp (awayToLocalization a) = (s.ι.app (op a)).hom := by
  apply IsLocalization.ringHom_ext (Submonoid.powers a.v) (S := AwayLocalization a)
  ext r
  simp only [RingHom.comp_apply, awayToLocalization_algebraMap, IsLocalization.lift_eq, AwayCoconeBaseHom]
  exact awayCocone_algebraMap_eq s (SubmonoidDvdIndex.le_one a) r

variable (M) in
def LκIsColimit4d : IsColimit (AwayRingCocone M) where
  desc s := CommRingCat.ofHom (IsLocalization.lift (M := M) (S := Localization M) (isUnit_awayCoconeBaseHom s))
  fac s a := CommRingCat.hom_ext (awayCocone_lift_fac s a.unop)
  uniq s m hm := by
    apply CommRingCat.hom_ext
    show m.hom = IsLocalization.lift (M := M) (S := Localization M) (isUnit_awayCoconeBaseHom s)
    apply IsLocalization.ringHom_ext M (S := Localization M)
    ext r
    have := congrArg (fun f => f.hom (algebraMap R (AwayLocalization SubmonoidDvdIndex.one) r)) (hm (op SubmonoidDvdIndex.one))
    change m.hom (awayToLocalization SubmonoidDvdIndex.one (algebraMap R (AwayLocalization SubmonoidDvdIndex.one) r)) = _ at this
    rw [awayToLocalization_algebraMap] at this
    simp only [RingHom.comp_apply, IsLocalization.lift_eq]
    exact this

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
namespace EtaleCohomologyTheory
variable {R : Type} [CommRing R]

abbrev AwaySpecDiagram (M : Submonoid R) : SubmonoidDvdIndex M ⥤ SmallScheme₂ := AwayRingDiagram M ⋙ Scheme.Spec

def AwaySpecStructureMap (M : Submonoid R) : AwaySpecDiagram M ⟶ (Functor.const (SubmonoidDvdIndex M)).obj (Sp R) where
  app a := specMapOfRingHom₂ (algebraMap R (AwayLocalization a))
  naturality a b h := by
    change Spec.map (CommRingCat.ofHom (awayTransition (leOfHom h))) ≫ Spec.map (CommRingCat.ofHom (algebraMap R (AwayLocalization b))) =
      Spec.map (CommRingCat.ofHom (algebraMap R (AwayLocalization a))) ≫ 𝟙 (Sp R)
    rw [Category.comp_id, ← Spec.map_comp, ← CommRingCat.ofHom_comp, tr_comp4d]

abbrev AwaySpecCone (M : Submonoid R) : Cone (AwaySpecDiagram M) := Scheme.Spec.mapCone (coneOfCoconeLeftOp (AwayRingCocone M))

lemma awaySpecCone_comp_structureMap (M : Submonoid R) (j : SubmonoidDvdIndex M) : (AwaySpecCone M).π.app j ≫ (AwaySpecStructureMap M).app j = specMapOfRingHom₂ (algebraMap R (Localization M)) := by
  change Spec.map (CommRingCat.ofHom (awayToLocalization j)) ≫ Spec.map (CommRingCat.ofHom (algebraMap R (AwayLocalization j))) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, awayToLocalization_comp_algebraMap]

def AwaySpecConeIsLimit (M : Submonoid R) : IsLimit (AwaySpecCone M) :=
  haveI : PreservesLimits Scheme.Spec := ΓSpec.adjunction.rightAdjoint_preservesLimits
  isLimitOfPreserves Scheme.Spec (isLimitConeOfCoconeLeftOp _ (LκIsColimit4d M))

theorem isProEt_localization {R : Type} [CommRing R] (M : Submonoid R) :
    IsProEt (specMapOfRingHom₂ (algebraMap R (Localization M))) :=
  ⟨SubmonoidDvdIndex M, inferInstance, inferInstance, Over.lift (AwaySpecDiagram M) (AwaySpecStructureMap M),
    (Over.liftCone (AwaySpecDiagram M) (AwaySpecStructureMap M) (AwaySpecCone M) (specMapOfRingHom₂ (algebraMap R (Localization M))) (awaySpecCone_comp_structureMap M)).π,
    ⟨Over.isLimitLiftCone _ _ _ _ (awaySpecCone_comp_structureMap M) (AwaySpecConeIsLimit M)⟩, fun a => by
      change Etale (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away a.v)))) ∧
        IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away a.v))))
      exact ⟨inferInstance, inferInstance⟩⟩

end EtaleCohomologyTheory
end
end
