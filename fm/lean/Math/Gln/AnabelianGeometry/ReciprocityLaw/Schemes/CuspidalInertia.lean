import Gln.AnabelianGeometry.ReciprocityLaw.Schemes.Defs
import Gln.AnabelianGeometry.ReciprocityLaw.Schemes.Centres

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Schemes
open CategoryTheory AlgebraicGeometry Opposite IsLocalRing

namespace Cusps
variable {k : Type} [Field k] {C : Over (Spec (.of k))} {D : FieldCurve k} (G : GenericPoint C D)
  {x : C.left}

theorem exists_factor_of_isCusp {V} (h : IsCusp x V) :
    ∃ f, Spec.map f ≫ C.left.fromSpecResidueField x = G.η := by
  have := G.isDominant
  obtain ⟨f, hf⟩ := exists_factor_stalk G.η (x := x) <| specializes_iff_mem_closure.2 <|
    closure_mono (by rintro _ ⟨y, rfl⟩; exact congrArg G.η (Subsingleton.elim _ _))
      (G.η.denseRange x)
  obtain ⟨c, hc⟩ := Spec.map_surjective (C.left.fromSpecStalk x ≫ C.hom)
  have hη := G.comp_hom
  rw [← hf, Category.assoc, ← hc, ← Spec.map_comp, Spec.map_inj] at hη
  have h₁ := (hasCentre_specMap_comp (K := C.left.residueField x) _
    (C.left.fromSpecResidueField x ≫ C.hom) V).1 h.1
  have h₂ := mt (hasCentre_specMap_comp _ (C.left.fromSpecResidueField x) V).2 h.2
  rw [Scheme.fromSpecResidueField, Category.assoc, ← hc, ← Spec.map_comp] at h₁
  have : IsLocalHom f.hom := isLocalHom_of_ne_top D.trdeg.le c.hom f.hom
    (fun a => congr($(hη).hom a)) (v := V.comap (algebraMap (C.left.residueField x) _))
    (fun h => h₂ ((congrArg (HasCentre _) h).mpr (hasCentre_top _))) ((hasCentre_specMap _ _).1 h₁)
  exact ⟨C.left.descResidueField f, by
    rw [Scheme.fromSpecResidueField, ← Spec.map_comp_assoc, Scheme.residue_descResidueField, hf]⟩

variable (x) in
structure Identification where
  base : C.left.residueField x ≃+* D.F
  equiv : AlgebraicClosure (C.left.residueField x) ≃+* D.Ω
  equiv_algebraMap : ∀ a, equiv (algebraMap _ _ a) = algebraMap D.F D.Ω (base a)
  base_comp : Spec.map (CommRingCat.ofHom base.toRingHom) ≫ C.left.fromSpecResidueField x = G.η

theorem nonempty_identification (h : ∃ f, Spec.map f ≫ C.left.fromSpecResidueField x = G.η) :
    Nonempty (Identification G x) := by
  obtain ⟨f, hf⟩ := h
  have hp := G.isPreimmersion
  rw [← hf, IsPreimmersion.comp_iff, IsPreimmersion.SpecMap_iff] at hp
  let e : C.left.residueField x ≃+* D.F :=
    .ofBijective f.hom ⟨f.hom.injective, RingHom.surjectiveOnStalks_iff_of_isLocalHom.1 hp.2⟩
  have : IsAlgClosure D.F D.Ω := ⟨inferInstance, inferInstance⟩
  exact ⟨e, IsAlgClosure.equivOfEquiv _ _ e, IsAlgClosure.equivOfEquiv_algebraMap _ _ e, hf⟩

namespace Identification
variable {G} (E : Identification G x)

theorem equiv_comp : Spec.map (CommRingCat.ofHom E.equiv.toRingHom) ≫ pointOver x =
    Spec.map (CommRingCat.ofHom (algebraMap D.F D.Ω)) ≫ G.η := by
  rw [← E.base_comp, pointOver, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
  congr 2
  ext a
  exact E.equiv_algebraMap a

theorem isCusp_iff (V : ValuationSubring D.Ω) : IsCusp x (V.comap E.equiv.toRingHom) ↔
    V ∈ D.places ∧ V.comap (algebraMap D.F D.Ω) ∈ D.cusps := by
  change HasCentre _ _ ∧ ¬ HasCentre _ _ ↔ _
  rw [← hasCentre_specMap_comp, ← hasCentre_specMap_comp, ← Category.assoc, E.equiv_comp,
    Category.assoc, hasCentre_specMap_comp, hasCentre_specMap_comp, G.comp_hom, hasCentre_specMap]
  constructor
  · rintro ⟨hk, hn⟩
    have hv : V.comap (algebraMap D.F D.Ω) ≠ ⊤ := fun h => hn (h ▸ hasCentre_top _)
    exact ⟨⟨by rintro rfl; exact hv rfl, fun a ha => mem_of_isIntegral (v := V) hk ha.isIntegral⟩,
      by_contra fun h => hn ((G.notMem_cusps _ hv hk).1 h)⟩
  · rintro ⟨⟨hV, ha⟩, hc⟩
    have hk : ∀ c, algebraMap k D.Ω c ∈ V := fun c => ha _ (isAlgebraic_algebraMap c)
    have hv : V.comap (algebraMap D.F D.Ω) ≠ ⊤ := fun h => hV <| top_unique fun a _ =>
      mem_of_isIntegral (v := V) (fun b : D.F => h.ge (ValuationSubring.mem_top b))
        (Algebra.IsIntegral.isIntegral a)
    exact ⟨hk, fun h => (G.notMem_cusps _ hv hk).2 h hc⟩

def path : fibreOver x ≅ G.fibre :=
  Functor.isoWhiskerLeft _ <| coyoneda.mapIso <| Iso.op <|
    Over.isoMk (Scheme.Spec.mapIso E.equiv.toCommRingCatIso.op) E.equiv_comp

def conj (s : SectionsAndComplements.Gal (C.left.residueField x)) : D.Ω ≃ₐ[D.F] D.Ω :=
  .ofRingEquiv (f := E.equiv.symm.trans (s.toRingEquiv.trans E.equiv)) fun a => by
    obtain ⟨a, rfl⟩ := E.base.surjective a
    rw [← E.equiv_algebraMap]
    simp

theorem conj_apply (s) (a) : E.conj s (E.equiv a) = E.equiv (s a) :=
  congrArg (fun b => E.equiv (s b)) (E.equiv.symm_apply_apply a)

theorem conj_surjective : Function.Surjective E.conj := fun t =>
  ⟨.ofRingEquiv (f := E.equiv.trans (t.toRingEquiv.trans E.equiv.symm)) fun a =>
    E.equiv.symm_apply_eq.2 <| show t (E.equiv _) = _ by rw [E.equiv_algebraMap, t.commutes],
    AlgEquiv.ext <| E.equiv.surjective.forall.2 fun a =>
      (E.conj_apply _ a).trans (E.equiv.apply_symm_apply _)⟩

theorem conj_mem_inertia (V : ValuationSubring D.Ω) (s) : E.conj s ∈ D.inertia V ↔
    ∀ a ∈ V.comap E.equiv.toRingHom, (V.comap E.equiv.toRingHom).valuation (s a - a) < 1 := by
  refine E.equiv.surjective.forall.trans (forall_congr' fun a => imp_congr Iff.rfl ?_)
  rw [E.conj_apply, ← map_sub, ← ValuationSubring.mem_nonunits_iff,
    ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or,
    ValuationSubring.mem_nonunits_iff_or, map_eq_zero, ← map_inv₀]
  rfl

variable {ξ : SectionsAndComplements.GeomPoint C} (P : Comparison G ξ)

theorem acts_iff (s : SectionsAndComplements.Gal (C.left.residueField x)) (γ : SectionsAndComplements.EtaleFundamentalGroup ξ) :
    (∀ (Y : SectionsAndComplements.Cover C) (y y' : (fibreOver x).obj Y),
      CommaMorphism.left y' = SectionsAndComplements.spec s ≫ CommaMorphism.left y →
        γ.hom.app Y ((E.path ≪≫ P.path).hom.app Y y) = (E.path ≪≫ P.path).hom.app Y y') ↔
      P.φ (E.conj s) = γ := by
  have hE : Spec.map (CommRingCat.ofHom E.equiv.toRingHom) ≫ SectionsAndComplements.spec s =
      Spec.map (CommRingCat.ofHom (E.conj s : D.Ω →+* D.Ω)) ≫
        Spec.map (CommRingCat.ofHom E.equiv.toRingHom) := by
    rw [SectionsAndComplements.spec, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext a
    exact (E.conj_apply s a).symm
  have hs : SectionsAndComplements.spec s ≫ pointOver x = pointOver x := by
    rw [SectionsAndComplements.spec, pointOver, ← Spec.map_comp_assoc]
    congr 2
    ext a
    exact s.commutes a
  have key (Y : SectionsAndComplements.Cover C) (y y' : (fibreOver x).obj Y)
      (h : CommaMorphism.left y' = SectionsAndComplements.spec s ≫ CommaMorphism.left y) :=
    P.φ_apply (E.conj s) Y (E.path.hom.app Y y) (E.path.hom.app Y y')
      ((Spec.map (CommRingCat.ofHom E.equiv.toRingHom) ≫= h).trans (hE =≫ CommaMorphism.left y))
  refine ⟨fun h => ?_, by rintro rfl; exact key⟩
  refine Iso.ext ((cancel_epi (E.path ≪≫ P.path).hom).1 ?_)
  ext Y y
  let y' : (fibreOver x).obj Y :=
    Over.homMk (U := Over.mk (pointOver x)) (V := Over.mk (pointOver x)) (SectionsAndComplements.spec s) hs ≫ y
  exact (key Y y y' rfl).trans (h Y y y' rfl).symm

theorem image_inertia (V : ValuationSubring D.Ω) : P.φ '' D.inertia V =
    {γ | ∃ s : SectionsAndComplements.Gal (C.left.residueField x),
      (∀ a ∈ V.comap E.equiv.toRingHom, (V.comap E.equiv.toRingHom).valuation (s a - a) < 1) ∧
      ∀ (Y : SectionsAndComplements.Cover C) (y y' : (fibreOver x).obj Y),
        CommaMorphism.left y' = SectionsAndComplements.spec s ≫ CommaMorphism.left y →
          γ.hom.app Y ((E.path ≪≫ P.path).hom.app Y y) = (E.path ≪≫ P.path).hom.app Y y'} :=
  Set.ext fun γ => E.conj_surjective.exists.trans <| exists_congr fun s =>
    and_congr (E.conj_mem_inertia V s) (E.acts_iff P s γ).symm

include E in
theorem exists_path_eq (p : fibreOver x ≅ SectionsAndComplements.fibre ξ) :
    ∃ E' : Identification G x, E'.path ≪≫ P.path = p := by
  obtain ⟨t, ht⟩ := P.surjective ((E.path ≪≫ P.path).symm ≪≫ p)
  obtain rfl : (E.path ≪≫ P.path) ≪≫ P.φ t = p :=
    (congrArg _ ht).trans (Iso.self_symm_id_assoc _ _)
  let E' : Identification G x := ⟨E.base, E.equiv.trans t.toRingEquiv,
    fun a => (congrArg t (E.equiv_algebraMap a)).trans (t.commutes _), E.base_comp⟩
  refine ⟨E', ?_⟩
  ext Y y
  exact (P.φ_apply t Y (E.path.hom.app Y y) (E'.path.hom.app Y y)
    (Spec.map_comp_assoc (CommRingCat.ofHom E.equiv.toRingHom)
      (CommRingCat.ofHom (t : D.Ω →+* D.Ω)) (CommaMorphism.left y))).symm

end Identification
end Cusps

open Cusps in
theorem cuspidalInertiaEq : CuspidalInertiaEq := by
  intro k _ _ C D G ξ P _
  ext I
  constructor
  · rintro ⟨x, V, hV, p, rfl⟩
    obtain ⟨E₀⟩ := nonempty_identification G (exists_factor_of_isCusp G hV)
    obtain ⟨E, rfl⟩ := E₀.exists_path_eq P p
    obtain ⟨V, rfl⟩ : ∃ W : ValuationSubring D.Ω, W.comap E.equiv.toRingHom = V :=
      ⟨V.comap E.equiv.symm.toRingHom, by ext; simp⟩
    rw [E.isCusp_iff] at hV
    exact ⟨V, hV.1, hV.2, (E.image_inertia P V).symm⟩
  · rintro ⟨V, hV, hc, rfl⟩
    obtain ⟨E⟩ := nonempty_identification G
      ⟨_, Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField _ _ G.η⟩
    exact ⟨_, _, (E.isCusp_iff V).2 ⟨hV, hc⟩, E.path ≪≫ P.path, E.image_inertia P V⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Schemes
