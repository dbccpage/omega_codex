import Gln.AnabelianGeometry.ReciprocityLaw.Complements.Curves
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Places
import Gln.AnabelianGeometry.ReciprocityLaw.Schemes.Comparison

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Uniqueness
open CategoryTheory AlgebraicGeometry AnabelianReciprocityLaw.Schemes AnabelianReciprocityLaw.Schemes.Cusps AnabelianReciprocityLaw.Complements
open AnabelianReciprocityLaw (FieldCurve)
open SectionsAndComplements.SchemesToFields (sp sp_comp specMap_comp_assoc₂ specMap_injective₁₂)

variable {k : Type} [Field k] {D D' D'' : FieldCurve k}

variable (D D') in
structure FieldIso where
  base : D.F ≃ₐ[k] D'.F
  lift : D.Ω ≃+* D'.Ω
  lift_algebraMap : ∀ a, lift (algebraMap D.F D.Ω a) = algebraMap D'.F D'.Ω (base a)

namespace FieldIso
variable (α : FieldIso D D') (β : FieldIso D' D'')

def symm : FieldIso D' D :=
  ⟨α.base.symm, α.lift.symm, fun a => α.lift.symm_apply_eq.2 (by rw [α.lift_algebraMap, α.base.apply_symm_apply])⟩

def trans : FieldIso D D'' :=
  ⟨α.base.trans β.base, α.lift.trans β.lift, fun a => (congrArg β.lift (α.lift_algebraMap a)).trans (β.lift_algebraMap _)⟩

def twist (t : Gal(D'.Ω/D'.F)) : FieldIso D D' :=
  ⟨α.base, α.lift.trans t.toRingEquiv, fun a => (congrArg t (α.lift_algebraMap a)).trans (t.commutes _)⟩

def galois (s : Gal(D.Ω/D.F)) : Gal(D'.Ω/D'.F) :=
  .ofRingEquiv (f := α.lift.symm.trans (s.toRingEquiv.trans α.lift)) <| α.base.surjective.forall.2 fun a => by
    change α.lift (s (α.lift.symm _)) = _
    rw [← α.lift_algebraMap, α.lift.symm_apply_apply, s.commutes]

theorem galois_apply (s : Gal(D.Ω/D.F)) (x : D.Ω) : α.galois s (α.lift x) = α.lift (s x) :=
  congrArg (α.lift <| s ·) (α.lift.symm_apply_apply x)

theorem galois_symm (s : Gal(D'.Ω/D'.F)) : α.galois (α.symm.galois s) = s :=
  AlgEquiv.ext fun x => (α.lift.apply_symm_apply _).trans (congrArg s (α.lift.apply_symm_apply x))

theorem galois_surjective : Function.Surjective α.galois := fun s => ⟨_, α.galois_symm s⟩

theorem galois_trans (s : Gal(D.Ω/D.F)) : (α.trans β).galois s = β.galois (α.galois s) := AlgEquiv.ext fun _ => rfl

theorem galois_twist (t : Gal(D'.Ω/D'.F)) (s : Gal(D.Ω/D.F)) : (α.twist t).galois s = t * α.galois s * t⁻¹ :=
  AlgEquiv.ext fun _ => rfl

def toAlgEquiv : D.Ω ≃ₐ[k] D'.Ω := .ofRingEquiv (f := α.lift) fun c =>
  (α.lift_algebraMap (algebraMap k D.F c)).trans (congrArg (algebraMap D'.F D'.Ω) (α.base.commutes c))

theorem galois_mem_geometric {s : Gal(D.Ω/D.F)} (hs : s ∈ D.geometric) : α.galois s ∈ D'.geometric :=
  (D'.mem_geometric _).2 fun x hx =>
    (congrArg α.lift ((D.mem_geometric s).1 hs _ (hx.algHom α.symm.toAlgEquiv.toAlgHom))).trans (α.lift.apply_symm_apply x)

theorem comap_mem_places {V : ValuationSubring D'.Ω} (hV : V ∈ D'.places) : V.comap α.lift.toRingHom ∈ D.places :=
  ⟨fun h => hV.1 (top_unique (α.lift.surjective.forall.2 fun x _ => h.ge (ValuationSubring.mem_top x))),
    fun _ hx => hV.2 _ (hx.algHom α.toAlgEquiv.toAlgHom)⟩

theorem galois_mem_inertiaGroup (V : ValuationSubring D'.Ω) (s : Gal(D.Ω/D.F)) :
    α.galois s ∈ D'.inertiaGroup V ↔ s ∈ D.inertiaGroup (V.comap α.lift.toRingHom) :=
  α.lift.surjective.forall.trans <| forall_congr' fun x => imp_congr_right fun _ => by
    rw [AnabelianReciprocityLaw.Layers.Places.valuation_comap_lt_one_iff, galois_apply, ← map_sub]
    rfl

theorem exists_extension_matching_constants [CharZero k] (e : D.F ≃ₐ[k] D'.F) (ι : AlgebraicClosure k →ₐ[k] D.Ω)
    (ι' : AlgebraicClosure k →ₐ[k] D'.Ω) : ∃ α : FieldIso D D', α.base = e ∧ ∀ c, α.lift (ι c) = ι' c := by
  have (D : FieldCurve k) : IsAlgClosure D.F D.Ω := ⟨inferInstance, inferInstance⟩
  let α : FieldIso D D' := ⟨e, IsAlgClosure.equivOfEquiv _ _ e.toRingEquiv, IsAlgClosure.equivOfEquiv_algebraMap _ _ _⟩
  obtain ⟨σ, hσ⟩ := Join.exists_factor (K := k) (α.toAlgEquiv.toAlgHom.comp ι) ι'.toRingHom ι'.commutes
  obtain ⟨t, ht⟩ := D'.exists_lift (α.toAlgEquiv.toAlgHom.comp ι) (.ofBijective σ (Algebra.IsAlgebraic.algHom_bijective σ))
  exact ⟨α.twist t, rfl, fun c => (ht c).symm.trans (hσ c)⟩

end FieldIso

variable {C C' : Over (Spec (.of k))} (G : GenericPoint C D) (G' : GenericPoint C' D')

def OnFunctions (u : C ≅ C') (e : D.F ≃ₐ[k] D'.F) : Prop := sp (e : D.F →+* D'.F) ≫ G.η ≫ u.hom.left = G'.η

variable (hC : IsSmoothCurve C) (hC' : IsSmoothCurve C')

include hC' in
theorem exists_onFunctions (u : C ≅ C') : ∃ e, OnFunctions G G' u e := by
  obtain ⟨η, hη, _, _, _⟩ := G
  obtain ⟨η', hη', _, _, _⟩ := G'
  obtain ⟨_, -, -, _⟩ := hC'
  have := Curves.isIntegral C'.hom
  have : IsIso u.hom.left := ((Over.forget _).mapIso u).isIso_hom
  obtain ⟨a, ha⟩ := Compare.exists_functionField_equiv (η ≫ u.hom.left)
  obtain ⟨b, hb⟩ := Compare.exists_functionField_equiv η'
  have h : sp (a.symm.trans b).toRingHom ≫ η ≫ u.hom.left = η' := by
    rw [← ha, ← hb]
    exact (specMap_comp_assoc₂ _ _ _).trans (congrArg (sp · ≫ _) (RingHom.ext fun x => congrArg b (a.symm_apply_apply x)))
  have const : (a.symm.trans b).toRingHom.comp (algebraMap k D.F) = algebraMap k D'.F := specMap_injective₁₂ <| by
    rw [← sp_comp]
    exact .trans (by rw [← h, Category.assoc, Category.assoc, Over.w, hη]) hη'
  exact ⟨.ofRingEquiv (f := a.symm.trans b) (RingHom.congr_fun const), h⟩

include hC hC'

variable {G G'} in
theorem OnFunctions.unique {u v : C ≅ C'} {e : D.F ≃ₐ[k] D'.F} (hu : OnFunctions G G' u e) (hv : OnFunctions G G' v e) :
    u = v := by
  obtain ⟨_, -, -, _⟩ := hC
  obtain ⟨-, _, -, -⟩ := hC'
  have := Curves.isIntegral C.hom
  have := Curves.isSeparated C'.hom
  have := G.isDominant
  exact Iso.ext (Over.OverMorphism.ext (ext_of_isDominant G.η (SectionsAndComplements.SchemesToFields.specMap_cancel₂ _ (hu.trans hv.symm))))

theorem exists_iso {e : D.F ≃ₐ[k] D'.F} (h : MatchesCusps e) : ∃ u, OnFunctions G G' u e := by
  obtain ⟨η, hη, _, _, H⟩ := G
  obtain ⟨η', hη', _, _, H'⟩ := G'
  obtain ⟨_, _, -, _⟩ := hC
  obtain ⟨_, _, -, _⟩ := hC'
  have : IsIso (CommRingCat.ofHom (e : D.F →+* D'.F)) := e.toRingEquiv.toCommRingCatIso.isIso_hom
  let ζ := sp (e : D.F →+* D'.F) ≫ η
  have hζ : ζ ≫ C.hom = sp (algebraMap k D'.F) := by
    rw [Category.assoc, hη, sp_comp]
    exact congrArg sp (RingHom.ext e.commutes)
  have centres (v) : HasCentre ζ v ↔ HasCentre η' v := by
    obtain rfl | hv := eq_or_ne v ⊤
    · exact iff_of_true (hasCentre_top _) (hasCentre_top _)
    by_cases hk : ∀ c, algebraMap k D'.F c ∈ v
    · rw [hasCentre_specMap_comp]
      refine (H _ (fun ht => hv (top_unique ?_)) (by simpa using hk)).symm.trans ((h v hv hk).not.trans (H' v hv hk))
      exact e.surjective.forall.2 fun z _ => ht.ge (ValuationSubring.mem_top z)
    · exact iff_of_false (mt (Curves.algebraMap_mem hζ) hk) (mt (Curves.algebraMap_mem hη') hk)
  obtain ⟨_, _, _⟩ : Smooth C.hom ∧ IsIntegral C.left ∧ C.left.IsSeparated :=
    ⟨SmoothOfRelativeDimension.smooth 1 _, Curves.isIntegral C.hom, Curves.isSeparated C.hom⟩
  obtain ⟨_, _, _⟩ : Smooth C'.hom ∧ IsIntegral C'.left ∧ C'.left.IsSeparated :=
    ⟨SmoothOfRelativeDimension.smooth 1 _, Curves.isIntegral C'.hom, Curves.isSeparated C'.hom⟩
  obtain ⟨g, hg, hs⟩ := Curves.exists_extension C.hom ζ C'.hom η' (hη'.trans hζ.symm) fun v => (centres v).1
  obtain ⟨g', hg', -⟩ := Curves.exists_extension C'.hom η' C.hom ζ (hζ.trans hη'.symm) fun v => (centres v).2
  exact ⟨Over.isoMk ⟨g, g', ext_of_isDominant ζ (by rw [← Category.assoc, hg, hg', Category.comp_id]),
    ext_of_isDominant η' (by rw [← Category.assoc, hg', hg, Category.comp_id])⟩ hs, (Category.assoc _ _ _).symm.trans hg⟩

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Uniqueness
