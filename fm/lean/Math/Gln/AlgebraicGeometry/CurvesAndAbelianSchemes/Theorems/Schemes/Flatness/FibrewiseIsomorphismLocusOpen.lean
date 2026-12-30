import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Flatness.FlatCokernelTensorInjective
section
namespace FermatProofs.S_AlgebraicGeometry_isIso_fiberToSpecResidueField_and_exists_isFinite_morphismRestrict_of_isIso_pullbackMap_fromSpecResidueField

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace FibreIsoResidueField

theorem isIso_fiberToSpecResidueField {X Y Z : Scheme.{0}} (p : Z ⟶ Y) (q : X ⟶ Y) (h : Z ⟶ X) (w : h ≫ q = p)
    (x : X)
    (hy : IsIso (pullback.map p (Y.fromSpecResidueField (q.base x)) q (Y.fromSpecResidueField (q.base x)) h (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp]))) :
    IsIso (h.fiberToSpecResidueField x) := by
  set κy := Y.fromSpecResidueField (q.base x) with hκy
  set m := pullback.map p κy q κy h (𝟙 _) (𝟙 _) (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp])
    with hm
  haveI : IsIso m := hy
  have hm₁ : m ≫ pullback.fst q κy = pullback.fst p κy ≫ h := pullback.lift_fst _ _ _
  have hm₂ : m ≫ pullback.snd q κy = pullback.snd p κy := by
    rw [hm, pullback.lift_snd, Category.comp_id]

  have big : IsPullback (pullback.fst p κy) (m ≫ pullback.snd q κy) (h ≫ q) κy := by
    rw [hm₂, w]; exact IsPullback.of_hasPullback p κy
  have hT : IsPullback (pullback.fst p κy) m h (pullback.fst q κy) :=
    big.of_bot hm₁.symm (IsPullback.of_hasPullback q κy)

  let a : Spec (X.residueField x) ⟶ pullback q κy :=
    pullback.lift (X.fromSpecResidueField x) (Spec.map (q.residueFieldMap x))
      (q.SpecMap_residueFieldMap_fromSpecResidueField x).symm
  have ha : a ≫ pullback.fst q κy = X.fromSpecResidueField x := pullback.lift_fst _ _ _
  have hQ : IsPullback (pullback.fst m a) (pullback.snd m a) m a := IsPullback.of_hasPullback m a
  have big₂ : IsPullback (pullback.fst m a ≫ pullback.fst p κy) (pullback.snd m a) h (X.fromSpecResidueField x) := by
    rw [← ha]; exact hQ.paste_horiz hT
  obtain ⟨e, he⟩ : ∃ e : pullback m a ≅ pullback h (X.fromSpecResidueField x),
      e.hom ≫ pullback.snd h (X.fromSpecResidueField x) = pullback.snd m a :=
    ⟨big₂.isoPullback, big₂.isoPullback_hom_snd⟩
  have hsnd : pullback.snd h (X.fromSpecResidueField x) = e.inv ≫ pullback.snd m a := by
    rw [← he, Iso.inv_hom_id_assoc]
  show IsIso (pullback.snd h (X.fromSpecResidueField x))
  rw [hsnd]; infer_instance

end FibreIsoResidueField

open FibreIsoResidueField in
theorem solution
    {X Y Z : Scheme.{0}} (p : Z ⟶ Y) (q : X ⟶ Y) (h : Z ⟶ X) (w : h ≫ q = p)
    [IsProper p] [Flat p] [LocallyOfFinitePresentation p]
    [IsProper q] [Flat q] [LocallyOfFinitePresentation q]
    (y : Y) (hy : IsIso (pullback.map p (Y.fromSpecResidueField y) q (Y.fromSpecResidueField y) h (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp]))) :
    (∀ x : X, q.base x = y → IsIso (h.fiberToSpecResidueField x)) ∧
      ∃ V : Y.Opens, y ∈ V ∧ IsFinite (h ∣_ (q ⁻¹ᵁ V)) := by

  have exists_place_above₆ : ∀ x : X, q.base x = y → IsIso (h.fiberToSpecResidueField x) := by
    intro x hx
    subst hx
    exact isIso_fiberToSpecResidueField p q h w x hy
  refine ⟨exists_place_above₆, ?_⟩

  haveI : IsProper (h ≫ q) := by rw [w]; infer_instance
  haveI : IsProper h := IsProper.of_comp h q
  have hqf : ∀ z : Z, p.base z = y → h.QuasiFiniteAt z := by
    intro z hz
    have hqz : q.base (h.base z) = y := by
      rw [← hz, ← w, Scheme.Hom.comp_base]; rfl
    haveI := exists_place_above₆ (h.base z) hqz
    have : Finite (h.fiber (h.base z)) :=
      Finite.of_equiv _ (Scheme.homeoOfIso (asIso (h.fiberToSpecResidueField (h.base z)))).symm.toEquiv
    exact Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr (isOpen_discrete _)
  let V : Y.Opens := ⟨(p.base '' (h.quasiFiniteLocus : Set Z)ᶜ)ᶜ,
    (p.isClosedMap _ h.quasiFiniteLocus.isOpen.isClosed_compl).isOpen_compl⟩
  refine ⟨V, ?_, ?_⟩
  · rintro ⟨z, hz, hzy⟩
    exact hz (hqf z hzy)
  · suffices LocallyQuasiFinite (h ∣_ (q ⁻¹ᵁ V)) from .of_isProper_of_locallyQuasiFinite _
    rw [← Scheme.Hom.quasiFiniteLocus_eq_top_iff]
    rw [eq_top_iff]
    rintro z -
    rw [Scheme.Hom.mem_quasiFiniteLocus]
    have hz : h.QuasiFiniteAt ((h ⁻¹ᵁ (q ⁻¹ᵁ V)).ι.base z) := by
      by_contra H
      apply z.2
      refine ⟨z.1, H, ?_⟩
      rw [← w, Scheme.Hom.comp_base]; rfl
    rw [← Scheme.Hom.quasiFiniteAt_comp_iff_of_isOpenImmersion, ← morphismRestrict_ι,
      Scheme.Hom.quasiFiniteAt_comp_iff] at hz
    exact hz
end S_AlgebraicGeometry_isIso_fiberToSpecResidueField_and_exists_isFinite_morphismRestrict_of_isIso_pullbackMap_fromSpecResidueField
end FermatProofs
end
section

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.isIso_fiberToSpecResidueField_and_exists_isFinite_morphismRestrict_of_isIso_pullbackMap_fromSpecResidueField
    {X Y Z : Scheme.{0}} (p : Z ⟶ Y) (q : X ⟶ Y) (h : Z ⟶ X) (w : h ≫ q = p)
    [IsProper p] [Flat p] [LocallyOfFinitePresentation p]
    [IsProper q] [Flat q] [LocallyOfFinitePresentation q]
    (y : Y) (hy : IsIso (pullback.map p (Y.fromSpecResidueField y) q (Y.fromSpecResidueField y) h (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp]))) :
    (∀ x : X, q.base x = y → IsIso (h.fiberToSpecResidueField x)) ∧
      ∃ V : Y.Opens, y ∈ V ∧ IsFinite (h ∣_ (q ⁻¹ᵁ V)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_isIso_fiberToSpecResidueField_and_exists_isFinite_morphismRestrict_of_isIso_pullbackMap_fromSpecResidueField.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_exists_mem_and_isClosedImmersion_pullbackMap_opens_of_isFinite_morphismRestrict_of_isIso_fiberToSpecResidueField

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

namespace FibreIsoClosedImmersion

universe u

theorem exists_smul_mem_range_of_surjective_fiber {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [Module.Finite A B] (𝔭 : PrimeSpectrum A)
    (hs : Function.Surjective (algebraMap 𝔭.asIdeal.ResidueField (𝔭.asIdeal.Fiber B))) :
    ∃ s : A, s ∉ 𝔭.asIdeal ∧ ∀ b : B, ∃ a : A, s • b = algebraMap A B a := by
  classical
  let N : Submodule A B := LinearMap.range (Algebra.linearMap A B)
  have h1 : (1 : B) ∈ N := ⟨1, by simp⟩

  have hT : Function.Surjective (LinearMap.lTensor 𝔭.asIdeal.ResidueField N.mkQ) :=
    LinearMap.lTensor_surjective _ (Submodule.mkQ_surjective N)
  have hzero : ∀ z : 𝔭.asIdeal.ResidueField ⊗[A] (B ⧸ N), z = 0 := by
    intro z
    obtain ⟨w, rfl⟩ := hT z
    obtain ⟨c, rfl⟩ := hs w
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      LinearMap.lTensor_tmul, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).mpr h1, tmul_zero]
  have hsub : Subsingleton (𝔭.asIdeal.ResidueField ⊗[A] (B ⧸ N)) :=
    ⟨fun a b => by rw [hzero a, hzero b]⟩
  have h𝔭 : 𝔭 ∉ Module.support A (B ⧸ N) := by
    rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct, not_nontrivial_iff_subsingleton]
    exact hsub
  rw [Module.mem_support_iff_of_finite, SetLike.not_le_iff_exists] at h𝔭
  obtain ⟨s, hs1, hs2⟩ := h𝔭
  refine ⟨s, hs2, fun b => ?_⟩
  have h3 : s • N.mkQ b = 0 := Module.mem_annihilator.mp hs1 _
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h3
  obtain ⟨a, ha⟩ := h3
  exact ⟨a, by rw [← ha]; rfl⟩

theorem surjective_algebraMap_fiber_of_isIso {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (𝔭 : PrimeSpectrum A)
    (h : IsIso ((Spec.map (CommRingCat.ofHom (algebraMap A B))).fiberToSpecResidueField 𝔭)) :
    Function.Surjective (algebraMap 𝔭.asIdeal.ResidueField (𝔭.asIdeal.Fiber B)) := by
  have e := Spec.fiberToSpecResidueFieldIso A B 𝔭
  have h1 : IsIso (Spec.map (CommRingCat.ofHom
      (algebraMap 𝔭.asIdeal.ResidueField (𝔭.asIdeal.Fiber B)))) :=
    ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff e).mp h
  have h2 : IsIso (CommRingCat.ofHom (algebraMap 𝔭.asIdeal.ResidueField (𝔭.asIdeal.Fiber B))).op := by
    haveI : IsIso (Scheme.Spec.map (CommRingCat.ofHom
        (algebraMap 𝔭.asIdeal.ResidueField (𝔭.asIdeal.Fiber B))).op) := h1
    exact isIso_of_fully_faithful Scheme.Spec _
  have h3 : IsIso (CommRingCat.ofHom (algebraMap 𝔭.asIdeal.ResidueField (𝔭.asIdeal.Fiber B))) :=
    isIso_of_op _
  exact ((ConcreteCategory.isIso_iff_bijective _).mp h3).2

theorem finite_app {Γ X : Scheme.{u}} (ψ : Γ ⟶ X) [IsFinite ψ] (U : X.Opens) (hU : IsAffineOpen U) :
    (ψ.app U).hom.Finite := by
  have h1 : targetAffineLocally (affineAnd RingHom.Finite) ψ := by
    have := (inferInstance : IsFinite ψ)
    rwa [HasAffineProperty.eq_targetAffineLocally (P := @IsFinite)] at this
  obtain ⟨-, h⟩ := (targetAffineLocally_affineAnd_iff RingHom.finite_respectsIso ψ).mp h1 U hU
  exact h

theorem exists_isClosedImmersion_morphismRestrict {Z' X' : Scheme.{u}} (g : Z' ⟶ X') [IsFinite g]
    (x : X') (hx : IsIso (g.fiberToSpecResidueField x)) :
    ∃ W : X'.Opens, x ∈ W ∧ IsClosedImmersion (g ∣_ W) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X'.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hU' : IsAffineOpen U := hU
  have hV : IsAffineOpen (g ⁻¹ᵁ U) := hU'.preimage g

  obtain ⟨𝔮, rfl⟩ : x ∈ Set.range hU'.fromSpec := by rw [hU'.range_fromSpec]; exact hxU

  let φ := g.app U
  letI alg : Algebra Γ(X', U) Γ(Z', g ⁻¹ᵁ U) := φ.hom.toAlgebra
  haveI : Module.Finite Γ(X', U) Γ(Z', g ⁻¹ᵁ U) := finite_app g U hU'

  have H : hV.fromSpec ≫ g = Spec.map φ ≫ hU'.fromSpec := by
    have := IsAffineOpen.SpecMap_appLE_fromSpec g hU' hV (le_rfl : g ⁻¹ᵁ U ≤ g ⁻¹ᵁ U)
    rw [← Scheme.Hom.app_eq_appLE] at this
    exact this.symm
  have sq : IsPullback (Spec.map φ) hV.fromSpec hU'.fromSpec g :=
    IsOpenImmersion.isPullback _ _ _ _ H (by rw [hU'.opensRange_fromSpec, hV.opensRange_fromSpec])
  have fib := isPullback_fiberToSpecResidueField_of_isPullback sq.flip 𝔮
  haveI := hx
  obtain ⟨e, he⟩ : ∃ e : (Spec.map φ).fiber 𝔮 ≅ pullback (g.fiberToSpecResidueField (hU'.fromSpec 𝔮))
      (Spec.map (hU'.fromSpec.residueFieldMap 𝔮)),
      e.hom ≫ pullback.snd _ _ = (Spec.map φ).fiberToSpecResidueField 𝔮 :=
    ⟨fib.isoPullback, fib.isoPullback_hom_snd⟩
  have hiso : IsIso ((Spec.map φ).fiberToSpecResidueField 𝔮) := by
    rw [← he]; infer_instance
  have hsurj : Function.Surjective (algebraMap 𝔮.asIdeal.ResidueField (𝔮.asIdeal.Fiber Γ(Z', g ⁻¹ᵁ U))) :=
    surjective_algebraMap_fiber_of_isIso 𝔮 hiso
  obtain ⟨s, hs𝔮, hsb⟩ := exists_smul_mem_range_of_surjective_fiber 𝔮 hsurj
  refine ⟨X'.basicOpen s, ?_, ?_⟩
  · change 𝔮 ∈ hU'.fromSpec ⁻¹ᵁ X'.basicOpen s
    rw [hU'.fromSpec_preimage_basicOpen]
    exact (PrimeSpectrum.mem_basicOpen _ _).mpr hs𝔮
  · haveI := hU'.isLocalization_basicOpen s
    haveI := hV.isLocalization_basicOpen (g.app U s)
    have hmap : Function.Surjective (IsLocalization.Away.map Γ(X', X'.basicOpen s)
        Γ(Z', Z'.basicOpen (g.app U s)) (g.app U).hom s) := by
      intro z
      obtain ⟨⟨b, ⟨_, n, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers ((g.app U) s)) z
      obtain ⟨a, ha⟩ := hsb b
      have ha' : (g.app U).hom s * b = (g.app U).hom a := by rw [Algebra.smul_def] at ha; exact ha
      refine ⟨IsLocalization.mk' _ a ⟨s ^ (n + 1), pow_mem (Submonoid.mem_powers s) (n + 1)⟩, ?_⟩
      rw [IsLocalization.Away.map, IsLocalization.map_mk', IsLocalization.mk'_eq_iff_eq]
      simp only [map_pow]
      congr 1
      rw [← ha', pow_succ, mul_assoc]
    have hε : Function.Bijective (Z'.presheaf.map (eqToHom (Scheme.preimage_basicOpen g s)).op).hom :=
      ConcreteCategory.bijective_of_isIso (Z'.presheaf.map (eqToHom (Scheme.preimage_basicOpen g s)).op)
    have happ : Function.Surjective (g.app (X'.basicOpen s)).hom := by
      rw [hU'.app_basicOpen_eq_away_map g hV s, CommRingCat.hom_comp, CommRingCat.hom_ofHom]
      exact hε.2.comp hmap
    have h1 : IsClosedImmersion (Spec.map (g.appLE (X'.basicOpen s) (g ⁻¹ᵁ X'.basicOpen s) le_rfl)) := by
      rw [← Scheme.Hom.app_eq_appLE]; exact IsClosedImmersion.spec_of_surjective _ happ
    have h2 := Scheme.Opens.toSpecΓ_SpecMap_appLE g (X'.basicOpen s) (g ⁻¹ᵁ X'.basicOpen s) le_rfl
    have hUs : IsAffineOpen (X'.basicOpen s) := hU'.basicOpen s
    have hVs : IsAffineOpen (g ⁻¹ᵁ X'.basicOpen s) := by
      rw [Scheme.preimage_basicOpen]; exact hV.basicOpen _
    haveI : IsIso (X'.basicOpen s).toSpecΓ := by rw [← hUs.isoSpec_hom]; infer_instance
    haveI : IsIso (g ⁻¹ᵁ X'.basicOpen s).toSpecΓ := by rw [← hVs.isoSpec_hom]; infer_instance
    have h3 : IsClosedImmersion (g.resLE (X'.basicOpen s) (g ⁻¹ᵁ X'.basicOpen s) le_rfl ≫
        (X'.basicOpen s).toSpecΓ) := by
      rw [← h2]; infer_instance
    have h4 : IsClosedImmersion (g.resLE (X'.basicOpen s) (g ⁻¹ᵁ X'.basicOpen s) le_rfl) :=
      (MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion) _ _).mp h3
    rwa [Scheme.Hom.resLE_eq_morphismRestrict] at h4

end FibreIsoClosedImmersion

open FibreIsoClosedImmersion in
theorem solution
    {X Y Z : Scheme.{0}} (p : Z ⟶ Y) (q : X ⟶ Y) (h : Z ⟶ X) (w : h ≫ q = p)
    [IsProper p] [Flat p] [LocallyOfFinitePresentation p]
    [IsProper q] [Flat q] [LocallyOfFinitePresentation q]
    (y : Y) (V₀ : Y.Opens) (hy₀ : y ∈ V₀) (hfin : IsFinite (h ∣_ (q ⁻¹ᵁ V₀)))
    (exists_place_above₆ : ∀ x : X, q.base x = y → IsIso (h.fiberToSpecResidueField x)) :
    ∃ V : Y.Opens, y ∈ V ∧
      IsClosedImmersion (pullback.map p V.ι q V.ι h (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp])) := by
  haveI := hfin

  have loc : ∀ x : X, q.base x = y → ∃ U : X.Opens, x ∈ U ∧ IsClosedImmersion (h ∣_ U) := by
    intro x hx
    have hxO : x ∈ q ⁻¹ᵁ V₀ := by show q.base x ∈ V₀; rw [hx]; exact hy₀
    have sqO := (isPullback_morphismRestrict h (q ⁻¹ᵁ V₀)).flip
    have fib := isPullback_fiberToSpecResidueField_of_isPullback sqO ⟨x, hxO⟩
    have hpt : q.base ((q ⁻¹ᵁ V₀).ι.base ⟨x, hxO⟩) = y := hx
    haveI : IsIso (h.fiberToSpecResidueField ((q ⁻¹ᵁ V₀).ι.base ⟨x, hxO⟩)) := exists_place_above₆ _ hpt
    obtain ⟨e, he⟩ : ∃ e : (h ∣_ q ⁻¹ᵁ V₀).fiber ⟨x, hxO⟩ ≅
        pullback (h.fiberToSpecResidueField ((q ⁻¹ᵁ V₀).ι.base ⟨x, hxO⟩))
          (Spec.map ((q ⁻¹ᵁ V₀).ι.residueFieldMap ⟨x, hxO⟩)),
        e.hom ≫ pullback.snd _ _ = (h ∣_ q ⁻¹ᵁ V₀).fiberToSpecResidueField ⟨x, hxO⟩ :=
      ⟨fib.isoPullback, fib.isoPullback_hom_snd⟩
    have hiso : IsIso ((h ∣_ q ⁻¹ᵁ V₀).fiberToSpecResidueField ⟨x, hxO⟩) := by
      rw [← he]; infer_instance
    obtain ⟨W, hxW, hW⟩ := exists_isClosedImmersion_morphismRestrict (h ∣_ q ⁻¹ᵁ V₀) ⟨x, hxO⟩ hiso
    refine ⟨(q ⁻¹ᵁ V₀).ι ''ᵁ W, ⟨⟨x, hxO⟩, hxW, rfl⟩, ?_⟩
    exact (MorphismProperty.arrow_mk_iso_iff @IsClosedImmersion (morphismRestrictRestrict h (q ⁻¹ᵁ V₀) W)).mp hW
  choose U hU using loc

  let Wset : Set X := ⋃ x : {x : X // q.base x = y}, (U x.1 x.2 : Set X)
  have hWopen : IsOpen Wset := isOpen_iUnion fun x => (U x.1 x.2).isOpen
  let V : Y.Opens := ⟨(q.base '' Wsetᶜ)ᶜ, (q.isClosedMap _ hWopen.isClosed_compl).isOpen_compl⟩
  have hyV : y ∈ V := by
    rintro ⟨x, hx, hxy⟩
    exact hx (Set.mem_iUnion.mpr ⟨⟨x, hxy⟩, (hU x hxy).1⟩)
  have hVW : ∀ x : X, q.base x ∈ V → x ∈ Wset := fun x hx => by
    by_contra H; exact hx ⟨x, H, rfl⟩
  refine ⟨V, hyV, ?_⟩

  set m := pullback.map p V.ι q V.ι h (𝟙 _) (𝟙 _) (by rw [Category.comp_id, w])
    (by rw [Category.comp_id, Category.id_comp]) with hm
  have hm₁ : m ≫ pullback.fst q V.ι = pullback.fst p V.ι ≫ h := pullback.lift_fst _ _ _
  have hm₂ : m ≫ pullback.snd q V.ι = pullback.snd p V.ι := by
    rw [hm, pullback.lift_snd, Category.comp_id]
  have big : IsPullback (pullback.fst p V.ι) (m ≫ pullback.snd q V.ι) (h ≫ q) V.ι := by
    rw [hm₂, w]; exact IsPullback.of_hasPullback p V.ι
  have hT : IsPullback (pullback.fst p V.ι) m h (pullback.fst q V.ι) :=
    big.of_bot hm₁.symm (IsPullback.of_hasPullback q V.ι)
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := @IsClosedImmersion)
  intro x'

  have hx'V : q.base ((pullback.fst q V.ι).base x') ∈ V := by
    have h1 : (pullback.fst q V.ι ≫ q).base x' = (pullback.snd q V.ι ≫ V.ι).base x' := by
      rw [pullback.condition]
    simp only [Scheme.Hom.comp_base, TopCat.comp_app] at h1
    rw [h1]
    have : V.ι.base ((pullback.snd q V.ι).base x') ∈ Set.range V.ι.base := ⟨_, rfl⟩
    rwa [Scheme.Opens.range_ι] at this
  obtain ⟨⟨x₀, hx₀⟩, hxU⟩ := Set.mem_iUnion.mp (hVW _ hx'V)
  refine ⟨(pullback.fst q V.ι) ⁻¹ᵁ (U x₀ hx₀), hxU, ?_⟩
  have hU₀ : IsClosedImmersion (h ∣_ U x₀ hx₀) := (hU x₀ hx₀).2

  have r1 := isPullback_morphismRestrict m ((pullback.fst q V.ι) ⁻¹ᵁ (U x₀ hx₀))
  have big2 := r1.paste_vert hT.flip

  have hrange : Set.range ((m ⁻¹ᵁ ((pullback.fst q V.ι) ⁻¹ᵁ (U x₀ hx₀))).ι ≫ pullback.fst p V.ι).base ⊆
      Set.range (h ⁻¹ᵁ (U x₀ hx₀)).ι.base := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    show h.base (((m ⁻¹ᵁ ((pullback.fst q V.ι) ⁻¹ᵁ (U x₀ hx₀))).ι ≫ pullback.fst p V.ι).base z) ∈ U x₀ hx₀
    have e1 : ((m ⁻¹ᵁ ((pullback.fst q V.ι) ⁻¹ᵁ (U x₀ hx₀))).ι ≫ pullback.fst p V.ι ≫ h).base z =
        (m ∣_ ((pullback.fst q V.ι) ⁻¹ᵁ (U x₀ hx₀)) ≫ ((pullback.fst q V.ι) ⁻¹ᵁ (U x₀ hx₀)).ι ≫
          pullback.fst q V.ι).base z := by
      rw [← hm₁, ← Category.assoc, ← morphismRestrict_ι, Category.assoc]
    have e2 : h.base (((m ⁻¹ᵁ ((pullback.fst q V.ι) ⁻¹ᵁ (U x₀ hx₀))).ι ≫ pullback.fst p V.ι).base z) =
        (pullback.fst q V.ι).base ((((pullback.fst q V.ι) ⁻¹ᵁ (U x₀ hx₀)).ι).base
          ((m ∣_ ((pullback.fst q V.ι) ⁻¹ᵁ (U x₀ hx₀))).base z)) := by
      simp only [Scheme.Hom.comp_base, TopCat.comp_app] at e1 ⊢
      exact e1
    rw [e2]
    exact (((m ∣_ ((pullback.fst q V.ι) ⁻¹ᵁ (U x₀ hx₀))).base z)).2
  let t' := IsOpenImmersion.lift (h ⁻¹ᵁ (U x₀ hx₀)).ι _ hrange
  have ht' : t' ≫ (h ⁻¹ᵁ (U x₀ hx₀)).ι = (m ⁻¹ᵁ ((pullback.fst q V.ι) ⁻¹ᵁ (U x₀ hx₀))).ι ≫ pullback.fst p V.ι :=
    IsOpenImmersion.lift_fac _ _ _
  have big3 : IsPullback (t' ≫ (h ⁻¹ᵁ (U x₀ hx₀)).ι) (m ∣_ ((pullback.fst q V.ι) ⁻¹ᵁ (U x₀ hx₀))) h
      ((pullback.fst q V.ι ∣_ (U x₀ hx₀)) ≫ (U x₀ hx₀).ι) := by
    rw [ht', morphismRestrict_ι]; exact big2.flip
  have pcomm : t' ≫ (h ∣_ U x₀ hx₀) =
      (m ∣_ ((pullback.fst q V.ι) ⁻¹ᵁ (U x₀ hx₀))) ≫ (pullback.fst q V.ι ∣_ (U x₀ hx₀)) := by
    rw [← cancel_mono (U x₀ hx₀).ι]
    simp only [Category.assoc]
    rw [morphismRestrict_ι, morphismRestrict_ι, ← Category.assoc t', ht', Category.assoc, ← hm₁,
      ← Category.assoc ((m ⁻¹ᵁ ((pullback.fst q V.ι) ⁻¹ᵁ (U x₀ hx₀))).ι) m (pullback.fst q V.ι),
      ← morphismRestrict_ι, Category.assoc]
  have fin := big3.of_right pcomm (isPullback_morphismRestrict h (U x₀ hx₀)).flip
  exact MorphismProperty.of_isPullback fin hU₀
end S_AlgebraicGeometry_exists_mem_and_isClosedImmersion_pullbackMap_opens_of_isFinite_morphismRestrict_of_isIso_fiberToSpecResidueField
end FermatProofs
end
section

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.exists_mem_and_isClosedImmersion_pullbackMap_opens_of_isFinite_morphismRestrict_of_isIso_fiberToSpecResidueField
    {X Y Z : Scheme.{0}} (p : Z ⟶ Y) (q : X ⟶ Y) (h : Z ⟶ X) (w : h ≫ q = p)
    [IsProper p] [Flat p] [LocallyOfFinitePresentation p]
    [IsProper q] [Flat q] [LocallyOfFinitePresentation q]
    (y : Y) (V₀ : Y.Opens) (hy₀ : y ∈ V₀) (hfin : IsFinite (h ∣_ (q ⁻¹ᵁ V₀)))
    (exists_place_above₆ : ∀ x : X, q.base x = y → IsIso (h.fiberToSpecResidueField x)) :
    ∃ V : Y.Opens, y ∈ V ∧
      IsClosedImmersion (pullback.map p V.ι q V.ι h (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp])) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_mem_and_isClosedImmersion_pullbackMap_opens_of_isFinite_morphismRestrict_of_isIso_fiberToSpecResidueField.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_exists_mem_and_isClosedImmersion_pullbackMap_opens_of_isIso_pullbackMap_fromSpecResidueField

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem solution
    {X Y Z : Scheme.{0}} (p : Z ⟶ Y) (q : X ⟶ Y) (h : Z ⟶ X) (w : h ≫ q = p)
    [IsProper p] [Flat p] [LocallyOfFinitePresentation p]
    [IsProper q] [Flat q] [LocallyOfFinitePresentation q]
    (y : Y) (hy : IsIso (pullback.map p (Y.fromSpecResidueField y) q (Y.fromSpecResidueField y) h (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp]))) :
    ∃ V : Y.Opens, y ∈ V ∧
      IsClosedImmersion (pullback.map p V.ι q V.ι h (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp])) := by
  obtain ⟨exists_place_above₆, V₀, hy₀, hfin⟩ :=
    AlgebraicGeometry.isIso_fiberToSpecResidueField_and_exists_isFinite_morphismRestrict_of_isIso_pullbackMap_fromSpecResidueField p q h w y hy
  exact AlgebraicGeometry.exists_mem_and_isClosedImmersion_pullbackMap_opens_of_isFinite_morphismRestrict_of_isIso_fiberToSpecResidueField p q h w y V₀ hy₀ hfin exists_place_above₆
end S_AlgebraicGeometry_exists_mem_and_isClosedImmersion_pullbackMap_opens_of_isIso_pullbackMap_fromSpecResidueField
end FermatProofs
end
section

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.exists_mem_and_isClosedImmersion_pullbackMap_opens_of_isIso_pullbackMap_fromSpecResidueField
    {X Y Z : Scheme.{0}} (p : Z ⟶ Y) (q : X ⟶ Y) (h : Z ⟶ X) (w : h ≫ q = p)
    [IsProper p] [Flat p] [LocallyOfFinitePresentation p]
    [IsProper q] [Flat q] [LocallyOfFinitePresentation q]
    (y : Y) (hy : IsIso (pullback.map p (Y.fromSpecResidueField y) q (Y.fromSpecResidueField y) h (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp]))) :
    ∃ V : Y.Opens, y ∈ V ∧
      IsClosedImmersion (pullback.map p V.ι q V.ι h (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp])) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_mem_and_isClosedImmersion_pullbackMap_opens_of_isIso_pullbackMap_fromSpecResidueField.solution
end
section
namespace FermatProofs.S_Ideal_exists_notMem_and_forall_mul_eq_zero_of_flat_quotient_of_rTensor_injective

set_option autoImplicit false

universe u

open TensorProduct

namespace TorsionOfTrivialBaseChange

theorem exists_ne_zero_and_smul_eq_zero {D K N : Type u} [CommRing D] [IsDomain D] [Field K] [Algebra D K]
    (hinj : Function.Injective (algebraMap D K)) [AddCommGroup N] [Module D N]
    (h : Subsingleton (K ⊗[D] N)) (n : N) : ∃ d : D, d ≠ 0 ∧ d • n = 0 := by
  let F := FractionRing D
  letI : Algebra F K := (IsFractionRing.lift (K := F) hinj).toAlgebra
  haveI : IsScalarTower D F K := IsScalarTower.of_algebraMap_eq fun d => by
    exact (IsFractionRing.lift_algebraMap hinj d).symm

  haveI : Subsingleton (K ⊗[F] (F ⊗[D] N)) :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange D F K K N).toEquiv.subsingleton
  haveI : Subsingleton (F ⊗[D] N) := Module.FaithfullyFlat.lTensor_reflects_triviality F K (F ⊗[D] N)

  haveI : IsLocalizedModule (nonZeroDivisors D) (TensorProduct.mk D F N 1) :=
    (isLocalizedModule_iff_isBaseChange (nonZeroDivisors D) F _).mpr (TensorProduct.isBaseChange D N F)
  have h0 : (TensorProduct.mk D F N 1) n = 0 := Subsingleton.elim _ _
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors D) (TensorProduct.mk D F N 1)).mp h0
  exact ⟨s, nonZeroDivisors.ne_zero s.2, hs⟩

end TorsionOfTrivialBaseChange

theorem solution
    {R A K : Type u} [CommRing R] [CommRing A] [Algebra R A] [Field K] [Algebra R K]
    (J : Ideal A) (hJ : J.FG) [Module.Flat R (A ⧸ J)]
    (𝔭 : Ideal A) [𝔭.IsPrime] (hK : RingHom.ker (algebraMap R K) = 𝔭.comap (algebraMap R A))
    (hinj : Function.Injective ((Ideal.Quotient.mkₐ R J).toLinearMap.rTensor K)) :
    ∃ s : A, s ∉ 𝔭 ∧ ∀ j ∈ J, s * j = 0 := by
  classical

  set 𝔮 : Ideal R := 𝔭.comap (algebraMap R A) with h𝔮
  haveI h𝔮p : 𝔮.IsPrime := Ideal.IsPrime.comap _

  let ι : J →ₗ[R] A := J.subtype.restrictScalars R
  let π : A →ₗ[R] A ⧸ J := (Ideal.Quotient.mkₐ R J).toLinearMap
  have hι : Function.Injective ι := fun a b hab => Subtype.ext hab
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hexact : Function.Exact ι π := by
    intro x
    constructor
    · intro hx
      have hx' : x ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp hx
      exact ⟨⟨x, hx'⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      exact Ideal.Quotient.eq_zero_iff_mem.mpr j.2
  have hpure : Function.Injective (ι.lTensor K) :=
    Module.Flat.lTensor_injective_of_exact_of_surjective_of_flat ι π hι hexact hπ K
  have hexK : Function.Exact (ι.lTensor K) (π.lTensor K) := lTensor_exact K hexact hπ
  have hinjK : Function.Injective (π.lTensor K) := (LinearMap.lTensor_inj_iff_rTensor_inj K π).mpr hinj
  have hsubJ : Subsingleton (K ⊗[R] J) := by
    refine ⟨fun a b => hpure ?_⟩
    have ha : ι.lTensor K a = 0 := hinjK (by rw [map_zero]; exact (hexK _).mpr ⟨a, rfl⟩)
    have hb : ι.lTensor K b = 0 := hinjK (by rw [map_zero]; exact (hexK _).mpr ⟨b, rfl⟩)
    rw [ha, hb]

  have hker : ∀ a ∈ 𝔮, algebraMap R K a = 0 := fun a ha => by
    rw [← RingHom.mem_ker, hK]; exact ha
  letI algQK : Algebra (R ⧸ 𝔮) K := (Ideal.Quotient.lift 𝔮 (algebraMap R K) hker).toAlgebra
  haveI : IsScalarTower R (R ⧸ 𝔮) K := IsScalarTower.of_algebraMap_eq fun r =>
    (Ideal.Quotient.lift_mk 𝔮 (algebraMap R K) hker).symm
  have hφ : Function.Injective (algebraMap (R ⧸ 𝔮) K) :=
    (Ideal.injective_lift_iff hker).mpr hK
  haveI : Subsingleton (K ⊗[R ⧸ 𝔮] ((R ⧸ 𝔮) ⊗[R] J)) :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R (R ⧸ 𝔮) K K J).toEquiv.subsingleton
  have htor : ∀ j : J, ∃ r : R, r ∉ 𝔮 ∧ (r • j : J) ∈ (𝔮 • ⊤ : Submodule R J) := by
    intro j
    obtain ⟨d, hd0, hd⟩ := TorsionOfTrivialBaseChange.exists_ne_zero_and_smul_eq_zero hφ inferInstance ((1 : R ⧸ 𝔮) ⊗ₜ[R] j)
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective d
    refine ⟨r, fun hr => hd0 (Ideal.Quotient.eq_zero_iff_mem.mpr hr), ?_⟩
    have h1 : (Ideal.Quotient.mk 𝔮 r) • ((1 : R ⧸ 𝔮) ⊗ₜ[R] j) = (Ideal.Quotient.mk 𝔮 r) ⊗ₜ[R] j := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h1] at hd
    have h2 := congrArg (TensorProduct.quotTensorEquivQuotSMul J 𝔮) hd
    rw [TensorProduct.quotTensorEquivQuotSMul_mk_tmul, LinearEquiv.map_zero, Submodule.Quotient.mk_eq_zero] at h2
    exact h2

  let S := Localization.AtPrime 𝔭
  let f := algebraMap A S
  have hmem : ∀ j ∈ J, ∃ r : R, r ∉ 𝔮 ∧
      algebraMap R A r * j ∈ 𝔮.map (algebraMap R A) * J := by
    intro j hj
    obtain ⟨r, hr, hrj⟩ := htor ⟨j, hj⟩
    refine ⟨r, hr, ?_⟩
    have key : ∀ x : J, x ∈ (𝔮 • ⊤ : Submodule R J) → (x : A) ∈ 𝔮.map (algebraMap R A) * J := by
      intro x hx
      refine Submodule.smul_induction_on hx ?_ ?_
      · intro r' hr' n _
        show r' • (n : A) ∈ _
        rw [Algebra.smul_def]
        exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ hr') n.2
      · intro x y hx hy
        rw [Submodule.coe_add]
        exact Ideal.add_mem _ hx hy
    have := key _ hrj
    change r • j ∈ _ at this
    rwa [Algebra.smul_def] at this
  have hle : J.map f ≤ IsLocalRing.maximalIdeal S • J.map f := by
    rw [Ideal.smul_eq_mul, Ideal.map_le_iff_le_comap]
    intro j hj
    rw [Ideal.mem_comap]
    obtain ⟨r, hr, hrj⟩ := hmem j hj
    have hunit : IsUnit (f (algebraMap R A r)) := by
      have hr' : algebraMap R A r ∈ 𝔭.primeCompl := by
        intro h'
        exact hr (by rw [h𝔮, Ideal.mem_comap]; exact h')
      exact IsLocalization.map_units S ⟨_, hr'⟩
    rw [← Ideal.unit_mul_mem_iff_mem _ hunit, ← map_mul]
    have h1 : f (algebraMap R A r * j) ∈ (𝔮.map (algebraMap R A) * J).map f := Ideal.mem_map_of_mem _ hrj
    rw [Ideal.map_mul] at h1
    refine Ideal.mul_mono_left ?_ h1
    calc (𝔮.map (algebraMap R A)).map f ≤ 𝔭.map f := Ideal.map_mono (by rw [h𝔮]; exact Ideal.map_comap_le)
      _ = IsLocalRing.maximalIdeal S := Localization.AtPrime.map_eq_maximalIdeal
  have hfg : (J.map f).FG := hJ.map f
  have hJ' : J.map f = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _ hfg hle (IsLocalRing.maximalIdeal_le_jacobson ⊥)

  obtain ⟨G, hG⟩ := hJ
  have hgen : ∀ g ∈ G, ∃ s : 𝔭.primeCompl, (s : A) * g = 0 := fun g hg => by
    have h1 : f g ∈ J.map f := Ideal.mem_map_of_mem _ (hG ▸ Ideal.subset_span hg)
    rw [hJ', Ideal.mem_bot] at h1
    exact (IsLocalization.map_eq_zero_iff 𝔭.primeCompl S g).mp h1
  choose sf hsf using hgen
  refine ⟨((∏ g ∈ G.attach, sf g.1 g.2 : 𝔭.primeCompl) : A), (∏ g ∈ G.attach, sf g.1 g.2).2, ?_⟩
  intro j hj
  rw [← hG] at hj
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hj
  · intro g hg
    rw [← Finset.mul_prod_erase G.attach (fun g => sf g.1 g.2) (Finset.mem_attach G ⟨g, hg⟩),
      Submonoid.coe_mul, mul_comm, ← mul_assoc, mul_comm g, hsf g hg, zero_mul]
  · rw [mul_zero]
  · intro x y _ _ hx hy
    rw [mul_add, hx, hy, add_zero]
  · intro a x _ hx
    rw [smul_eq_mul, mul_left_comm, hx, mul_zero]
end S_Ideal_exists_notMem_and_forall_mul_eq_zero_of_flat_quotient_of_rTensor_injective
end FermatProofs
end
section

set_option autoImplicit false

universe u

open TensorProduct

theorem Ideal.exists_notMem_and_forall_mul_eq_zero_of_flat_quotient_of_rTensor_injective
    {R A K : Type u} [CommRing R] [CommRing A] [Algebra R A] [Field K] [Algebra R K]
    (J : Ideal A) (hJ : J.FG) [Module.Flat R (A ⧸ J)]
    (𝔭 : Ideal A) [𝔭.IsPrime] (hK : RingHom.ker (algebraMap R K) = 𝔭.comap (algebraMap R A))
    (hinj : Function.Injective ((Ideal.Quotient.mkₐ R J).toLinearMap.rTensor K)) :
    ∃ s : A, s ∉ 𝔭 ∧ ∀ j ∈ J, s * j = 0 := by p2m_exact_reverting @_root_.FermatProofs.S_Ideal_exists_notMem_and_forall_mul_eq_zero_of_flat_quotient_of_rTensor_injective.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_bijective_rTensor_residueField_appLE_of_isIso_pullbackMap_fromSpecResidueField

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TensorProduct

theorem solution
    {X Y Z : Scheme.{0}} (p : Z ⟶ Y) (q : X ⟶ Y) (h : Z ⟶ X) (w : h ≫ q = p)
    (y : Y) (hy : IsIso (pullback.map p (Y.fromSpecResidueField y) q (Y.fromSpecResidueField y) h (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp])))
    (W : Y.Opens) (hW : IsAffineOpen W) (hyW : y ∈ W)
    (U : X.Opens) (hU : IsAffineOpen U) (hUW : U ≤ q ⁻¹ᵁ W) (hhU : IsAffineOpen (h ⁻¹ᵁ U)) :
    letI : Algebra Γ(Y, W) Γ(X, U) := (q.appLE W U hUW).hom.toAlgebra
    letI : Algebra Γ(Y, W) Γ(Z, h ⁻¹ᵁ U) := (q.appLE W U hUW ≫ h.appLE U (h ⁻¹ᵁ U) le_rfl).hom.toAlgebra
    letI : Algebra Γ(Y, W) (Y.residueField y) := (Y.evaluation W y hyW).hom.toAlgebra
    Function.Bijective
      ((AlgHom.mk (h.appLE U (h ⁻¹ᵁ U) le_rfl).hom (fun _ => rfl) :
          Γ(X, U) →ₐ[Γ(Y, W)] Γ(Z, h ⁻¹ᵁ U)).toLinearMap.rTensor (Y.residueField y)) := by
  classical

  letI iRA : Algebra Γ(Y, W) Γ(X, U) := (q.appLE W U hUW).hom.toAlgebra
  letI iRB : Algebra Γ(Y, W) Γ(Z, h ⁻¹ᵁ U) := (q.appLE W U hUW ≫ h.appLE U (h ⁻¹ᵁ U) le_rfl).hom.toAlgebra
  letI iRκ : Algebra Γ(Y, W) (Y.residueField y) := (Y.evaluation W y hyW).hom.toAlgebra
  show Function.Bijective
      ((AlgHom.mk (h.appLE U (h ⁻¹ᵁ U) le_rfl).hom (fun _ => rfl) :
          Γ(X, U) →ₐ[Γ(Y, W)] Γ(Z, h ⁻¹ᵁ U)).toLinearMap.rTensor (Y.residueField y))
  set ψ : Γ(X, U) →ₐ[Γ(Y, W)] Γ(Z, h ⁻¹ᵁ U) := AlgHom.mk (h.appLE U (h ⁻¹ᵁ U) le_rfl).hom (fun _ => rfl) with hψ

  have ea : Spec.map (q.appLE W U hUW) ≫ hW.fromSpec = hU.fromSpec ≫ q := IsAffineOpen.SpecMap_appLE_fromSpec q hW hU hUW
  have eb : Spec.map (h.appLE U (h ⁻¹ᵁ U) le_rfl) ≫ hU.fromSpec = hhU.fromSpec ≫ h :=
    IsAffineOpen.SpecMap_appLE_fromSpec h hU hhU le_rfl
  have ec : Spec.map (Y.evaluation W y hyW) ≫ hW.fromSpec = Y.fromSpecResidueField y := by
    rw [← Scheme.germ_residue, Spec.map_comp, Category.assoc]
    change Spec.map (Y.residue y) ≫ hW.fromSpecStalk hyW = _
    rw [IsAffineOpen.fromSpecStalk_eq_fromSpecStalk]
    rfl
  have hRA : Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, W) Γ(X, U))) = Spec.map (q.appLE W U hUW) := rfl
  have hRκ : Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, W) (Y.residueField y))) = Spec.map (Y.evaluation W y hyW) := rfl
  have hRB : Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, W) Γ(Z, h ⁻¹ᵁ U))) =
      Spec.map (h.appLE U (h ⁻¹ᵁ U) le_rfl) ≫ Spec.map (q.appLE W U hUW) := by
    rw [← Spec.map_comp]; rfl
  have hAB : Spec.map (CommRingCat.ofHom (ψ : Γ(X, U) →+* Γ(Z, h ⁻¹ᵁ U))) = Spec.map (h.appLE U (h ⁻¹ᵁ U) le_rfl) := by
    rw [hψ]; rfl

  set Hy := pullback.map p (Y.fromSpecResidueField y) q (Y.fromSpecResidueField y) h (𝟙 _) (𝟙 _)
      (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp]) with hHy
  set jA : pullback (Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, W) Γ(X, U))))
        (Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, W) (Y.residueField y)))) ⟶ pullback q (Y.fromSpecResidueField y) :=
    pullback.map _ _ _ _ hU.fromSpec (𝟙 _) hW.fromSpec (by rw [hRA, ea]) (by rw [hRκ, ec, Category.id_comp]) with hjA
  set jB : pullback (Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, W) Γ(Z, h ⁻¹ᵁ U))))
        (Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, W) (Y.residueField y)))) ⟶ pullback p (Y.fromSpecResidueField y) :=
    pullback.map _ _ _ _ hhU.fromSpec (𝟙 _) hW.fromSpec
      (by rw [hRB, Category.assoc, ea, ← Category.assoc, eb, Category.assoc, w]) (by rw [hRκ, ec, Category.id_comp]) with hjB
  set g : pullback (Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, W) Γ(Z, h ⁻¹ᵁ U))))
        (Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, W) (Y.residueField y)))) ⟶
      pullback (Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, W) Γ(X, U))))
        (Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, W) (Y.residueField y)))) :=
    pullback.map _ _ _ _ (Spec.map (CommRingCat.ofHom (ψ : Γ(X, U) →+* Γ(Z, h ⁻¹ᵁ U)))) (𝟙 _) (𝟙 _)
      (by rw [Category.comp_id, hRB, hAB, hRA]) (by rw [Category.comp_id, Category.id_comp]) with hg
  have hsq : g ≫ jA = jB ≫ Hy := by
    apply pullback.hom_ext
    · simp only [hg, hjA, hjB, hHy, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      rw [hAB, eb]
    · simp only [hg, hjA, hjB, hHy, Category.assoc, pullback.lift_snd, Category.comp_id]

  haveI : IsIso Hy := hy
  have hgopen : IsOpenImmersion g := by
    haveI : IsOpenImmersion (g ≫ jA) := by rw [hsq]; infer_instance
    exact IsOpenImmersion.of_comp g jA

  have hgsurj : Function.Surjective g := by
    intro x
    haveI : Surjective Hy := ((isIso_iff_isOpenImmersion_and_surjective Hy).1 hy).2
    obtain ⟨z, hz⟩ := Hy.surjective (jA x)

    have hxU : (pullback.fst q (Y.fromSpecResidueField y)) (jA x) ∈ (U : Set X) := by
      rw [← IsAffineOpen.range_fromSpec hU]
      have hr : jA x ∈ Set.range jA := ⟨x, rfl⟩
      rw [hjA, Scheme.Pullback.range_map] at hr
      exact hr.1
    have hzU : (pullback.fst p (Y.fromSpecResidueField y)) z ∈ (h ⁻¹ᵁ U : Set Z) := by
      show h ((pullback.fst p (Y.fromSpecResidueField y)) z) ∈ (U : Set X)
      have hc : (pullback.fst p (Y.fromSpecResidueField y) ≫ h) z = (Hy ≫ pullback.fst q (Y.fromSpecResidueField y)) z := by
        rw [hHy, pullback.lift_fst]
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hz] at hc
      rw [hc]; exact hxU
    have hzr : z ∈ Set.range jB := by
      rw [hjB, Scheme.Pullback.range_map, IsAffineOpen.range_fromSpec]
      refine ⟨hzU, ?_⟩
      simp
    obtain ⟨b, rfl⟩ := hzr
    refine ⟨b, jA.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, hsq, Scheme.Hom.comp_apply, hz]
  have hgiso : IsIso g := (isIso_iff_isOpenImmersion_and_surjective g).2 ⟨hgopen, ⟨hgsurj⟩⟩

  set T : Γ(X, U) ⊗[Γ(Y, W)] Y.residueField y →ₐ[Γ(Y, W)] Γ(Z, h ⁻¹ᵁ U) ⊗[Γ(Y, W)] Y.residueField y :=
    Algebra.TensorProduct.map ψ (AlgHom.id Γ(Y, W) (Y.residueField y)) with hT
  have hconj : (pullbackSpecIso Γ(Y, W) Γ(Z, h ⁻¹ᵁ U) (Y.residueField y)).hom ≫
      Spec.map (CommRingCat.ofHom T.toRingHom) ≫ (pullbackSpecIso Γ(Y, W) Γ(X, U) (Y.residueField y)).inv = g := by
    apply pullback.hom_ext
    · have eL : g ≫ pullback.fst _ _ = pullback.fst _ _ ≫ Spec.map (CommRingCat.ofHom (ψ : Γ(X, U) →+* Γ(Z, h ⁻¹ᵁ U))) := by
        simp only [hg, pullback.lift_fst]
      rw [eL, ← pullbackSpecIso_hom_fst Γ(Y, W) Γ(Z, h ⁻¹ᵁ U) (Y.residueField y), Category.assoc, Category.assoc,
        Category.assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp]
      congr 3
    · have eR : g ≫ pullback.snd _ _ = pullback.snd _ _ := by
        simp only [hg, pullback.lift_snd, Category.comp_id]
      rw [eR, ← pullbackSpecIso_hom_snd Γ(Y, W) Γ(Z, h ⁻¹ᵁ U) (Y.residueField y), Category.assoc, Category.assoc,
        pullbackSpecIso_inv_snd, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 3
      ext k
      simp [hT, Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.map_tmul]
  have hSpecT : IsIso (Spec.map (CommRingCat.ofHom T.toRingHom)) := by
    have : Spec.map (CommRingCat.ofHom T.toRingHom) =
        (pullbackSpecIso Γ(Y, W) Γ(Z, h ⁻¹ᵁ U) (Y.residueField y)).inv ≫ g ≫
          (pullbackSpecIso Γ(Y, W) Γ(X, U) (Y.residueField y)).hom := by
      rw [← hconj]; simp
    rw [this]; infer_instance

  have hTiso : IsIso (CommRingCat.ofHom T.toRingHom) := by
    haveI : IsIso (Scheme.Spec.map (CommRingCat.ofHom T.toRingHom).op) := hSpecT
    haveI := Spec.fullyFaithful.isIso_of_isIso_map (CommRingCat.ofHom T.toRingHom).op
    exact isIso_unop (CommRingCat.ofHom T.toRingHom).op
  have hTbij : Function.Bijective T.toRingHom := by
    simpa using ConcreteCategory.bijective_of_isIso (CommRingCat.ofHom T.toRingHom)
  have hfun : ⇑(ψ.toLinearMap.rTensor (Y.residueField y)) = ⇑T := by
    funext x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a k => simp [hT, Algebra.TensorProduct.map_tmul]
    | add a b ha hb => simp only [map_add, ha, hb]
  rw [hfun]
  exact hTbij

end S_AlgebraicGeometry_bijective_rTensor_residueField_appLE_of_isIso_pullbackMap_fromSpecResidueField
end FermatProofs
end
section

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TensorProduct

theorem AlgebraicGeometry.bijective_rTensor_residueField_appLE_of_isIso_pullbackMap_fromSpecResidueField
    {X Y Z : Scheme.{0}} (p : Z ⟶ Y) (q : X ⟶ Y) (h : Z ⟶ X) (w : h ≫ q = p)
    (y : Y) (hy : IsIso (pullback.map p (Y.fromSpecResidueField y) q (Y.fromSpecResidueField y) h (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp])))
    (W : Y.Opens) (hW : IsAffineOpen W) (hyW : y ∈ W)
    (U : X.Opens) (hU : IsAffineOpen U) (hUW : U ≤ q ⁻¹ᵁ W) (hhU : IsAffineOpen (h ⁻¹ᵁ U)) :
    letI : Algebra Γ(Y, W) Γ(X, U) := (q.appLE W U hUW).hom.toAlgebra
    letI : Algebra Γ(Y, W) Γ(Z, h ⁻¹ᵁ U) := (q.appLE W U hUW ≫ h.appLE U (h ⁻¹ᵁ U) le_rfl).hom.toAlgebra
    letI : Algebra Γ(Y, W) (Y.residueField y) := (Y.evaluation W y hyW).hom.toAlgebra
    Function.Bijective
      ((AlgHom.mk (h.appLE U (h ⁻¹ᵁ U) le_rfl).hom (fun _ => rfl) :
          Γ(X, U) →ₐ[Γ(Y, W)] Γ(Z, h ⁻¹ᵁ U)).toLinearMap.rTensor (Y.residueField y)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_bijective_rTensor_residueField_appLE_of_isIso_pullbackMap_fromSpecResidueField.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_exists_mem_and_isIso_morphismRestrict_of_isClosedImmersion_pullbackMap_opens_of_isIso_pullbackMap_fromSpecResidueField

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TensorProduct

namespace ClosedImmersionRestrict

theorem isPullback_fst_map_fst {X Y Z W : Scheme.{0}} (p : Z ⟶ Y) (q : X ⟶ Y) (h : Z ⟶ X)
    (w : h ≫ q = p) (g : W ⟶ Y) :
    IsPullback (pullback.fst p g)
      (pullback.map p g q g h (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp]))
      h (pullback.fst q g) := by
  refine IsPullback.of_bot (v₂₁ := pullback.snd q g) (v₂₂ := q) (h₃₁ := g) ?_ ?_
    (IsPullback.of_hasPullback q g)
  · have e1 : pullback.map p g q g h (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp]) ≫ pullback.snd q g =
        pullback.snd p g := by rw [pullback.lift_snd, Category.comp_id]
    rw [e1, w]
    exact IsPullback.of_hasPullback p g
  · rw [pullback.lift_fst]

theorem isClosedImmersion_morphismRestrict {X Y Z : Scheme.{0}} (p : Z ⟶ Y) (q : X ⟶ Y) (h : Z ⟶ X)
    (w : h ≫ q = p) (V₁ : Y.Opens)
    (hci : IsClosedImmersion (pullback.map p V₁.ι q V₁.ι h (𝟙 _) (𝟙 _)
      (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp])))
    (D : X.Opens) (hD : D ≤ q ⁻¹ᵁ V₁) : IsClosedImmersion (h ∣_ D) := by
  set hV := pullback.map p V₁.ι q V₁.ι h (𝟙 _) (𝟙 _)
      (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp]) with hhV

  have hsub : Set.range (D.ι ≫ q).base ⊆ Set.range V₁.ι.base := by
    rintro _ ⟨d, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact hD d.2
  let dV : (D : Scheme.{0}) ⟶ V₁ := IsOpenImmersion.lift V₁.ι (D.ι ≫ q) hsub
  have hdV : dV ≫ V₁.ι = D.ι ≫ q := IsOpenImmersion.lift_fac _ _ _
  let u : (D : Scheme.{0}) ⟶ pullback q V₁.ι := pullback.lift D.ι dV hdV.symm

  let f' : (h ⁻¹ᵁ D : Scheme.{0}) ⟶ pullback p V₁.ι :=
    pullback.lift (h ⁻¹ᵁ D).ι ((h ∣_ D) ≫ dV)
      (by rw [Category.assoc, hdV, ← Category.assoc, morphismRestrict_ι, Category.assoc, w])
  have sq : IsPullback f' (h ∣_ D) hV u := by
    refine IsPullback.of_right (h₁₂ := pullback.fst p V₁.ι) (v₁₃ := h) (h₂₂ := pullback.fst q V₁.ι) ?_ ?_
      (by rw [hhV]; exact isPullback_fst_map_fst p q h w V₁.ι)
    · have e1 : f' ≫ pullback.fst p V₁.ι = (h ⁻¹ᵁ D).ι := pullback.lift_fst _ _ _
      have e2 : u ≫ pullback.fst q V₁.ι = D.ι := pullback.lift_fst _ _ _
      rw [e1, e2]
      exact (isPullback_morphismRestrict h D).flip
    · apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, hhV, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
          pullback.lift_fst, morphismRestrict_ι]
      · rw [Category.assoc, Category.assoc, hhV, pullback.lift_snd, ← Category.assoc, pullback.lift_snd,
          pullback.lift_snd, Category.comp_id]
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion) sq hci

end ClosedImmersionRestrict

theorem solution
    {X Y Z : Scheme.{0}} (p : Z ⟶ Y) (q : X ⟶ Y) (h : Z ⟶ X) (w : h ≫ q = p)
    [IsProper p] [Flat p] [LocallyOfFinitePresentation p]
    [IsProper q] [Flat q] [LocallyOfFinitePresentation q]
    (y : Y) (hy : IsIso (pullback.map p (Y.fromSpecResidueField y) q (Y.fromSpecResidueField y) h (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp])))
    (V₁ : Y.Opens) (hyV₁ : y ∈ V₁)
    (hci : IsClosedImmersion (pullback.map p V₁.ι q V₁.ι h (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp])))
    (x : X) (hx : q.base x = y) :
    ∃ D : X.Opens, x ∈ D ∧ IsIso (h ∣_ D) := by
  classical
  subst hx

  obtain ⟨W, hWaff, hyW, hWV₁⟩ :=
    (TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens) hyV₁
  obtain ⟨U, hUaff, hxU, hUW⟩ :=
    (TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens) (show x ∈ q ⁻¹ᵁ W from hyW)
  have hUV₁ : U ≤ q ⁻¹ᵁ V₁ := hUW.trans (Scheme.Hom.preimage_mono q hWV₁)

  have hciD : ∀ D : X.Opens, D ≤ q ⁻¹ᵁ V₁ → IsClosedImmersion (h ∣_ D) :=
    ClosedImmersionRestrict.isClosedImmersion_morphismRestrict p q h w V₁ hci
  haveI : IsClosedImmersion (h ∣_ U) := hciD U hUV₁
  haveI : IsAffine (U : Scheme.{0}) := hUaff
  have hhU : IsAffineOpen (h ⁻¹ᵁ U) := isAffine_of_isAffineHom (h ∣_ U)

  letI algA : Algebra Γ(Y, W) Γ(X, U) := (q.appLE W U hUW).hom.toAlgebra
  letI algB : Algebra Γ(Y, W) Γ(Z, h ⁻¹ᵁ U) := (q.appLE W U hUW ≫ h.appLE U (h ⁻¹ᵁ U) le_rfl).hom.toAlgebra
  letI algK : Algebra Γ(Y, W) (Y.residueField (q.base x)) := (Y.evaluation W (q.base x) hyW).hom.toAlgebra
  let φ : Γ(X, U) →ₐ[Γ(Y, W)] Γ(Z, h ⁻¹ᵁ U) := AlgHom.mk (h.appLE U (h ⁻¹ᵁ U) le_rfl).hom (fun _ => rfl)

  have hφsurj : Function.Surjective φ := by
    haveI : IsAffine (U : Scheme.{0}) := hUaff
    have h0 : Function.Surjective ((h ∣_ U).app ⊤).hom :=
      Scheme.Hom.app_surjective (h ∣_ U) ⊤ (isAffineOpen_top _)
    rw [morphismRestrict_app'] at h0
    have h1 := (Scheme.Hom.appLE_congr h _ (Scheme.Opens.ι_image_top U)
      (by rw [Scheme.Hom.preimage_top, Scheme.Opens.ι_image_top])
      (fun g => Function.Surjective g.hom)).mp h0
    exact h1

  have hbij := AlgebraicGeometry.bijective_rTensor_residueField_appLE_of_isIso_pullbackMap_fromSpecResidueField
    p q h w (q.base x) hy W hWaff hyW U hUaff hUW hhU

  haveI : LocallyOfFinitePresentation (h ≫ q) := by rw [w]; infer_instance
  haveI : Flat (h ≫ q) := by rw [w]; infer_instance
  have hUW' : h ⁻¹ᵁ U ≤ (h ≫ q) ⁻¹ᵁ W := by
    rw [Scheme.Hom.comp_preimage]; exact Scheme.Hom.preimage_mono h hUW
  have hcomp : q.appLE W U hUW ≫ h.appLE U (h ⁻¹ᵁ U) le_rfl = (h ≫ q).appLE W (h ⁻¹ᵁ U) hUW' :=
    Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _
  haveI : Algebra.FinitePresentation Γ(Y, W) Γ(X, U) :=
    HasRingHomProperty.appLE @LocallyOfFinitePresentation q inferInstance ⟨W, hWaff⟩ ⟨U, hUaff⟩ hUW
  haveI : Algebra.FinitePresentation Γ(Y, W) Γ(Z, h ⁻¹ᵁ U) := by
    have := HasRingHomProperty.appLE @LocallyOfFinitePresentation (h ≫ q) inferInstance ⟨W, hWaff⟩ ⟨h ⁻¹ᵁ U, hhU⟩ hUW'
    rw [← hcomp] at this
    exact this
  haveI : Module.Flat Γ(Y, W) Γ(Z, h ⁻¹ᵁ U) := by
    have := HasRingHomProperty.appLE @Flat (h ≫ q) inferInstance ⟨W, hWaff⟩ ⟨h ⁻¹ᵁ U, hhU⟩ hUW'
    rw [← hcomp] at this
    exact this
  let J : Ideal Γ(X, U) := RingHom.ker φ.toRingHom
  have hJ : J.FG := Algebra.FinitePresentation.ker_fG_of_surjective φ hφsurj
  let e : (Γ(X, U) ⧸ J) ≃ₐ[Γ(Y, W)] Γ(Z, h ⁻¹ᵁ U) := Ideal.quotientKerAlgEquivOfSurjective hφsurj
  haveI : Module.Flat Γ(Y, W) (Γ(X, U) ⧸ J) := Module.Flat.of_linearEquiv e.toLinearEquiv

  let 𝔭 : Ideal Γ(X, U) := RingHom.ker (X.evaluation U x hxU).hom
  haveI : 𝔭.IsPrime := RingHom.ker_isPrime _
  have hK : RingHom.ker (algebraMap Γ(Y, W) (Y.residueField (q.base x))) = 𝔭.comap (algebraMap Γ(Y, W) Γ(X, U)) := by
    ext r
    simp only [RingHom.mem_ker, Ideal.mem_comap]
    show (Y.evaluation W (q.base x) hyW).hom r = 0 ↔
      (X.evaluation U x hxU).hom ((q.appLE W U hUW).hom r) = 0
    have hev : (X.evaluation U x hxU).hom ((q.appLE W U hUW).hom r) =
        (q.residueFieldMap x).hom ((Y.evaluation W (q.base x) hyW).hom r) := by
      rw [Scheme.evaluation_naturality_apply]
      simp only [Scheme.Hom.appLE, CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
      show (X.presheaf.map (homOfLE hUW).op ≫ X.evaluation U x hxU).hom ((q.app W).hom r) = _
      congr 2
      rw [← Scheme.germ_residue, ← Scheme.germ_residue, ← Category.assoc, TopCat.Presheaf.germ_res]
    rw [hev, map_eq_zero_iff _ (q.residueFieldMap x).hom.injective]
  have hinj : Function.Injective ((Ideal.Quotient.mkₐ Γ(Y, W) J).toLinearMap.rTensor (Y.residueField (q.base x))) := by
    have hfac : φ.toLinearMap = e.toAlgHom.toLinearMap ∘ₗ (Ideal.Quotient.mkₐ Γ(Y, W) J).toLinearMap := by
      ext a
      simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, e]
      rfl
    have h1 := hbij.1
    rw [hfac, LinearMap.rTensor_comp, LinearMap.coe_comp] at h1
    exact h1.of_comp
  obtain ⟨s, hs𝔭, hsJ⟩ :=
    Ideal.exists_notMem_and_forall_mul_eq_zero_of_flat_quotient_of_rTensor_injective J hJ 𝔭 hK hinj

  refine ⟨X.basicOpen s, ?_, ?_⟩
  · exact (X.evaluation_ne_zero_iff_mem_basicOpen x hxU s).mp hs𝔭
  · haveI : IsClosedImmersion (h ∣_ X.basicOpen s) := hciD _ ((X.basicOpen_le s).trans hUV₁)
    haveI : IsAffine (X.basicOpen s : Scheme.{0}) := hUaff.basicOpen s
    apply IsClosedImmersion.isIso_of_injective_of_isAffine

    set t : Γ(Z, h ⁻¹ᵁ U) := (h.appLE U (h ⁻¹ᵁ U) le_rfl).hom s with ht
    have hpre : h ⁻¹ᵁ X.basicOpen s = Z.basicOpen t := by
      rw [ht, Scheme.preimage_basicOpen, Scheme.Hom.app_eq_appLE]
    have hle : Z.basicOpen t ≤ h ⁻¹ᵁ X.basicOpen s := hpre.ge
    suffices hψ : Function.Injective (h.appLE (X.basicOpen s) (Z.basicOpen t) hle).hom by
      show Function.Injective ((h ∣_ X.basicOpen s).app ⊤).hom
      rw [morphismRestrict_app']
      exact (Scheme.Hom.appLE_congr h hle (Scheme.Opens.ι_image_top _).symm
        (by rw [Scheme.Hom.preimage_top, Scheme.Opens.ι_image_top, hpre])
        (fun g => Function.Injective g.hom)).mp hψ

    haveI hlocA : IsLocalization.Away s Γ(X, X.basicOpen s) := hUaff.isLocalization_basicOpen s
    haveI hlocB : IsLocalization.Away t Γ(Z, Z.basicOpen t) := hhU.isLocalization_basicOpen t
    set ψ := (h.appLE (X.basicOpen s) (Z.basicOpen t) hle).hom with hψdef
    have hnat : ∀ a : Γ(X, U), ψ (algebraMap Γ(X, U) Γ(X, X.basicOpen s) a) =
        algebraMap Γ(Z, h ⁻¹ᵁ U) Γ(Z, Z.basicOpen t) (φ a) := by
      intro a
      show (X.presheaf.map (homOfLE (X.basicOpen_le s)).op ≫ h.appLE (X.basicOpen s) (Z.basicOpen t) hle).hom a =
        (h.appLE U (h ⁻¹ᵁ U) le_rfl ≫ Z.presheaf.map (homOfLE (Z.basicOpen_le t)).op).hom a
      rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro z hz
    obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers s) z
    rw [IsLocalization.mk'_eq_zero_iff]

    have h1 : algebraMap Γ(Z, h ⁻¹ᵁ U) Γ(Z, Z.basicOpen t) (φ a) = 0 := by
      rw [← hnat]
      have h2 := IsLocalization.mk'_spec Γ(X, X.basicOpen s) a (⟨s ^ n, n, rfl⟩ : Submonoid.powers s)
      rw [← h2, map_mul, hz, zero_mul]
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers t) Γ(Z, Z.basicOpen t) (φ a)).mp h1

    have h3 : φ (s ^ m * a) = 0 := by
      rw [map_mul, map_pow]
      exact hm
    have h4 : s ^ m * a ∈ J := by
      rw [RingHom.mem_ker]
      exact h3
    refine ⟨⟨s ^ (m + 1), m + 1, rfl⟩, ?_⟩
    show s ^ (m + 1) * a = 0
    rw [pow_succ', mul_assoc]
    exact hsJ _ h4
end S_AlgebraicGeometry_exists_mem_and_isIso_morphismRestrict_of_isClosedImmersion_pullbackMap_opens_of_isIso_pullbackMap_fromSpecResidueField
end FermatProofs
end
section

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.exists_mem_and_isIso_morphismRestrict_of_isClosedImmersion_pullbackMap_opens_of_isIso_pullbackMap_fromSpecResidueField
    {X Y Z : Scheme.{0}} (p : Z ⟶ Y) (q : X ⟶ Y) (h : Z ⟶ X) (w : h ≫ q = p)
    [IsProper p] [Flat p] [LocallyOfFinitePresentation p]
    [IsProper q] [Flat q] [LocallyOfFinitePresentation q]
    (y : Y) (hy : IsIso (pullback.map p (Y.fromSpecResidueField y) q (Y.fromSpecResidueField y) h (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp])))
    (V₁ : Y.Opens) (hyV₁ : y ∈ V₁)
    (hci : IsClosedImmersion (pullback.map p V₁.ι q V₁.ι h (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp])))
    (x : X) (hx : q.base x = y) :
    ∃ D : X.Opens, x ∈ D ∧ IsIso (h ∣_ D) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_mem_and_isIso_morphismRestrict_of_isClosedImmersion_pullbackMap_opens_of_isIso_pullbackMap_fromSpecResidueField.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_exists_mem_and_isIso_pullbackMap_opens_of_forall_exists_isIso_morphismRestrict

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace PullbackMapOpensIso

theorem exists_mem_and_preimage_le_of_isClosedMap {X Y : Scheme.{0}} (q : X ⟶ Y)
    (hq : IsClosedMap q.base) (y : Y) (W : X.Opens) (hW : ∀ x : X, q.base x = y → x ∈ W) :
    ∃ V : Y.Opens, y ∈ V ∧ q ⁻¹ᵁ V ≤ W := by
  refine ⟨⟨(q.base '' (W : Set X)ᶜ)ᶜ, (hq _ W.isOpen.isClosed_compl).isOpen_compl⟩, ?_, ?_⟩
  · rintro ⟨x, hx, hxy⟩
    exact hx (hW x hxy)
  · intro x hx
    by_contra hxW
    exact hx ⟨x, hxW, rfl⟩

theorem isPullback_fst_map_fst {X Y Z W : Scheme.{0}} (p : Z ⟶ Y) (q : X ⟶ Y) (h : Z ⟶ X)
    (w : h ≫ q = p) (g : W ⟶ Y) :
    IsPullback (pullback.fst p g)
      (pullback.map p g q g h (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp]))
      h (pullback.fst q g) := by
  refine IsPullback.of_bot (v₂₁ := pullback.snd q g) (v₂₂ := q) (h₃₁ := g) ?_ ?_
    (IsPullback.of_hasPullback q g)
  · have e1 : pullback.map p g q g h (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp]) ≫ pullback.snd q g =
        pullback.snd p g := by rw [pullback.lift_snd, Category.comp_id]
    rw [e1, w]
    exact IsPullback.of_hasPullback p g
  · rw [pullback.lift_fst]

end PullbackMapOpensIso

theorem solution
    {X Y Z : Scheme.{0}} (p : Z ⟶ Y) (q : X ⟶ Y) (h : Z ⟶ X) (w : h ≫ q = p)
    [IsProper p] [Flat p] [LocallyOfFinitePresentation p]
    [IsProper q] [Flat q] [LocallyOfFinitePresentation q]
    (y : Y) (hD : ∀ x : X, q.base x = y → ∃ D : X.Opens, x ∈ D ∧ IsIso (h ∣_ D)) :
    ∃ V : Y.Opens, y ∈ V ∧
      IsIso (pullback.map p V.ι q V.ι h (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp])) := by
  classical

  choose D hxD hDi using fun x : {x : X // q.base x = y} => hD x.1 x.2
  let W : X.Opens := ⨆ x : {x : X // q.base x = y}, D x
  have hW : ∀ x : X, q.base x = y → x ∈ W := fun x hx =>
    TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxD ⟨x, hx⟩⟩

  obtain ⟨V, hyV, hVW⟩ := PullbackMapOpensIso.exists_mem_and_preimage_le_of_isClosedMap q q.isClosedMap y W hW
  refine ⟨V, hyV, ?_⟩

  set hV := pullback.map p V.ι q V.ι h (𝟙 _) (𝟙 _)
      (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp]) with hhV
  let E : {x : X // q.base x = y} → (pullback q V.ι).Opens := fun x => pullback.fst q V.ι ⁻¹ᵁ D x
  have hcover : ⨆ x, E x = ⊤ := by
    refine top_unique fun z _ => ?_
    rw [TopologicalSpace.Opens.mem_iSup]
    have hz : pullback.fst q V.ι z ∈ W := by
      apply hVW
      show q.base (pullback.fst q V.ι z) ∈ V
      rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
      exact (pullback.snd q V.ι z).2
    obtain ⟨x, hx⟩ := TopologicalSpace.Opens.mem_iSup.mp hz
    exact ⟨x, hx⟩
  rw [← MorphismProperty.isomorphisms.iff]
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme) E hcover fun x => ?_

  have sq2 : IsPullback (pullback.fst p V.ι) hV h (pullback.fst q V.ι) := by
    rw [hhV]; exact PullbackMapOpensIso.isPullback_fst_map_fst p q h w V.ι
  have big : IsPullback (hV ∣_ E x) ((hV ⁻¹ᵁ E x).ι ≫ pullback.fst p V.ι) ((E x).ι ≫ pullback.fst q V.ι) h :=
    (isPullback_morphismRestrict hV (E x)).paste_vert sq2.flip
  have hsubE : Set.range ((E x).ι ≫ pullback.fst q V.ι).base ⊆ Set.range (D x).ι.base := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact z.2
  let u : ((E x : (pullback q V.ι).Opens) : Scheme.{0}) ⟶ (D x : X.Opens) :=
    IsOpenImmersion.lift (D x).ι ((E x).ι ≫ pullback.fst q V.ι) hsubE
  have hu : u ≫ (D x).ι = (E x).ι ≫ pullback.fst q V.ι := IsOpenImmersion.lift_fac _ _ _
  have hsubF : Set.range ((hV ⁻¹ᵁ E x).ι ≫ pullback.fst p V.ι).base ⊆ Set.range (h ⁻¹ᵁ D x).ι.base := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    show h.base (((hV ⁻¹ᵁ E x).ι ≫ pullback.fst p V.ι).base z) ∈ D x
    have key : ((hV ⁻¹ᵁ E x).ι ≫ pullback.fst p V.ι) ≫ h = (hV ∣_ E x) ≫ (E x).ι ≫ pullback.fst q V.ι :=
      big.w.symm
    rw [← Scheme.Hom.comp_apply, key, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    exact ((hV ∣_ E x).base z).2
  let f' : ((hV ⁻¹ᵁ E x : (pullback p V.ι).Opens) : Scheme.{0}) ⟶ (h ⁻¹ᵁ D x : Z.Opens) :=
    IsOpenImmersion.lift (h ⁻¹ᵁ D x).ι ((hV ⁻¹ᵁ E x).ι ≫ pullback.fst p V.ι) hsubF
  have hf' : f' ≫ (h ⁻¹ᵁ D x).ι = (hV ⁻¹ᵁ E x).ι ≫ pullback.fst p V.ι := IsOpenImmersion.lift_fac _ _ _
  have sq : IsPullback f' (hV ∣_ E x) (h ∣_ D x) u := by
    refine IsPullback.of_right (h₁₂ := (h ⁻¹ᵁ D x).ι) (v₁₃ := h) (h₂₂ := (D x).ι) ?_ ?_
      (isPullback_morphismRestrict h (D x)).flip
    · rw [hf', hu]; exact big.flip
    · have hVfst : hV ≫ pullback.fst q V.ι = pullback.fst p V.ι ≫ h := by rw [hhV, pullback.lift_fst]
      rw [← cancel_mono (D x).ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hf', Category.assoc,
        Category.assoc, hu, ← Category.assoc (hV ∣_ E x), morphismRestrict_ι, Category.assoc, hVfst]
  haveI := hDi x
  exact MorphismProperty.of_isPullback (P := MorphismProperty.isomorphisms Scheme) sq
    ((MorphismProperty.isomorphisms.iff _).mpr inferInstance)
end S_AlgebraicGeometry_exists_mem_and_isIso_pullbackMap_opens_of_forall_exists_isIso_morphismRestrict
end FermatProofs
end
section

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.exists_mem_and_isIso_pullbackMap_opens_of_forall_exists_isIso_morphismRestrict
    {X Y Z : Scheme.{0}} (p : Z ⟶ Y) (q : X ⟶ Y) (h : Z ⟶ X) (w : h ≫ q = p)
    [IsProper p] [Flat p] [LocallyOfFinitePresentation p]
    [IsProper q] [Flat q] [LocallyOfFinitePresentation q]
    (y : Y) (hD : ∀ x : X, q.base x = y → ∃ D : X.Opens, x ∈ D ∧ IsIso (h ∣_ D)) :
    ∃ V : Y.Opens, y ∈ V ∧
      IsIso (pullback.map p V.ι q V.ι h (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp])) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_mem_and_isIso_pullbackMap_opens_of_forall_exists_isIso_morphismRestrict.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_exists_mem_and_isIso_pullbackMap_opens_of_isClosedImmersion_pullbackMap_opens

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem solution
    {X Y Z : Scheme.{0}} (p : Z ⟶ Y) (q : X ⟶ Y) (h : Z ⟶ X) (w : h ≫ q = p)
    [IsProper p] [Flat p] [LocallyOfFinitePresentation p]
    [IsProper q] [Flat q] [LocallyOfFinitePresentation q]
    (y : Y) (hy : IsIso (pullback.map p (Y.fromSpecResidueField y) q (Y.fromSpecResidueField y) h (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp])))
    (V₁ : Y.Opens) (hyV₁ : y ∈ V₁)
    (hci : IsClosedImmersion (pullback.map p V₁.ι q V₁.ι h (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp]))) :
    ∃ V : Y.Opens, y ∈ V ∧
      IsIso (pullback.map p V.ι q V.ι h (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp])) := by
  exact AlgebraicGeometry.exists_mem_and_isIso_pullbackMap_opens_of_forall_exists_isIso_morphismRestrict p q h w y
    (fun x hx =>
      AlgebraicGeometry.exists_mem_and_isIso_morphismRestrict_of_isClosedImmersion_pullbackMap_opens_of_isIso_pullbackMap_fromSpecResidueField
        p q h w y hy V₁ hyV₁ hci x hx)
end S_AlgebraicGeometry_exists_mem_and_isIso_pullbackMap_opens_of_isClosedImmersion_pullbackMap_opens
end FermatProofs
end
section

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.exists_mem_and_isIso_pullbackMap_opens_of_isClosedImmersion_pullbackMap_opens
    {X Y Z : Scheme.{0}} (p : Z ⟶ Y) (q : X ⟶ Y) (h : Z ⟶ X) (w : h ≫ q = p)
    [IsProper p] [Flat p] [LocallyOfFinitePresentation p]
    [IsProper q] [Flat q] [LocallyOfFinitePresentation q]
    (y : Y) (hy : IsIso (pullback.map p (Y.fromSpecResidueField y) q (Y.fromSpecResidueField y) h (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp])))
    (V₁ : Y.Opens) (hyV₁ : y ∈ V₁)
    (hci : IsClosedImmersion (pullback.map p V₁.ι q V₁.ι h (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp]))) :
    ∃ V : Y.Opens, y ∈ V ∧
      IsIso (pullback.map p V.ι q V.ι h (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp])) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_mem_and_isIso_pullbackMap_opens_of_isClosedImmersion_pullbackMap_opens.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_exists_mem_and_isIso_pullbackMap_opens_of_isIso_pullbackMap_fromSpecResidueField

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem solution
    {X Y Z : Scheme.{0}} (p : Z ⟶ Y) (q : X ⟶ Y) (h : Z ⟶ X) (w : h ≫ q = p)
    [IsProper p] [Flat p] [LocallyOfFinitePresentation p]
    [IsProper q] [Flat q] [LocallyOfFinitePresentation q]
    (y : Y) (hy : IsIso (pullback.map p (Y.fromSpecResidueField y) q (Y.fromSpecResidueField y) h (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp]))) :
    ∃ V : Y.Opens, y ∈ V ∧
      IsIso (pullback.map p V.ι q V.ι h (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp])) := by
  obtain ⟨V₁, hyV₁, hci⟩ :=
    AlgebraicGeometry.exists_mem_and_isClosedImmersion_pullbackMap_opens_of_isIso_pullbackMap_fromSpecResidueField
      p q h w y hy
  exact AlgebraicGeometry.exists_mem_and_isIso_pullbackMap_opens_of_isClosedImmersion_pullbackMap_opens
    p q h w y hy V₁ hyV₁ hci
end S_AlgebraicGeometry_exists_mem_and_isIso_pullbackMap_opens_of_isIso_pullbackMap_fromSpecResidueField
end FermatProofs
end
section

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.exists_mem_and_isIso_pullbackMap_opens_of_isIso_pullbackMap_fromSpecResidueField
    {X Y Z : Scheme.{0}} (p : Z ⟶ Y) (q : X ⟶ Y) (h : Z ⟶ X) (w : h ≫ q = p)
    [IsProper p] [Flat p] [LocallyOfFinitePresentation p]
    [IsProper q] [Flat q] [LocallyOfFinitePresentation q]
    (y : Y) (hy : IsIso (pullback.map p (Y.fromSpecResidueField y) q (Y.fromSpecResidueField y) h (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp]))) :
    ∃ V : Y.Opens, y ∈ V ∧
      IsIso (pullback.map p V.ι q V.ι h (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp])) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_mem_and_isIso_pullbackMap_opens_of_isIso_pullbackMap_fromSpecResidueField.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_isIso_pullbackMap_fromSpecResidueField_of_isIso_pullbackMap_opens

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace PullbackMapOpensIso

theorem isIso_pullbackMap_of_fac {X Y Z W W' : Scheme.{0}} (p : Z ⟶ Y) (q : X ⟶ Y) (h : Z ⟶ X)
    (w : h ≫ q = p) (i : W' ⟶ Y) (g : W ⟶ Y) (j : W ⟶ W') (hj : j ≫ i = g)
    (hi : IsIso (pullback.map p i q i h (𝟙 _) (𝟙 _)
      (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp]))) :
    IsIso (pullback.map p g q g h (𝟙 _) (𝟙 _)
      (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp])) := by
  set HI := pullback.map p i q i h (𝟙 _) (𝟙 _)
      (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp]) with hHI
  have F1 : inv HI ≫ pullback.fst p i ≫ h = pullback.fst q i := by
    rw [IsIso.inv_comp_eq, hHI, pullback.lift_fst]
  have F2 : inv HI ≫ pullback.snd p i = pullback.snd q i := by
    rw [IsIso.inv_comp_eq, hHI, pullback.lift_snd, Category.comp_id]
  let mapX : pullback q g ⟶ pullback q i :=
    pullback.map q g q i (𝟙 X) j (𝟙 Y) (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, hj])
  let mapZ : pullback p g ⟶ pullback p i :=
    pullback.map p g p i (𝟙 Z) j (𝟙 Y) (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, hj])
  let z : pullback q g ⟶ Z := mapX ≫ inv HI ≫ pullback.fst p i
  have hz : z ≫ p = pullback.snd q g ≫ g := by
    simp only [z, Category.assoc, pullback.condition]
    rw [← Category.assoc (inv HI), F2]
    simp only [mapX, pullback.lift_snd_assoc, Category.assoc, hj]
  refine ⟨⟨pullback.lift z (pullback.snd q g) hz, ?_, ?_⟩⟩
  ·
    have hsq : pullback.map p g q g h (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp]) ≫ mapX = mapZ ≫ HI := by
      apply pullback.hom_ext
      · simp only [mapX, mapZ, hHI, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
          Category.comp_id]
      · simp only [mapX, mapZ, hHI, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
          Category.comp_id]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp (pullback.fst p g)]
      simp only [z]
      rw [← Category.assoc, hsq, Category.assoc, IsIso.hom_inv_id_assoc]
      simp only [mapZ, pullback.lift_fst, Category.comp_id]
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp (pullback.snd p g), pullback.lift_snd,
        Category.comp_id]
  ·
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
        Category.id_comp (pullback.fst q g)]
      simp only [z, Category.assoc]
      rw [F1]
      simp only [mapX, pullback.lift_fst, Category.comp_id]
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id, pullback.lift_snd,
        Category.id_comp (pullback.snd q g)]

end PullbackMapOpensIso

theorem solution
    {X Y Z : Scheme.{0}} (p : Z ⟶ Y) (q : X ⟶ Y) (h : Z ⟶ X) (w : h ≫ q = p)
    (V : Y.Opens) (y : Y) (hy : y ∈ V)
    (hV : IsIso (pullback.map p V.ι q V.ι h (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp]))) :
    IsIso (pullback.map p (Y.fromSpecResidueField y) q (Y.fromSpecResidueField y) h (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp])) := by
  have hsub : Set.range (Y.fromSpecResidueField y).base ⊆ Set.range V.ι.base := by
    rw [Scheme.range_fromSpecResidueField, Scheme.Opens.range_ι, Set.singleton_subset_iff]
    exact hy
  exact PullbackMapOpensIso.isIso_pullbackMap_of_fac p q h w V.ι (Y.fromSpecResidueField y)
    (IsOpenImmersion.lift V.ι (Y.fromSpecResidueField y) hsub) (IsOpenImmersion.lift_fac _ _ _) hV
end S_AlgebraicGeometry_isIso_pullbackMap_fromSpecResidueField_of_isIso_pullbackMap_opens
end FermatProofs
end
section

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.isIso_pullbackMap_fromSpecResidueField_of_isIso_pullbackMap_opens
    {X Y Z : Scheme.{0}} (p : Z ⟶ Y) (q : X ⟶ Y) (h : Z ⟶ X) (w : h ≫ q = p)
    (V : Y.Opens) (y : Y) (hy : y ∈ V)
    (hV : IsIso (pullback.map p V.ι q V.ι h (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp]))) :
    IsIso (pullback.map p (Y.fromSpecResidueField y) q (Y.fromSpecResidueField y) h (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp])) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_isIso_pullbackMap_fromSpecResidueField_of_isIso_pullbackMap_opens.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_isIso_pullbackMap_opens_of_forall_exists_le_isIso_pullbackMap_opens

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace PullbackMapOpensIso

theorem isPullback_snd_map {X Y W W' : Scheme.{0}} (q : X ⟶ Y) (i : W' ⟶ Y) (g : W ⟶ Y) (j : W ⟶ W')
    (hj : j ≫ i = g) :
    IsPullback (pullback.snd q g)
      (pullback.map q g q i (𝟙 X) j (𝟙 Y) (by rw [Category.comp_id, Category.id_comp])
        (by rw [Category.comp_id, hj]))
      j (pullback.snd q i) := by
  refine IsPullback.of_bot (v₂₁ := pullback.fst q i) (v₂₂ := i) (h₃₁ := q) ?_ ?_
    (IsPullback.of_hasPullback q i).flip
  · have e1 : pullback.map q g q i (𝟙 X) j (𝟙 Y) (by rw [Category.comp_id, Category.id_comp])
          (by rw [Category.comp_id, hj]) ≫ pullback.fst q i = pullback.fst q g := by
      rw [pullback.lift_fst, Category.comp_id]
    rw [e1, hj]
    exact (IsPullback.of_hasPullback q g).flip
  · rw [pullback.lift_snd]

theorem isPullback_map_map {X Y Z W W' : Scheme.{0}} (p : Z ⟶ Y) (q : X ⟶ Y) (h : Z ⟶ X)
    (w : h ≫ q = p) (i : W' ⟶ Y) (g : W ⟶ Y) (j : W ⟶ W') (hj : j ≫ i = g) :
    IsPullback
      (pullback.map p g p i (𝟙 Z) j (𝟙 Y) (by rw [Category.comp_id, Category.id_comp])
        (by rw [Category.comp_id, hj]))
      (pullback.map p g q g h (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp]))
      (pullback.map p i q i h (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp]))
      (pullback.map q g q i (𝟙 X) j (𝟙 Y) (by rw [Category.comp_id, Category.id_comp])
        (by rw [Category.comp_id, hj])) := by
  apply IsPullback.flip
  refine IsPullback.of_right (h₁₂ := pullback.snd q g) (v₁₃ := j) (h₂₂ := pullback.snd q i) ?_ ?_
    (isPullback_snd_map q i g j hj)
  · have e1 : pullback.map p g q g h (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp]) ≫ pullback.snd q g =
        pullback.snd p g := by rw [pullback.lift_snd, Category.comp_id]
    have e2 : pullback.map p i q i h (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp]) ≫ pullback.snd q i =
        pullback.snd p i := by rw [pullback.lift_snd, Category.comp_id]
    rw [e1, e2]
    exact isPullback_snd_map p i g j hj
  · apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.comp_id]
    · simp only [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Category.comp_id]

end PullbackMapOpensIso

theorem solution
    {X Y Z : Scheme.{0}} (p : Z ⟶ Y) (q : X ⟶ Y) (h : Z ⟶ X) (w : h ≫ q = p)
    (U : Y.Opens)
    (hU : ∀ y ∈ U, ∃ V : Y.Opens, y ∈ V ∧ V ≤ U ∧
      IsIso (pullback.map p V.ι q V.ι h (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp]))) :
    IsIso (pullback.map p U.ι q U.ι h (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp])) := by

  have hU' : ∀ y : U, ∃ V : Y.Opens, (y : Y) ∈ V ∧ V ≤ U ∧
      IsIso (pullback.map p V.ι q V.ι h (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp])) :=
    fun y => hU y y.2
  choose V hyV hVU hVi using hU'

  let mX : ∀ y : U, pullback q (V y).ι ⟶ pullback q U.ι := fun y =>
    pullback.map q (V y).ι q U.ι (𝟙 X) (Y.homOfLE (hVU y)) (𝟙 Y)
      (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, Scheme.homOfLE_ι])
  haveI hmX : ∀ y : U, IsOpenImmersion (mX y) := fun y =>
    MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (PullbackMapOpensIso.isPullback_snd_map q U.ι (V y).ι (Y.homOfLE (hVU y)) (Scheme.homOfLE_ι _ _)) inferInstance
  have hcover : ⨆ y : U, (mX y).opensRange = ⊤ := by
    refine top_unique fun x _ => ?_
    rw [TopologicalSpace.Opens.mem_iSup]
    refine ⟨pullback.snd q U.ι x, ?_⟩
    show x ∈ Set.range (mX (pullback.snd q U.ι x))
    rw [Scheme.Pullback.range_map]
    refine ⟨⟨pullback.fst q U.ι x, by simp⟩, ?_⟩
    refine ⟨⟨(pullback.snd q U.ι x).1, hyV _⟩, ?_⟩
    show (Y.homOfLE (hVU (pullback.snd q U.ι x))) ⟨_, hyV _⟩ = pullback.snd q U.ι x
    rw [Scheme.homOfLE_apply']
    rfl

  rw [← MorphismProperty.isomorphisms.iff]
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme) _ hcover fun y => ?_
  refine ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff (morphismRestrictOpensRange _ (mX y))).mpr ?_
  rw [MorphismProperty.isomorphisms.iff]

  have sq := (PullbackMapOpensIso.isPullback_map_map p q h w U.ι (V y).ι (Y.homOfLE (hVU y)) (Scheme.homOfLE_ι _ _))
  have e : pullback.snd (pullback.map p U.ι q U.ι h (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp])) (mX y) =
      sq.isoPullback.inv ≫ pullback.map p (V y).ι q (V y).ι h (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp]) := by
    rw [Iso.eq_inv_comp]
    exact sq.isoPullback_hom_snd
  haveI := hVi y
  rw [e]
  infer_instance
end S_AlgebraicGeometry_isIso_pullbackMap_opens_of_forall_exists_le_isIso_pullbackMap_opens
end FermatProofs
end
section

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.isIso_pullbackMap_opens_of_forall_exists_le_isIso_pullbackMap_opens
    {X Y Z : Scheme.{0}} (p : Z ⟶ Y) (q : X ⟶ Y) (h : Z ⟶ X) (w : h ≫ q = p)
    (U : Y.Opens)
    (hU : ∀ y ∈ U, ∃ V : Y.Opens, y ∈ V ∧ V ≤ U ∧
      IsIso (pullback.map p V.ι q V.ι h (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp]))) :
    IsIso (pullback.map p U.ι q U.ι h (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp])) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_isIso_pullbackMap_opens_of_forall_exists_le_isIso_pullbackMap_opens.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_exists_isOpen_mem_iff_isIso_fibre_and_isIso_restrict_of_isProper_of_isProper_of_flat

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem solution
    {X Y Z : Scheme.{0}} (p : Z ⟶ Y) (q : X ⟶ Y) (h : Z ⟶ X) (w : h ≫ q = p)
    [IsProper p] [Flat p] [LocallyOfFinitePresentation p]
    [IsProper q] [Flat q] [LocallyOfFinitePresentation q] :
    ∃ U : Y.Opens,
      (∀ y : Y, y ∈ (U : Set Y) ↔
        IsIso (pullback.map p (Y.fromSpecResidueField y) q (Y.fromSpecResidueField y) h (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp]))) ∧
      IsIso (pullback.map p U.ι q U.ι h (𝟙 _) (𝟙 _) (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp])) := by
  classical

  let U : Y.Opens := ⨆ V : {V : Y.Opens // IsIso (pullback.map p V.ι q V.ι h (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp]))}, V.1
  have hmem : ∀ y : Y, y ∈ U ↔ ∃ V : Y.Opens, y ∈ V ∧
      IsIso (pullback.map p V.ι q V.ι h (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp])) := by
    intro y
    simp only [U, TopologicalSpace.Opens.mem_iSup, Subtype.exists, exists_prop]
    exact ⟨fun ⟨V, hV, hyV⟩ => ⟨V, hyV, hV⟩, fun ⟨V, hyV, hV⟩ => ⟨V, hV, hyV⟩⟩
  have hle : ∀ V : Y.Opens, IsIso (pullback.map p V.ι q V.ι h (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp])) → V ≤ U := by
    intro V hV
    exact le_iSup (fun V : {V : Y.Opens // IsIso (pullback.map p V.ι q V.ι h (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp]))} => V.1) ⟨V, hV⟩
  refine ⟨U, fun y => ⟨fun hy => ?_, fun hy => ?_⟩, ?_⟩
  · obtain ⟨V, hyV, hV⟩ := (hmem y).mp hy
    exact AlgebraicGeometry.isIso_pullbackMap_fromSpecResidueField_of_isIso_pullbackMap_opens p q h w V y hyV hV
  · obtain ⟨V, hyV, hV⟩ :=
      AlgebraicGeometry.exists_mem_and_isIso_pullbackMap_opens_of_isIso_pullbackMap_fromSpecResidueField p q h w y hy
    exact (hmem y).mpr ⟨V, hyV, hV⟩
  · refine AlgebraicGeometry.isIso_pullbackMap_opens_of_forall_exists_le_isIso_pullbackMap_opens p q h w U ?_
    intro y hy
    obtain ⟨V, hyV, hV⟩ := (hmem y).mp hy
    exact ⟨V, hyV, hle V hV, hV⟩
end S_AlgebraicGeometry_exists_isOpen_mem_iff_isIso_fibre_and_isIso_restrict_of_isProper_of_isProper_of_flat
end FermatProofs
end
section

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.exists_isOpen_mem_iff_isIso_fibre_and_isIso_restrict_of_isProper_of_isProper_of_flat
    {X Y Z : Scheme.{0}} (p : Z ⟶ Y) (q : X ⟶ Y) (h : Z ⟶ X) (w : h ≫ q = p)
    [IsProper p] [Flat p] [LocallyOfFinitePresentation p]
    [IsProper q] [Flat q] [LocallyOfFinitePresentation q] :
    ∃ U : Y.Opens,
      (∀ y : Y, y ∈ (U : Set Y) ↔
        IsIso (pullback.map p (Y.fromSpecResidueField y) q (Y.fromSpecResidueField y) h (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp]))) ∧
      IsIso (pullback.map p U.ι q U.ι h (𝟙 _) (𝟙 _) (by rw [Category.comp_id, w]) (by rw [Category.comp_id, Category.id_comp])) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_isOpen_mem_iff_isIso_fibre_and_isIso_restrict_of_isProper_of_isProper_of_flat.solution
end
