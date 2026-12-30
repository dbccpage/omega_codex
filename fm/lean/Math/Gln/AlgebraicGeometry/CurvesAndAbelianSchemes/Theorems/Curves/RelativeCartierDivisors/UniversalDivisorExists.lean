import Mathlib.AlgebraicGeometry.Sites.BigZariski
import Mathlib.AlgebraicGeometry.Cover.Open
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CartierDivisors.Functor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.IdealSheaves.OpenCoverGluing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.IdealSheaves.OpenCoverExtensionality
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Mathlib.AlgebraicGeometry.Sites.Representability
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CartierDivisors.SupportedIn
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CartierDivisors.SumOfPoints
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RelativeCartierDivisors.SplittingCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RelativeCartierDivisors.SumOfSections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.IdealSheaves.GraphIdealProductPullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.CategoryTheory.MorphismProperty.WidePullbackBase
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Integral
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CartierDivisors.RelativeEffective
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.IdealSheaves.ComapInjectiveFaithfullyFlat
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Quotients.AffineFiniteFlatEquivalenceRelation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CartierDivisors.Restriction
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
section
namespace FermatProofs.S_AlgebraicGeometry_RelEffCartierDiv_isSheaf_functor

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_RelEffCartierDiv_isSheaf_functor.AlgebraicGeometry"

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.zariskiTopology Scheme.IdealSheafData.comap_comp Scheme.Hom IsFinite Scheme.exists_preimage_of_isPullback IsZariskiLocalAtTarget Scheme IsOpenImmersion Scheme.OpenCover Scheme.Cover.pullbackHom Flat Scheme.Hom.finrank_of_isPullback IsZariskiLocalAtTarget.iff_of_openCover Scheme.exists_cover_of_mem_pretopology Scheme.Cover.mkOfCovers Scheme.Cover.hom_ext LocallyOfFinitePresentation Scheme.IdealSheafData.comapIso_hom_fst Scheme.IdealSheafData Scheme.Cover RelEffCartierDiv.functor RelEffCartierDiv RelEffCartierDiv.ext mapOnProdOver mapOnProdOver_fst mapOnProdOver_snd isPullback_mapOnProdOver RelEffCartierDiv.I Scheme.IdealSheafData.exists_comap_eq_of_openCover Scheme.IdealSheafData.eq_of_forall_comap_openCover_eq"
namespace RelEffCartierDiv
p2m_export "AlgebraicGeometry.RelEffCartierDiv" "pullbackAlong_heq functor functor_map_apply ext pullbackAlong I mk flat isFinite finrank_eq locallyOfFinitePresentation"
namespace SheafProof
p2m_open "AlgebraicGeometry.RelEffCartierDiv AlgebraicGeometry"

variable {𝒞 S : Scheme.{u}} (f : 𝒞 ⟶ S) (r : ℕ)

noncomputable def prodCover {T : Scheme.{u}} (g : T ⟶ S) (𝒰 : T.OpenCover) (gi : ∀ i, 𝒰.X i ⟶ S)
    (hgi : ∀ i, 𝒰.f i ≫ g = gi i) : (pullback f g).OpenCover :=
  Scheme.Cover.mkOfCovers 𝒰.I₀ (fun i => pullback f (gi i))
    (fun i => mapOnProdOver f (𝒰.f i) (hgi i))
    (fun z => by
      obtain ⟨y, hy⟩ := 𝒰.covers (pullback.snd f g z)
      obtain ⟨w, hw, -⟩ := Scheme.exists_preimage_of_isPullback
        (isPullback_mapOnProdOver f (𝒰.f _) (hgi _)) z y hy.symm
      exact ⟨_, w, hw⟩)
    (fun i => MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (isPullback_mapOnProdOver f (𝒰.f i) (hgi i)).flip inferInstance)

@[scoped simp] lemma prodCover_f {T : Scheme.{u}} (g : T ⟶ S) (𝒰 : T.OpenCover) (gi : ∀ i, 𝒰.X i ⟶ S)
    (hgi : ∀ i, 𝒰.f i ≫ g = gi i) (i : 𝒰.I₀) :
    (prodCover f g 𝒰 gi hgi).f i = mapOnProdOver f (𝒰.f i) (hgi i) := rfl

set_option backward.isDefEq.respectTransparency false in
open _root_.CategoryTheory.Presieve in
theorem isSheaf : Presieve.IsSheaf Scheme.zariskiTopology (RelEffCartierDiv.functor f r) := by
  rw [Precoverage.isSheaf_toGrothendieck_iff_of_isStableUnderBaseChange]
  rintro T R hR x hx
  obtain ⟨(𝒰 : Scheme.OpenCover T), rfl⟩ := Scheme.exists_cover_of_mem_pretopology hR

  let gi : ∀ i, 𝒰.X i ⟶ S := fun i => (x (𝒰.f i) (.mk i)).1
  let Di : ∀ i, RelEffCartierDiv f r (gi i) := fun i => (x (𝒰.f i) (.mk i)).2

  have hcompat : ∀ {i j : 𝒰.I₀} {V : Scheme.{u}} (a : V ⟶ 𝒰.X i) (b : V ⟶ 𝒰.X j)
      (hab : a ≫ 𝒰.f i = b ≫ 𝒰.f j),
      (RelEffCartierDiv.functor f r).map a.op (x (𝒰.f i) (.mk i)) =
        (RelEffCartierDiv.functor f r).map b.op (x (𝒰.f j) (.mk j)) :=
    fun a b hab => hx a b (.mk _) (.mk _) hab

  have hgcompat : ∀ i j, pullback.fst (𝒰.f i) (𝒰.f j) ≫ gi i = pullback.snd _ _ ≫ gi j := by
    intro i j
    have := congrArg Sigma.fst (hcompat (pullback.fst (𝒰.f i) (𝒰.f j)) (pullback.snd _ _)
      pullback.condition)
    simpa [functor_map_apply] using this
  let g : T ⟶ S := 𝒰.glueMorphisms gi hgcompat
  have hgi : ∀ i, 𝒰.f i ≫ g = gi i := fun i => 𝒰.ι_glueMorphisms gi hgcompat i

  let 𝒱 := prodCover f g 𝒰 gi hgi
  have hIcompat : ∀ ⦃i j : 𝒰.I₀⦄ ⦃V : Scheme.{u}⦄ (a : V ⟶ 𝒱.X i) (b : V ⟶ 𝒱.X j),
      a ≫ 𝒱.f i = b ≫ 𝒱.f j → (Di i).I.comap a = (Di j).I.comap b := by
    intro i j V a b hab
    let gi' : V ⟶ 𝒰.X i := a ≫ pullback.snd f (gi i)
    let gj' : V ⟶ 𝒰.X j := b ≫ pullback.snd f (gi j)
    have hab' : gi' ≫ 𝒰.f i = gj' ≫ 𝒰.f j := by
      have := congrArg (· ≫ pullback.snd f g) hab
      simpa [𝒱, gi', gj', mapOnProdOver_snd] using this
    have hc := hcompat gi' gj' hab'
    rw [functor_map_apply, functor_map_apply] at hc
    have hk : gi' ≫ gi i = gj' ≫ gi j := congrArg Sigma.fst hc
    have hIk : ((Di i).pullbackAlong gi' hk).I = ((Di j).pullbackAlong gj' rfl).I := by
      have h2 := (Sigma.ext_iff.mp hc).2
      exact congrArg RelEffCartierDiv.I
        (eq_of_heq (((Di i).pullbackAlong_heq gi' hk rfl).trans h2))

    have hfst : a ≫ pullback.fst f (gi i) = b ≫ pullback.fst f (gi j) := by
      have := congrArg (· ≫ pullback.fst f g) hab
      simpa [𝒱, mapOnProdOver_fst] using this
    let γ : V ⟶ pullback f (gj' ≫ gi j) := pullback.lift (a ≫ pullback.fst f (gi i)) (𝟙 V)
      (by rw [Category.assoc, pullback.condition, Category.id_comp, ← Category.assoc]; exact hk)
    have ha : a = γ ≫ mapOnProdOver f gi' hk := by
      apply pullback.hom_ext
      · simp [γ, mapOnProdOver_fst]; try erw [Category.id_comp]
      · simp [γ, gi', mapOnProdOver_snd]; try erw [Category.id_comp]
    have hb : b = γ ≫ mapOnProdOver f gj' rfl := by
      apply pullback.hom_ext
      · simp [γ, mapOnProdOver_fst, hfst]; try erw [Category.id_comp]
      · simp [γ, gj', mapOnProdOver_snd]; try erw [Category.id_comp]
    rw [ha, hb, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]
    change ((Di i).pullbackAlong gi' hk).I.comap γ = ((Di j).pullbackAlong gj' rfl).I.comap γ
    rw [hIk]
  obtain ⟨I₀, hI₀⟩ := Scheme.IdealSheafData.exists_comap_eq_of_openCover 𝒱 (fun i => (Di i).I) hIcompat

  let q := I₀.subschemeι ≫ pullback.snd f g
  have Hsq : ∀ i, ∃ (t : (Di i).I.subscheme ⟶ I₀.subscheme),
      IsPullback t ((Di i).I.subschemeι ≫ pullback.snd f (gi i)) q (𝒰.f i) := by
    intro i
    rw [← hI₀ i]
    refine ⟨(I₀.comapIso (𝒱.f i)).hom ≫ pullback.snd _ _, ?_⟩
    have A : IsPullback ((I₀.comap (𝒱.f i)).subschemeι)
        ((I₀.comapIso (𝒱.f i)).hom ≫ pullback.snd _ _) (𝒱.f i) I₀.subschemeι := by
      refine IsPullback.of_iso (IsPullback.of_hasPullback (𝒱.f i) I₀.subschemeι)
        (I₀.comapIso (𝒱.f i)).symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
      · simp [← Scheme.IdealSheafData.comapIso_hom_fst]
      · rw [Iso.symm_hom, Iso.inv_hom_id_assoc, Iso.refl_hom, Category.comp_id]
      · simp
      · simp
    exact A.flip.paste_vert (isPullback_mapOnProdOver f (𝒰.f i) (hgi i))

  have hfin : IsFinite q := by
    rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @IsFinite) 𝒰]
    intro i
    obtain ⟨t, Hi⟩ := Hsq i
    have := (Di i).isFinite
    dsimp [Scheme.Cover.pullbackHom]
    rw [← Hi.isoPullback_inv_snd]
    infer_instance
  have hflat : Flat q := by
    rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @Flat) 𝒰]
    intro i
    obtain ⟨t, Hi⟩ := Hsq i
    have := (Di i).flat
    dsimp [Scheme.Cover.pullbackHom]
    rw [← Hi.isoPullback_inv_snd]
    infer_instance
  have hlfp : LocallyOfFinitePresentation q := by
    rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @LocallyOfFinitePresentation) 𝒰]
    intro i
    obtain ⟨t, Hi⟩ := Hsq i
    have := (Di i).locallyOfFinitePresentation
    dsimp [Scheme.Cover.pullbackHom]
    rw [← Hi.isoPullback_inv_snd]
    infer_instance
  have hrank : ∀ t : T, q.finrank t = r := by
    intro t
    obtain ⟨y, hy⟩ := 𝒰.covers t
    obtain ⟨tm, Hi⟩ := Hsq (𝒰.idx t)
    have := (Di (𝒰.idx t)).isFinite
    have := (Di (𝒰.idx t)).flat
    rw [← hy, ← Scheme.Hom.finrank_of_isPullback _ _ _ _ Hi y]
    exact (Di _).finrank_eq y
  let D : RelEffCartierDiv f r g := ⟨I₀, hfin, hflat, hlfp, hrank⟩
  have hDi : ∀ i, D.pullbackAlong (𝒰.f i) (hgi i) = Di i := fun i =>
    RelEffCartierDiv.ext (hI₀ i)

  refine ⟨⟨g, D⟩, ?_, ?_⟩
  · rintro Y _ ⟨i⟩
    rw [functor_map_apply]
    change (⟨𝒰.f i ≫ g, D.pullbackAlong (𝒰.f i) rfl⟩ : Σ g, RelEffCartierDiv f r g) = ⟨gi i, Di i⟩
    exact Sigma.ext (hgi i)
      ((D.pullbackAlong_heq (𝒰.f i) rfl (hgi i)).trans (heq_of_eq (hDi i)))
  · rintro ⟨g', D'⟩ hA
    have hA' : ∀ i, (⟨𝒰.f i ≫ g', D'.pullbackAlong (𝒰.f i) rfl⟩ : Σ g, RelEffCartierDiv f r g) =
        ⟨gi i, Di i⟩ := fun i => by
      have := hA (𝒰.f i) (.mk i)
      rwa [functor_map_apply] at this
    have hg' : g' = g := Scheme.Cover.hom_ext 𝒰 _ _ fun i =>
      (congrArg Sigma.fst (hA' i)).trans (hgi i).symm
    subst hg'
    congr 1
    apply RelEffCartierDiv.ext
    apply Scheme.IdealSheafData.eq_of_forall_comap_openCover_eq 𝒱
    intro i
    have h2 := (Sigma.ext_iff.mp (hA' i)).2
    have hD'i : D'.pullbackAlong (𝒰.f i) (hgi i) = Di i :=
      eq_of_heq ((D'.pullbackAlong_heq (𝒰.f i) (hgi i) rfl).trans h2)
    exact (congrArg RelEffCartierDiv.I hD'i).trans (congrArg RelEffCartierDiv.I (hDi i)).symm

end AlgebraicGeometry.RelEffCartierDiv.SheafProof
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_RelEffCartierDiv_isSheaf_functor.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_RelEffCartierDiv_isSheaf_functor.AlgebraicGeometry.RelEffCartierDiv FermatProofs.S_AlgebraicGeometry_RelEffCartierDiv_isSheaf_functor.AlgebraicGeometry.RelEffCartierDiv.SheafProof"
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_RelEffCartierDiv_isSheaf_functor.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_RelEffCartierDiv_isSheaf_functor.AlgebraicGeometry.RelEffCartierDiv"
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_RelEffCartierDiv_isSheaf_functor.AlgebraicGeometry"

theorem solution {𝒞 S : Scheme.{u}} (f : 𝒞 ⟶ S) (r : ℕ) :
    Presieve.IsSheaf Scheme.zariskiTopology (RelEffCartierDiv.functor f r) :=
  AlgebraicGeometry.RelEffCartierDiv.SheafProof.isSheaf f r
end S_AlgebraicGeometry_RelEffCartierDiv_isSheaf_functor
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.RelEffCartierDiv.isSheaf_functor
    {𝒞 S : Scheme.{u}} (f : 𝒞 ⟶ S) (r : ℕ) :
    Presieve.IsSheaf Scheme.zariskiTopology (RelEffCartierDiv.functor f r) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_RelEffCartierDiv_isSheaf_functor.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_RelEffCartierDiv_isOpenImmersion_presheaf_supportedIn_incl

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_RelEffCartierDiv_isOpenImmersion_presheaf_supportedIn_incl.AlgebraicGeometry"

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "IsOpenImmersion.lift Scheme.Opens.range_ι Scheme IsOpenImmersion Scheme.Opens IsOpenImmersion.lift_fac RelEffCartierDiv.supportedIn RelEffCartierDiv.functor RelEffCartierDiv"
namespace RelEffCartierDiv
p2m_export "AlgebraicGeometry.RelEffCartierDiv" "SupportedIn supportedInLocus supportedIn_pullbackAlong_iff supportedIn mem_supportedIn_iff functor functor_map_snd ext pullbackAlong"
p2m_open "AlgebraicGeometry.RelEffCartierDiv AlgebraicGeometry"

variable {𝒞 S : Scheme.{u}} (f : 𝒞 ⟶ S) (r : ℕ) (U : 𝒞.Opens)

set_option backward.isDefEq.respectTransparency false in

theorem isOpenImmersion_presheaf_supportedIn_incl_aux :
    IsOpenImmersion.presheaf (RelEffCartierDiv.supportedIn f r U).ι := by
  apply MorphismProperty.relative.of_exists
  intro T g

  set x : (RelEffCartierDiv.functor f r).obj (op T) := yonedaEquiv g with hx
  have hg : ∀ {T' : Scheme.{u}ᵒᵖ} (φ : unop T' ⟶ T),
      g.app T' φ = (RelEffCartierDiv.functor f r).map φ.op x := by
    intro T' φ
    rw [hx, yonedaEquiv_naturality, yonedaEquiv_comp, yonedaEquiv_yoneda_map]

  let W : T.Opens := x.2.supportedInLocus U
  have hxW : (RelEffCartierDiv.functor f r).map W.ι.op x ∈
      (RelEffCartierDiv.supportedIn f r U).obj (op (W : Scheme.{u})) := by
    rw [mem_supportedIn_iff, functor_map_snd]
    exact (supportedIn_pullbackAlong_iff _ _ _ _).mpr
      (by simp only [Quiver.Hom.unop_op, Scheme.Opens.range_ι]; exact subset_rfl)
  let y : (RelEffCartierDiv.supportedIn f r U).toFunctor.obj (op (W : Scheme.{u})) := ⟨_, hxW⟩
  refine ⟨W, yonedaEquiv.symm y, W.ι, ?_, inferInstance⟩
  apply IsPullback.of_forall_isPullback_app
  intro T'
  rw [Types.isPullback_iff]
  refine ⟨?_, ?_, ?_⟩
  ·
    refine ConcreteCategory.hom_ext _ _ fun ψ => ?_
    simp only [ConcreteCategory.comp_apply, yonedaEquiv_symm_app_apply, yoneda_map_app, hg]
    change (RelEffCartierDiv.functor f r).map ψ.op ((RelEffCartierDiv.functor f r).map W.ι.op x) = _
    rw [← Functor.map_comp_apply, ← op_comp]
    rfl
  ·
    rintro ψ₁ ψ₂ ⟨-, h⟩
    simp only [yoneda_map_app] at h
    exact (cancel_mono W.ι).mp h
  ·
    intro y₂ φ h
    change unop T' ⟶ T at φ
    change y₂.1 = g.app T' φ at h
    rw [hg] at h
    have hφ : (x.2.pullbackAlong φ rfl).SupportedIn U := by
      have := y₂.2
      rw [h, mem_supportedIn_iff, functor_map_snd] at this
      exact this
    rw [supportedIn_pullbackAlong_iff] at hφ
    have hW : Set.range φ ⊆ Set.range W.ι := by rwa [Scheme.Opens.range_ι]
    refine ⟨IsOpenImmersion.lift W.ι φ hW, ?_, ?_⟩
    · apply Subtype.ext
      change (RelEffCartierDiv.functor f r).map (IsOpenImmersion.lift W.ι φ hW).op
        ((RelEffCartierDiv.functor f r).map W.ι.op x) = y₂.1
      rw [h, ← Functor.map_comp_apply, ← op_comp, IsOpenImmersion.lift_fac]
    · exact IsOpenImmersion.lift_fac W.ι φ hW

end AlgebraicGeometry.RelEffCartierDiv

theorem solution {𝒞 S : Scheme.{u}} (f : 𝒞 ⟶ S) (r : ℕ) (U : 𝒞.Opens) :
    IsOpenImmersion.presheaf (RelEffCartierDiv.supportedIn f r U).ι :=
  AlgebraicGeometry.RelEffCartierDiv.isOpenImmersion_presheaf_supportedIn_incl_aux f r U
end S_AlgebraicGeometry_RelEffCartierDiv_isOpenImmersion_presheaf_supportedIn_incl
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.RelEffCartierDiv.isOpenImmersion_presheaf_supportedIn_incl
    {𝒞 S : Scheme.{u}} (f : 𝒞 ⟶ S) (r : ℕ) (U : 𝒞.Opens) :
    IsOpenImmersion.presheaf (RelEffCartierDiv.supportedIn f r U).ι := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_RelEffCartierDiv_isOpenImmersion_presheaf_supportedIn_incl.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_RelEffCartierDiv_exists_sameDivisorScheme
attribute [-instance] AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instNeg AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulInt AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAddCommGroup AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAdd AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSub AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulNat AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instZero
attribute [-simp] AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.sub_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_restrictGlobalSections AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.add_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.sizeOf_spec AlgebraicGeometry.Scheme.IdealSheafData.coe_resLE AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.smul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_ofLE_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.ideal_range AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zero_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_sectionRestrict AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.comp_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.neg_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.id_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_mulRight_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.nsmul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.injEq AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zsmul_app

set_option autoImplicit false

universe v u

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_RelEffCartierDiv_exists_sameDivisorScheme.AlgebraicGeometry"

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Surjective Scheme.Hom.finrank_comp_left_of_isIso SmoothOfRelativeDimension Scheme.Hom IsFinite Scheme Smooth Flat IsClosedImmersion IsSeparated IsFinite.of_comp LocallyOfFinitePresentation IsClosedImmersion.iff_isFinite_and_mono fibrePowOver fibrePowOver.proj fibrePowOver.toBase fibrePowOver.proj_comp prodKerGraph SameDivisor RelEffCartierDiv mapOnProdOver RelEffCartierDiv.I RelEffCartierDiv.exists_split RelEffCartierDiv.exists_I_eq_prodKerGraph prodKerGraph_comap_mapOnProdOver"
p2m_open "AlgebraicGeometry"

theorem prodKerGraph_congr' {𝒞 S : Scheme.{u}} (f : 𝒞 ⟶ S) {r : ℕ} {T : Scheme.{u}} {g : T ⟶ S}
    {a a' : Fin r → (T ⟶ 𝒞)} (h : a = a') (ha : ∀ i, a i ≫ f = g) (ha' : ∀ i, a' i ≫ f = g) :
    prodKerGraph f a ha = prodKerGraph f a' ha' := by
  subst h; rfl

namespace RelEffCartierDiv
p2m_export "AlgebraicGeometry.RelEffCartierDiv" "pullbackAlong pullbackAlong_comp I exists_split exists_I_eq_prodKerGraph"
namespace SameDivisorScheme
p2m_open "AlgebraicGeometry.RelEffCartierDiv"

variable {𝒞 S : Scheme.{u}} (f : 𝒞 ⟶ S) [IsSeparated f] [SmoothOfRelativeDimension 1 f] (r : ℕ)

set_option backward.isDefEq.respectTransparency false in

theorem main :
    ∃ (R : Scheme.{u}) (s t : R ⟶ fibrePowOver f r)
      (hst : s ≫ fibrePowOver.toBase f r = t ≫ fibrePowOver.toBase f r),
      IsClosedImmersion (pullback.lift s t hst) ∧
      (IsFinite s ∧ Flat s ∧ LocallyOfFinitePresentation s ∧ Surjective s ∧
        ∀ x, s.finrank x = r.factorial) ∧
      (IsFinite t ∧ Flat t ∧ LocallyOfFinitePresentation t ∧ Surjective t ∧
        ∀ x, t.finrank x = r.factorial) ∧
      ∀ ⦃T' : Scheme.{u}⦄ (u v : T' ⟶ fibrePowOver f r)
        (huv : u ≫ fibrePowOver.toBase f r = v ≫ fibrePowOver.toBase f r),
        (∃ w : T' ⟶ R, w ≫ s = u ∧ w ≫ t = v) ↔
          SameDivisor f (fun i => u ≫ fibrePowOver.proj f r i)
            (fun i => by rw [Category.assoc, fibrePowOver.proj_comp])
            (fun i => v ≫ fibrePowOver.proj f r i)
            (fun i => by rw [Category.assoc, fibrePowOver.proj_comp, huv]) := by
  have hsep : IsSeparated (fibrePowOver.toBase f r) :=
    MorphismProperty.widePullback_base (P := @IsSeparated) (fun _ : Fin r => 𝒞) (fun _ => f)
      fun _ => inferInstance

  obtain ⟨Dt, hDt⟩ := RelEffCartierDiv.exists_I_eq_prodKerGraph (f := f)
    (fibrePowOver.proj f r) (fibrePowOver.proj_comp f r)
  obtain ⟨R, gR, s, hs, b, hb, hfin, hflat, hlfp, hsurj, hrank, hI, huniv⟩ :=
    RelEffCartierDiv.exists_split Dt
  subst hs

  let t : R ⟶ fibrePowOver f r := WidePullback.lift (s ≫ fibrePowOver.toBase f r) b hb
  have ht_proj : ∀ i, t ≫ fibrePowOver.proj f r i = b i := fun i => WidePullback.lift_π _ _ _ _ _
  have ht_base : t ≫ fibrePowOver.toBase f r = s ≫ fibrePowOver.toBase f r :=
    WidePullback.lift_base _ _ _ _

  have key : ∀ {T' : Scheme.{u}} (g' : T' ⟶ S) (u : T' ⟶ fibrePowOver f r)
      (hu : u ≫ fibrePowOver.toBase f r = g'),
      (Dt.pullbackAlong u hu).I = prodKerGraph f (fun i => u ≫ fibrePowOver.proj f r i)
        (fun i => by rw [Category.assoc, fibrePowOver.proj_comp, hu]) := by
    intro T' g' u hu
    change Dt.I.comap (mapOnProdOver f u hu) = _
    rw [hDt]
    exact prodKerGraph_comap_mapOnProdOver _ _ u hu

  have hsplit : ∀ {T' : Scheme.{u}} (w : T' ⟶ R),
      (Dt.pullbackAlong (w ≫ s) rfl).I = prodKerGraph f (fun i => w ≫ b i)
        (fun i => by rw [Category.assoc, hb, Category.assoc]) := by
    intro T' w
    have hw : w ≫ s ≫ fibrePowOver.toBase f r = (w ≫ s) ≫ fibrePowOver.toBase f r :=
      (Category.assoc _ _ _).symm
    rw [← congrArg RelEffCartierDiv.I (Dt.pullbackAlong_comp s rfl w hw)]
    change (Dt.pullbackAlong s rfl).I.comap (mapOnProdOver f w hw) = _
    rw [hI, prodKerGraph_comap_mapOnProdOver]

  have hR : ∀ ⦃T' : Scheme.{u}⦄ (u v : T' ⟶ fibrePowOver f r)
      (huv : u ≫ fibrePowOver.toBase f r = v ≫ fibrePowOver.toBase f r),
      (∃ w : T' ⟶ R, w ≫ s = u ∧ w ≫ t = v) ↔
        SameDivisor f (fun i => u ≫ fibrePowOver.proj f r i)
          (fun i => by rw [Category.assoc, fibrePowOver.proj_comp])
          (fun i => v ≫ fibrePowOver.proj f r i)
          (fun i => by rw [Category.assoc, fibrePowOver.proj_comp, huv]) := by
    intro T' u v huv
    constructor
    · rintro ⟨w, rfl, rfl⟩
      change prodKerGraph f _ _ = prodKerGraph f _ _
      rw [← key ((w ≫ s) ≫ fibrePowOver.toBase f r) (w ≫ s) rfl, hsplit w]
      exact prodKerGraph_congr' f (funext fun i => by rw [Category.assoc, ht_proj]) _ _
    · intro hSD
      obtain ⟨w, ⟨hws, hwb⟩, -⟩ := huniv (u ≫ fibrePowOver.toBase f r) u rfl
        (fun i => v ≫ fibrePowOver.proj f r i)
        (fun i => by rw [Category.assoc, fibrePowOver.proj_comp, huv])
        ((key _ u rfl).trans hSD)
      refine ⟨w, hws, ?_⟩
      apply WidePullback.hom_ext
      · intro i; rw [Category.assoc, ht_proj, hwb]
      · rw [Category.assoc, ht_base, ← Category.assoc, hws, huv]
  have hst : s ≫ fibrePowOver.toBase f r = t ≫ fibrePowOver.toBase f r := ht_base.symm

  have hmono : Mono (pullback.lift s t hst) := ⟨fun {Z} w₁ w₂ h => by
    have h1 : w₁ ≫ s = w₂ ≫ s := by
      simpa using congrArg (· ≫ pullback.fst _ _) h
    have h2 : w₁ ≫ t = w₂ ≫ t := by
      simpa using congrArg (· ≫ pullback.snd _ _) h
    obtain ⟨w, -, hwuniq⟩ := huniv ((w₂ ≫ s) ≫ fibrePowOver.toBase f r) (w₂ ≫ s) rfl
      (fun i => w₂ ≫ b i) (fun i => by rw [Category.assoc, hb, Category.assoc]) (hsplit w₂)
    refine (hwuniq w₁ ⟨h1, fun i => ?_⟩).trans (hwuniq w₂ ⟨rfl, fun i => rfl⟩).symm
    rw [← ht_proj, ← Category.assoc, h2, Category.assoc]⟩

  have hfin_st : IsFinite (pullback.lift s t hst) := by
    have : IsFinite (pullback.lift s t hst ≫ pullback.fst _ _) := by
      rw [pullback.lift_fst]; exact hfin
    exact IsFinite.of_comp _ (pullback.fst _ _)
  have hcl : IsClosedImmersion (pullback.lift s t hst) :=
    (IsClosedImmersion.iff_isFinite_and_mono _).mpr ⟨hfin_st, hmono⟩

  have hmem := (hR s t hst).mp ⟨𝟙 R, Category.id_comp _, Category.id_comp _⟩
  have hmem' : ∀ (g : R ⟶ S) (e : s ≫ fibrePowOver.toBase f r = g)
      (h₁ : ∀ i, (t ≫ fibrePowOver.proj f r i) ≫ f = g)
      (h₂ : ∀ i, (s ≫ fibrePowOver.proj f r i) ≫ f = g),
      SameDivisor f (fun i => t ≫ fibrePowOver.proj f r i) h₁
        (fun i => s ≫ fibrePowOver.proj f r i) h₂ := by
    intro g e h₁ h₂; subst e; exact hmem.symm
  obtain ⟨ι, hιs, hιt⟩ := (hR t s hst.symm).mpr (hmem' _ hst _ _)
  have hιι : ι ≫ ι = 𝟙 R := by
    rw [← cancel_mono (pullback.lift s t hst)]
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, Category.id_comp]; rw [hιs, hιt]
    · simp only [Category.assoc, pullback.lift_snd, Category.id_comp]; rw [hιt, hιs]
  have : IsIso ι := ⟨⟨ι, hιι, hιι⟩⟩
  have htι : t = ι ≫ s := hιs.symm
  refine ⟨R, s, t, hst, hcl, ⟨hfin, hflat, hlfp, hsurj, hrank⟩, ?_, hR⟩
  rw [htι]
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    fun x => by rw [Scheme.Hom.finrank_comp_left_of_isIso]; exact hrank x⟩

end RelEffCartierDiv.SameDivisorScheme

end AlgebraicGeometry

theorem solution
    {𝒞 S : Scheme.{u}} (f : 𝒞 ⟶ S) [IsSeparated f] [SmoothOfRelativeDimension 1 f] (r : ℕ) :
    ∃ (R : Scheme.{u}) (s t : R ⟶ fibrePowOver f r)
      (hst : s ≫ fibrePowOver.toBase f r = t ≫ fibrePowOver.toBase f r),
      IsClosedImmersion (pullback.lift s t hst) ∧
      (IsFinite s ∧ Flat s ∧ LocallyOfFinitePresentation s ∧ Surjective s ∧
        ∀ x, s.finrank x = r.factorial) ∧
      (IsFinite t ∧ Flat t ∧ LocallyOfFinitePresentation t ∧ Surjective t ∧
        ∀ x, t.finrank x = r.factorial) ∧
      ∀ ⦃T' : Scheme.{u}⦄ (u v : T' ⟶ fibrePowOver f r)
        (huv : u ≫ fibrePowOver.toBase f r = v ≫ fibrePowOver.toBase f r),
        (∃ w : T' ⟶ R, w ≫ s = u ∧ w ≫ t = v) ↔
          SameDivisor f (fun i => u ≫ fibrePowOver.proj f r i)
            (fun i => by rw [Category.assoc, fibrePowOver.proj_comp])
            (fun i => v ≫ fibrePowOver.proj f r i)
            (fun i => by rw [Category.assoc, fibrePowOver.proj_comp, huv]) :=
  AlgebraicGeometry.RelEffCartierDiv.SameDivisorScheme.main f r
end S_AlgebraicGeometry_RelEffCartierDiv_exists_sameDivisorScheme
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instNeg AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulInt AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAddCommGroup AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAdd AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSub AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulNat AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instZero
attribute [-simp] AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.sub_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_restrictGlobalSections AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.add_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.sizeOf_spec AlgebraicGeometry.Scheme.IdealSheafData.coe_resLE AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.smul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_ofLE_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.ideal_range AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zero_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_sectionRestrict AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.comp_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.neg_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.id_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_mulRight_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.nsmul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.injEq AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zsmul_app

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits open AlgebraicGeometry hiding prodKerGraph_comap_mapOnProdOver

theorem AlgebraicGeometry.RelEffCartierDiv.exists_sameDivisorScheme
    {𝒞 S : Scheme.{u}} (f : 𝒞 ⟶ S) [IsSeparated f] [SmoothOfRelativeDimension 1 f] (r : ℕ) :
    ∃ (R : Scheme.{u}) (s t : R ⟶ fibrePowOver f r)
      (hst : s ≫ fibrePowOver.toBase f r = t ≫ fibrePowOver.toBase f r),
      IsClosedImmersion (pullback.lift s t hst) ∧
      (IsFinite s ∧ Flat s ∧ LocallyOfFinitePresentation s ∧ Surjective s ∧
        ∀ x, s.finrank x = r.factorial) ∧
      (IsFinite t ∧ Flat t ∧ LocallyOfFinitePresentation t ∧ Surjective t ∧
        ∀ x, t.finrank x = r.factorial) ∧
      ∀ ⦃T' : Scheme.{u}⦄ (u v : T' ⟶ fibrePowOver f r)
        (huv : u ≫ fibrePowOver.toBase f r = v ≫ fibrePowOver.toBase f r),
        (∃ w : T' ⟶ R, w ≫ s = u ∧ w ≫ t = v) ↔
          SameDivisor f (fun i => u ≫ fibrePowOver.proj f r i)
            (fun i => by rw [Category.assoc, fibrePowOver.proj_comp])
            (fun i => v ≫ fibrePowOver.proj f r i)
            (fun i => by rw [Category.assoc, fibrePowOver.proj_comp, huv]) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_RelEffCartierDiv_exists_sameDivisorScheme.solution
end
section
namespace FermatProofs.S_Ideal_map_comap_eq_self_of_map_includeLeft_eq_map_includeRight

set_option autoImplicit false

universe u

open TensorProduct

namespace Ideal
p2m_export "Ideal" "map_le_iff_le_comap map_map Quotient.eq_zero_iff_mem Quotient.mkₐ comap_map_eq_self_of_faithfullyFlat Quotient.mk map_id map quotientMap_injective' ext map_comap_le quotientMapₐ mem_map_of_mem mem_comap map_mono comap Quotient.mkₐ_eq_mk"
p2m_open "Ideal"

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

def DescentCondition (I : Ideal B) : Prop :=
  I.map (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[A] B) =
    I.map ((Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B) : B →+* B ⊗[A] B)

theorem map_comap_eq_self_of_descentCondition_of_section (σ : B →ₐ[A] A) (I : Ideal B)
    (hI : DescentCondition (A := A) I) :
    (I.comap (algebraMap A B)).map (algebraMap A B) = I := by
  refine le_antisymm Ideal.map_comap_le ?_

  let θ : B ⊗[A] B →ₐ[A] B :=
    Algebra.TensorProduct.lift ((Algebra.ofId A B).comp σ) (AlgHom.id A B) fun _ _ => Commute.all _ _
  have hθL : (θ : B ⊗[A] B →+* B).comp
      (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[A] B) =
      (algebraMap A B).comp (σ : B →+* A) := by
    ext b
    simp [θ, Algebra.TensorProduct.includeLeftRingHom]
  have hθR : (θ : B ⊗[A] B →+* B).comp
      ((Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B) : B →+* B ⊗[A] B) = RingHom.id B := by
    ext b
    simp [θ]

  have h2 : I.map (σ : B →+* A) ≤ I.comap (algebraMap A B) := by
    rw [Ideal.map_le_iff_le_comap]
    intro i hi
    change algebraMap A B (σ i) ∈ I
    have hmem : Algebra.TensorProduct.includeLeftRingHom i ∈
        I.map ((Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B) : B →+* B ⊗[A] B) := by
      rw [← show I.map _ = _ from hI]
      exact Ideal.mem_map_of_mem _ hi
    have := Ideal.mem_map_of_mem (θ : B ⊗[A] B →+* B) hmem
    rw [Ideal.map_map, hθR, Ideal.map_id] at this
    convert this using 1
    exact (RingHom.congr_fun hθL i).symm

  have h1 : I ≤ (I.map (σ : B →+* A)).map (algebraMap A B) := by
    intro i hi
    have hmem : ((Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B) : B →+* B ⊗[A] B) i ∈
        I.map (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[A] B) := by
      rw [show I.map _ = _ from hI]
      exact Ideal.mem_map_of_mem _ hi
    have := Ideal.mem_map_of_mem (θ : B ⊗[A] B →+* B) hmem
    rw [Ideal.map_map, hθL, ← Ideal.map_map] at this
    convert this using 1
    exact (RingHom.congr_fun hθR i).symm
  exact h1.trans (Ideal.map_mono h2)

end Ideal

namespace Ideal
p2m_export "Ideal" "map_le_iff_le_comap map_map Quotient.eq_zero_iff_mem Quotient.mkₐ comap_map_eq_self_of_faithfullyFlat Quotient.mk map_id map quotientMap_injective' ext map_comap_le quotientMapₐ mem_map_of_mem mem_comap map_mono comap Quotient.mkₐ_eq_mk"
p2m_open "Ideal"

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

theorem descentCondition_map (I₀ : Ideal A) : DescentCondition (A := A) (I₀.map (algebraMap A B)) := by
  unfold DescentCondition
  rw [Ideal.map_map, Ideal.map_map]
  congr 1
  ext a
  simp [Algebra.TensorProduct.includeLeftRingHom, Algebra.TensorProduct.algebraMap_apply,
    Algebra.TensorProduct.tmul_one_eq_one_tmul]

theorem comap_includeLeft_map_includeRight [Module.Flat A B] (I : Ideal B) :
    (I.map ((Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B) : B →+* B ⊗[A] B)).comap
        (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[A] B) =
      (I.comap (algebraMap A B)).map (algebraMap A B) := by
  set I₀ := I.comap (algebraMap A B) with hI₀
  refine le_antisymm ?_ ?_
  · intro b hb
    rw [Ideal.mem_comap] at hb

    let g : B ⊗[A] B →ₐ[A] B ⊗[A] (B ⧸ I) :=
      Algebra.TensorProduct.map (AlgHom.id A B) (Ideal.Quotient.mkₐ A I)
    have hker : I.map ((Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B) : B →+* B ⊗[A] B) ≤
        RingHom.ker (g : B ⊗[A] B →+* B ⊗[A] (B ⧸ I)) := by
      rw [Ideal.map_le_iff_le_comap]
      intro i hi
      rw [Ideal.mem_comap, RingHom.mem_ker]
      change g ((1 : B) ⊗ₜ[A] i) = 0
      rw [show g ((1 : B) ⊗ₜ[A] i) = (AlgHom.id A B 1) ⊗ₜ[A] (Ideal.Quotient.mkₐ A I i) from
        Algebra.TensorProduct.map_tmul _ _ _ _, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem.mpr hi, TensorProduct.tmul_zero]
    have hb0 : b ⊗ₜ[A] (1 : B ⧸ I) = 0 := by
      have := hker hb
      simpa [g, Algebra.TensorProduct.includeLeftRingHom] using this

    have hH : I₀ ≤ I.comap (Algebra.ofId A B : A →+* B) := le_of_eq hI₀
    let ι : (A ⧸ I₀) →ₐ[A] (B ⧸ I) := Ideal.quotientMapₐ I (Algebra.ofId A B) hH
    have hι : Function.Injective ι.toLinearMap :=
      Ideal.quotientMap_injective' (I := I) (f := (Algebra.ofId A B : A →+* B)) (H := hH)
        (le_of_eq hI₀.symm)
    have hinj := Module.Flat.lTensor_preserves_injective_linearMap (M := B) ι.toLinearMap hι
    have h1 : (LinearMap.lTensor B ι.toLinearMap) (b ⊗ₜ[A] (1 : A ⧸ I₀)) = 0 := by
      rw [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, map_one, hb0]
    have h2 : b ⊗ₜ[A] (1 : A ⧸ I₀) = 0 := hinj (by rw [h1, map_zero])

    have h3 : (Ideal.Quotient.mk (I₀.map (algebraMap A B)) b) = 0 := by
      apply (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B I₀).injective
      rw [map_zero, Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk, h2]
    exact Ideal.Quotient.eq_zero_iff_mem.mp h3
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap] at ha
    rw [Ideal.mem_comap, Ideal.mem_comap]
    have : Algebra.TensorProduct.includeLeftRingHom (algebraMap A B a) =
        (Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B) (algebraMap A B a) := by
      simp [Algebra.TensorProduct.includeLeftRingHom, Algebra.algebraMap_eq_smul_one,
        TensorProduct.smul_tmul]
    rw [this]
    exact Ideal.mem_map_of_mem _ ha

theorem map_comap_eq_self_of_descentCondition [Module.FaithfullyFlat A B] (I : Ideal B)
    (hI : DescentCondition (A := A) I) :
    (I.comap (algebraMap A B)).map (algebraMap A B) = I := by

  set iL : B →+* B ⊗[A] B := Algebra.TensorProduct.includeLeftRingHom with hiL
  set iR : B →+* B ⊗[A] B :=
    ((Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B) : B →+* B ⊗[A] B) with hiR
  have hI' : I.map iL = I.map iR := hI

  let jL : B ⊗[A] B →+* (B ⊗[A] B) ⊗[B] (B ⊗[A] B) := Algebra.TensorProduct.includeLeftRingHom
  let jR : B ⊗[A] B →+* (B ⊗[A] B) ⊗[B] (B ⊗[A] B) :=
    ((Algebra.TensorProduct.includeRight : (B ⊗[A] B) →ₐ[B] (B ⊗[A] B) ⊗[B] (B ⊗[A] B)) : B ⊗[A] B →+* (B ⊗[A] B) ⊗[B] (B ⊗[A] B))

  let χ₁ : B →ₐ[A] (B ⊗[A] B) ⊗[B] (B ⊗[A] B) :=
    ((Algebra.TensorProduct.includeLeft : (B ⊗[A] B) →ₐ[B] (B ⊗[A] B) ⊗[B] (B ⊗[A] B)).restrictScalars A).comp
      (Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B)
  let χ₂ : B →ₐ[A] (B ⊗[A] B) ⊗[B] (B ⊗[A] B) :=
    ((Algebra.TensorProduct.includeRight : (B ⊗[A] B) →ₐ[B] (B ⊗[A] B) ⊗[B] (B ⊗[A] B)).restrictScalars A).comp
      (Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B)
  let χ : B ⊗[A] B →ₐ[A] (B ⊗[A] B) ⊗[B] (B ⊗[A] B) :=
    Algebra.TensorProduct.lift χ₁ χ₂ fun x y => Commute.all (χ₁ x) (χ₂ y)
  have hχL : (χ : B ⊗[A] B →+* (B ⊗[A] B) ⊗[B] (B ⊗[A] B)).comp iL = jL.comp iR := by
    ext b
    simp [χ, χ₁, χ₂, iL, iR, jL, Algebra.TensorProduct.includeLeftRingHom]
    rfl
  have hχR : (χ : B ⊗[A] B →+* (B ⊗[A] B) ⊗[B] (B ⊗[A] B)).comp iR = jR.comp iR := by
    ext b
    simp [χ, χ₁, χ₂, iR, jR]
    rfl
  have hDC : DescentCondition (A := B) (I.map iR) := by
    change (I.map iR).map jL = (I.map iR).map jR
    rw [Ideal.map_map, Ideal.map_map, ← hχL, ← hχR, ← Ideal.map_map, ← Ideal.map_map, hI']

  have hsplit := map_comap_eq_self_of_descentCondition_of_section
    (Algebra.TensorProduct.lmul'' A (S := B)) (I.map iR) hDC

  have halg : algebraMap B (B ⊗[A] B) = iL := rfl
  rw [halg, comap_includeLeft_map_includeRight] at hsplit

  rw [← hI'] at hsplit
  have := congrArg (fun J => J.comap iL) hsplit
  rwa [← halg, Ideal.comap_map_eq_self_of_faithfullyFlat,
    Ideal.comap_map_eq_self_of_faithfullyFlat] at this

end Ideal

theorem solution
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B]
    (I : Ideal B)
    (hI : I.map (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[A] B) =
      I.map ((Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B) : B →+* B ⊗[A] B)) :
    (I.comap (algebraMap A B)).map (algebraMap A B) = I :=
  Ideal.map_comap_eq_self_of_descentCondition I hI
end S_Ideal_map_comap_eq_self_of_map_includeLeft_eq_map_includeRight
end FermatProofs
end
section

set_option autoImplicit false

universe u

open TensorProduct

theorem Ideal.map_comap_eq_self_of_map_includeLeft_eq_map_includeRight
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B]
    (I : Ideal B)
    (hI : I.map (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[A] B) =
      I.map ((Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B) : B →+* B ⊗[A] B)) :
    (I.comap (algebraMap A B)).map (algebraMap A B) = I := by p2m_exact_reverting @_root_.FermatProofs.S_Ideal_map_comap_eq_self_of_map_includeLeft_eq_map_includeRight.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_RelEffCartierDiv_existsUnique_pullbackAlong_eq_of_isPullback_of_isAffine

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits TensorProduct

open CategoryTheory CategoryTheory.Limits TensorProduct

namespace Algebra
p2m_export "Algebra" "TensorProduct.rid ofId IsPushout TensorProduct.includeRight mk algebraMap TensorProduct.lTensor_ker IsPushout.equiv smul_def TensorProduct.includeLeft id TensorProduct.map TensorProduct.includeLeftRingHom FinitePresentation"
namespace IsPushout
p2m_export "Algebra.IsPushout" "mk equiv symm"
p2m_open "Algebra.IsPushout Algebra"

theorem ker_algebraMap_eq_map_ker
    (R B C P : Type*) [CommRing R] [CommRing B] [CommRing C] [CommRing P]
    [Algebra R B] [Algebra R C] [Algebra B P] [Algebra C P] [Algebra R P]
    [IsScalarTower R B P] [IsScalarTower R C P] [Algebra.IsPushout R B C P]
    (hC : Function.Surjective (algebraMap R C)) :
    RingHom.ker (algebraMap B P) = (RingHom.ker (algebraMap R C)).map (algebraMap R B) := by
  let e : B ⊗[R] C ≃ₐ[B] P := Algebra.IsPushout.equiv R B C P

  have h1 : algebraMap B P = e.toRingEquiv.toRingHom.comp
      (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := B) (B := C)).toRingHom := by
    ext b
    simp [e]
  rw [h1, RingHom.ker_comp_of_injective _ e.toRingEquiv.injective]

  let g : R →ₐ[R] C := Algebra.ofId R C
  have h2 : (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := B) (B := C)).toRingHom =
      (Algebra.TensorProduct.map (AlgHom.id R B) g).toRingHom.comp
        (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := B) (B := R)).toRingHom := by
    ext b
    simp [g]
  have h3 : RingHom.ker (Algebra.TensorProduct.map (AlgHom.id R B) g).toRingHom =
      (RingHom.ker (algebraMap R C)).map
        (Algebra.TensorProduct.includeRight (R := R) (A := B) (B := R)).toRingHom := by
    have := Algebra.TensorProduct.lTensor_ker (A := B) g hC
    simp [g] at this
    exact this
  rw [h2, ← RingHom.comap_ker, h3]

  let r : B ⊗[R] R ≃ₐ[R] B := Algebra.TensorProduct.rid R R B
  have h4 : (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := B) (B := R)).toRingHom =
      (r.toRingEquiv.symm : B →+* B ⊗[R] R) := by
    ext b
    apply r.toRingEquiv.injective
    simp [r]
  have h5 : (algebraMap R B) = (r.toRingEquiv : B ⊗[R] R →+* B).comp
      (Algebra.TensorProduct.includeRight (R := R) (A := B) (B := R)).toRingHom := by
    ext x
    simp [r, Algebra.smul_def]
  rw [h4, h5, ← Ideal.map_map, Ideal.comap_coe, Ideal.map_coe, Ideal.comap_symm]

end Algebra.IsPushout

namespace CommRingCat
p2m_export "CommRingCat" "hom_comp free of hom_ext flat ofHom hom_ofHom Hom isPushout_tensorProduct isPushout_iff_isPushout"
p2m_open "CommRingCat"

theorem ker_eq_map_ker_of_isPushout {R B C P : CommRingCat.{u}} {f : R ⟶ B} {g : R ⟶ C}
    {inl : B ⟶ P} {inr : C ⟶ P} (h : IsPushout f g inl inr)
    (hg : Function.Surjective g.hom) :
    RingHom.ker inl.hom = (RingHom.ker g.hom).map f.hom := by
  algebraize [f.hom, g.hom, inl.hom, inr.hom, inl.hom.comp f.hom]
  have hw : inl.hom.comp f.hom = inr.hom.comp g.hom := by
    simpa only [CommRingCat.hom_comp] using congr(($(h.w)).hom)
  have : IsScalarTower R C P := .of_algebraMap_eq' hw
  have : Algebra.IsPushout R B C P := CommRingCat.isPushout_iff_isPushout.mp h
  exact Algebra.IsPushout.ker_algebraMap_eq_map_ker R B C P hg

end CommRingCat

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.Hom.resLE_comp_ι Scheme.Hom.map_appLE Scheme.Opens.topIso_inv Scheme.IdealSheafData.equivOfIsAffine Surjective HasAffineProperty IsFinite.iff_isIntegralHom_and_locallyOfFiniteType isPushout_appTop_of_isPullback Scheme.Hom Scheme.Hom.flat_appTop Scheme.Opens.ι_appIso ext_of_isAffine IsIntegralHom UniversallyClosed IsFinite isAffine_of_isAffineHom QuasiCompact IsAffine LocallyOfFiniteType Spec Spec.map Scheme Scheme.Hom.appTop Scheme.Opens.topIso_hom HasAffineProperty.iff_of_isAffine Flat Scheme.Hom.finrank_of_isPullback isAffineOpen_top Scheme.isoSpec_hom_naturality Scheme.IdealSheafData.ext_of_isAffine Scheme.IdealSheafData.ideal_map_of_isAffineHom HasRingHomProperty.descendsAlong_flat Scheme.Hom.ker_apply Scheme.Opens Scheme.Hom.appLE_map Scheme.Hom.app_eq_appLE LocallyOfFinitePresentation Scheme.Hom.resLE_app_top Scheme.Opens.ι_image_top IsAffineHom Scheme.IdealSheafData.ofIdealTop HasRingHomProperty isIntegral_appTop_of_universallyClosed Scheme.IdealSheafData RelEffCartierDiv RelEffCartierDiv.ext mapOnProdOver mapOnProdOver_fst mapOnProdOver_snd isPullback_mapOnProdOver isPullback_comap_snd_over RelEffCartierDiv.I mapOnProdOver_snd_assoc Scheme.IdealSheafData.comap_injective_of_flat_of_surjective"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "Hom.resLE_comp_ι Hom.map_appLE Opens.topIso_inv IdealSheafData.equivOfIsAffine Hom mk Γ Hom.flat_appTop Opens.ι_appIso topIso_hom Hom.appTop Opens.topIso_hom isoSpec Hom.finrank_of_isPullback affineOpens isoSpec_hom_naturality IdealSheafData.ext_of_isAffine IdealSheafData.ideal_map_of_isAffineHom Hom.ker_apply Opens Hom.appLE_map Hom.app_eq_appLE Hom.resLE_app_top Opens.ι_image_top IdealSheafData.ofIdealTop restrict IdealSheafData IdealSheafData.comap_injective_of_flat_of_surjective"
namespace IdealSheafData
p2m_export "AlgebraicGeometry.Scheme.IdealSheafData" "equivOfIsAffine comap_comp mk map subscheme subschemeι_app_surjective ideal ext_of_isAffine ideal_map_of_isAffineHom subschemeι comap ofIdealTop ker_subschemeι_app ideal_comap_of_isOpenImmersion comap_injective_of_flat_of_surjective"
p2m_open "AlgebraicGeometry.Scheme.IdealSheafData AlgebraicGeometry.Scheme AlgebraicGeometry"

variable {X Y : Scheme.{u}}

theorem ideal_comap_top [IsAffine X] [IsAffine Y] (I : X.IdealSheafData) (f : Y ⟶ X) :
    (I.comap f).ideal ⟨⊤, isAffineOpen_top Y⟩ =
      (I.ideal ⟨⊤, isAffineOpen_top X⟩).map f.appTop.hom := by
  have : IsAffine I.subscheme := isAffine_of_isAffineHom I.subschemeι
  have H := isPushout_appTop_of_isPullback (IsPullback.of_hasPullback f I.subschemeι)
  have := CommRingCat.ker_eq_map_ker_of_isPushout H
    (I.subschemeι_app_surjective ⟨⊤, isAffineOpen_top X⟩)
  rw [← ker_subschemeι_app I ⟨⊤, isAffineOpen_top X⟩, comap, Scheme.Hom.ker_apply]
  exact this

set_option backward.isDefEq.respectTransparency false in

theorem ideal_comap_of_le (I : X.IdealSheafData) (f : Y ⟶ X) (U : X.affineOpens)
    (V : Y.affineOpens) (hVU : (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens)) :
    (I.comap f).ideal V = (I.ideal U).map (f.appLE U V hVU).hom := by

  suffices key : ∀ (U' : X.affineOpens) (V' : Y.affineOpens),
      U' = ⟨(U : X.Opens).ι ''ᵁ ⊤, by simpa only [Scheme.Opens.ι_image_top] using U.2⟩ →
      V' = ⟨(V : Y.Opens).ι ''ᵁ ⊤, by simpa only [Scheme.Opens.ι_image_top] using V.2⟩ →
      ∀ (e : (V' : Y.Opens) ≤ f ⁻¹ᵁ (U' : X.Opens)),
        (I.comap f).ideal V' = (I.ideal U').map (f.appLE U' V' e).hom from
    key U V (Subtype.ext (U : X.Opens).ι_image_top.symm)
      (Subtype.ext (V : Y.Opens).ι_image_top.symm) hVU
  rintro _ _ rfl rfl e
  have : IsAffine (U : X.Opens) := U.2
  have : IsAffine (V : Y.Opens) := V.2

  have h := ideal_comap_top (I.comap (U : X.Opens).ι) (f.resLE U V hVU)
  rw [← comap_comp, Scheme.Hom.resLE_comp_ι, comap_comp,
    ideal_comap_of_isOpenImmersion (I.comap f) (V : Y.Opens).ι,
    ideal_comap_of_isOpenImmersion I (U : X.Opens).ι] at h
  simp only [Scheme.Opens.ι_appIso, Iso.refl_inv, Scheme.Hom.appTop,
    Scheme.Hom.resLE_app_top] at h
  convert h using 2
  all_goals first | rfl | (erw [Ideal.comap_id]) | skip
  congr 1
  simp only [Scheme.Opens.topIso_hom, Scheme.Opens.topIso_inv, eqToHom_op, Scheme.Hom.appLE_map,
    Scheme.Hom.map_appLE]

theorem ideal_comap_of_isAffineHom (I : X.IdealSheafData) (f : Y ⟶ X) [IsAffineHom f]
    (U : X.affineOpens) :
    (I.comap f).ideal ⟨f ⁻¹ᵁ U, U.2.preimage f⟩ = (I.ideal U).map (f.app U).hom := by
  rw [Scheme.Hom.app_eq_appLE]
  exact ideal_comap_of_le I f U ⟨f ⁻¹ᵁ U, U.2.preimage f⟩ le_rfl

end AlgebraicGeometry.Scheme.IdealSheafData

namespace RingHom p2m_export "RingHom" "restrict snd finrank inverse ker_comp_of_injective Flat Flat.respectsIso surjective Finite ext CodescendsAlong faithfullyFlat_algebraMap_iff FaithfullyFlat mk CodescendsAlong.mk flat_algebraMap_iff ker id comp comap_ker FinitePresentation toAlgebra" namespace Flat p2m_export "RingHom.Flat" "comp id respectsIso" end RingHom.Flat
p2m_open_scoped "RingHom RingHom.Flat" in
lemma RingHom.Flat.codescendsAlong_faithfullyFlat' :
    RingHom.CodescendsAlong (fun f => RingHom.Flat f) (fun f => RingHom.FaithfullyFlat f) := by
  refine RingHom.CodescendsAlong.mk _ RingHom.Flat.respectsIso ?_
  intro R S T _ _ _ _ _ h H
  rw [RingHom.faithfullyFlat_algebraMap_iff] at h
  rw [RingHom.flat_algebraMap_iff] at H ⊢
  exact Module.Flat.of_flat_tensorProduct R T S

namespace AlgebraicGeometry p2m_export "AlgebraicGeometry" "Scheme.Hom.resLE_comp_ι Scheme.Hom.map_appLE Scheme.Opens.topIso_inv Scheme.IdealSheafData.equivOfIsAffine Surjective HasAffineProperty IsFinite.iff_isIntegralHom_and_locallyOfFiniteType isPushout_appTop_of_isPullback Scheme.Hom Scheme.Hom.flat_appTop Scheme.Opens.ι_appIso ext_of_isAffine IsIntegralHom UniversallyClosed IsFinite isAffine_of_isAffineHom QuasiCompact IsAffine LocallyOfFiniteType Spec Spec.map Scheme Scheme.Hom.appTop Scheme.Opens.topIso_hom HasAffineProperty.iff_of_isAffine Flat Scheme.Hom.finrank_of_isPullback isAffineOpen_top Scheme.isoSpec_hom_naturality Scheme.IdealSheafData.ext_of_isAffine Scheme.IdealSheafData.ideal_map_of_isAffineHom HasRingHomProperty.descendsAlong_flat Scheme.Hom.ker_apply Scheme.Opens Scheme.Hom.appLE_map Scheme.Hom.app_eq_appLE LocallyOfFinitePresentation Scheme.Hom.resLE_app_top Scheme.Opens.ι_image_top IsAffineHom Scheme.IdealSheafData.ofIdealTop HasRingHomProperty isIntegral_appTop_of_universallyClosed Scheme.IdealSheafData RelEffCartierDiv RelEffCartierDiv.ext mapOnProdOver mapOnProdOver_fst mapOnProdOver_snd isPullback_mapOnProdOver isPullback_comap_snd_over RelEffCartierDiv.I mapOnProdOver_snd_assoc Scheme.IdealSheafData.comap_injective_of_flat_of_surjective" namespace Flat p2m_export "AlgebraicGeometry.Flat" "mk comp" end AlgebraicGeometry.Flat
p2m_open_scoped "AlgebraicGeometry AlgebraicGeometry.Flat" in
scoped instance AlgebraicGeometry.Flat.descendsAlong_surjective_inf_flat_inf_quasicompact' :
    MorphismProperty.DescendsAlong @AlgebraicGeometry.Flat
      (@AlgebraicGeometry.Surjective ⊓ @AlgebraicGeometry.Flat ⊓ @AlgebraicGeometry.QuasiCompact) :=
  AlgebraicGeometry.HasRingHomProperty.descendsAlong_flat RingHom.Flat.codescendsAlong_faithfullyFlat'

p2m_reactivate "FermatProofs.S_AlgebraicGeometry_RelEffCartierDiv_existsUnique_pullbackAlong_eq_of_isPullback_of_isAffine.AlgebraicGeometry.Flat"
namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.Hom.resLE_comp_ι Scheme.Hom.map_appLE Scheme.Opens.topIso_inv Scheme.IdealSheafData.equivOfIsAffine Surjective HasAffineProperty IsFinite.iff_isIntegralHom_and_locallyOfFiniteType isPushout_appTop_of_isPullback Scheme.Hom Scheme.Hom.flat_appTop Scheme.Opens.ι_appIso ext_of_isAffine IsIntegralHom UniversallyClosed IsFinite isAffine_of_isAffineHom QuasiCompact IsAffine LocallyOfFiniteType Spec Spec.map Scheme Scheme.Hom.appTop Scheme.Opens.topIso_hom HasAffineProperty.iff_of_isAffine Flat Scheme.Hom.finrank_of_isPullback isAffineOpen_top Scheme.isoSpec_hom_naturality Scheme.IdealSheafData.ext_of_isAffine Scheme.IdealSheafData.ideal_map_of_isAffineHom HasRingHomProperty.descendsAlong_flat Scheme.Hom.ker_apply Scheme.Opens Scheme.Hom.appLE_map Scheme.Hom.app_eq_appLE LocallyOfFinitePresentation Scheme.Hom.resLE_app_top Scheme.Opens.ι_image_top IsAffineHom Scheme.IdealSheafData.ofIdealTop HasRingHomProperty isIntegral_appTop_of_universallyClosed Scheme.IdealSheafData RelEffCartierDiv RelEffCartierDiv.ext mapOnProdOver mapOnProdOver_fst mapOnProdOver_snd isPullback_mapOnProdOver isPullback_comap_snd_over RelEffCartierDiv.I mapOnProdOver_snd_assoc Scheme.IdealSheafData.comap_injective_of_flat_of_surjective"
namespace RelEffCartierDiv
p2m_export "AlgebraicGeometry.RelEffCartierDiv" "ext pullbackAlong I mk flat isFinite finrank_eq locallyOfFinitePresentation"
namespace AffineDescent
p2m_open "AlgebraicGeometry.RelEffCartierDiv AlgebraicGeometry"

variable {𝒞 S : Scheme.{u}} [IsAffine 𝒞] [IsAffine S] {f : 𝒞 ⟶ S} {r : ℕ}
  {X Y R : Scheme.{u}} [IsAffine X] [IsAffine Y] {gX : X ⟶ S} {gY : Y ⟶ S} {gR : R ⟶ S}
  (p : X ⟶ Y) (hp : p ≫ gY = gX)
  (s t : R ⟶ X) (hs : s ≫ gX = gR) (ht : t ≫ gX = gR) (hR : IsPullback s t p p)

include hR in
omit [IsAffine 𝒞] [IsAffine S] [IsAffine X] [IsAffine Y] in

lemma isPullback_mapOnProdOver_kernelPair :
    IsPullback (mapOnProdOver f s hs) (mapOnProdOver f t ht)
      (mapOnProdOver f p hp) (mapOnProdOver f p hp) := by
  have outer := (isPullback_mapOnProdOver f s hs).paste_vert hR
  rw [← mapOnProdOver_snd f t ht, ← mapOnProdOver_snd f p hp] at outer
  refine IsPullback.of_bot outer ?_ (isPullback_mapOnProdOver f p hp)
  apply pullback.hom_ext
  · simp only [Category.assoc, mapOnProdOver_fst]
  · simp only [Category.assoc, mapOnProdOver_snd, mapOnProdOver_snd_assoc, hR.w]

variable [IsFinite p] [Flat p] [Surjective p]

include hp in
omit [IsFinite p] in

lemma faithfullyFlat_appTop_mapOnProdOver :
    letI := (mapOnProdOver f p hp).appTop.hom.toAlgebra
    Module.FaithfullyFlat Γ(pullback f gY, ⊤) Γ(pullback f gX, ⊤) := by
  haveI : IsAffine (pullback f gY) := isAffine_of_isAffineHom (pullback.snd f gY)
  haveI : IsAffine (pullback f gX) := isAffine_of_isAffineHom (pullback.snd f gX)
  set π := mapOnProdOver f p hp
  haveI : Flat π := MorphismProperty.of_isPullback (isPullback_mapOnProdOver f p hp).flip inferInstance
  haveI : Surjective π :=
    MorphismProperty.of_isPullback (isPullback_mapOnProdOver f p hp).flip inferInstance
  letI := π.appTop.hom.toAlgebra
  haveI : Module.Flat Γ(pullback f gY, ⊤) Γ(pullback f gX, ⊤) := Scheme.Hom.flat_appTop π
  refine Module.FaithfullyFlat.of_comap_surjective ?_

  have hsurj : Surjective (Spec.map π.appTop) := by
    have : Spec.map π.appTop = (pullback f gX).isoSpec.inv ≫ π ≫ (pullback f gY).isoSpec.hom := by
      rw [← Scheme.isoSpec_hom_naturality, Iso.inv_hom_id_assoc]
    rw [this]
    infer_instance
  exact hsurj.surj

end AlgebraicGeometry.RelEffCartierDiv.AffineDescent
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_RelEffCartierDiv_existsUnique_pullbackAlong_eq_of_isPullback_of_isAffine.AlgebraicGeometry.Flat"
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_RelEffCartierDiv_existsUnique_pullbackAlong_eq_of_isPullback_of_isAffine.AlgebraicGeometry.Flat"
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_RelEffCartierDiv_existsUnique_pullbackAlong_eq_of_isPullback_of_isAffine.AlgebraicGeometry.Flat"

open _root_.AlgebraicGeometry _root_.FermatProofs.S_AlgebraicGeometry_RelEffCartierDiv_existsUnique_pullbackAlong_eq_of_isPullback_of_isAffine.AlgebraicGeometry _root_.FermatProofs.S_AlgebraicGeometry_RelEffCartierDiv_existsUnique_pullbackAlong_eq_of_isPullback_of_isAffine.AlgebraicGeometry.RelEffCartierDiv.AffineDescent in
theorem solution
    {𝒞 S : Scheme.{u}} [IsAffine 𝒞] [IsAffine S] {f : 𝒞 ⟶ S} {r : ℕ}
    {X Y R : Scheme.{u}} [IsAffine X] [IsAffine Y] {gX : X ⟶ S} {gY : Y ⟶ S} {gR : R ⟶ S}
    (p : X ⟶ Y) (hp : p ≫ gY = gX)
    [IsFinite p] [Flat p] [LocallyOfFinitePresentation p] [Surjective p]
    (s t : R ⟶ X) (hs : s ≫ gX = gR) (ht : t ≫ gX = gR) (hR : IsPullback s t p p)
    (D : RelEffCartierDiv f r gX) (hD : D.pullbackAlong s hs = D.pullbackAlong t ht) :
    ∃! DY : RelEffCartierDiv f r gY, DY.pullbackAlong p hp = D := by
  classical

  haveI : IsAffine (pullback f gY) := isAffine_of_isAffineHom (pullback.snd f gY)
  haveI : IsAffine (pullback f gX) := isAffine_of_isAffineHom (pullback.snd f gX)
  haveI : IsAffineHom s := MorphismProperty.of_isPullback hR.flip inferInstance
  haveI : IsAffine R := isAffine_of_isAffineHom s
  haveI : IsAffine (pullback f gR) := isAffine_of_isAffineHom (pullback.snd f gR)
  set π := mapOnProdOver f p hp with hπ
  haveI : Flat π := MorphismProperty.of_isPullback (isPullback_mapOnProdOver f p hp).flip inferInstance
  haveI : Surjective π :=
    MorphismProperty.of_isPullback (isPullback_mapOnProdOver f p hp).flip inferInstance

  have huniq : ∀ DY DY' : RelEffCartierDiv f r gY,
      DY.pullbackAlong p hp = D → DY'.pullbackAlong p hp = D → DY = DY' := by
    intro DY DY' h h'
    refine RelEffCartierDiv.ext (Scheme.IdealSheafData.comap_injective_of_flat_of_surjective π ?_)
    exact (congrArg RelEffCartierDiv.I h).trans (congrArg RelEffCartierDiv.I h').symm
  suffices hex : ∃ DY : RelEffCartierDiv f r gY, DY.pullbackAlong p hp = D by
    obtain ⟨DY, hDY⟩ := hex
    exact ⟨DY, hDY, fun DY' hDY' => huniq DY' DY hDY' hDY⟩

  letI alg := π.appTop.hom.toAlgebra
  haveI : Module.FaithfullyFlat Γ(pullback f gY, ⊤) Γ(pullback f gX, ⊤) :=
    faithfullyFlat_appTop_mapOnProdOver p hp
  have h1 := isPushout_appTop_of_isPullback
    (isPullback_mapOnProdOver_kernelPair (f := f) p hp s t hs ht hR)
  have h2 : IsPushout π.appTop π.appTop
      (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
        Γ(pullback f gX, ⊤) →+* Γ(pullback f gX, ⊤) ⊗[Γ(pullback f gY, ⊤)] Γ(pullback f gX, ⊤)))
      (CommRingCat.ofHom ((Algebra.TensorProduct.includeRight :
        Γ(pullback f gX, ⊤) →ₐ[Γ(pullback f gY, ⊤)]
          Γ(pullback f gX, ⊤) ⊗[Γ(pullback f gY, ⊤)] Γ(pullback f gX, ⊤)) :
        Γ(pullback f gX, ⊤) →+* Γ(pullback f gX, ⊤) ⊗[Γ(pullback f gY, ⊤)] Γ(pullback f gX, ⊤))) := by
    exact CommRingCat.isPushout_tensorProduct Γ(pullback f gY, ⊤) Γ(pullback f gX, ⊤) Γ(pullback f gX, ⊤)
  let e := h1.isoIsPushout _ _ h2
  have heL : e.hom.hom.comp (mapOnProdOver f s hs).appTop.hom = Algebra.TensorProduct.includeLeftRingHom := by
    rw [← CommRingCat.hom_comp, IsPushout.inl_isoIsPushout_hom, CommRingCat.hom_ofHom]
  have heR : e.hom.hom.comp (mapOnProdOver f t ht).appTop.hom =
      ((Algebra.TensorProduct.includeRight :
        Γ(pullback f gX, ⊤) →ₐ[Γ(pullback f gY, ⊤)]
          Γ(pullback f gX, ⊤) ⊗[Γ(pullback f gY, ⊤)] Γ(pullback f gX, ⊤)) : _ →+* _) := by
    rw [← CommRingCat.hom_comp, IsPushout.inr_isoIsPushout_hom, CommRingCat.hom_ofHom]

  set IB : Ideal Γ(pullback f gX, ⊤) := D.I.ideal ⟨⊤, isAffineOpen_top _⟩ with hIB
  have hinv : D.I.comap (mapOnProdOver f s hs) = D.I.comap (mapOnProdOver f t ht) :=
    congrArg RelEffCartierDiv.I hD
  have hinv' : IB.map (mapOnProdOver f s hs).appTop.hom = IB.map (mapOnProdOver f t ht).appTop.hom := by
    rw [hIB, ← Scheme.IdealSheafData.ideal_comap_top, ← Scheme.IdealSheafData.ideal_comap_top, hinv]
  have hDC : IB.map (Algebra.TensorProduct.includeLeftRingHom :
        Γ(pullback f gX, ⊤) →+* Γ(pullback f gX, ⊤) ⊗[Γ(pullback f gY, ⊤)] Γ(pullback f gX, ⊤)) =
      IB.map ((Algebra.TensorProduct.includeRight :
        Γ(pullback f gX, ⊤) →ₐ[Γ(pullback f gY, ⊤)]
          Γ(pullback f gX, ⊤) ⊗[Γ(pullback f gY, ⊤)] Γ(pullback f gX, ⊤)) : _ →+* _) := by
    rw [← heL, ← heR, ← Ideal.map_map, ← Ideal.map_map, hinv']

  have hdesc := Ideal.map_comap_eq_self_of_map_includeLeft_eq_map_includeRight IB hDC
  set IA : Ideal Γ(pullback f gY, ⊤) := IB.comap (algebraMap _ _) with hIA
  let DYI : (pullback f gY).IdealSheafData := Scheme.IdealSheafData.ofIdealTop IA
  have hDYI : DYI.ideal ⟨⊤, isAffineOpen_top _⟩ = IA :=
    Scheme.IdealSheafData.equivOfIsAffine.apply_symm_apply IA
  have key : DYI.comap π = D.I := by
    apply Scheme.IdealSheafData.ext_of_isAffine
    rw [Scheme.IdealSheafData.ideal_comap_top, hDYI]
    exact hdesc

  have sq := isPullback_comap_snd_over DYI p hp
  set zY := DYI.subschemeι ≫ pullback.snd f gY with hzY
  set zX := (DYI.comap (mapOnProdOver f p hp)).subschemeι ≫ pullback.snd f gX with hzX
  haveI : IsFinite zX := by rw [hzX, key]; exact D.isFinite
  haveI : Flat zX := by rw [hzX, key]; exact D.flat
  haveI : LocallyOfFinitePresentation zX := by rw [hzX, key]; exact D.locallyOfFinitePresentation
  have hrkX : ∀ x, zX.finrank x = r := by rw [hzX, key]; exact D.finrank_eq
  have hQ : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme) p :=
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩

  haveI : Flat zY :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := @Flat)
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) sq.flip hQ inferInstance
  haveI : LocallyOfFinitePresentation zY :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := @LocallyOfFinitePresentation)
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) sq.flip hQ inferInstance
  haveI : LocallyOfFiniteType zY :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := @LocallyOfFiniteType)
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) sq.flip hQ inferInstance
  haveI : UniversallyClosed zY :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := @UniversallyClosed)
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) sq.flip hQ inferInstance
  haveI : IsAffine DYI.subscheme := isAffine_of_isAffineHom DYI.subschemeι
  haveI : IsIntegralHom zY := by
    rw [HasAffineProperty.iff_of_isAffine (P := @IsIntegralHom)]
    exact ⟨inferInstance, isIntegral_appTop_of_universallyClosed zY⟩
  haveI : IsFinite zY := (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType zY).2 ⟨inferInstance, inferInstance⟩
  have hrkY : ∀ y, zY.finrank y = r := by
    intro y
    obtain ⟨x, rfl⟩ := p.surjective y
    rw [← Scheme.Hom.finrank_of_isPullback _ _ _ _ sq x]
    exact hrkX x
  exact ⟨⟨DYI, ‹_›, ‹_›, ‹_›, hrkY⟩, RelEffCartierDiv.ext key⟩
end S_AlgebraicGeometry_RelEffCartierDiv_existsUnique_pullbackAlong_eq_of_isPullback_of_isAffine
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.RelEffCartierDiv.existsUnique_pullbackAlong_eq_of_isPullback_of_isAffine
    {𝒞 S : Scheme.{u}} [IsAffine 𝒞] [IsAffine S] {f : 𝒞 ⟶ S} {r : ℕ}
    {X Y R : Scheme.{u}} [IsAffine X] [IsAffine Y] {gX : X ⟶ S} {gY : Y ⟶ S} {gR : R ⟶ S}
    (p : X ⟶ Y) (hp : p ≫ gY = gX)
    [IsFinite p] [Flat p] [LocallyOfFinitePresentation p] [Surjective p]
    (s t : R ⟶ X) (hs : s ≫ gX = gR) (ht : t ≫ gX = gR) (hR : IsPullback s t p p)
    (D : RelEffCartierDiv f r gX) (hD : D.pullbackAlong s hs = D.pullbackAlong t ht) :
    ∃! DY : RelEffCartierDiv f r gY, DY.pullbackAlong p hp = D := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_RelEffCartierDiv_existsUnique_pullbackAlong_eq_of_isPullback_of_isAffine.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_RelEffCartierDiv_pullbackAlong_injective

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

open AlgebraicGeometry in
theorem solution
    {𝒞 S : Scheme.{u}} {f : 𝒞 ⟶ S} {r : ℕ} {T T' : Scheme.{u}} {g : T ⟶ S} {g' : T' ⟶ S}
    (φ : T ⟶ T') (hφ : φ ≫ g' = g) [Flat φ] [Surjective φ] :
    Function.Injective fun D : RelEffCartierDiv f r g' => D.pullbackAlong φ hφ := by
  intro D E h
  have hI := congrArg RelEffCartierDiv.I h
  change D.I.comap (mapOnProdOver f φ hφ) = E.I.comap (mapOnProdOver f φ hφ) at hI

  haveI : Flat (mapOnProdOver f φ hφ) :=
    MorphismProperty.of_isPullback (isPullback_mapOnProdOver f φ hφ).flip inferInstance
  haveI : Surjective (mapOnProdOver f φ hφ) :=
    MorphismProperty.of_isPullback (isPullback_mapOnProdOver f φ hφ).flip inferInstance
  exact RelEffCartierDiv.ext
    (Scheme.IdealSheafData.comap_injective_of_flat_of_surjective (mapOnProdOver f φ hφ) hI)
end S_AlgebraicGeometry_RelEffCartierDiv_pullbackAlong_injective
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.RelEffCartierDiv.pullbackAlong_injective
    {𝒞 S : Scheme.{u}} {f : 𝒞 ⟶ S} {r : ℕ} {T T' : Scheme.{u}} {g : T ⟶ S} {g' : T' ⟶ S}
    (φ : T ⟶ T') (hφ : φ ≫ g' = g) [Flat φ] [Surjective φ] :
    Function.Injective fun D : RelEffCartierDiv f r g' => D.pullbackAlong φ hφ := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_RelEffCartierDiv_pullbackAlong_injective.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_RelEffCartierDiv_exists_isUniversal_of_isAffine
attribute [-instance] AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instNeg AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulInt AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAddCommGroup AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAdd AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSub AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulNat AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instZero
attribute [-simp] AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.sub_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_restrictGlobalSections AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.add_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.sizeOf_spec AlgebraicGeometry.Scheme.IdealSheafData.coe_resLE AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.smul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_ofLE_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.ideal_range AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zero_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_sectionRestrict AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.comp_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.neg_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.id_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_mulRight_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.nsmul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.injEq AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zsmul_app

set_option autoImplicit false

universe v u

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_RelEffCartierDiv_exists_isUniversal_of_isAffine.AlgebraicGeometry"

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "SmoothOfRelativeDimension isAffine_of_isAffineHom IsAffine Scheme Smooth IsSeparated IsAffineHom fibrePowOver fibrePowOver.proj fibrePowOver.toBase fibrePowOver.proj_comp prodKerGraph SameDivisor RelEffCartierDiv RelEffCartierDiv.ext mapOnProdOver PullsBackOver PullsBackOver.eq_pullbackAlong RelEffCartierDiv.I RelEffCartierDiv.exists_I_eq_prodKerGraph prodKerGraph_comap_mapOnProdOver RelEffCartierDiv.exists_sameDivisorScheme Scheme.exists_affine_quotient_of_finiteLocallyFree_equivalenceRelation RelEffCartierDiv.existsUnique_pullbackAlong_eq_of_isPullback_of_isAffine RelEffCartierDiv.pullbackAlong_injective"
namespace RelEffCartierDiv
p2m_export "AlgebraicGeometry.RelEffCartierDiv" "ext pullbackAlong pullbackAlong_comp I IsUniversal exists_split exists_I_eq_prodKerGraph exists_sameDivisorScheme existsUnique_pullbackAlong_eq_of_isPullback_of_isAffine pullbackAlong_injective"
namespace ChartAffine
p2m_open "AlgebraicGeometry.RelEffCartierDiv AlgebraicGeometry"

theorem prodKerGraph_congr'' {𝒞 S : Scheme.{u}} (f : 𝒞 ⟶ S) {r : ℕ} {T : Scheme.{u}} {g : T ⟶ S}
    {a a' : Fin r → (T ⟶ 𝒞)} (h : a = a') (ha : ∀ i, a i ≫ f = g) (ha' : ∀ i, a' i ≫ f = g) :
    prodKerGraph f a ha = prodKerGraph f a' ha' := by
  subst h; rfl

lemma pullbackAlong_congr_hom {𝒞 S : Scheme.{u}} {f : 𝒞 ⟶ S} {r : ℕ} {T T' : Scheme.{u}}
    {g : T ⟶ S} {g' : T' ⟶ S} (D : RelEffCartierDiv f r g') {φ₁ φ₂ : T ⟶ T'} (e : φ₁ = φ₂)
    (h₁ : φ₁ ≫ g' = g) (h₂ : φ₂ ≫ g' = g) : D.pullbackAlong φ₁ h₁ = D.pullbackAlong φ₂ h₂ := by
  subst e; rfl

lemma pullbackAlong_congr_base {𝒞 S : Scheme.{u}} {f : 𝒞 ⟶ S} {r : ℕ} {T T' : Scheme.{u}}
    {g₁ g₂ : T ⟶ S} {g' : T' ⟶ S} (D : RelEffCartierDiv f r g') (e : g₁ = g₂)
    {φ ψ : T ⟶ T'} (hφ₁ : φ ≫ g' = g₁) (hψ₁ : ψ ≫ g' = g₁) (hφ₂ : φ ≫ g' = g₂) (hψ₂ : ψ ≫ g' = g₂)
    (h : D.pullbackAlong φ hφ₁ = D.pullbackAlong ψ hψ₁) :
    (D.pullbackAlong φ hφ₂).I = (D.pullbackAlong ψ hψ₂).I := by
  subst e; exact congrArg RelEffCartierDiv.I h

lemma sameDivisor_symm' {𝒞 S : Scheme.{u}} (f : 𝒞 ⟶ S) {r : ℕ} {T : Scheme.{u}} {g g' : T ⟶ S}
    (e : g = g') {a b : Fin r → (T ⟶ 𝒞)} (ha : ∀ i, a i ≫ f = g) (hb : ∀ i, b i ≫ f = g)
    (hb' : ∀ i, b i ≫ f = g') (ha' : ∀ i, a i ≫ f = g') :
    SameDivisor f a ha b hb → SameDivisor f b hb' a ha' := by
  subst e; exact fun h => h.symm

lemma sameDivisor_trans' {𝒞 S : Scheme.{u}} (f : 𝒞 ⟶ S) {r : ℕ} {T : Scheme.{u}}
    {g g' g'' : T ⟶ S} (e : g = g') (e' : g = g'') {a b c : Fin r → (T ⟶ 𝒞)}
    (ha : ∀ i, a i ≫ f = g) (hb : ∀ i, b i ≫ f = g)
    (hb' : ∀ i, b i ≫ f = g') (hc' : ∀ i, c i ≫ f = g')
    (ha'' : ∀ i, a i ≫ f = g'') (hc'' : ∀ i, c i ≫ f = g'') :
    SameDivisor f a ha b hb → SameDivisor f b hb' c hc' → SameDivisor f a ha'' c hc'' := by
  subst e; subst e'; exact fun h h' => h.trans h'

variable {𝒞 S : Scheme.{u}} [IsAffine 𝒞] [IsAffine S] (f : 𝒞 ⟶ S)
  [IsSeparated f] [SmoothOfRelativeDimension 1 f] (r : ℕ)

set_option backward.isDefEq.respectTransparency false in
theorem main : ∃ (Y : Scheme.{u}) (_ : IsAffine Y) (y : Y ⟶ S) (Duniv : RelEffCartierDiv f r y),
    Duniv.IsUniversal := by

  have haffHom : IsAffineHom (fibrePowOver.toBase f r) :=
    MorphismProperty.widePullback_base (P := @IsAffineHom) (fun _ : Fin r => 𝒞) (fun _ => f)
      fun _ => inferInstance
  have hXaff : IsAffine (fibrePowOver f r) := isAffine_of_isAffineHom (fibrePowOver.toBase f r)
  obtain ⟨Dt, hDt⟩ := RelEffCartierDiv.exists_I_eq_prodKerGraph (f := f)
    (fibrePowOver.proj f r) (fibrePowOver.proj_comp f r)
  have key : ∀ {T' : Scheme.{u}} (g' : T' ⟶ S) (u : T' ⟶ fibrePowOver f r)
      (hu : u ≫ fibrePowOver.toBase f r = g'),
      (Dt.pullbackAlong u hu).I = prodKerGraph f (fun i => u ≫ fibrePowOver.proj f r i)
        (fun i => by rw [Category.assoc, fibrePowOver.proj_comp, hu]) := by
    intro T' g' u hu
    change Dt.I.comap (mapOnProdOver f u hu) = _
    rw [hDt]
    exact prodKerGraph_comap_mapOnProdOver _ _ u hu

  obtain ⟨R, s, t, hst, hcl, ⟨hsfin, hsflat, hslfp, hssurj, -⟩, ⟨htfin, htflat, htlfp, htsurj, -⟩, hR⟩ :=
    RelEffCartierDiv.exists_sameDivisorScheme f r
  have hmono : ∀ {T : Scheme.{u}} (a b : T ⟶ R), a ≫ s = b ≫ s → a ≫ t = b ≫ t → a = b := by
    intro T a b h1 h2
    rw [← cancel_mono (pullback.lift s t hst)]
    apply pullback.hom_ext <;> simp [h1, h2]
  have hequiv : ∀ T : Scheme.{u},
      _root_.Equivalence fun x y : T ⟶ fibrePowOver f r => ∃ φ : T ⟶ R, φ ≫ s = x ∧ φ ≫ t = y := by
    intro T
    have hbase : ∀ {x y : T ⟶ fibrePowOver f r}, (∃ φ : T ⟶ R, φ ≫ s = x ∧ φ ≫ t = y) →
        x ≫ fibrePowOver.toBase f r = y ≫ fibrePowOver.toBase f r := by
      rintro x y ⟨φ, rfl, rfl⟩
      rw [Category.assoc, Category.assoc, hst]
    refine ⟨fun x => (hR x x rfl).mpr rfl, fun {x y} hxy => ?_, fun {x y z} hxy hyz => ?_⟩
    · have hb := hbase hxy
      exact (hR y x hb.symm).mpr (sameDivisor_symm' f hb _ _ _ _ ((hR x y hb).mp hxy))
    · have hb₁ := hbase hxy
      have hb₂ := hbase hyz
      exact (hR x z (hb₁.trans hb₂)).mpr
        (sameDivisor_trans' f hb₁ rfl _ _ _ _ _ _ ((hR x y hb₁).mp hxy) ((hR y z hb₂).mp hyz))

  obtain ⟨Y, hYaff, p, w, hpfin, hpflat, hplfp, hpsurj, hsq, ⟨hcoeq⟩⟩ :=
    Scheme.exists_affine_quotient_of_finiteLocallyFree_equivalenceRelation s t hmono hequiv
  have hwb : s ≫ fibrePowOver.toBase f r = t ≫ fibrePowOver.toBase f r := hst
  let y : Y ⟶ S := Cofork.IsColimit.desc hcoeq (fibrePowOver.toBase f r) hwb
  have hp : p ≫ y = fibrePowOver.toBase f r := Cofork.IsColimit.π_desc' hcoeq _ hwb

  have hinv : Dt.pullbackAlong s rfl = Dt.pullbackAlong t hst.symm := by
    apply RelEffCartierDiv.ext
    rw [key _ s rfl, key _ t hst.symm]
    exact (hR s t hst).mp ⟨𝟙 R, Category.id_comp _, Category.id_comp _⟩
  obtain ⟨DY, hDY, -⟩ := RelEffCartierDiv.existsUnique_pullbackAlong_eq_of_isPullback_of_isAffine
    (gR := s ≫ fibrePowOver.toBase f r) p hp s t rfl hst.symm hsq Dt hinv

  refine ⟨Y, hYaff, y, DY, ?_⟩
  intro T g D
  obtain ⟨P, gP, π, hπ, b, hb, hπfin, hπflat, hπlfp, hπsurj, -, hI, -⟩ := D.exists_split

  let u : P ⟶ fibrePowOver f r := WidePullback.lift gP b hb
  have hub : ∀ i, u ≫ fibrePowOver.proj f r i = b i := fun i => WidePullback.lift_π _ _ _ _ _
  have hutb : u ≫ fibrePowOver.toBase f r = gP := WidePullback.lift_base _ _ _ _
  have hDu : Dt.pullbackAlong u hutb = D.pullbackAlong π hπ := by
    apply RelEffCartierDiv.ext
    rw [key _ u hutb, hI]
    exact prodKerGraph_congr'' f (funext hub) _ _

  have hcompat : ∀ {Z : Scheme.{u}} (g₁ g₂ : Z ⟶ P), g₁ ≫ π = g₂ ≫ π →
      g₁ ≫ (u ≫ p) = g₂ ≫ (u ≫ p) := by
    intro Z g₁ g₂ h12
    have hb12 : (g₁ ≫ u) ≫ fibrePowOver.toBase f r = (g₂ ≫ u) ≫ fibrePowOver.toBase f r := by
      rw [Category.assoc, Category.assoc, hutb, ← hπ, reassoc_of% h12]
    have hsd : SameDivisor f (fun i => (g₁ ≫ u) ≫ fibrePowOver.proj f r i)
        (fun i => by rw [Category.assoc, fibrePowOver.proj_comp])
        (fun i => (g₂ ≫ u) ≫ fibrePowOver.proj f r i)
        (fun i => by rw [Category.assoc, fibrePowOver.proj_comp, hb12]) := by
      change prodKerGraph f _ _ = prodKerGraph f _ _
      rw [← key _ (g₁ ≫ u) rfl, ← key _ (g₂ ≫ u) hb12.symm]
      have hg₁ : g₁ ≫ gP = (g₁ ≫ u) ≫ fibrePowOver.toBase f r := by rw [Category.assoc, hutb]
      have hg₂ : g₂ ≫ gP = (g₁ ≫ u) ≫ fibrePowOver.toBase f r := by
        rw [hb12, Category.assoc, hutb]
      have e1 := Dt.pullbackAlong_comp u hutb g₁ hg₁
      have e2 := Dt.pullbackAlong_comp u hutb g₂ hg₂
      rw [hDu, D.pullbackAlong_comp] at e1 e2
      exact congrArg RelEffCartierDiv.I
        (e1.symm.trans ((pullbackAlong_congr_hom D (by rw [h12]) _ _).trans e2))
    obtain ⟨φ, h1, h2⟩ := (hR (g₁ ≫ u) (g₂ ≫ u) hb12).mpr hsd
    calc g₁ ≫ u ≫ p = φ ≫ s ≫ p := by rw [← Category.assoc, ← h1, Category.assoc]
      _ = φ ≫ t ≫ p := by rw [w]
      _ = g₂ ≫ u ≫ p := by rw [← Category.assoc, h2, Category.assoc]

  let φT : T ⟶ Y := EffectiveEpi.desc π (u ≫ p) hcompat
  have hfac : π ≫ φT = u ≫ p := EffectiveEpi.fac π (u ≫ p) hcompat
  have hφy : φT ≫ y = g := by
    rw [← cancel_epi π, reassoc_of% hfac, hp, hutb, hπ]
  have hDφT : DY.pullbackAlong φT hφy = D := by
    apply RelEffCartierDiv.pullbackAlong_injective π hπ
    change (DY.pullbackAlong φT hφy).pullbackAlong π hπ = D.pullbackAlong π hπ
    rw [DY.pullbackAlong_comp, pullbackAlong_congr_hom DY hfac _
      (by rw [Category.assoc, hp, hutb]), ← DY.pullbackAlong_comp p hp u hutb, hDY, hDu]
  refine ⟨⟨φT, hφy⟩, (congrArg RelEffCartierDiv.I hDφT :), ?_⟩

  rintro ⟨φ', hφ'y⟩ hPB'
  have hD' : DY.pullbackAlong φ' hφ'y = D := (PullsBackOver.eq_pullbackAlong hPB').symm
  apply Subtype.ext
  change φ' = φT
  let pr := pullback.fst φ' p
  let v := pullback.snd φ' p
  let q₁ := pullback.fst pr π
  let q₂ := pullback.snd pr π
  let k : pullback pr π ⟶ S := (q₁ ≫ pr) ≫ g
  have hv : (q₁ ≫ v) ≫ fibrePowOver.toBase f r = k := by
    simp only [k, Category.assoc, ← hp, ← hφ'y]
    rw [← pullback.condition_assoc]
  have hu' : (q₂ ≫ u) ≫ fibrePowOver.toBase f r = k := by
    simp only [k, Category.assoc, hutb, ← hπ]
    rw [← pullback.condition_assoc]
  have E : Dt.pullbackAlong (q₁ ≫ v) hv = Dt.pullbackAlong (q₂ ≫ u) hu' := by
    have L : Dt.pullbackAlong (q₁ ≫ v) hv = D.pullbackAlong (q₁ ≫ pr) rfl := by
      rw [← hDY, DY.pullbackAlong_comp, pullbackAlong_congr_hom DY
        (show (q₁ ≫ v) ≫ p = (q₁ ≫ pr) ≫ φ' by rw [Category.assoc, Category.assoc,
          pullback.condition]) _ (by rw [Category.assoc, hφ'y]),
        ← DY.pullbackAlong_comp φ' hφ'y (q₁ ≫ pr) rfl, hD']
    have R' : Dt.pullbackAlong (q₂ ≫ u) hu' = D.pullbackAlong (q₁ ≫ pr) rfl := by
      rw [← hDY, DY.pullbackAlong_comp, pullbackAlong_congr_hom DY
        (show (q₂ ≫ u) ≫ p = (q₂ ≫ π) ≫ φT by rw [Category.assoc, Category.assoc, hfac]) _
          (by rw [Category.assoc, hφy]; change (q₂ ≫ π) ≫ g = (q₁ ≫ pr) ≫ g
              change (pullback.snd pr π ≫ π) ≫ g = (pullback.fst pr π ≫ pr) ≫ g
              rw [pullback.condition]),
        ← DY.pullbackAlong_comp φT hφy (q₂ ≫ π) (show (q₂ ≫ π) ≫ g = k by
          change (pullback.snd pr π ≫ π) ≫ g = (pullback.fst pr π ≫ pr) ≫ g
          rw [pullback.condition]), hDφT]
      exact pullbackAlong_congr_hom D (pullback.condition (f := pr) (g := π)).symm _ _
    exact L.trans R'.symm
  have hsd : SameDivisor f (fun i => (q₁ ≫ v) ≫ fibrePowOver.proj f r i)
      (fun i => by rw [Category.assoc, fibrePowOver.proj_comp])
      (fun i => (q₂ ≫ u) ≫ fibrePowOver.proj f r i)
      (fun i => by rw [Category.assoc, fibrePowOver.proj_comp, hu', hv]) := by
    change prodKerGraph f _ _ = prodKerGraph f _ _
    rw [← key _ (q₁ ≫ v) rfl, ← key _ (q₂ ≫ u) (hu'.trans hv.symm)]
    exact pullbackAlong_congr_base Dt hv.symm _ _ _ _ E
  obtain ⟨ρ, hρs, hρt⟩ := (hR (q₁ ≫ v) (q₂ ≫ u) (hv.trans hu'.symm)).mpr hsd
  have hvp : (q₁ ≫ v) ≫ p = (q₂ ≫ u) ≫ p := by
    rw [← hρs, Category.assoc, w, ← Category.assoc, hρt]
  have : Epi (q₁ ≫ pr) := epi_comp _ _
  rw [← cancel_epi (q₁ ≫ pr)]
  calc (q₁ ≫ pr) ≫ φ' = (q₁ ≫ v) ≫ p := by
        rw [Category.assoc, Category.assoc, pullback.condition]
    _ = (q₂ ≫ u) ≫ p := hvp
    _ = (q₂ ≫ π) ≫ φT := by rw [Category.assoc, Category.assoc, hfac]
    _ = (q₁ ≫ pr) ≫ φT := by
        change (pullback.snd pr π ≫ π) ≫ φT = (pullback.fst pr π ≫ pr) ≫ φT
        rw [pullback.condition]

end AlgebraicGeometry.RelEffCartierDiv.ChartAffine

theorem solution
    {𝒞 S : Scheme.{u}} [IsAffine 𝒞] [IsAffine S] (f : 𝒞 ⟶ S)
    [IsSeparated f] [SmoothOfRelativeDimension 1 f] (r : ℕ) :
    ∃ (Y : Scheme.{u}) (_ : IsAffine Y) (y : Y ⟶ S) (Duniv : RelEffCartierDiv f r y),
      Duniv.IsUniversal :=
  AlgebraicGeometry.RelEffCartierDiv.ChartAffine.main f r
end S_AlgebraicGeometry_RelEffCartierDiv_exists_isUniversal_of_isAffine
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.RelEffCartierDiv.subsingleton_of_degree_zero AlgebraicGeometry.RelEffCartierDiv.isIso_subschemeIota_snd_of_degree_one AlgebraicGeometry.isIso_ker_graphOver_subschemeIota_snd AlgebraicGeometry.isClosedImmersion_graphOver AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instNeg AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulInt AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAddCommGroup AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAdd AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSub AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulNat AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instZero
attribute [-simp] AlgebraicGeometry.prodKerGraph_one AlgebraicGeometry.fibrePowOver.proj_comp AlgebraicGeometry.prodKerGraph_zero AlgebraicGeometry.RelEffCartierDiv.empty_I AlgebraicGeometry.fibrePowOver.proj_comp_assoc AlgebraicGeometry.graphOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.toPoint_comp AlgebraicGeometry.RelEffCartierDiv.toPoint_comp_assoc AlgebraicGeometry.graphOver_fst AlgebraicGeometry.RelEffCartierDiv.ofPoint_I AlgebraicGeometry.graphOver_snd AlgebraicGeometry.graphOver_snd_assoc AlgebraicCurve.SymmetricPowerPackage.mk.sizeOf_spec AlgebraicCurve.SymmetricPowerPackage.mk.injEq AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.sub_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_restrictGlobalSections AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.add_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.sizeOf_spec AlgebraicGeometry.Scheme.IdealSheafData.coe_resLE AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.smul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_ofLE_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.ideal_range AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zero_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_sectionRestrict AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.comp_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.neg_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.id_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_mulRight_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.nsmul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.injEq AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zsmul_app

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.RelEffCartierDiv.exists_isUniversal_of_isAffine
    {𝒞 S : Scheme.{u}} [IsAffine 𝒞] [IsAffine S] (f : 𝒞 ⟶ S)
    [IsSeparated f] [SmoothOfRelativeDimension 1 f] (r : ℕ) :
    ∃ (Y : Scheme.{u}) (_ : IsAffine Y) (y : Y ⟶ S) (Duniv : RelEffCartierDiv f r y),
      Duniv.IsUniversal := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_RelEffCartierDiv_exists_isUniversal_of_isAffine.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_RelEffCartierDiv_isUniversal_empty

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_RelEffCartierDiv_isUniversal_empty.AlgebraicGeometry"

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme Scheme.IdealSheafData.comap_top Scheme.IdealSheafData RelEffCartierDiv.empty RelEffCartierDiv.empty_I RelEffCartierDiv"
namespace RelEffCartierDiv
p2m_export "AlgebraicGeometry.RelEffCartierDiv" "empty empty_I I_eq_top_of_degree_zero ext I IsUniversal"
p2m_open "AlgebraicGeometry.RelEffCartierDiv AlgebraicGeometry"

theorem isUniversal_empty_aux {𝒞 S : Scheme.{u}} (f : 𝒞 ⟶ S) :
    (RelEffCartierDiv.empty f (𝟙 S)).IsUniversal := by
  intro T g D
  refine ⟨⟨g, Category.comp_id g⟩, ?_, ?_⟩
  · change (RelEffCartierDiv.empty f (𝟙 S)).I.comap _ = D.I
    rw [RelEffCartierDiv.empty_I, Scheme.IdealSheafData.comap_top, D.I_eq_top_of_degree_zero]
  · rintro ⟨ψ, hψ⟩ -
    exact Subtype.ext ((Category.comp_id ψ).symm.trans hψ)

end AlgebraicGeometry.RelEffCartierDiv

theorem solution {𝒞 S : Scheme.{u}} (f : 𝒞 ⟶ S) :
    (RelEffCartierDiv.empty f (𝟙 S)).IsUniversal :=
  AlgebraicGeometry.RelEffCartierDiv.isUniversal_empty_aux f
end S_AlgebraicGeometry_RelEffCartierDiv_isUniversal_empty
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.RelEffCartierDiv.isUniversal_empty {𝒞 S : Scheme.{u}} (f : 𝒞 ⟶ S) :
    (RelEffCartierDiv.empty f (𝟙 S)).IsUniversal := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_RelEffCartierDiv_isUniversal_empty.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_RelEffCartierDiv_isRepresentable_supportedIn
attribute [-instance] AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instNeg AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulInt AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAddCommGroup AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAdd AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSub AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulNat AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instZero
attribute [-simp] AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.sub_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_restrictGlobalSections AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.add_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.sizeOf_spec AlgebraicGeometry.Scheme.IdealSheafData.coe_resLE AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.smul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_ofLE_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.ideal_range AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zero_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_sectionRestrict AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.comp_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.neg_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.id_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_mulRight_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.nsmul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.injEq AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zsmul_app

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "IsZariskiLocalAtTarget.restrict IsOpenImmersion.lift SmoothOfRelativeDimension Scheme.Hom.resLE Scheme.Hom IsAffine IsZariskiLocalAtTarget Scheme Smooth IsOpenImmersion Scheme.IdealSheafData.support_top IsSeparated IsOpenImmersion.lift_uniq IsOpenImmersion.lift_fac Scheme.IdealSheafData RelEffCartierDiv.functor RelEffCartierDiv RelEffCartierDiv.supportedIn"
namespace RelEffCartierDiv
p2m_export "AlgebraicGeometry.RelEffCartierDiv" "functor ext pullbackAlong pullbackAlong_comp empty I_eq_top_of_degree_zero SupportedIn supportedIn restrictAlong extendAlong extendAlong_supportedIn extendAlong_restrictAlong restrictAlong_extendAlong extendAlong_pullbackAlong range_subset_of_supportedIn exists_isUniversal_of_isAffine isUniversal_empty"
namespace ChartRep
p2m_open "AlgebraicGeometry.RelEffCartierDiv AlgebraicGeometry"

variable {𝒞 S : Scheme.{u}} {f : 𝒞 ⟶ S} [IsSeparated f] {r : ℕ} {V : S.Opens} {U : 𝒞.Opens}
  {hUV : U ≤ f ⁻¹ᵁ V}

lemma extendAlong_congr {T : Scheme.{u}} {gV₁ gV₂ : T ⟶ V} (hV : gV₁ = gV₂) {g : T ⟶ S}
    (hg₁ : gV₁ ≫ V.ι = g) (hg₂ : gV₂ ≫ V.ι = g)
    (D₁ : RelEffCartierDiv (f.resLE V U hUV) r gV₁) (D₂ : RelEffCartierDiv (f.resLE V U hUV) r gV₂)
    (hD : HEq D₁ D₂) :
    extendAlong f r V U hUV gV₁ g hg₁ D₁ = extendAlong f r V U hUV gV₂ g hg₂ D₂ := by
  subst hV
  rw [eq_of_heq hD]

lemma extendAlong_heq {T : Scheme.{u}} {gV₁ gV₂ : T ⟶ V} (hV : gV₁ = gV₂) {g₁ g₂ : T ⟶ S}
    (hg : g₁ = g₂) (hg₁ : gV₁ ≫ V.ι = g₁) (hg₂ : gV₂ ≫ V.ι = g₂)
    (D₁ : RelEffCartierDiv (f.resLE V U hUV) r gV₁) (D₂ : RelEffCartierDiv (f.resLE V U hUV) r gV₂)
    (hD : HEq D₁ D₂) :
    HEq (extendAlong f r V U hUV gV₁ g₁ hg₁ D₁) (extendAlong f r V U hUV gV₂ g₂ hg₂ D₂) := by
  subst hV; subst hg
  rw [eq_of_heq hD]

omit [IsSeparated f] in
lemma pullbackAlong_heq' {T T' : Scheme.{u}} {y : T' ⟶ V} (D : RelEffCartierDiv (f.resLE V U hUV) r y)
    {φ₁ φ₂ : T ⟶ T'} (hφ : φ₁ = φ₂) {g₁ g₂ : T ⟶ V} (h₁ : φ₁ ≫ y = g₁) (h₂ : φ₂ ≫ y = g₂) :
    HEq (D.pullbackAlong φ₁ h₁) (D.pullbackAlong φ₂ h₂) := by
  subst hφ
  obtain rfl : g₁ = g₂ := h₁.symm.trans h₂
  rfl

end AlgebraicGeometry.RelEffCartierDiv.ChartRep

open _root_.AlgebraicGeometry _root_.FermatProofs.S_AlgebraicGeometry_RelEffCartierDiv_isRepresentable_supportedIn.AlgebraicGeometry _root_.AlgebraicGeometry.RelEffCartierDiv _root_.FermatProofs.S_AlgebraicGeometry_RelEffCartierDiv_isRepresentable_supportedIn.AlgebraicGeometry.RelEffCartierDiv _root_.FermatProofs.S_AlgebraicGeometry_RelEffCartierDiv_isRepresentable_supportedIn.AlgebraicGeometry.RelEffCartierDiv.ChartRep in
theorem solution
    {𝒞 S : Scheme.{u}} (f : 𝒞 ⟶ S) [IsSeparated f] [SmoothOfRelativeDimension 1 f] (r : ℕ)
    (V : S.affineOpens) (U : 𝒞.affineOpens) (hUV : (U : 𝒞.Opens) ≤ f ⁻¹ᵁ (V : S.Opens)) :
    ∃ X : Scheme.{u}, (0 < r → IsAffine X) ∧
      Nonempty ((RelEffCartierDiv.supportedIn f r U).toFunctor.RepresentableBy X) := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hr
  ·
    refine ⟨S, fun h => absurd h (lt_irrefl 0), ⟨?_⟩⟩
    have hall : ∀ (T : Scheme.{u}ᵒᵖ) (x : (RelEffCartierDiv.functor f 0).obj T),
        x ∈ (RelEffCartierDiv.supportedIn f 0 (U : 𝒞.Opens)).obj T := by
      rintro T ⟨g, D⟩
      change D.SupportedIn U
      intro z hz
      rw [D.I_eq_top_of_degree_zero, Scheme.IdealSheafData.support_top] at hz
      exact absurd hz (Set.notMem_empty z)
    let e0 : RelEffCartierDiv.functor f 0 ≅ (RelEffCartierDiv.supportedIn f 0 (U : 𝒞.Opens)).toFunctor :=
      NatIso.ofComponents (fun T => Equiv.toIso
        { toFun := fun x => ⟨x, hall T x⟩
          invFun := fun x => x.1
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }) (by intros; rfl)
    exact (isUniversal_empty f).representableBy.ofIso e0
  ·
    haveI : IsAffine (U : Scheme.{u}) := U.2
    haveI : IsAffine ((V : S.Opens) : Scheme.{u}) := V.2
    set V' : S.Opens := (V : S.Opens) with hV'
    set U' : 𝒞.Opens := (U : 𝒞.Opens) with hU'
    let fU : (U' : Scheme.{u}) ⟶ (V' : Scheme.{u}) := f.resLE V' U' hUV
    haveI : SmoothOfRelativeDimension 1 (f ∣_ V') := IsZariskiLocalAtTarget.restrict ‹_› V'
    haveI : SmoothOfRelativeDimension 1 fU := by
      change SmoothOfRelativeDimension 1 (Scheme.Hom.resLE f V' U' hUV)
      delta Scheme.Hom.resLE
      exact inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (𝒞.homOfLE hUV ≫ f ∣_ V'))
    obtain ⟨Yc, hYc, yc, Dc, hUc⟩ := exists_isUniversal_of_isAffine fU r

    have hrange : ∀ {T : Scheme.{u}} (x : (RelEffCartierDiv.supportedIn f r U').toFunctor.obj (op T)),
        Set.range x.1.1 ⊆ Set.range V'.ι := fun x =>
      range_subset_of_supportedIn f r V' U' hUV x.1.2 x.2 hr
    let ℓ : ∀ {T : Scheme.{u}} (x : (RelEffCartierDiv.supportedIn f r U').toFunctor.obj (op T)), T ⟶ V' :=
      fun x => IsOpenImmersion.lift V'.ι x.1.1 (hrange x)
    have hℓ : ∀ {T : Scheme.{u}} (x : (RelEffCartierDiv.supportedIn f r U').toFunctor.obj (op T)),
        ℓ x ≫ V'.ι = x.1.1 := fun x => IsOpenImmersion.lift_fac _ _ _

    let fwd : ∀ {T : Scheme.{u}}, (T ⟶ Yc) → (RelEffCartierDiv.supportedIn f r U').toFunctor.obj (op T) :=
      fun φ => ⟨⟨φ ≫ (yc ≫ V'.ι), extendAlong f r V' U' hUV (φ ≫ yc) (φ ≫ (yc ≫ V'.ι))
          (Category.assoc _ _ _) (Dc.pullbackAlong φ rfl)⟩,
        extendAlong_supportedIn f r V' U' hUV _ _ _ _⟩

    let bwd : ∀ {T : Scheme.{u}}, (RelEffCartierDiv.supportedIn f r U').toFunctor.obj (op T) → (T ⟶ Yc) :=
      fun x => hUc.lift (restrictAlong f r V' U' hUV (ℓ x) x.1.1 (hℓ x) x.1.2 x.2)

    have hleft_aux : ∀ {T : Scheme.{u}} (φ : T ⟶ Yc) (L : T ⟶ V') (hL : L = φ ≫ yc)
        (hInverseLocalLFactor : L ≫ V'.ι = φ ≫ (yc ≫ V'.ι))
        (hsupp : (extendAlong f r V' U' hUV (φ ≫ yc) (φ ≫ (yc ≫ V'.ι)) (Category.assoc _ _ _)
          (Dc.pullbackAlong φ rfl)).SupportedIn U'),
        hUc.lift (restrictAlong f r V' U' hUV L (φ ≫ (yc ≫ V'.ι)) hInverseLocalLFactor
          (extendAlong f r V' U' hUV (φ ≫ yc) (φ ≫ (yc ≫ V'.ι)) (Category.assoc _ _ _)
            (Dc.pullbackAlong φ rfl)) hsupp) = φ := by
      intro T φ L hL hInverseLocalLFactor hsupp
      subst hL
      rw [restrictAlong_extendAlong]
      exact hUc.lift_pullbackAlong φ
    have hleft : ∀ {T : Scheme.{u}} (φ : T ⟶ Yc), bwd (fwd φ) = φ := by
      intro T φ
      refine hleft_aux φ (ℓ (fwd φ)) ?_ (hℓ (fwd φ)) (fwd φ).2
      exact (IsOpenImmersion.lift_uniq _ _ _ (φ ≫ yc) (Category.assoc _ _ _)).symm
    have hright : ∀ {T : Scheme.{u}} (x : (RelEffCartierDiv.supportedIn f r U').toFunctor.obj (op T)),
        fwd (bwd x) = x := by
      intro T x
      obtain ⟨⟨g, D⟩, hD⟩ := x
      set D'' := restrictAlong f r V' U' hUV (ℓ ⟨⟨g, D⟩, hD⟩) g (hℓ ⟨⟨g, D⟩, hD⟩) D hD with hD''
      have h1 : hUc.lift D'' ≫ yc = ℓ ⟨⟨g, D⟩, hD⟩ := hUc.lift_comp D''
      have hg : hUc.lift D'' ≫ (yc ≫ V'.ι) = g := by
        rw [← Category.assoc, h1, hℓ]
      apply Subtype.ext
      refine Sigma.ext hg ?_
      change HEq (extendAlong f r V' U' hUV (hUc.lift D'' ≫ yc) (hUc.lift D'' ≫ (yc ≫ V'.ι))
        (Category.assoc _ _ _) (Dc.pullbackAlong (hUc.lift D'') rfl)) D
      have h2 : extendAlong f r V' U' hUV (ℓ ⟨⟨g, D⟩, hD⟩) g (hℓ ⟨⟨g, D⟩, hD⟩)
          (Dc.pullbackAlong (hUc.lift D'') (hUc.lift_comp D'')) = D := by
        rw [hUc.pullbackAlong_lift D'', hD'', extendAlong_restrictAlong]
      exact (extendAlong_heq h1 hg _ _ _ _ (pullbackAlong_heq' Dc rfl rfl _)).trans (heq_of_eq h2)

    have hnat : ∀ {T₁ T₂ : Scheme.{u}} (φ : T₁ ⟶ T₂) (ψ : T₂ ⟶ Yc),
        fwd (φ ≫ ψ) = (RelEffCartierDiv.supportedIn f r U').toFunctor.map φ.op (fwd ψ) := by
      intro T₁ T₂ φ ψ
      apply Subtype.ext
      change (⟨(φ ≫ ψ) ≫ (yc ≫ V'.ι), _⟩ : Σ g : T₁ ⟶ S, RelEffCartierDiv f r g) =
        ⟨φ ≫ (ψ ≫ (yc ≫ V'.ι)), (extendAlong f r V' U' hUV (ψ ≫ yc) (ψ ≫ (yc ≫ V'.ι))
          (Category.assoc _ _ _) (Dc.pullbackAlong ψ rfl)).pullbackAlong φ rfl⟩
      refine Sigma.ext (Category.assoc _ _ _) ?_
      rw [← extendAlong_pullbackAlong f r V' U' hUV (gV₁ := φ ≫ ψ ≫ yc) (by simp only [Category.assoc])
        (Category.assoc _ _ _) (Dc.pullbackAlong ψ rfl) φ rfl rfl, Dc.pullbackAlong_comp ψ rfl φ rfl]
      exact extendAlong_heq (Category.assoc _ _ _) (Category.assoc _ _ _) _ _ _ _
        (pullbackAlong_heq' Dc rfl _ _)
    refine ⟨Yc, fun _ => hYc, ⟨Functor.representableByEquiv.symm (NatIso.ofComponents
      (fun T => Equiv.toIso { toFun := fwd, invFun := bwd, left_inv := hleft, right_inv := hright })
      ?_)⟩⟩
    intro T₁ T₂ φ
    ext ψ
    exact hnat φ.unop ψ
end S_AlgebraicGeometry_RelEffCartierDiv_isRepresentable_supportedIn
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.RelEffCartierDiv.subsingleton_of_degree_zero AlgebraicGeometry.RelEffCartierDiv.isIso_subschemeIota_snd_of_degree_one AlgebraicGeometry.isIso_ker_graphOver_subschemeIota_snd AlgebraicGeometry.isClosedImmersion_graphOver AlgebraicGeometry.RelEffCartierDiv.isClosedImmersion_subschemeι_resProdMap AlgebraicGeometry.RelEffCartierDiv.isOpenImmersion_resProdMap AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instNeg AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulInt AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAddCommGroup AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAdd AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSub AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulNat AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instZero
attribute [-simp] AlgebraicGeometry.prodKerGraph_one AlgebraicGeometry.fibrePowOver.proj_comp AlgebraicGeometry.prodKerGraph_zero AlgebraicGeometry.RelEffCartierDiv.empty_I AlgebraicGeometry.fibrePowOver.proj_comp_assoc AlgebraicGeometry.graphOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.toPoint_comp AlgebraicGeometry.RelEffCartierDiv.toPoint_comp_assoc AlgebraicGeometry.graphOver_fst AlgebraicGeometry.RelEffCartierDiv.ofPoint_I AlgebraicGeometry.graphOver_snd AlgebraicGeometry.graphOver_snd_assoc AlgebraicCurve.SymmetricPowerPackage.mk.sizeOf_spec AlgebraicCurve.SymmetricPowerPackage.mk.injEq AlgebraicGeometry.RelEffCartierDiv.restrictAlong_extendAlong AlgebraicGeometry.RelEffCartierDiv.extendAlong_I AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd AlgebraicGeometry.RelEffCartierDiv.restrictAlong_I AlgebraicGeometry.RelEffCartierDiv.extendAlong_restrictAlong AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.sub_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_restrictGlobalSections AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.add_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.sizeOf_spec AlgebraicGeometry.Scheme.IdealSheafData.coe_resLE AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.smul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_ofLE_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.ideal_range AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zero_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_sectionRestrict AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.comp_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.neg_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.id_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_mulRight_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.nsmul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.injEq AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zsmul_app

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.RelEffCartierDiv.isRepresentable_supportedIn
    {𝒞 S : Scheme.{u}} (f : 𝒞 ⟶ S) [IsSeparated f] [SmoothOfRelativeDimension 1 f] (r : ℕ)
    (V : S.affineOpens) (U : 𝒞.affineOpens) (hUV : (U : 𝒞.Opens) ≤ f ⁻¹ᵁ (V : S.Opens)) :
    ∃ X : Scheme.{u}, (0 < r → IsAffine X) ∧
      Nonempty ((RelEffCartierDiv.supportedIn f r U).toFunctor.RepresentableBy X) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_RelEffCartierDiv_isRepresentable_supportedIn.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_RelEffCartierDiv_exists_supportedIn_of_forall_finset

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_RelEffCartierDiv_exists_supportedIn_of_forall_finset.AlgebraicGeometry"

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.Opens.range_ι Scheme.Hom Scheme IsAffineOpen Scheme.Opens Scheme.Hom.comp_apply RelEffCartierDiv"
namespace RelEffCartierDiv
p2m_export "AlgebraicGeometry.RelEffCartierDiv" "SupportedIn supportedInLocus mem_supportedInLocus_iff supportedIn_pullbackAlong_iff pullbackAlong I isFinite"
p2m_open "AlgebraicGeometry.RelEffCartierDiv AlgebraicGeometry"

set_option backward.isDefEq.respectTransparency false in
theorem exists_supportedIn_of_forall_finset_aux
    {𝒞 S : Scheme.{u}} (f : 𝒞 ⟶ S)
    (hcov : ∀ (V : S.affineOpens) (F : Finset 𝒞), (∀ x ∈ F, f x ∈ (V : S.Opens)) →
      ∃ U : 𝒞.Opens, IsAffineOpen U ∧ U ≤ f ⁻¹ᵁ (V : S.Opens) ∧ ∀ x ∈ F, x ∈ U)
    (r : ℕ) {T : Scheme.{u}} {g : T ⟶ S} (D : RelEffCartierDiv f r g) (t : T) :
    ∃ (W : T.Opens) (_ : t ∈ W) (V : S.affineOpens) (U : 𝒞.affineOpens)
      (_ : (U : 𝒞.Opens) ≤ f ⁻¹ᵁ (V : S.Opens)),
      (D.pullbackAlong W.ι rfl).SupportedIn U := by
  have := D.isFinite

  let q : D.I.subscheme ⟶ T := D.I.subschemeι ≫ pullback.snd f g
  have exists_place_above₆ : (q ⁻¹' {t}).Finite := q.finite_preimage_singleton t

  let F : Finset 𝒞 := (exists_place_above₆.image fun z => pullback.fst f g (D.I.subschemeι z)).toFinset
  have hF : ∀ x ∈ F, f x = g t := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := (Set.Finite.mem_toFinset _).mp hx
    have hzt : q z = t := hz
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition,
      Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    exact congrArg g hzt

  obtain ⟨_, ⟨V, hV, rfl⟩, htV, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (g t)) isOpen_univ
  obtain ⟨U, hU, hUV, hFU⟩ := hcov ⟨V, hV⟩ F fun x hx => by
    change f x ∈ V
    rw [hF x hx]
    exact htV

  refine ⟨D.supportedInLocus U, ?_, ⟨V, hV⟩, ⟨U, hU⟩, hUV, ?_⟩
  · rw [mem_supportedInLocus_iff]
    intro z hz
    exact hFU _ ((Set.Finite.mem_toFinset _).mpr ⟨z, hz, rfl⟩)
  · exact (supportedIn_pullbackAlong_iff _ _ _ _).mpr (by rw [Scheme.Opens.range_ι])

end AlgebraicGeometry.RelEffCartierDiv

theorem solution
    {𝒞 S : Scheme.{u}} (f : 𝒞 ⟶ S)
    (hcov : ∀ (V : S.affineOpens) (F : Finset 𝒞), (∀ x ∈ F, f x ∈ (V : S.Opens)) →
      ∃ U : 𝒞.Opens, IsAffineOpen U ∧ U ≤ f ⁻¹ᵁ (V : S.Opens) ∧ ∀ x ∈ F, x ∈ U)
    (r : ℕ) {T : Scheme.{u}} {g : T ⟶ S} (D : RelEffCartierDiv f r g) (t : T) :
    ∃ (W : T.Opens) (_ : t ∈ W) (V : S.affineOpens) (U : 𝒞.affineOpens)
      (_ : (U : 𝒞.Opens) ≤ f ⁻¹ᵁ (V : S.Opens)),
      (D.pullbackAlong W.ι rfl).SupportedIn U :=
  AlgebraicGeometry.RelEffCartierDiv.exists_supportedIn_of_forall_finset_aux f hcov r D t
end S_AlgebraicGeometry_RelEffCartierDiv_exists_supportedIn_of_forall_finset
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.RelEffCartierDiv.exists_supportedIn_of_forall_finset
    {𝒞 S : Scheme.{u}} (f : 𝒞 ⟶ S)
    (hcov : ∀ (V : S.affineOpens) (F : Finset 𝒞), (∀ x ∈ F, f x ∈ (V : S.Opens)) →
      ∃ U : 𝒞.Opens, IsAffineOpen U ∧ U ≤ f ⁻¹ᵁ (V : S.Opens) ∧ ∀ x ∈ F, x ∈ U)
    (r : ℕ) {T : Scheme.{u}} {g : T ⟶ S} (D : RelEffCartierDiv f r g) (t : T) :
    ∃ (W : T.Opens) (_ : t ∈ W) (V : S.affineOpens) (U : 𝒞.affineOpens)
      (_ : (U : 𝒞.Opens) ≤ f ⁻¹ᵁ (V : S.Opens)),
      (D.pullbackAlong W.ι rfl).SupportedIn U := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_RelEffCartierDiv_exists_supportedIn_of_forall_finset.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_RelEffCartierDiv_exists_isUniversal
attribute [-instance] AlgebraicGeometry.RelEffCartierDiv.subsingleton_of_degree_zero AlgebraicGeometry.RelEffCartierDiv.isIso_subschemeIota_snd_of_degree_one AlgebraicGeometry.isIso_ker_graphOver_subschemeIota_snd AlgebraicGeometry.isClosedImmersion_graphOver AlgebraicGeometry.RelEffCartierDiv.isClosedImmersion_subschemeι_resProdMap AlgebraicGeometry.RelEffCartierDiv.isOpenImmersion_resProdMap AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instNeg AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulInt AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAddCommGroup AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAdd AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSub AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulNat AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instZero
attribute [-simp] AlgebraicGeometry.prodKerGraph_one AlgebraicGeometry.fibrePowOver.proj_comp AlgebraicGeometry.prodKerGraph_zero AlgebraicGeometry.RelEffCartierDiv.empty_I AlgebraicGeometry.fibrePowOver.proj_comp_assoc AlgebraicGeometry.graphOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.toPoint_comp AlgebraicGeometry.RelEffCartierDiv.toPoint_comp_assoc AlgebraicGeometry.graphOver_fst AlgebraicGeometry.RelEffCartierDiv.ofPoint_I AlgebraicGeometry.graphOver_snd AlgebraicGeometry.graphOver_snd_assoc AlgebraicCurve.SymmetricPowerPackage.mk.sizeOf_spec AlgebraicCurve.SymmetricPowerPackage.mk.injEq AlgebraicGeometry.RelEffCartierDiv.restrictAlong_extendAlong AlgebraicGeometry.RelEffCartierDiv.extendAlong_I AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd AlgebraicGeometry.RelEffCartierDiv.restrictAlong_I AlgebraicGeometry.RelEffCartierDiv.extendAlong_restrictAlong AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.sub_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_restrictGlobalSections AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.add_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.sizeOf_spec AlgebraicGeometry.Scheme.IdealSheafData.coe_resLE AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.smul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_ofLE_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.ideal_range AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zero_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_sectionRestrict AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.comp_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.neg_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.id_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_mulRight_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.nsmul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.injEq AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zsmul_app

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

open AlgebraicGeometry _root_.AlgebraicGeometry.RelEffCartierDiv in
theorem solution
    {𝒞 S : Scheme.{u}} (f : 𝒞 ⟶ S) [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    (hcov : ∀ (V : S.affineOpens) (F : Finset 𝒞), (∀ x ∈ F, f x ∈ (V : S.Opens)) →
      ∃ U : 𝒞.Opens, IsAffineOpen U ∧ U ≤ f ⁻¹ᵁ (V : S.Opens) ∧ ∀ x ∈ F, x ∈ U)
    (r : ℕ) :
    ∃ (Y : Scheme.{u}) (y : Y ⟶ S) (Duniv : RelEffCartierDiv f r y), Duniv.IsUniversal := by
  classical

  let F : Sheaf Scheme.zariskiTopology.{u} (Type u) :=
    ⟨RelEffCartierDiv.functor f r, (isSheaf_iff_isSheaf_of_type _ _).2 (RelEffCartierDiv.isSheaf_functor f r)⟩

  let ι : Type u := Σ V : S.affineOpens, {U : 𝒞.affineOpens // (U : 𝒞.Opens) ≤ f ⁻¹ᵁ (V : S.Opens)}
  have hrep : ∀ i : ι, ∃ X : Scheme.{u},
      Nonempty ((RelEffCartierDiv.supportedIn f r (i.2.1 : 𝒞.Opens)).toFunctor.RepresentableBy X) :=
    fun i => by
      obtain ⟨X, -, hX⟩ := RelEffCartierDiv.isRepresentable_supportedIn f r i.1 i.2.1 i.2.2
      exact ⟨X, hX⟩
  choose X hX using hrep
  let e : ∀ i : ι, yoneda.obj (X i) ≅ (RelEffCartierDiv.supportedIn f r (i.2.1 : 𝒞.Opens)).toFunctor :=
    fun i => Functor.representableByEquiv (hX i).some
  let fam : ∀ i : ι, yoneda.obj (X i) ⟶ F.1 :=
    fun i => (e i).hom ≫ (RelEffCartierDiv.supportedIn f r (i.2.1 : 𝒞.Opens)).ι

  have hfam : ∀ i, IsOpenImmersion.presheaf (fam i) := fun i =>
    (MorphismProperty.cancel_left_of_respectsIso _ _ _).2
      (RelEffCartierDiv.isOpenImmersion_presheaf_supportedIn_incl f r _)

  haveI : Presheaf.IsLocallySurjective Scheme.zariskiTopology (Limits.Sigma.desc fam) := by
    constructor
    rintro T ⟨g, D⟩
    rw [Scheme.mem_grothendieckTopology_iff]
    choose W hW V U hUV hsupp using
      fun t : T => RelEffCartierDiv.exists_supportedIn_of_forall_finset f hcov r D t
    refine ⟨Scheme.Cover.mkOfCovers T (fun t => (W t : Scheme.{u})) (fun t => (W t).ι)
      (fun t => ⟨t, ⟨t, hW t⟩, rfl⟩) (fun t => inferInstance), ?_⟩
    rintro Y q ⟨t⟩

    let i : ι := ⟨V t, ⟨U t, hUV t⟩⟩
    let sec : (RelEffCartierDiv.supportedIn f r (i.2.1 : 𝒞.Opens)).toFunctor.obj (op (W t : Scheme.{u})) :=
      ⟨(RelEffCartierDiv.functor f r).map (W t).ι.op ⟨g, D⟩, hsupp t⟩
    refine ⟨(Limits.Sigma.ι (fun i => yoneda.obj (X i)) i).app _ ((e i).inv.app _ sec), ?_⟩
    have h1 : (Limits.Sigma.desc fam).app (op (W t : Scheme.{u}))
        ((Limits.Sigma.ι (fun i => yoneda.obj (X i)) i).app _ ((e i).inv.app _ sec)) =
        (fam i).app _ ((e i).inv.app _ sec) := by
      rw [← types_comp_apply ((Limits.Sigma.ι (fun i => yoneda.obj (X i)) i).app _)
          ((Limits.Sigma.desc fam).app _),
        ← NatTrans.comp_app, Limits.Sigma.ι_desc]
    change (Limits.Sigma.desc fam).app (op (W t : Scheme.{u}))
        ((Limits.Sigma.ι (fun i => yoneda.obj (X i)) i).app _ ((e i).inv.app _ sec)) =
      (RelEffCartierDiv.functor f r).map (W t).ι.op ⟨g, D⟩
    rw [h1]
    change ((e i).inv.app _ ≫ (e i).hom.app _ ≫ (RelEffCartierDiv.supportedIn f r _).ι.app _) sec = _
    rw [Iso.inv_hom_id_app_assoc]
    rfl

  have hR : (RelEffCartierDiv.functor f r).IsRepresentable :=
    Scheme.LocalRepresentability.isRepresentable hfam
  exact (RelEffCartierDiv.isRepresentable_functor_iff f r).1 hR
end S_AlgebraicGeometry_RelEffCartierDiv_exists_isUniversal
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.RelEffCartierDiv.subsingleton_of_degree_zero AlgebraicGeometry.RelEffCartierDiv.isIso_subschemeIota_snd_of_degree_one AlgebraicGeometry.isIso_ker_graphOver_subschemeIota_snd AlgebraicGeometry.isClosedImmersion_graphOver AlgebraicGeometry.RelEffCartierDiv.isClosedImmersion_subschemeι_resProdMap AlgebraicGeometry.RelEffCartierDiv.isOpenImmersion_resProdMap AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instNeg AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulInt AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAddCommGroup AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAdd AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSub AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulNat AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instZero
attribute [-simp] AlgebraicGeometry.RelEffCartierDiv.supportedIn_top AlgebraicGeometry.RelEffCartierDiv.mem_supportedIn_iff AlgebraicGeometry.RelEffCartierDiv.supportedIn_top_eq AlgebraicGeometry.prodKerGraph_one AlgebraicGeometry.fibrePowOver.proj_comp AlgebraicGeometry.prodKerGraph_zero AlgebraicGeometry.RelEffCartierDiv.empty_I AlgebraicGeometry.fibrePowOver.proj_comp_assoc AlgebraicGeometry.graphOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.toPoint_comp AlgebraicGeometry.RelEffCartierDiv.toPoint_comp_assoc AlgebraicGeometry.graphOver_fst AlgebraicGeometry.RelEffCartierDiv.ofPoint_I AlgebraicGeometry.graphOver_snd AlgebraicGeometry.graphOver_snd_assoc AlgebraicCurve.SymmetricPowerPackage.mk.sizeOf_spec AlgebraicCurve.SymmetricPowerPackage.mk.injEq AlgebraicGeometry.RelEffCartierDiv.restrictAlong_extendAlong AlgebraicGeometry.RelEffCartierDiv.extendAlong_I AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd AlgebraicGeometry.RelEffCartierDiv.restrictAlong_I AlgebraicGeometry.RelEffCartierDiv.extendAlong_restrictAlong AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.sub_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_restrictGlobalSections AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.add_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.sizeOf_spec AlgebraicGeometry.Scheme.IdealSheafData.coe_resLE AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.smul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_ofLE_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.ideal_range AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zero_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_sectionRestrict AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.comp_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.neg_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.id_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_mulRight_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.nsmul_app
attribute [-simp] AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.injEq AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zsmul_app

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.RelEffCartierDiv.exists_isUniversal
    {𝒞 S : Scheme.{u}} (f : 𝒞 ⟶ S) [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    (hcov : ∀ (V : S.affineOpens) (F : Finset 𝒞), (∀ x ∈ F, f x ∈ (V : S.Opens)) →
      ∃ U : 𝒞.Opens, IsAffineOpen U ∧ U ≤ f ⁻¹ᵁ (V : S.Opens) ∧ ∀ x ∈ F, x ∈ U)
    (r : ℕ) :
    ∃ (Y : Scheme.{u}) (y : Y ⟶ S) (Duniv : RelEffCartierDiv f r y), Duniv.IsUniversal := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_RelEffCartierDiv_exists_isUniversal.solution
end
