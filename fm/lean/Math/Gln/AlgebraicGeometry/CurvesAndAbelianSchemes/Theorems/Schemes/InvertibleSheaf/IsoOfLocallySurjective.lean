import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.Functor
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_isIso_of_locallySurjective

set_option autoImplicit false

universe u v

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_isIso_of_locallySurjective.AlgebraicGeometry Opposite"

noncomputable section

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.Modules.pullback Scheme.Hom Scheme.Modules.Hom Scheme.Hom.image_preimage_eq_opensRange_inf Scheme Scheme.Modules.restrictFunctor RingedSpace.isUnit_of_isUnit_germ Scheme.Modules.Hom.isIso_iff_isIso_app Scheme.Modules Scheme.Opens Scheme.Opens.opensRange_ι RingedSpace Scheme.Modules.IsInvertible Scheme.Modules.pullbackUnitIso"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "Modules.Hom.app_smul forget ringCatSheaf Modules.pullback Hom.id_app Hom Γ Hom.app Modules.Hom Hom.image_preimage_eq_opensRange_inf Modules.mapPresheaf_app Modules.restrictFunctor toLocallyRingedSpace restrictFunctor Hom.comp_app Modules.Hom.isIso_iff_isIso_app Modules Opens homOfLE_ι grothendieckTopology Opens.opensRange_ι restrict Modules.IsInvertible Modules.pullbackUnitIso"
namespace Modules
p2m_export "AlgebraicGeometry.Scheme.Modules" "Hom.app_smul pullback presheaf Hom.comp_app Hom restrictFunctorCongr mapPresheaf_app restrictFunctor Hom.id_app Hom.app restrictFunctorIsoPullback restrict_map isSheaf Hom.isIso_iff_isIso_app restrictFunctorComp restrict IsInvertible pullbackUnitIso"
p2m_open "AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme AlgebraicGeometry"

variable {X : Scheme.{u}}

def restrictTrivializationOfLE {L : X.Modules} {U W : X.Opens} (h : W ≤ U)
    (e : (Modules.pullback U.ι).obj L ≅ SheafOfModules.unit U.toScheme.ringCatSheaf) :
    L.restrict W.ι ≅ (SheafOfModules.unit W.toScheme.ringCatSheaf : W.toScheme.Modules) :=
  (restrictFunctorCongr (X.homOfLE_ι h).symm).app L ≪≫
    (restrictFunctorComp (X.homOfLE h) U.ι).app L ≪≫
    (restrictFunctor (X.homOfLE h)).mapIso ((restrictFunctorIsoPullback U.ι).app L ≪≫ e) ≪≫
    (restrictFunctorIsoPullback (X.homOfLE h)).app _ ≪≫
    Scheme.Modules.pullbackUnitIso (X.homOfLE h)

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.Modules.pullback Scheme.Hom Scheme.Modules.Hom Scheme.Hom.image_preimage_eq_opensRange_inf Scheme Scheme.Modules.restrictFunctor RingedSpace.isUnit_of_isUnit_germ Scheme.Modules.Hom.isIso_iff_isIso_app Scheme.Modules Scheme.Opens Scheme.Opens.opensRange_ι RingedSpace Scheme.Modules.IsInvertible Scheme.Modules.pullbackUnitIso"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "Modules.Hom.app_smul forget ringCatSheaf Modules.pullback Hom.id_app Hom Γ Hom.app Modules.Hom Hom.image_preimage_eq_opensRange_inf Modules.mapPresheaf_app Modules.restrictFunctor toLocallyRingedSpace restrictFunctor Hom.comp_app Modules.Hom.isIso_iff_isIso_app Modules Opens homOfLE_ι grothendieckTopology Opens.opensRange_ι restrict Modules.IsInvertible Modules.pullbackUnitIso"
namespace Modules
p2m_export "AlgebraicGeometry.Scheme.Modules" "Hom.app_smul pullback presheaf Hom.comp_app Hom restrictFunctorCongr mapPresheaf_app restrictFunctor Hom.id_app Hom.app restrictFunctorIsoPullback restrict_map isSheaf Hom.isIso_iff_isIso_app restrictFunctorComp restrict IsInvertible pullbackUnitIso"
p2m_open "AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme AlgebraicGeometry"

variable {W : Scheme.{u}}

abbrev structureUnitModule (W : Scheme.{u}) : W.Modules := SheafOfModules.unit W.ringCatSheaf

local notation "𝒪[" W "]" => structureUnitModule W

def toUnitSection₂ (U : W.Opens) : Γ(W, U) → Γ(𝒪[W], U) := fun r ↦ r

def ofUnitSection₂ (U : W.Opens) : Γ(𝒪[W], U) → Γ(W, U) := fun m ↦ m

@[scoped simp] lemma ofUnitSection_toUnitSection₂ (U : W.Opens) (r : Γ(W, U)) : ofUnitSection₂ U (toUnitSection₂ U r) = r := rfl
@[scoped simp] lemma toUnitSection_ofUnitSection₂ (U : W.Opens) (m : Γ(𝒪[W], U)) : toUnitSection₂ U (ofUnitSection₂ U m) = m := rfl
lemma ofUnitSection_injective₂ (U : W.Opens) : Function.Injective (ofUnitSection₂ (W := W) U) := fun _ _ h ↦ h

lemma ofUnitSection_map₂ (U V : W.Opens) (i : V ≤ U) (m : Γ(𝒪[W], U)) :
    ofUnitSection₂ V ((𝒪[W]).presheaf.map (homOfLE i).op m) = W.presheaf.map (homOfLE i).op (ofUnitSection₂ U m) :=
  rfl

lemma ofUnitSection_app_smul (ψ : 𝒪[W] ⟶ 𝒪[W]) (U : W.Opens) (r : Γ(W, U)) (m : Γ(𝒪[W], U)) :
    ofUnitSection₂ U (ψ.app U (r • m)) = r * ofUnitSection₂ U (ψ.app U m) :=
  congrArg (ofUnitSection₂ U) (Modules.Hom.app_smul ψ r m)

lemma smul_toUnitSection_one (U : W.Opens) (r : Γ(W, U)) : r • toUnitSection₂ U 1 = toUnitSection₂ U r :=
  mul_one r

theorem isIso_unitEndo_of_locallySurjective (ψ : 𝒪[W] ⟶ 𝒪[W])
    (hψ : ∀ (U : W.Opens) (s : Γ(𝒪[W], U)), ∀ x ∈ U, ∃ (V : W.Opens) (i : V ≤ U),
      x ∈ V ∧ (𝒪[W]).presheaf.map (homOfLE i).op s ∈ Set.range (ψ.app V)) :
    IsIso ψ := by

  let c : ∀ U : W.Opens, Γ(W, U) := fun U ↦ ofUnitSection₂ U (ψ.app U (toUnitSection₂ U 1))
  have hmul : ∀ (U : W.Opens) (m : Γ(𝒪[W], U)), ofUnitSection₂ U (ψ.app U m) = ofUnitSection₂ U m * c U :=
    fun U m ↦ by
    have := ofUnitSection_app_smul ψ U (ofUnitSection₂ U m) (toUnitSection₂ U 1)
    rw [smul_toUnitSection_one] at this
    exact this

  have hres : ∀ (U V : W.Opens) (i : V ≤ U), W.presheaf.map (homOfLE i).op (c U) = c V :=
    fun U V i ↦ by
    have nat := congrArg (fun g ↦ ofUnitSection₂ V (g (toUnitSection₂ U 1))) (ψ.mapPresheaf.naturality (homOfLE i).op)

    simp only [Modules.mapPresheaf_app, Opposite.unop_op] at nat
    change ofUnitSection₂ V (ψ.app V ((𝒪[W]).presheaf.map (homOfLE i).op (toUnitSection₂ U 1))) =
      ofUnitSection₂ V ((𝒪[W]).presheaf.map (homOfLE i).op (ψ.app U (toUnitSection₂ U 1))) at nat
    rw [ofUnitSection_map₂] at nat
    have h1 : (𝒪[W]).presheaf.map (homOfLE i).op (toUnitSection₂ U 1) = toUnitSection₂ V 1 :=
      congrArg (toUnitSection₂ V) (map_one (W.presheaf.map (homOfLE i).op).hom)
    rw [h1] at nat
    exact nat.symm

  have hunit : ∀ U : W.Opens, IsUnit (c U) := fun U ↦ by
    apply W.toLocallyRingedSpace.toRingedSpace.isUnit_of_isUnit_germ
    intro x hx
    obtain ⟨V, i, hxV, t, ht⟩ := hψ U (toUnitSection₂ U 1) x hx
    have ht' : ofUnitSection₂ V t * c V = 1 := by
      rw [← hmul V t, ht, ofUnitSection_map₂]
      exact map_one (W.presheaf.map (homOfLE i).op).hom
    have hcV : IsUnit (c V) := ⟨⟨c V, ofUnitSection₂ V t, (mul_comm _ _).trans ht', ht'⟩, rfl⟩
    rw [← hres U V i] at hcV
    have := hcV.map (W.presheaf.germ V x hxV).hom
    rwa [TopCat.Presheaf.germ_res_apply] at this

  rw [Modules.Hom.isIso_iff_isIso_app]
  intro U
  obtain ⟨u, hu⟩ := hunit U
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · intro m₁ m₂ h
    apply ofUnitSection_injective₂ U
    have h' : ofUnitSection₂ U m₁ * u = ofUnitSection₂ U m₂ * u := by rw [hu, ← hmul, ← hmul]; exact congrArg _ h
    exact (Units.mul_left_inj u).mp h'
  · intro s
    refine ⟨toUnitSection₂ U (ofUnitSection₂ U s * ↑u⁻¹), ofUnitSection_injective₂ U ?_⟩
    rw [hmul, ofUnitSection_toUnitSection₂, ← hu, Units.inv_mul_cancel_right]

end AlgebraicGeometry.Scheme.Modules
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_isIso_of_locallySurjective.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_isIso_of_locallySurjective.AlgebraicGeometry.Scheme FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_isIso_of_locallySurjective.AlgebraicGeometry.Scheme.Modules"
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_isIso_of_locallySurjective.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_isIso_of_locallySurjective.AlgebraicGeometry.Scheme"
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_isIso_of_locallySurjective.AlgebraicGeometry"

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.Modules.pullback Scheme.Hom Scheme.Modules.Hom Scheme.Hom.image_preimage_eq_opensRange_inf Scheme Scheme.Modules.restrictFunctor RingedSpace.isUnit_of_isUnit_germ Scheme.Modules.Hom.isIso_iff_isIso_app Scheme.Modules Scheme.Opens Scheme.Opens.opensRange_ι RingedSpace Scheme.Modules.IsInvertible Scheme.Modules.pullbackUnitIso"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "Modules.Hom.app_smul forget ringCatSheaf Modules.pullback Hom.id_app Hom Γ Hom.app Modules.Hom Hom.image_preimage_eq_opensRange_inf Modules.mapPresheaf_app Modules.restrictFunctor toLocallyRingedSpace restrictFunctor Hom.comp_app Modules.Hom.isIso_iff_isIso_app Modules Opens homOfLE_ι grothendieckTopology Opens.opensRange_ι restrict Modules.IsInvertible Modules.pullbackUnitIso"
namespace Modules
p2m_export "AlgebraicGeometry.Scheme.Modules" "Hom.app_smul pullback presheaf Hom.comp_app Hom restrictFunctorCongr mapPresheaf_app restrictFunctor Hom.id_app Hom.app restrictFunctorIsoPullback restrict_map isSheaf Hom.isIso_iff_isIso_app restrictFunctorComp restrict IsInvertible pullbackUnitIso"
p2m_open "AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme AlgebraicGeometry"

variable {X : Scheme.{u}}

theorem isIso_of_isIso_app_of_iSup_eq_top₂ {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N) {ι : Type v}
    (U : ι → X.Opens) (hU : ⨆ i, U i = ⊤)
    (h : ∀ (i : ι) (V : X.Opens), V ≤ U i → IsIso (φ.app V)) : IsIso φ := by

  have cover : ∀ x : X, ∃ i, x ∈ U i := fun x ↦
    TopologicalSpace.Opens.mem_iSup.mp (by rw [hU]; trivial)

  let F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} := ⟨M.presheaf, M.isSheaf⟩
  let G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} := ⟨N.presheaf, N.isSheaf⟩
  let ψ : F ⟶ G := ⟨φ.mapPresheaf⟩
  haveI : (Opens.grothendieckTopology X).HasSheafCompose (CategoryTheory.forget AddCommGrpCat.{u}) :=
    inferInstance
  have hψ : IsIso ψ := by
    refine (Sheaf.isLocallyBijective_iff_isIso ψ).mp ⟨?_, ?_⟩
    ·
      refine ⟨fun {W} x y hxy p hp ↦ ?_⟩
      obtain ⟨i, hi⟩ := cover p
      refine ⟨W.unop ⊓ U i, homOfLE inf_le_left, ?_, hp, hi⟩
      have hiso := h i (W.unop ⊓ U i) inf_le_right
      apply (ConcreteCategory.bijective_of_isIso (φ.app (W.unop ⊓ U i))).1
      change φ.mapPresheaf.app _ (M.presheaf.map _ x) = φ.mapPresheaf.app _ (M.presheaf.map _ y)
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
      exact congrArg _ hxy
    ·
      refine ⟨fun {W} s p hp ↦ ?_⟩
      obtain ⟨i, hi⟩ := cover p
      refine ⟨W ⊓ U i, homOfLE inf_le_left, ?_, hp, hi⟩
      have hiso := h i (W ⊓ U i) inf_le_right
      obtain ⟨t, ht⟩ := (ConcreteCategory.bijective_of_isIso (φ.app (W ⊓ U i))).2
        (N.presheaf.map (homOfLE (inf_le_left : W ⊓ U i ≤ W)).op s)
      exact ⟨t, ht⟩

  rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
  intro V
  have : IsIso ((sheafToPresheaf _ _).map ψ) := inferInstance
  have : IsIso (ψ.hom.app (Opposite.op V)) := by
    change IsIso (((sheafToPresheaf _ _).map ψ).app (Opposite.op V))
    infer_instance
  exact this

namespace IsInvertible p2m_export "AlgebraicGeometry.Scheme.Modules.IsInvertible" "pullback exists_trivialization" end IsInvertible
p2m_open_scoped "AlgebraicGeometry.Scheme.Modules.IsInvertible" in

theorem IsInvertible.isIso_of_locallySurjective' {L L' : X.Modules}
    (hL : Scheme.Modules.IsInvertible L) (hL' : Scheme.Modules.IsInvertible L') (φ : L ⟶ L')
    (hφ : ∀ (U : X.Opens) (s : Γ(L', U)), ∀ x ∈ U, ∃ (V : X.Opens) (i : V ≤ U),
      x ∈ V ∧ L'.presheaf.map (homOfLE i).op s ∈ Set.range (φ.app V)) : IsIso φ := by
  choose U₁ hxU₁ e₁ using hL.exists_trivialization
  choose U₂ hxU₂ e₂ using hL'.exists_trivialization

  let W : X → X.Opens := fun x ↦ U₁ x ⊓ U₂ x
  have hcover : ⨆ x, W x = ⊤ :=
    eq_top_iff.mpr fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hxU₁ x, hxU₂ x⟩
  apply isIso_of_isIso_app_of_iSup_eq_top₂ φ W hcover
  intro x V hV

  let Wx : X.Opens := W x
  let a : L.restrict Wx.ι ≅ structureUnitModule Wx.toScheme :=
    restrictTrivializationOfLE (inf_le_left : Wx ≤ U₁ x) (e₁ x).some
  let b : L'.restrict Wx.ι ≅ structureUnitModule Wx.toScheme :=
    restrictTrivializationOfLE (inf_le_right : Wx ≤ U₂ x) (e₂ x).some
  let φW : L.restrict Wx.ι ⟶ L'.restrict Wx.ι := (restrictFunctor Wx.ι).map φ
  let ψ : structureUnitModule Wx.toScheme ⟶ structureUnitModule Wx.toScheme := a.inv ≫ φW ≫ b.hom

  have ha : ∀ (U' : Wx.toScheme.Opens) (m : Γ(L.restrict Wx.ι, U')),
      a.inv.app U' (a.hom.app U' m) = m := fun U' m ↦ by
    have := congrArg (fun g ↦ Hom.app g U' m) a.hom_inv_id
    simp only [Hom.comp_app, Hom.id_app] at this
    exact this
  have hb : ∀ (U' : Wx.toScheme.Opens) (m : Γ(structureUnitModule Wx.toScheme, U')),
      b.hom.app U' (b.inv.app U' m) = m := fun U' m ↦ by
    have := congrArg (fun g ↦ Hom.app g U' m) b.inv_hom_id
    simp only [Hom.comp_app, Hom.id_app] at this
    exact this

  have hψ : ∀ (U' : Wx.toScheme.Opens) (s : Γ(structureUnitModule Wx.toScheme, U')), ∀ y ∈ U',
      ∃ (V' : Wx.toScheme.Opens) (i : V' ≤ U'), y ∈ V' ∧
        (structureUnitModule Wx.toScheme).presheaf.map (homOfLE i).op s ∈ Set.range (ψ.app V') := by
    intro U' s y hy

    have hy' : y.1 ∈ Wx.ι ''ᵁ U' := ⟨y, hy, rfl⟩
    obtain ⟨V₀, i₀, hyV₀, t₀, ht₀⟩ := hφ (Wx.ι ''ᵁ U') (b.inv.app U' s) y.1 hy'
    let V' : Wx.toScheme.Opens := Wx.ι ⁻¹ᵁ V₀
    have i : V' ≤ U' := by
      intro z hz
      obtain ⟨z', hz', hzz'⟩ := i₀ hz
      have : z' = z := Subtype.ext hzz'
      exact this ▸ hz'
    have hyV' : y ∈ V' := hyV₀
    have hle : Wx.ι ''ᵁ V' ≤ V₀ := Wx.ι.image_preimage_le V₀
    refine ⟨V', i, hyV', a.hom.app V' (L.presheaf.map (homOfLE hle).op t₀), ?_⟩
    change (a.inv ≫ φW ≫ b.hom).app V' _ = _
    rw [Hom.comp_app, Hom.comp_app]
    change b.hom.app V' (φW.app V' (a.inv.app V' (a.hom.app V' _))) = _
    rw [ha]

    have nat := congrArg (fun g ↦ g t₀) (φ.mapPresheaf.naturality (homOfLE hle).op)
    simp only [mapPresheaf_app, Opposite.unop_op, ConcreteCategory.comp_apply] at nat
    change b.hom.app V' (φ.app (Wx.ι ''ᵁ V') (L.presheaf.map (homOfLE hle).op t₀)) = _
    erw [nat, ht₀]

    have hcomp : L'.presheaf.map (homOfLE hle).op
        (L'.presheaf.map (homOfLE i₀).op (b.inv.app U' s)) =
        (L'.restrict Wx.ι).presheaf.map (homOfLE i).op (b.inv.app U' s) := by
      rw [restrict_map, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
      exact congrFun (congrArg (fun k ↦ ⇑(ConcreteCategory.hom (L'.presheaf.map k)))
        (Subsingleton.elim _ _)) _
    erw [hcomp]

    have natb := congrArg (fun g ↦ g s) (b.inv.mapPresheaf.naturality (homOfLE i).op)
    simp only [mapPresheaf_app, Opposite.unop_op, ConcreteCategory.comp_apply] at natb
    erw [← natb, hb]
  have : IsIso ψ := isIso_unitEndo_of_locallySurjective ψ hψ
  have hφW : IsIso φW := by
    have : φW = a.hom ≫ ψ ≫ b.inv := by simp [ψ]
    rw [this]
    infer_instance

  have hV' : Wx.ι ''ᵁ (Wx.ι ⁻¹ᵁ V) = V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact inf_eq_right.mpr hV
  rw [← hV']
  change IsIso (φW.app (Wx.ι ⁻¹ᵁ V))
  infer_instance

end AlgebraicGeometry.Scheme.Modules
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_isIso_of_locallySurjective.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_isIso_of_locallySurjective.AlgebraicGeometry.Scheme FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_isIso_of_locallySurjective.AlgebraicGeometry.Scheme.Modules"
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_isIso_of_locallySurjective.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_isIso_of_locallySurjective.AlgebraicGeometry.Scheme FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_isIso_of_locallySurjective.AlgebraicGeometry.Scheme.Modules"
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_isIso_of_locallySurjective.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_isIso_of_locallySurjective.AlgebraicGeometry.Scheme FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_isIso_of_locallySurjective.AlgebraicGeometry.Scheme.Modules"

end
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_isIso_of_locallySurjective.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_isIso_of_locallySurjective.AlgebraicGeometry.Scheme FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_isIso_of_locallySurjective.AlgebraicGeometry.Scheme.Modules"

theorem solution
    {X : Scheme.{u}} {L L' : X.Modules} (hL : Scheme.Modules.IsInvertible L)
    (hL' : Scheme.Modules.IsInvertible L') (φ : L ⟶ L')
    (hφ : ∀ (U : X.Opens) (s : Γ(L', U)), ∀ x ∈ U, ∃ (V : X.Opens) (i : V ≤ U),
      x ∈ V ∧ L'.presheaf.map (homOfLE i).op s ∈ Set.range (φ.app V)) : IsIso φ :=
  AlgebraicGeometry.Scheme.Modules.IsInvertible.isIso_of_locallySurjective' hL hL' φ hφ
end S_AlgebraicGeometry_Scheme_Modules_IsInvertible_isIso_of_locallySurjective
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.IsInvertible.isIso_of_locallySurjective
    {X : Scheme.{u}} {L L' : X.Modules} (hL : Scheme.Modules.IsInvertible L)
    (hL' : Scheme.Modules.IsInvertible L') (φ : L ⟶ L')
    (hφ : ∀ (U : X.Opens) (s : Γ(L', U)), ∀ x ∈ U, ∃ (V : X.Opens) (i : V ≤ U),
      x ∈ V ∧ L'.presheaf.map (homOfLE i).op s ∈ Set.range (φ.app V)) : IsIso φ := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_isIso_of_locallySurjective.solution
end
