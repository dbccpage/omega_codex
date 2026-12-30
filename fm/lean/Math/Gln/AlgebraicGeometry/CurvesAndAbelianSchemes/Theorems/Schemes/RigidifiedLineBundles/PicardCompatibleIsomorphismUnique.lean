import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModels.MappingProperty
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.Functor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.TwoAffineOpenCover
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_existsUnique_app_eq_smul

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_existsUnique_app_eq_smul.AlgebraicGeometry Opposite"

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.Hom Scheme.Opens.ι_appIso Scheme.Hom.image_preimage_eq_opensRange_inf Scheme Scheme.Hom.appTop Scheme.Hom.comp_appTop Scheme.Hom.naturality Scheme.Modules Scheme.Opens Scheme.Opens.ι_image_top Scheme.Opens.opensRange_ι Scheme.Modules.IsInvertible"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "ringCatSheaf Modules.pullback Hom Γ Opens.ι_appIso Hom.image_preimage_eq_opensRange_inf Hom.appTop Hom.comp_appTop Hom.naturality Modules Opens Opens.ι_image_top Modules.map_smul Opens.opensRange_ι restrict PresheafOfModules Modules.IsInvertible"
namespace Modules
p2m_export "AlgebraicGeometry.Scheme.Modules" "Hom.app_smul pushforward pullback presheaf Hom mapPresheaf_app restrictFunctorIsoPullback isSheaf pullbackPushforwardAdjunction restrict map_smul IsInvertible"
p2m_open "AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme AlgebraicGeometry"

variable {X Y : Scheme.{u}}

noncomputable abbrev unitModule (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

namespace Hom p2m_export "AlgebraicGeometry.Scheme.Modules.Hom" "app_smul mapPresheaf app" end Hom
p2m_open_scoped "AlgebraicGeometry.Scheme.Modules.Hom" in

lemma Hom.app_naturality {M N : X.Modules} (φ : M ⟶ N) {U V : X.Opens} (i : U ⟶ V) (x : Γ(M, V)) :
    φ.app U (M.presheaf.map i.op x) = N.presheaf.map i.op (φ.app V x) := by
  have h := φ.mapPresheaf.naturality i.op
  simp only [mapPresheaf_app] at h
  have h' := ConcreteCategory.congr_hom h x
  simp only [ConcreteCategory.comp_apply] at h'
  exact h'

noncomputable abbrev resTop (s : Γ(X, ⊤)) (U : X.Opens) : Γ(X, U) :=
  X.presheaf.map (homOfLE le_top : U ⟶ ⊤).op s

@[scoped simp] lemma map_resTop (s : Γ(X, ⊤)) {U V : X.Opens} (i : U ⟶ V) :
    X.presheaf.map i.op (resTop s V) = resTop s U := by
  simp only [resTop, ← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

@[scoped simp] lemma resTop_top (s : Γ(X, ⊤)) : resTop s ⊤ = s := by
  simp [resTop]

lemma smul_res_comm (s : Γ(X, ⊤)) (M : X.Modules) (U : X.Opens) (r : Γ(X, U)) (m : Γ(M, U)) :
    resTop s U • r • m = r • resTop s U • m := by
  rw [smul_smul, smul_smul, mul_comm]

lemma map_resTop_smul (s : Γ(X, ⊤)) (M : X.Modules) {U V : X.Opens} (i : U ⟶ V) (x : Γ(M, V)) :
    M.presheaf.map i.op (resTop s V • x) = resTop s U • M.presheaf.map i.op x := by
  rw [Modules.map_smul, map_resTop]

noncomputable def smulHom (s : Γ(X, ⊤)) (M : X.Modules) : M ⟶ M :=
  ⟨PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom
        (DistribSMul.toAddMonoidHom Γ(M, U.unop) (resTop s U.unop))
      naturality := fun {U V} i => by
        ext x
        exact (map_resTop_smul s M i.unop (x : Γ(M, U.unop))).symm }
    (fun U r m => smul_res_comm s M U.unop r m)⟩

@[scoped simp] lemma smulHom_app_apply (s : Γ(X, ⊤)) (M : X.Modules) (U : X.Opens) (x : Γ(M, U)) :
    (smulHom s M).app U x = resTop s U • x := rfl

@[reassoc] lemma smulHom_comp (s : Γ(X, ⊤)) {M N : X.Modules} (φ : M ⟶ N) :
    smulHom s M ≫ φ = φ ≫ smulHom s N := by
  ext U x
  change φ.app U ((smulHom s M).app U x) = (smulHom s N).app U (φ.app U x)
  rw [smulHom_app_apply, smulHom_app_apply, Hom.app_smul]

lemma smulHom_mul (s s' : Γ(X, ⊤)) (M : X.Modules) :
    smulHom (s * s') M = smulHom s' M ≫ smulHom s M := by
  ext U x
  change (smulHom (s * s') M).app U x = (smulHom s M).app U ((smulHom s' M).app U x)
  simp only [smulHom_app_apply, resTop, map_mul, mul_smul]

@[scoped simp] lemma smulHom_one (M : X.Modules) : smulHom (1 : Γ(X, ⊤)) M = 𝟙 M := by
  ext U x
  change (smulHom 1 M).app U x = x
  simp [smulHom_app_apply, resTop]

noncomputable def smulIso (s : Γ(X, ⊤)ˣ) (M : X.Modules) : M ≅ M where
  hom := smulHom (s : Γ(X, ⊤)) M
  inv := smulHom (↑s⁻¹ : Γ(X, ⊤)) M
  hom_inv_id := by rw [← smulHom_mul, Units.inv_mul, smulHom_one]
  inv_hom_id := by rw [← smulHom_mul, Units.mul_inv, smulHom_one]

noncomputable def unitOne (U : X.Opens) : Γ(unitModule X, U) := (1 : Γ(X, U))

def toΓ {U : X.Opens} (x : Γ(unitModule X, U)) : Γ(X, U) := x

lemma eq_toΓ_smul_unitOne {U : X.Opens} (x : Γ(unitModule X, U)) : x = toΓ x • unitOne U :=
  (mul_one (toΓ x)).symm

lemma map_unitOne {U V : X.Opens} (i : U ⟶ V) :
    (unitModule X).presheaf.map i.op (unitOne V) = unitOne U :=
  map_one (X.presheaf.map i.op).hom

lemma smulHom_app_top_one (u : unitModule X ⟶ unitModule X) :
    smulHom (u.app ⊤ (unitOne ⊤)) (unitModule X) = u := by
  ext U x
  change resTop (u.app ⊤ (unitOne ⊤)) U • x = u.app U x
  have h1 : u.app U (unitOne U) = resTop (u.app ⊤ (unitOne ⊤)) U := by
    have h := Hom.app_naturality u (homOfLE (le_top : U ≤ ⊤)) (unitOne ⊤)
    rw [map_unitOne] at h
    exact h
  rw [eq_toΓ_smul_unitOne x, Hom.app_smul, h1]
  change (resTop (u.app ⊤ (unitOne ⊤)) U * (toΓ x * 1) : Γ(X, U)) = toΓ x * resTop (u.app ⊤ (unitOne ⊤)) U
  ring

lemma app_top_comp_unitOne (u v : unitModule X ⟶ unitModule X) :
    toΓ ((u ≫ v).app ⊤ (unitOne ⊤)) = toΓ (u.app ⊤ (unitOne ⊤)) * toΓ (v.app ⊤ (unitOne ⊤)) := by
  conv_lhs => rw [← smulHom_app_top_one v]
  change toΓ ((smulHom (v.app ⊤ (unitOne ⊤)) (unitModule X)).app ⊤ (u.app ⊤ (unitOne ⊤))) = _
  rw [smulHom_app_apply, resTop_top]
  exact mul_comm _ _

noncomputable def unitOfAut (δ : unitModule X ≅ unitModule X) : Γ(X, ⊤)ˣ where
  val := toΓ (δ.hom.app ⊤ (unitOne ⊤))
  inv := toΓ (δ.inv.app ⊤ (unitOne ⊤))
  val_inv := by rw [← app_top_comp_unitOne, δ.hom_inv_id]; rfl
  inv_val := by rw [← app_top_comp_unitOne, δ.inv_hom_id]; rfl

lemma smulIso_unitOfAut (δ : unitModule X ≅ unitModule X) :
    smulIso (unitOfAut δ) (unitModule X) = δ := by
  ext : 1
  exact smulHom_app_top_one δ.hom

lemma resTop_appTop (f : X ⟶ Y) (s : Γ(Y, ⊤)) (U : Y.Opens) :
    resTop (f.appTop s) (f ⁻¹ᵁ U) = f.app U (resTop s U) := by
  simp only [resTop, Scheme.Hom.appTop, ← CommRingCat.comp_apply, Scheme.Hom.naturality]
  rfl

lemma pushforward_map_smulHom (f : X ⟶ Y) (s : Γ(Y, ⊤)) (P : X.Modules) :
    (pushforward f).map (smulHom (f.appTop s) P) = smulHom s ((pushforward f).obj P) := by
  ext U x
  change (smulHom (f.appTop s) P).app (f ⁻¹ᵁ U) x = resTop s U • x
  rw [smulHom_app_apply, resTop_appTop]
  rfl

lemma pullback_map_smulHom (f : X ⟶ Y) (s : Γ(Y, ⊤)) (M : Y.Modules) :
    (pullback f).map (smulHom s M) = smulHom (f.appTop s) ((pullback f).obj M) := by
  apply ((pullbackPushforwardAdjunction f).homEquiv M ((pullback f).obj M)).injective
  have h1 := (pullbackPushforwardAdjunction f).unit.naturality (smulHom s M)
  dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map] at h1
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  erw [← h1, pushforward_map_smulHom]
  exact smulHom_comp _ _

lemma pullback_mapIso_smulIso (f : X ⟶ Y) (s : Γ(Y, ⊤)ˣ) (M : Y.Modules) :
    (pullback f).mapIso (smulIso s M) = smulIso (Units.map (f.appTop).hom.toMonoidHom s) ((pullback f).obj M) := by
  ext : 1
  exact pullback_map_smulHom f s M

lemma appTop_appTop_of_comp_eq_id {T P : Scheme.{u}} (e : T ⟶ P) (p : P ⟶ T) (h : e ≫ p = 𝟙 T) (d : Γ(T, ⊤)) :
    e.appTop (p.appTop d) = d := by
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop]
  rw [h]
  simp

end AlgebraicGeometry.Scheme.Modules
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_existsUnique_app_eq_smul.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_existsUnique_app_eq_smul.AlgebraicGeometry.Scheme FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_existsUnique_app_eq_smul.AlgebraicGeometry.Scheme.Modules"
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_existsUnique_app_eq_smul.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_existsUnique_app_eq_smul.AlgebraicGeometry.Scheme"
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_existsUnique_app_eq_smul.AlgebraicGeometry"

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.Hom Scheme.Opens.ι_appIso Scheme.Hom.image_preimage_eq_opensRange_inf Scheme Scheme.Hom.appTop Scheme.Hom.comp_appTop Scheme.Hom.naturality Scheme.Modules Scheme.Opens Scheme.Opens.ι_image_top Scheme.Opens.opensRange_ι Scheme.Modules.IsInvertible"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "ringCatSheaf Modules.pullback Hom Γ Opens.ι_appIso Hom.image_preimage_eq_opensRange_inf Hom.appTop Hom.comp_appTop Hom.naturality Modules Opens Opens.ι_image_top Modules.map_smul Opens.opensRange_ι restrict PresheafOfModules Modules.IsInvertible"
namespace Modules
p2m_export "AlgebraicGeometry.Scheme.Modules" "Hom.app_smul pushforward pullback presheaf Hom mapPresheaf_app restrictFunctorIsoPullback isSheaf pullbackPushforwardAdjunction restrict map_smul IsInvertible"
p2m_open "AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme AlgebraicGeometry"

variable {X : Scheme.{u}} (M : X.Modules) (g : M ⟶ M)

def Represents (V : X.Opens) (s : Γ(X, V)) : Prop :=
  ∀ (W : X.Opens) (h : W ≤ V) (x : Γ(M, W)), g.app W x = X.presheaf.map (homOfLE h).op s • x

variable {M g}

lemma Represents.restrict {V V' : X.Opens} (h : V' ≤ V) {s : Γ(X, V)} (hs : Represents M g V s) :
    Represents M g V' (X.presheaf.map (homOfLE h).op s) := by
  intro W hW x
  rw [hs W (hW.trans h) x, ← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

lemma presheaf_map_map {U V W : X.Opens} (h₁ : V ≤ U) (h₂ : W ≤ V) (s : Γ(X, U)) :
    X.presheaf.map (homOfLE h₂).op (X.presheaf.map (homOfLE h₁).op s) =
      X.presheaf.map (homOfLE (h₂.trans h₁)).op s := by
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

lemma module_map_map {U V W : X.Opens} (h₁ : V ≤ U) (h₂ : W ≤ V) (x : Γ(M, U)) :
    M.presheaf.map (homOfLE h₂).op (M.presheaf.map (homOfLE h₁).op x) =
      M.presheaf.map (homOfLE (h₂.trans h₁)).op x := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

lemma Represents.of_cover {V : X.Opens} {ι : Type*} (Vi : ι → X.Opens) (hVi : ∀ i, Vi i ≤ V)
    (hcov : V ≤ iSup Vi) (s : Γ(X, V))
    (h : ∀ i, Represents M g (Vi i) (X.presheaf.map (homOfLE (hVi i)).op s)) : Represents M g V s := by
  intro W hW x
  have hWcov : W ≤ ⨆ i, W ⊓ Vi i := by
    rw [← inf_iSup_eq]
    exact le_inf le_rfl (hW.trans hcov)
  apply TopCat.Sheaf.eq_of_locally_eq' (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf Ab X) (fun i => W ⊓ Vi i) W
    (fun i => homOfLE inf_le_left) hWcov
  intro i
  change M.presheaf.map (homOfLE (inf_le_left : W ⊓ Vi i ≤ W)).op (g.app W x) =
    M.presheaf.map (homOfLE (inf_le_left : W ⊓ Vi i ≤ W)).op (X.presheaf.map (homOfLE hW).op s • x)
  rw [← Hom.app_naturality, Modules.map_smul, presheaf_map_map,
    h i (W ⊓ Vi i) inf_le_right, presheaf_map_map]

def TrivOn (M : X.Modules) (V : X.Opens) : Prop :=
  ∃ e : Γ(M, V), ∀ (W : X.Opens) (h : W ≤ V),
    Function.Bijective (fun r : Γ(X, W) => r • M.presheaf.map (homOfLE h).op e)

lemma TrivOn.restrict {V V' : X.Opens} (h : V' ≤ V) (hV : TrivOn M V) : TrivOn M V' := by
  obtain ⟨e, he⟩ := hV
  refine ⟨M.presheaf.map (homOfLE h).op e, fun W hW => ?_⟩
  simp only [module_map_map]
  exact he W (hW.trans h)

lemma exists_represents_of_trivOn {V : X.Opens} (hV : TrivOn M V) : ∃ s, Represents M g V s := by
  obtain ⟨e, he⟩ := hV
  obtain ⟨s, hs⟩ := (he V le_rfl).2 (g.app V (M.presheaf.map (homOfLE le_rfl).op e))
  refine ⟨s, fun W hW x => ?_⟩
  obtain ⟨r, rfl⟩ := (he W hW).2 x
  dsimp only
  rw [Hom.app_smul]
  have h1 : g.app W (M.presheaf.map (homOfLE hW).op e) =
      X.presheaf.map (homOfLE hW).op s • M.presheaf.map (homOfLE hW).op e := by
    have h2 := congrArg (M.presheaf.map (homOfLE hW).op) hs
    dsimp only at h2
    rw [Modules.map_smul, module_map_map, ← Hom.app_naturality, module_map_map] at h2
    exact h2.symm
  rw [h1, smul_smul, smul_smul, mul_comm]

lemma represents_unique_of_trivOn {V : X.Opens} (hV : TrivOn M V) {s s' : Γ(X, V)}
    (hs : Represents M g V s) (hs' : Represents M g V s') : s = s' := by
  obtain ⟨e, he⟩ := hV
  have h := (hs V le_rfl (M.presheaf.map (homOfLE le_rfl).op e)).symm.trans
    (hs' V le_rfl (M.presheaf.map (homOfLE le_rfl).op e))
  have h' := (he V le_rfl).1 h
  simpa using h'

lemma trivOn_of_iso (U : X.Opens) (τ : (Modules.pullback U.ι).obj M ≅ unitModule U) :
    TrivOn M (U.ι ''ᵁ ⊤) := by
  let τ' : M.restrict U.ι ≅ unitModule (U : Scheme.{u}) := (restrictFunctorIsoPullback U.ι).app M ≪≫ τ
  let e : Γ(M, U.ι ''ᵁ ⊤) := τ'.inv.app ⊤ (unitOne ⊤)
  refine ⟨e, fun W hW => ?_⟩
  obtain ⟨W', rfl⟩ : ∃ W' : (U : Scheme.{u}).Opens, W = U.ι ''ᵁ W' :=
    ⟨U.ι ⁻¹ᵁ W, by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
        inf_eq_right.mpr (hW.trans_eq (Scheme.Opens.ι_image_top U))]⟩

  have key : ∀ r : Γ(X, U.ι ''ᵁ W'),
      r • M.presheaf.map (homOfLE hW).op e = τ'.inv.app W' (@id Γ(unitModule (U : Scheme.{u}), W') r) := by
    intro r
    have hr : (@id Γ(unitModule (U : Scheme.{u}), W') r) = toΓ (@id Γ(unitModule (U : Scheme.{u}), W') r) • unitOne W' :=
      eq_toΓ_smul_unitOne _
    rw [hr, Hom.app_smul]

    have hn := Hom.app_naturality τ'.inv (homOfLE (le_top : W' ≤ ⊤)) (unitOne ⊤)
    rw [map_unitOne] at hn
    rw [hn]

    change _ = ((U.ι.appIso W').inv.hom (toΓ (@id Γ(unitModule (U : Scheme.{u}), W') r))) •
      M.presheaf.map (homOfLE hW).op e
    rw [Scheme.Opens.ι_appIso]
    rfl
  have hbij : Function.Bijective (τ'.inv.app W') := ConcreteCategory.bijective_of_isIso (τ'.inv.app W')
  rw [show (fun r : Γ(X, U.ι ''ᵁ W') => r • M.presheaf.map (homOfLE hW).op e) =
      fun r => τ'.inv.app W' (@id Γ(unitModule (U : Scheme.{u}), W') r) from funext key]
  exact hbij

namespace IsInvertible p2m_export "AlgebraicGeometry.Scheme.Modules.IsInvertible" "pullback exists_trivialization" end IsInvertible
p2m_open_scoped "AlgebraicGeometry.Scheme.Modules.IsInvertible" in

theorem IsInvertible.existsUnique_represents (hM : Scheme.Modules.IsInvertible M) (g : M ⟶ M) :
    ∃! s : Γ(X, ⊤), ∀ (U : X.Opens) (x : Γ(M, U)),
      g.app U x = X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s • x := by
  choose U hxU hτ using hM.exists_trivialization
  have htriv : ∀ x, TrivOn M (U x) := fun x => by
    have h := trivOn_of_iso (M := M) (U x) (hτ x).some
    rwa [Scheme.Opens.ι_image_top] at h
  have hcov : (⊤ : X.Opens) ≤ iSup U := fun y _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨y, hxU y⟩
  choose s hs using fun x => exists_represents_of_trivOn (g := g) (htriv x)
  have hcompat : TopCat.Presheaf.IsCompatible X.presheaf U s := fun i j =>
    represents_unique_of_trivOn ((htriv i).restrict inf_le_left)
      ((hs i).restrict inf_le_left) ((hs j).restrict inf_le_right)
  obtain ⟨S, hS, -⟩ := X.sheaf.existsUnique_gluing' U ⊤ (fun i => homOfLE le_top) hcov s hcompat
  have hS' : ∀ i, X.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op (S : Γ(X, ⊤)) = s i := hS
  have hrep : Represents M g ⊤ S :=
    Represents.of_cover U (fun _ => le_top) hcov S (fun i => by rw [hS' i]; exact hs i)
  refine ⟨S, fun W x => hrep W le_top x, fun S' hS' => ?_⟩
  have hrep' : Represents M g ⊤ S' := fun W hW x => hS' W x
  apply X.sheaf.eq_of_locally_eq' U ⊤ (fun i => homOfLE le_top) hcov
  intro i
  exact represents_unique_of_trivOn (htriv i) (hrep'.restrict le_top) (hrep.restrict le_top)

end AlgebraicGeometry.Scheme.Modules
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_existsUnique_app_eq_smul.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_existsUnique_app_eq_smul.AlgebraicGeometry.Scheme FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_existsUnique_app_eq_smul.AlgebraicGeometry.Scheme.Modules"
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_existsUnique_app_eq_smul.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_existsUnique_app_eq_smul.AlgebraicGeometry.Scheme FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_existsUnique_app_eq_smul.AlgebraicGeometry.Scheme.Modules"
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_existsUnique_app_eq_smul.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_existsUnique_app_eq_smul.AlgebraicGeometry.Scheme FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_existsUnique_app_eq_smul.AlgebraicGeometry.Scheme.Modules"

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_existsUnique_app_eq_smul.AlgebraicGeometry"

theorem solution
    {X : Scheme.{u}} {M : X.Modules} (hM : Scheme.Modules.IsInvertible M) (g : M ⟶ M) :
    ∃! s : Γ(X, ⊤), ∀ (U : X.Opens) (x : Γ(M, U)),
      g.app U x = X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s • x :=
  AlgebraicGeometry.Scheme.Modules.IsInvertible.existsUnique_represents hM g
end S_AlgebraicGeometry_Scheme_Modules_IsInvertible_existsUnique_app_eq_smul
end FermatProofs
end
section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.IsInvertible.existsUnique_app_eq_smul
    {X : Scheme.{u}} {M : X.Modules} (hM : Scheme.Modules.IsInvertible M) (g : M ⟶ M) :
    ∃! s : Γ(X, ⊤), ∀ (U : X.Opens) (x : Γ(M, U)),
      g.app U x = X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s • x := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_existsUnique_app_eq_smul.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_RelPicard_RigidifiedLineBundle_iso_eq_of_map_pullback_rigSection_comp_eq_of_surjective

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_RelPicard_RigidifiedLineBundle_iso_eq_of_map_pullback_rigSection_comp_eq_of_surjective.AlgebraicGeometry Opposite"

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Surjective Scheme.Modules.pullback Scheme.Hom Scheme.Modules.Hom Spec Scheme Scheme.Modules.Hom.id_app Scheme.Modules.Hom.app Scheme.Hom.appTop Scheme.Hom.comp_appTop Scheme.Hom.naturality Scheme.Modules Scheme.Modules.IsInvertible Scheme.Modules.IsInvertible.existsUnique_app_eq_smul"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "ringCatSheaf Modules.pullback Hom.id_app Hom Γ Hom.app Modules.Hom Modules.Hom.id_app Modules.Hom.app Hom.appTop Hom.comp_appTop Hom.naturality Modules Opens Modules.map_smul PresheafOfModules Modules.IsInvertible Modules.IsInvertible.existsUnique_app_eq_smul"
namespace Modules
p2m_export "AlgebraicGeometry.Scheme.Modules" "Hom.app_smul pushforward pullback presheaf Hom mapPresheaf_app Hom.id_app Hom.app pullbackPushforwardAdjunction map_smul IsInvertible IsInvertible.existsUnique_app_eq_smul"
p2m_open "AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme AlgebraicGeometry"

variable {X Y : Scheme.{u}}

noncomputable abbrev unitModule (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

namespace Hom p2m_export "AlgebraicGeometry.Scheme.Modules.Hom" "app_smul mapPresheaf id_app app" end Hom
p2m_open_scoped "AlgebraicGeometry.Scheme.Modules.Hom" in

lemma Hom.app_naturality {M N : X.Modules} (φ : M ⟶ N) {U V : X.Opens} (i : U ⟶ V) (x : Γ(M, V)) :
    φ.app U (M.presheaf.map i.op x) = N.presheaf.map i.op (φ.app V x) := by
  have h := φ.mapPresheaf.naturality i.op
  simp only [mapPresheaf_app] at h
  have h' := ConcreteCategory.congr_hom h x
  simp only [ConcreteCategory.comp_apply] at h'
  exact h'

noncomputable abbrev resTop (s : Γ(X, ⊤)) (U : X.Opens) : Γ(X, U) :=
  X.presheaf.map (homOfLE le_top : U ⟶ ⊤).op s

@[scoped simp] lemma map_resTop (s : Γ(X, ⊤)) {U V : X.Opens} (i : U ⟶ V) :
    X.presheaf.map i.op (resTop s V) = resTop s U := by
  simp only [resTop, ← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

@[scoped simp] lemma resTop_top (s : Γ(X, ⊤)) : resTop s ⊤ = s := by
  simp [resTop]

lemma smul_res_comm (s : Γ(X, ⊤)) (M : X.Modules) (U : X.Opens) (r : Γ(X, U)) (m : Γ(M, U)) :
    resTop s U • r • m = r • resTop s U • m := by
  rw [smul_smul, smul_smul, mul_comm]

lemma map_resTop_smul (s : Γ(X, ⊤)) (M : X.Modules) {U V : X.Opens} (i : U ⟶ V) (x : Γ(M, V)) :
    M.presheaf.map i.op (resTop s V • x) = resTop s U • M.presheaf.map i.op x := by
  rw [Modules.map_smul, map_resTop]

noncomputable def smulHom (s : Γ(X, ⊤)) (M : X.Modules) : M ⟶ M :=
  ⟨PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom
        (DistribSMul.toAddMonoidHom Γ(M, U.unop) (resTop s U.unop))
      naturality := fun {U V} i => by
        ext x
        exact (map_resTop_smul s M i.unop (x : Γ(M, U.unop))).symm }
    (fun U r m => smul_res_comm s M U.unop r m)⟩

@[scoped simp] lemma smulHom_app_apply (s : Γ(X, ⊤)) (M : X.Modules) (U : X.Opens) (x : Γ(M, U)) :
    (smulHom s M).app U x = resTop s U • x := rfl

@[reassoc] lemma smulHom_comp (s : Γ(X, ⊤)) {M N : X.Modules} (φ : M ⟶ N) :
    smulHom s M ≫ φ = φ ≫ smulHom s N := by
  ext U x
  change φ.app U ((smulHom s M).app U x) = (smulHom s N).app U (φ.app U x)
  rw [smulHom_app_apply, smulHom_app_apply, Hom.app_smul]

lemma smulHom_mul (s s' : Γ(X, ⊤)) (M : X.Modules) :
    smulHom (s * s') M = smulHom s' M ≫ smulHom s M := by
  ext U x
  change (smulHom (s * s') M).app U x = (smulHom s M).app U ((smulHom s' M).app U x)
  simp only [smulHom_app_apply, resTop, map_mul, mul_smul]

@[scoped simp] lemma smulHom_one (M : X.Modules) : smulHom (1 : Γ(X, ⊤)) M = 𝟙 M := by
  ext U x
  change (smulHom 1 M).app U x = x
  simp [smulHom_app_apply, resTop]

noncomputable def smulIso (s : Γ(X, ⊤)ˣ) (M : X.Modules) : M ≅ M where
  hom := smulHom (s : Γ(X, ⊤)) M
  inv := smulHom (↑s⁻¹ : Γ(X, ⊤)) M
  hom_inv_id := by rw [← smulHom_mul, Units.inv_mul, smulHom_one]
  inv_hom_id := by rw [← smulHom_mul, Units.mul_inv, smulHom_one]

noncomputable def unitOne (U : X.Opens) : Γ(unitModule X, U) := (1 : Γ(X, U))

def toΓ {U : X.Opens} (x : Γ(unitModule X, U)) : Γ(X, U) := x

lemma eq_toΓ_smul_unitOne {U : X.Opens} (x : Γ(unitModule X, U)) : x = toΓ x • unitOne U :=
  (mul_one (toΓ x)).symm

lemma map_unitOne {U V : X.Opens} (i : U ⟶ V) :
    (unitModule X).presheaf.map i.op (unitOne V) = unitOne U :=
  map_one (X.presheaf.map i.op).hom

lemma smulHom_app_top_one (u : unitModule X ⟶ unitModule X) :
    smulHom (u.app ⊤ (unitOne ⊤)) (unitModule X) = u := by
  ext U x
  change resTop (u.app ⊤ (unitOne ⊤)) U • x = u.app U x
  have h1 : u.app U (unitOne U) = resTop (u.app ⊤ (unitOne ⊤)) U := by
    have h := Hom.app_naturality u (homOfLE (le_top : U ≤ ⊤)) (unitOne ⊤)
    rw [map_unitOne] at h
    exact h
  rw [eq_toΓ_smul_unitOne x, Hom.app_smul, h1]
  change (resTop (u.app ⊤ (unitOne ⊤)) U * (toΓ x * 1) : Γ(X, U)) = toΓ x * resTop (u.app ⊤ (unitOne ⊤)) U
  ring

lemma app_top_comp_unitOne (u v : unitModule X ⟶ unitModule X) :
    toΓ ((u ≫ v).app ⊤ (unitOne ⊤)) = toΓ (u.app ⊤ (unitOne ⊤)) * toΓ (v.app ⊤ (unitOne ⊤)) := by
  conv_lhs => rw [← smulHom_app_top_one v]
  change toΓ ((smulHom (v.app ⊤ (unitOne ⊤)) (unitModule X)).app ⊤ (u.app ⊤ (unitOne ⊤))) = _
  rw [smulHom_app_apply, resTop_top]
  exact mul_comm _ _

noncomputable def unitOfAut (δ : unitModule X ≅ unitModule X) : Γ(X, ⊤)ˣ where
  val := toΓ (δ.hom.app ⊤ (unitOne ⊤))
  inv := toΓ (δ.inv.app ⊤ (unitOne ⊤))
  val_inv := by rw [← app_top_comp_unitOne, δ.hom_inv_id]; rfl
  inv_val := by rw [← app_top_comp_unitOne, δ.inv_hom_id]; rfl

lemma smulIso_unitOfAut (δ : unitModule X ≅ unitModule X) :
    smulIso (unitOfAut δ) (unitModule X) = δ := by
  ext : 1
  exact smulHom_app_top_one δ.hom

lemma resTop_appTop (f : X ⟶ Y) (s : Γ(Y, ⊤)) (U : Y.Opens) :
    resTop (f.appTop s) (f ⁻¹ᵁ U) = f.app U (resTop s U) := by
  simp only [resTop, Scheme.Hom.appTop, ← CommRingCat.comp_apply, Scheme.Hom.naturality]
  rfl

lemma pushforward_map_smulHom (f : X ⟶ Y) (s : Γ(Y, ⊤)) (P : X.Modules) :
    (pushforward f).map (smulHom (f.appTop s) P) = smulHom s ((pushforward f).obj P) := by
  ext U x
  change (smulHom (f.appTop s) P).app (f ⁻¹ᵁ U) x = resTop s U • x
  rw [smulHom_app_apply, resTop_appTop]
  rfl

lemma pullback_map_smulHom (f : X ⟶ Y) (s : Γ(Y, ⊤)) (M : Y.Modules) :
    (pullback f).map (smulHom s M) = smulHom (f.appTop s) ((pullback f).obj M) := by
  apply ((pullbackPushforwardAdjunction f).homEquiv M ((pullback f).obj M)).injective
  have h1 := (pullbackPushforwardAdjunction f).unit.naturality (smulHom s M)
  dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map] at h1
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  erw [← h1, pushforward_map_smulHom]
  exact smulHom_comp _ _

lemma pullback_mapIso_smulIso (f : X ⟶ Y) (s : Γ(Y, ⊤)ˣ) (M : Y.Modules) :
    (pullback f).mapIso (smulIso s M) = smulIso (Units.map (f.appTop).hom.toMonoidHom s) ((pullback f).obj M) := by
  ext : 1
  exact pullback_map_smulHom f s M

lemma appTop_appTop_of_comp_eq_id {T P : Scheme.{u}} (e : T ⟶ P) (p : P ⟶ T) (h : e ≫ p = 𝟙 T) (d : Γ(T, ⊤)) :
    e.appTop (p.appTop d) = d := by
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop]
  rw [h]
  simp

end AlgebraicGeometry.Scheme.Modules
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_RelPicard_RigidifiedLineBundle_iso_eq_of_map_pullback_rigSection_comp_eq_of_surjective.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_RelPicard_RigidifiedLineBundle_iso_eq_of_map_pullback_rigSection_comp_eq_of_surjective.AlgebraicGeometry.Scheme FermatProofs.S_AlgebraicGeometry_RelPicard_RigidifiedLineBundle_iso_eq_of_map_pullback_rigSection_comp_eq_of_surjective.AlgebraicGeometry.Scheme.Modules"
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_RelPicard_RigidifiedLineBundle_iso_eq_of_map_pullback_rigSection_comp_eq_of_surjective.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_RelPicard_RigidifiedLineBundle_iso_eq_of_map_pullback_rigSection_comp_eq_of_surjective.AlgebraicGeometry.Scheme"
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_RelPicard_RigidifiedLineBundle_iso_eq_of_map_pullback_rigSection_comp_eq_of_surjective.AlgebraicGeometry"

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_RelPicard_RigidifiedLineBundle_iso_eq_of_map_pullback_rigSection_comp_eq_of_surjective.AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra"
open _root_.AlgebraicGeometry.Scheme.Modules _root_.FermatProofs.S_AlgebraicGeometry_RelPicard_RigidifiedLineBundle_iso_eq_of_map_pullback_rigSection_comp_eq_of_surjective.AlgebraicGeometry.Scheme.Modules in

theorem solution
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (hp : Function.Surjective (pullback.snd c t).appTop)
    (M M' : RigidifiedLineBundle c ε t)
    (α : (Scheme.Modules.pullback (rigSection c t ε)).obj M.L ≅ SheafOfModules.unit T.ringCatSheaf)
    (α' : (Scheme.Modules.pullback (rigSection c t ε)).obj M'.L ≅ SheafOfModules.unit T.ringCatSheaf)
    (φ ψ : M.L ≅ M'.L)
    (hφ : (Scheme.Modules.pullback (rigSection c t ε)).mapIso φ ≪≫ α' = α)
    (hψ : (Scheme.Modules.pullback (rigSection c t ε)).mapIso ψ ≪≫ α' = α) :
    φ = ψ := by
  have hep : rigSection c t ε ≫ pullback.snd c t = 𝟙 T := pullback.lift_snd _ _ _

  have hF : (Scheme.Modules.pullback (rigSection c t ε)).map φ.hom =
      (Scheme.Modules.pullback (rigSection c t ε)).map ψ.hom := by
    have h := congrArg Iso.hom (hφ.trans hψ.symm)
    simp only [Iso.trans_hom, Functor.mapIso_hom] at h
    simpa using h =≫ α'.inv

  have hγ : (Scheme.Modules.pullback (rigSection c t ε)).map (φ.hom ≫ ψ.inv) = 𝟙 _ := by
    rw [Functor.map_comp, hF, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]

  obtain ⟨s, hs, -⟩ :=
    AlgebraicGeometry.Scheme.Modules.IsInvertible.existsUnique_app_eq_smul M.isInvertible (φ.hom ≫ ψ.inv)
  have hγs : φ.hom ≫ ψ.inv = smulHom s M.L := by
    ext U x
    exact hs U x

  have h1 : (rigSection c t ε).appTop s = 1 := by
    have h := hγ
    rw [hγs, pullback_map_smulHom] at h
    have h' : smulHom ((rigSection c t ε).appTop s) (unitModule T) = 𝟙 _ := by
      have hc := smulHom_comp ((rigSection c t ε).appTop s) α.hom
      rw [h, Category.id_comp] at hc
      calc smulHom ((rigSection c t ε).appTop s) (unitModule T)
          = α.inv ≫ α.hom ≫ smulHom ((rigSection c t ε).appTop s) (unitModule T) := by simp
        _ = 𝟙 _ := by rw [← hc, Iso.inv_hom_id]
    have h'' := congrArg (fun u => toΓ (Scheme.Modules.Hom.app u ⊤ (unitOne ⊤))) h'
    simp only [smulHom_app_apply, resTop_top, Scheme.Modules.Hom.id_app] at h''
    have h3 : ((rigSection c t ε).appTop s * 1 : Γ(T, ⊤)) = 1 := h''
    simpa using h3

  obtain ⟨d, hd⟩ := hp s
  have hd1 : d = 1 := by
    rw [← appTop_appTop_of_comp_eq_id _ _ hep d, hd, h1]
  have hs1 : s = 1 := by rw [← hd, hd1, map_one]

  rw [hs1, smulHom_one] at hγs
  ext : 1
  simpa using hγs =≫ ψ.hom
end S_AlgebraicGeometry_RelPicard_RigidifiedLineBundle_iso_eq_of_map_pullback_rigSection_comp_eq_of_surjective
end FermatProofs
end
section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra

theorem AlgebraicGeometry.RelPicard.RigidifiedLineBundle.iso_eq_of_map_pullback_rigSection_comp_eq_of_surjective
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (hp : Function.Surjective (pullback.snd c t).appTop)
    (M M' : RigidifiedLineBundle c ε t)
    (α : (Scheme.Modules.pullback (rigSection c t ε)).obj M.L ≅ SheafOfModules.unit T.ringCatSheaf)
    (α' : (Scheme.Modules.pullback (rigSection c t ε)).obj M'.L ≅ SheafOfModules.unit T.ringCatSheaf)
    (φ ψ : M.L ≅ M'.L)
    (hφ : (Scheme.Modules.pullback (rigSection c t ε)).mapIso φ ≪≫ α' = α)
    (hψ : (Scheme.Modules.pullback (rigSection c t ε)).mapIso ψ ≪≫ α' = α) :
    φ = ψ := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_RelPicard_RigidifiedLineBundle_iso_eq_of_map_pullback_rigSection_comp_eq_of_surjective.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_bijective_appTop_pullback_snd_of_forall_bijective_algebraMap_sections

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_bijective_appTop_pullback_snd_of_forall_bijective_algebraMap_sections.AlgebraicGeometry Opposite TopologicalSpace"

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Spec.map_comp Scheme.Hom morphismRestrict_appTop IsAffineOpen.fromSpec_top IsAffineOpen.isoSpec_inv_ι IsAffineOpen.SpecMap_appLE_fromSpec Spec Scheme.Hom.id_appTop Spec.map Scheme Scheme.isoSpec_Spec_inv pullbackRestrictIsoRestrict_hom_morphismRestrict image_morphismRestrict_preimage Scheme.Hom.comp_appTop isAffineOpen_top IsAffineOpen pullbackRestrictIsoRestrict Scheme.Opens Scheme.Hom.app_eq_appLE Scheme.Opens.ι_image_top Scheme.ΓSpecIso Scheme.TwoAffineOpenCover Scheme.TwoAffineOpenCover.specMap Scheme.TwoAffineOpenCover.algebraOfHom"
namespace SectionsBaseChangeAux
p2m_open "AlgebraicGeometry"

lemma bijective_of_square {A B A' B' : CommRingCat.{u}} {f : A ⟶ B} {f' : A' ⟶ B'} (a : A ⟶ A') (b : B ⟶ B')
    [IsIso a] [IsIso b] (h : f ≫ b = a ≫ f') (hf : Function.Bijective f) : Function.Bijective f' := by
  have e : f' = inv a ≫ f ≫ b := by rw [h, IsIso.inv_hom_id_assoc]
  rw [e]
  change Function.Bijective ((f ≫ b).hom ∘ (inv a).hom)
  rw [CommRingCat.hom_comp]
  exact ((ConcreteCategory.bijective_of_isIso b).comp hf).comp (ConcreteCategory.bijective_of_isIso (inv a))

lemma isIso_appTop {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] : IsIso f.appTop :=
  ⟨⟨(inv f).appTop, by rw [← Scheme.Hom.comp_appTop, IsIso.inv_hom_id, Scheme.Hom.id_appTop],
    by rw [← Scheme.Hom.comp_appTop, IsIso.hom_inv_id, Scheme.Hom.id_appTop]⟩⟩

lemma isIso_of_bijective {A B : CommRingCat.{u}} (f : A ⟶ B) (hf : Function.Bijective f) : IsIso f := by
  have : IsIso ((forget CommRingCat).map f) := (isIso_iff_bijective _).mpr hf
  exact isIso_of_reflects_iso f (forget CommRingCat)

lemma isIso_of_isIso_app_basis {X : TopCat.{u}} {ι : Type u} {B : ι → Opens X} (hB : Opens.IsBasis (Set.range B))
    (F G : TopCat.Sheaf CommRingCat.{u} X) (φ : F.1 ⟶ G.1) (h : ∀ i, IsIso (φ.app (op (B i)))) : IsIso φ := by
  let φB : (inducedFunctor B).op ⋙ F.1 ⟶ (inducedFunctor B).op ⋙ G.1 := Functor.whiskerLeft (inducedFunctor B).op φ
  haveI : ∀ i : ιᵒᵖ, IsIso (φB.app i) := fun i => h i.unop
  haveI : IsIso φB := NatIso.isIso_of_isIso_app φB
  let ψ : G.1 ⟶ F.1 := TopCat.Sheaf.restrictHomEquivHom G.1 F hB (inv φB)
  refine ⟨ψ, ?_, ?_⟩
  · apply TopCat.Sheaf.hom_ext F.1 F hB
    intro i
    rw [NatTrans.comp_app, NatTrans.id_app, TopCat.Sheaf.extend_hom_app]
    change (φB ≫ inv φB).app (op i) = _
    rw [IsIso.hom_inv_id]
    rfl
  · apply TopCat.Sheaf.hom_ext G.1 G hB
    intro i
    rw [NatTrans.comp_app, NatTrans.id_app, TopCat.Sheaf.extend_hom_app]
    change (inv φB ≫ φB).app (op i) = _
    rw [IsIso.inv_hom_id]
    rfl

variable {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))

lemma bijective_appTop_snd_of_iso {T₁ T₂ : Scheme.{u}} (t₁ : T₁ ⟶ Spec (CommRingCat.of R)) (e : T₂ ≅ T₁)
    (h : Function.Bijective (pullback.snd c t₁).appTop) :
    Function.Bijective (pullback.snd c (e.hom ≫ t₁)).appTop := by
  let k : pullback c (e.hom ≫ t₁) ⟶ pullback c t₁ :=
    pullback.map c (e.hom ≫ t₁) c t₁ (𝟙 C) e.hom (𝟙 _) (by simp) (by simp)
  have hk : k ≫ pullback.snd c t₁ = pullback.snd c (e.hom ≫ t₁) ≫ e.hom := pullback.lift_snd _ _ _
  have hsq : (pullback.snd c t₁).appTop ≫ k.appTop = e.hom.appTop ≫ (pullback.snd c (e.hom ≫ t₁)).appTop := by
    rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, hk]
  haveI := isIso_appTop k
  haveI := isIso_appTop e.hom
  exact bijective_of_square _ _ hsq h

lemma bijective_app_of_bijective_appTop_restrict {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (U : T.Opens)
    (h : Function.Bijective (pullback.snd c (U.ι ≫ t)).appTop) :
    Function.Bijective ((pullback.snd c t).app U) := by
  set p := pullback.snd c t

  have h1 : Function.Bijective (pullback.snd p U.ι).appTop := by
    have hsq : (pullback.snd c (U.ι ≫ t)).appTop ≫ (pullbackLeftPullbackSndIso c t U.ι).hom.appTop =
        𝟙 _ ≫ (pullback.snd p U.ι).appTop := by
      rw [← Scheme.Hom.comp_appTop, pullbackLeftPullbackSndIso_hom_snd, Category.id_comp]
    haveI := isIso_appTop (pullbackLeftPullbackSndIso c t U.ι).hom
    exact bijective_of_square _ _ hsq h

  have h2 : Function.Bijective (p ∣_ U).appTop := by
    have hsq : (pullback.snd p U.ι).appTop ≫ (pullbackRestrictIsoRestrict p U).inv.appTop =
        𝟙 _ ≫ (p ∣_ U).appTop := by
      rw [← Scheme.Hom.comp_appTop, Category.id_comp, ← pullbackRestrictIsoRestrict_hom_morphismRestrict,
        Iso.inv_hom_id_assoc]
    haveI := isIso_appTop (pullbackRestrictIsoRestrict p U).inv
    exact bijective_of_square _ _ hsq h1

  have h3 : Function.Bijective (p.app (U.ι ''ᵁ ⊤)) := by
    obtain ⟨N, hN, hIsNonisotrivial⟩ : ∃ N, (p ∣_ U).appTop = p.app (U.ι ''ᵁ ⊤) ≫ N ∧ IsIso N :=
      ⟨((pullback c t).presheaf.mapIso (eqToIso (image_morphismRestrict_preimage p U ⊤)).op).hom,
        morphismRestrict_appTop p U, inferInstance⟩
    rw [hN] at h2
    change Function.Bijective ((p.app (U.ι ''ᵁ ⊤) ≫ N).hom) at h2
    rw [CommRingCat.hom_comp] at h2
    exact (Function.Bijective.of_comp_iff' (ConcreteCategory.bijective_of_isIso N) _).mp h2
  rwa [Scheme.Opens.ι_image_top] at h3

lemma bijective_appTop_restrict_of_affine {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (U : T.Opens)
    (hU : IsAffineOpen U)
    (hH0 : ∀ (A : Type u) [CommRing A] [Algebra R A],
      letI := Scheme.TwoAffineOpenCover.algebraOfHom
        (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R A)) ⊤
      Function.Bijective (algebraMap A Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A), ⊤))) :
    Function.Bijective (pullback.snd c (U.ι ≫ t)).appTop := by
  letI := Scheme.TwoAffineOpenCover.algebraOfHom t U

  have h0 := hH0 Γ(T, U)
  set sA := Scheme.TwoAffineOpenCover.specMap R Γ(T, U) with hsA
  have h1 : Function.Bijective (pullback.snd c sA).appTop := by
    have h0' : Function.Bijective (((pullback.snd c sA).appLE ⊤ ⊤ le_top).hom ∘
        (Scheme.ΓSpecIso (.of Γ(T, U))).inv.hom) := h0
    have h0'' := (Function.Bijective.of_comp_iff _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of Γ(T, U))).inv)).mp h0'
    have : (pullback.snd c sA).appLE ⊤ ⊤ le_top = (pullback.snd c sA).appTop :=
      (Scheme.Hom.app_eq_appLE _).symm
    rwa [this] at h0''

  have hE : hU.isoSpec.hom ≫ sA = U.ι ≫ t := by
    rw [← Iso.eq_inv_comp, hsA, Scheme.TwoAffineOpenCover.specMap]
    change Spec.map ((Scheme.ΓSpecIso (.of R)).inv ≫ t.appLE ⊤ U le_top) = _
    rw [Spec.map_comp, ← Scheme.isoSpec_Spec_inv, ← IsAffineOpen.fromSpec_top,
      IsAffineOpen.SpecMap_appLE_fromSpec t (isAffineOpen_top _) hU le_top, ← Category.assoc,
      IsAffineOpen.isoSpec_inv_ι]
  rw [← hE]
  exact bijective_appTop_snd_of_iso c sA hU.isoSpec h1

end AlgebraicGeometry.SectionsBaseChangeAux

open AlgebraicGeometry.SectionsBaseChangeAux in

theorem solution
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    (hH0 : ∀ (A : Type u) [CommRing A] [Algebra R A],
      letI := Scheme.TwoAffineOpenCover.algebraOfHom
        (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R A)) ⊤
      Function.Bijective (algebraMap A Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A), ⊤)))
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) :
    Function.Bijective (pullback.snd c t).appTop := by
  set p := pullback.snd c t

  have hB : Opens.IsBasis (Set.range (Subtype.val : T.affineOpens → T.Opens)) := by
    rw [Subtype.range_coe]; exact T.isBasis_affineOpens
  have hiso : IsIso p.c := by
    refine isIso_of_isIso_app_basis hB T.sheaf ((TopCat.Sheaf.pushforward _ p.base).obj (pullback c t).sheaf) p.c
      (fun U => isIso_of_bijective _ ?_)
    exact bijective_app_of_bijective_appTop_restrict c t U.1 (bijective_appTop_restrict_of_affine c t U.1 U.2 hH0)
  haveI : IsIso (p.c.app (op ⊤)) := @NatIso.isIso_app_of_isIso _ _ _ _ _ _ p.c hiso (op ⊤)
  exact ConcreteCategory.bijective_of_isIso (p.c.app (op ⊤))
end S_AlgebraicGeometry_bijective_appTop_pullback_snd_of_forall_bijective_algebraMap_sections
end FermatProofs
end
section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.bijective_appTop_pullback_snd_of_forall_bijective_algebraMap_sections
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    (hH0 : ∀ (A : Type u) [CommRing A] [Algebra R A],
      letI := Scheme.TwoAffineOpenCover.algebraOfHom
        (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R A)) ⊤
      Function.Bijective (algebraMap A Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A), ⊤)))
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) :
    Function.Bijective (pullback.snd c t).appTop := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_bijective_appTop_pullback_snd_of_forall_bijective_algebraMap_sections.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_RelPicard_RigidifiedLineBundle_iso_eq_of_map_pullback_rigSection_comp_eq

set_option autoImplicit false

universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra

theorem solution
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (hH0 : ∀ (A : Type u) [CommRing A] [Algebra R A],
      letI := Scheme.TwoAffineOpenCover.algebraOfHom
        (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R A)) ⊤
      Function.Bijective (algebraMap A Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A), ⊤)))
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (M M' : RigidifiedLineBundle c ε t)
    (α : (Scheme.Modules.pullback (rigSection c t ε)).obj M.L ≅ SheafOfModules.unit T.ringCatSheaf)
    (α' : (Scheme.Modules.pullback (rigSection c t ε)).obj M'.L ≅ SheafOfModules.unit T.ringCatSheaf)
    (φ ψ : M.L ≅ M'.L)
    (hφ : (Scheme.Modules.pullback (rigSection c t ε)).mapIso φ ≪≫ α' = α)
    (hψ : (Scheme.Modules.pullback (rigSection c t ε)).mapIso ψ ≪≫ α' = α) :
    φ = ψ :=
  AlgebraicGeometry.RelPicard.RigidifiedLineBundle.iso_eq_of_map_pullback_rigSection_comp_eq_of_surjective R c ε t
    (AlgebraicGeometry.bijective_appTop_pullback_snd_of_forall_bijective_algebraMap_sections R c hH0 t).2 M M' α α' φ ψ hφ hψ
end S_AlgebraicGeometry_RelPicard_RigidifiedLineBundle_iso_eq_of_map_pullback_rigSection_comp_eq
end FermatProofs
end
section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra

theorem AlgebraicGeometry.RelPicard.RigidifiedLineBundle.iso_eq_of_map_pullback_rigSection_comp_eq
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (hH0 : ∀ (A : Type u) [CommRing A] [Algebra R A],
      letI := Scheme.TwoAffineOpenCover.algebraOfHom
        (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R A)) ⊤
      Function.Bijective (algebraMap A Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A), ⊤)))
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (M M' : RigidifiedLineBundle c ε t)
    (α : (Scheme.Modules.pullback (rigSection c t ε)).obj M.L ≅ SheafOfModules.unit T.ringCatSheaf)
    (α' : (Scheme.Modules.pullback (rigSection c t ε)).obj M'.L ≅ SheafOfModules.unit T.ringCatSheaf)
    (φ ψ : M.L ≅ M'.L)
    (hφ : (Scheme.Modules.pullback (rigSection c t ε)).mapIso φ ≪≫ α' = α)
    (hψ : (Scheme.Modules.pullback (rigSection c t ε)).mapIso ψ ≪≫ α' = α) :
    φ = ψ := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_RelPicard_RigidifiedLineBundle_iso_eq_of_map_pullback_rigSection_comp_eq.solution
end
