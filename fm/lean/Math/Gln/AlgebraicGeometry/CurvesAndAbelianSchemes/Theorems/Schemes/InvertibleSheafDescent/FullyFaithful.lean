import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModels.MappingProperty
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.Functor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModuleDescent.OpenCoverFullyFaithful
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_toDescentData_map_bijective_unit_of_flat_of_surjective

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_toDescentData_map_bijective_unit_of_flat_of_surjective.AlgebraicGeometry Opposite Bicategory CategoryTheory.Bicategory TopologicalSpace"

noncomputable section

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.Modules.hom_ext Scheme.fpqcTopology Scheme.Modules.pseudofunctor Scheme.Hom.singleton_mem_fpqcPrecoverage Surjective AffineSpace.toSpecMvPolyIntEquiv Scheme.Modules.pushforward Scheme.Modules.pushforwardComp Scheme.Modules.pullback Scheme.Hom Scheme.Γ Scheme.Modules.Hom.comp_app Scheme.Modules.Hom Scheme.Modules.pushforward_map_app QuasiCompact Spec Scheme Scheme.Modules.Hom.app AffineSpace.toSpecMvPolyIntEquiv_comp AffineSpace Flat Scheme.Modules.pullbackCongr Scheme.Modules.pullbackPushforwardAdjunction Scheme.Modules Scheme.Modules.conjugateEquiv_pullbackComp_inv Scheme.Modules.pullbackComp"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "Modules.hom_ext fpqcTopology forget Modules.pseudofunctor Hom.singleton_mem_fpqcPrecoverage ringCatSheaf Modules.pushforward Modules.pushforwardComp Modules.pullback Hom mk Γ Modules.Hom.comp_app Hom.app Modules.Hom Modules.pushforward_map_app Modules.Hom.app Hom.comp_app Modules.pullbackCongr Modules.pullbackPushforwardAdjunction Modules Opens Modules.conjugateEquiv_pullbackComp_inv Modules.pullbackComp"
namespace Modules
p2m_export "AlgebraicGeometry.Scheme.Modules" "hom_ext pseudofunctor pushforward pushforwardComp pullback presheaf Hom.comp_app Hom pushforward_map_app Hom.app pullbackCongr pullbackPushforwardAdjunction conjugateEquiv_pullbackComp_inv pullbackComp"
namespace HomDescO
p2m_open "AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme AlgebraicGeometry"

abbrev MOD : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat :=
  (AlgebraicGeometry.Scheme.Modules.pseudofunctor.{u}).comp Bicategory.Adj.forget₁

variable {X Y Z : Scheme.{u}}

scoped instance opensMapFinal (f : X ⟶ Y) : (Opens.map f.base).Final :=
  CategoryTheory.final_of_representablyFlat _

example (f : X ⟶ Y) : IsIso (SheafOfModules.pullbackObjUnitToUnit.{u} f.toRingCatSheafHom) := inferInstance

abbrev OO (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

abbrev uu (f : X ⟶ Y) : OO Y ⟶ (Scheme.Modules.pushforward f).obj (OO X) :=
  SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom

def ee (f : X ⟶ Y) : (Scheme.Modules.pullback f).obj (OO Y) ≅ OO X :=
  haveI h : IsIso (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom) := inferInstance
  @asIso _ _ _ _ _ h

lemma homEquiv_pullbackUnitIso_hom₂ (f : X ⟶ Y) :
    (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ (ee f).hom = uu f := by
  simp only [ee, asIso_hom]
  exact SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit f.toRingCatSheafHom

lemma homEquiv_conjugate {C D : Type*} [Category C] [Category D] {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (α : L₂ ⟶ L₁) {c : C} {d : D} (f : L₁.obj c ⟶ d) :
    adj₂.homEquiv c d (α.app c ≫ f) = adj₁.homEquiv c d f ≫ (conjugateEquiv adj₁ adj₂ α).app d := by
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp]
  have h1 := unit_conjugateEquiv adj₁ adj₂ α c
  have h2 := (conjugateEquiv adj₁ adj₂ α).naturality f
  erw [← reassoc_of% h1, ← h2]
  try simp only [Category.assoc]
  try rfl

lemma conjugateEquiv_pullbackComp_hom (f : X ⟶ Y) (g : Y ⟶ Z) :
    conjugateEquiv (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g))
      ((Scheme.Modules.pullbackPushforwardAdjunction g).comp (Scheme.Modules.pullbackPushforwardAdjunction f))
      (Scheme.Modules.pullbackComp f g).hom = (Scheme.Modules.pushforwardComp f g).inv := by
  have h := conjugateEquiv_comm (adj₁ := Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g))
    (adj₂ := (Scheme.Modules.pullbackPushforwardAdjunction g).comp
      (Scheme.Modules.pullbackPushforwardAdjunction f))
    (α := (Scheme.Modules.pullbackComp f g).hom) (β := (Scheme.Modules.pullbackComp f g).inv)
    (Scheme.Modules.pullbackComp f g).inv_hom_id
  rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv] at h
  exact (Iso.comp_hom_eq_id _).mp h

lemma structureSheafPushforwardHom_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    uu (f ≫ g) ≫ (Scheme.Modules.pushforwardComp f g).inv.app (OO X) =
      uu g ≫ (Scheme.Modules.pushforward g).map (uu f) := by
  apply Scheme.Modules.hom_ext
  intro U
  ext x
  simp only [Scheme.Modules.Hom.comp_app]
  rfl

lemma pullbackComp_hom_app_pullbackUnitIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    (Scheme.Modules.pullbackComp f g).hom.app (OO Z) ≫ (ee (f ≫ g)).hom =
      (Scheme.Modules.pullback f).map (ee g).hom ≫ (ee f).hom := by
  have step1 : (((Scheme.Modules.pullbackPushforwardAdjunction g).comp
      (Scheme.Modules.pullbackPushforwardAdjunction f)).homEquiv _ _)
        ((Scheme.Modules.pullback f).map (ee g).hom ≫ (ee f).hom) =
      uu g ≫ (Scheme.Modules.pushforward g).map (uu f) := by
    rw [Adjunction.comp_homEquiv]
    show ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _)
      (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _)
        ((Scheme.Modules.pullback f).map (ee g).hom ≫ (ee f).hom)) = _
    rw [Adjunction.homEquiv_naturality_left, homEquiv_pullbackUnitIso_hom₂, Adjunction.homEquiv_naturality_right,
      homEquiv_pullbackUnitIso_hom₂]
  have step2 : (((Scheme.Modules.pullbackPushforwardAdjunction g).comp
      (Scheme.Modules.pullbackPushforwardAdjunction f)).homEquiv _ _)
        ((Scheme.Modules.pullbackComp f g).hom.app (OO Z) ≫ (ee (f ≫ g)).hom) =
      uu (f ≫ g) ≫ (Scheme.Modules.pushforwardComp f g).inv.app (OO X) := by
    rw [homEquiv_conjugate (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)) _
      (Scheme.Modules.pullbackComp f g).hom, conjugateEquiv_pullbackComp_hom, homEquiv_pullbackUnitIso_hom₂]
  exact (((Scheme.Modules.pullbackPushforwardAdjunction g).comp
    (Scheme.Modules.pullbackPushforwardAdjunction f)).homEquiv _ _).injective
    (step2.trans ((structureSheafPushforwardHom_comp f g).trans step1.symm))

def evalOne (X : Scheme.{u}) (ψ : OO X ⟶ OO X) : Γ(X, ⊤) :=
  ((OO X).unitHomEquiv ψ).val (op ⊤)

lemma evalOne_eq_app (X : Scheme.{u}) (ψ : OO X ⟶ OO X) :
    evalOne X ψ = (ψ.app ⊤ : Γ(X, ⊤) → Γ(X, ⊤)) (1 : Γ(X, ⊤)) := rfl

lemma sections_evalTop_bijective (M : X.Modules) :
    Function.Bijective (fun s : SheafOfModules.sections M => s.val (op ⊤)) := by
  constructor
  · intro s t h
    apply Subtype.ext
    funext U
    have hs := s.property ((homOfLE (le_top : U.unop ≤ ⊤)).op : op ⊤ ⟶ U)
    have ht := t.property ((homOfLE (le_top : U.unop ≤ ⊤)).op : op ⊤ ⟶ U)
    rw [← hs, ← ht]
    exact congr_arg _ h
  · intro a
    refine ⟨⟨fun U => M.val.presheaf.map ((homOfLE (le_top : U.unop ≤ ⊤)).op : op ⊤ ⟶ U) a, ?_⟩, ?_⟩
    · intro U V i
      change M.val.presheaf.map i (M.val.presheaf.map _ a) = M.val.presheaf.map _ a
      rw [← CategoryTheory.comp_apply, ← Functor.map_comp]
      rfl
    · change M.val.presheaf.map _ a = a
      have : ((homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op : op ⊤ ⟶ op ⊤) = 𝟙 _ := Subsingleton.elim _ _
      rw [this, CategoryTheory.Functor.map_id]
      rfl

lemma evalOne_bijective (X : Scheme.{u}) : Function.Bijective (evalOne X) :=
  (sections_evalTop_bijective (OO X)).comp (OO X).unitHomEquiv.bijective

lemma structureSheafPushforwardHom_app_apply (g : X ⟶ Y) (U : Y.Opens) (x : Γ(Y, U)) :
    (Scheme.Modules.Hom.app (uu g) U : Γ(Y, U) → Γ(X, g ⁻¹ᵁ U)) x = g.app U x := rfl

lemma evalOne_conj_pullback (g : X ⟶ Y) (ψ : OO Y ⟶ OO Y) :
    evalOne X ((ee g).inv ≫ (Scheme.Modules.pullback g).map ψ ≫ (ee g).hom) = g.appTop (evalOne Y ψ) := by
  set χ := (ee g).inv ≫ (Scheme.Modules.pullback g).map ψ ≫ (ee g).hom with hχdef
  have hχ : (ee g).hom ≫ χ = (Scheme.Modules.pullback g).map ψ ≫ (ee g).hom := by simp [hχdef]
  have H : uu g ≫ (Scheme.Modules.pushforward g).map χ = ψ ≫ uu g := by
    have := congr_arg ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _) hχ
    rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_left, homEquiv_pullbackUnitIso_hom₂] at this
    exact this
  have H1 := congr_arg (fun κ => (Scheme.Modules.Hom.app κ ⊤ : Γ(Y, ⊤) → Γ(X, g ⁻¹ᵁ ⊤)) (1 : Γ(Y, ⊤))) H
  simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app,
    CategoryTheory.comp_apply] at H1
  rw [evalOne_eq_app, evalOne_eq_app]

  erw [structureSheafPushforwardHom_app_apply, structureSheafPushforwardHom_app_apply, map_one] at H1
  exact H1

lemma evalOne_conj_pullHom (p₂ : Y ⟶ Z) (g : X ⟶ Y) (p₁ : X ⟶ Z) (w : g ≫ p₂ = p₁)
    (φ : (Scheme.Modules.pullback p₂).obj (OO Z) ⟶ (Scheme.Modules.pullback p₂).obj (OO Z)) :
    evalOne X ((ee p₁).inv ≫
      (((Scheme.Modules.pullbackCongr w.symm).hom.app _ ≫ (Scheme.Modules.pullbackComp g p₂).inv.app _) ≫
        (Scheme.Modules.pullback g).map φ ≫
        ((Scheme.Modules.pullbackComp g p₂).hom.app _ ≫ (Scheme.Modules.pullbackCongr w).hom.app _)) ≫
      (ee p₁).hom) = g.appTop (evalOne Y ((ee p₂).inv ≫ φ ≫ (ee p₂).hom)) := by
  subst w
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.id_comp,
    Category.comp_id]
  rw [← evalOne_conj_pullback g]
  have E1 := pullbackComp_hom_app_pullbackUnitIso g p₂
  have E1' : (ee (g ≫ p₂)).hom = (Scheme.Modules.pullbackComp g p₂).inv.app _ ≫
      ((Scheme.Modules.pullback g).map (ee p₂).hom ≫ (ee g).hom) := by
    rw [← cancel_epi ((Scheme.Modules.pullbackComp g p₂).hom.app (OO Z))]
    erw [Iso.hom_inv_id_app_assoc]
    exact E1
  have E1'' : (ee (g ≫ p₂)).inv = ((ee g).inv ≫ (Scheme.Modules.pullback g).map (ee p₂).inv) ≫
      (Scheme.Modules.pullbackComp g p₂).hom.app _ := by
    rw [← cancel_mono (ee (g ≫ p₂)).hom, Iso.inv_hom_id, E1']
    simp only [Category.assoc]
    erw [Iso.hom_inv_id_app_assoc]
    erw [Iso.map_inv_hom_id_assoc]
    exact (ee g).inv_hom_id.symm
  rw [E1', E1'']
  simp only [Category.assoc, Functor.map_comp]
  erw [Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app_assoc]
  try rfl

theorem modMapComp'_eq {a b d : LocallyDiscrete Scheme.{u}ᵒᵖ} (s : a ⟶ b) (t : b ⟶ d) (M : MOD.obj a) :
    (MOD.mapComp' s t (s ≫ t) rfl).hom.toNatTrans.app M = (MOD.mapComp s t).hom.toNatTrans.app M := by
  rw [Pseudofunctor.mapComp'_eq_mapComp]

theorem modMapComp'_eq_inv {a b d : LocallyDiscrete Scheme.{u}ᵒᵖ} (s : a ⟶ b) (t : b ⟶ d) (M : MOD.obj a) :
    (MOD.mapComp' s t (s ≫ t) rfl).inv.toNatTrans.app M = (MOD.mapComp s t).inv.toNatTrans.app M := by
  rw [Pseudofunctor.mapComp'_eq_mapComp]

theorem modMapComp'_hom_app (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (h : f ≫ g = fg) (L : Z.Modules) :
    (MOD.mapComp' g.op.toLoc f.op.toLoc fg.op.toLoc (by rw [← h]; rfl)).hom.toNatTrans.app L =
    (Scheme.Modules.pullbackCongr h.symm).hom.app L ≫ (Scheme.Modules.pullbackComp f g).inv.app L := by
  subst h
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.id_comp]
  exact modMapComp'_eq g.op.toLoc f.op.toLoc L

theorem modMapComp'_inv_app (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (h : f ≫ g = fg) (L : Z.Modules) :
    (MOD.mapComp' g.op.toLoc f.op.toLoc fg.op.toLoc (by rw [← h]; rfl)).inv.toNatTrans.app L =
    (Scheme.Modules.pullbackComp f g).hom.app L ≫ (Scheme.Modules.pullbackCongr h).hom.app L := by
  subst h
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.comp_id]
  exact modMapComp'_eq_inv g.op.toLoc f.op.toLoc L

abbrev ΓType : Scheme.{u}ᵒᵖ ⥤ Type u := Scheme.Γ ⋙ CategoryTheory.forget CommRingCat

def yonedaA1IsoΓType :
    yoneda.obj (Spec (CommRingCat.of (MvPolynomial PUnit.{u + 1} (ULift.{u} ℤ)))) ≅ ΓType.{u} :=
  NatIso.ofComponents
    (fun X => Equiv.toIso (((AffineSpace.toSpecMvPolyIntEquiv PUnit.{u + 1}).trans
      (Equiv.funUnique PUnit.{u + 1} _))))
    (by
      intro X X' f
      ext g
      exact AffineSpace.toSpecMvPolyIntEquiv_comp PUnit.{u + 1} f.unop g default)

lemma ΓType_isSheaf : Presieve.IsSheaf Scheme.fpqcTopology ΓType.{u} :=
  Presieve.isSheaf_iso Scheme.fpqcTopology yonedaA1IsoΓType
    (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)

abbrev ΓOver (Y : Scheme.{u}) : (Over Y)ᵒᵖ ⥤ Type u := (Over.forget Y).op ⋙ ΓType

lemma ΓOver_isSheaf (Y : Scheme.{u}) : Presieve.IsSheaf (Scheme.fpqcTopology.over Y) (ΓOver Y) :=
  (Over.forget Y).op_comp_isSheaf_of_types (Scheme.fpqcTopology.over Y) Scheme.fpqcTopology
    ⟨ΓType, (isSheaf_iff_isSheaf_of_type _ _).2 ΓType_isSheaf⟩

lemma ΓOver_isSheafFor {Y Y' : Scheme.{u}} (q : Y' ⟶ Y) [QuasiCompact q] [Flat q] [Surjective q] :
    Presieve.IsSheafFor (ΓOver Y) (Presieve.ofArrows (X := Over.mk (𝟙 Y)) (fun _ : Unit => Over.mk q)
      (fun _ : Unit => Over.homMk q)) := by
  refine (ΓOver_isSheaf Y).isSheafFor _ ?_
  rw [GrothendieckTopology.mem_over_iff]
  refine Scheme.fpqcTopology.superset_covering ?_
    (Precoverage.generate_mem_toGrothendieck (Scheme.Hom.singleton_mem_fpqcPrecoverage q))
  rw [Sieve.generate_le_iff]
  rintro Z g ⟨⟩
  rw [Sieve.overEquiv_iff]
  exact ⟨Over.mk q, Over.homMk (𝟙 _) (by simp), Over.homMk q, ⟨()⟩, by ext; simp⟩

def theta {Y : Scheme.{u}} (T : Over Y)
    (φ : (Scheme.Modules.pullback T.hom).obj (OO Y) ⟶ (Scheme.Modules.pullback T.hom).obj (OO Y)) :
    Γ(T.left, ⊤) :=
  evalOne T.left ((ee T.hom).inv ≫ φ ≫ (ee T.hom).hom)

lemma theta_bijective {Y : Scheme.{u}} (T : Over Y) : Function.Bijective (theta T) :=
  (evalOne_bijective T.left).comp (Iso.homCongr (ee T.hom) (ee T.hom)).bijective

lemma evalOne_conj_pullHom' {Y₀ X₁ X₂ : Scheme.{u}} (p₂ : X₂ ⟶ Y₀) (g : X₁ ⟶ X₂) (p₁ : X₁ ⟶ Y₀)
    (w : g ≫ p₂ = p₁)
    (φ : (Scheme.Modules.pullback p₂).obj (OO Y₀) ⟶ (Scheme.Modules.pullback p₂).obj (OO Y₀)) :
    evalOne X₁ ((ee p₁).inv ≫
      (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := MOD) (M₁ := OO Y₀) (M₂ := OO Y₀)
        (f₁ := p₂) (f₂ := p₂) φ g p₁ p₁ w w) ≫ (ee p₁).hom) =
      g.appTop (evalOne X₂ ((ee p₂).inv ≫ φ ≫ (ee p₂).hom)) := by
  rw [← evalOne_conj_pullHom p₂ g p₁ w φ]
  dsimp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom]
  rw [modMapComp'_hom_app g p₂ p₁ w, modMapComp'_inv_app g p₂ p₁ w]
  rfl

def thetaIso (Y : Scheme.{u}) : MOD.presheafHom (OO Y) (OO Y) ≅ ΓOver Y :=
  NatIso.ofComponents
    (fun T => Equiv.toIso (Equiv.ofBijective (theta T.unop) (theta_bijective T.unop)))
    (by
      intro T₂ T₁ f
      ext φ
      exact evalOne_conj_pullHom' T₂.unop.hom f.unop.left T₁.unop.hom (Over.w f.unop) φ)

end AlgebraicGeometry.Scheme.Modules.HomDescO
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_toDescentData_map_bijective_unit_of_flat_of_surjective.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_toDescentData_map_bijective_unit_of_flat_of_surjective.AlgebraicGeometry.Scheme FermatProofs.S_AlgebraicGeometry_Scheme_Modules_toDescentData_map_bijective_unit_of_flat_of_surjective.AlgebraicGeometry.Scheme.Modules FermatProofs.S_AlgebraicGeometry_Scheme_Modules_toDescentData_map_bijective_unit_of_flat_of_surjective.AlgebraicGeometry.Scheme.Modules.HomDescO"
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_toDescentData_map_bijective_unit_of_flat_of_surjective.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_toDescentData_map_bijective_unit_of_flat_of_surjective.AlgebraicGeometry.Scheme FermatProofs.S_AlgebraicGeometry_Scheme_Modules_toDescentData_map_bijective_unit_of_flat_of_surjective.AlgebraicGeometry.Scheme.Modules"
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_toDescentData_map_bijective_unit_of_flat_of_surjective.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_toDescentData_map_bijective_unit_of_flat_of_surjective.AlgebraicGeometry.Scheme"
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_toDescentData_map_bijective_unit_of_flat_of_surjective.AlgebraicGeometry"

open AlgebraicGeometry.Scheme.Modules.HomDescO in

theorem solution
    {Y Y' : Scheme.{u}} (q : Y' ⟶ Y) [QuasiCompact q] [Flat q] [Surjective q] :
    Function.Bijective
      ((((Scheme.Modules.pseudofunctor.{u}).comp Bicategory.Adj.forget₁).toDescentData
        (fun _ : Unit => q)).map :
          (SheafOfModules.unit Y.ringCatSheaf ⟶ SheafOfModules.unit Y.ringCatSheaf) → _) := by
  rw [Pseudofunctor.bijective_toDescentData_map_iff]
  exact Presieve.isSheafFor_iso (thetaIso Y).symm (ΓOver_isSheafFor q)
end
end S_AlgebraicGeometry_Scheme_Modules_toDescentData_map_bijective_unit_of_flat_of_surjective
end FermatProofs
end
section

universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.toDescentData_map_bijective_unit_of_flat_of_surjective
    {Y Y' : Scheme.{u}} (q : Y' ⟶ Y) [QuasiCompact q] [Flat q] [Surjective q] :
    Function.Bijective
      ((((Scheme.Modules.pseudofunctor.{u}).comp Bicategory.Adj.forget₁).toDescentData
        (fun _ : Unit => q)).map :
          (SheafOfModules.unit Y.ringCatSheaf ⟶ SheafOfModules.unit Y.ringCatSheaf) → _) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_toDescentData_map_bijective_unit_of_flat_of_surjective.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_toDescentData_map_bijective_of_isAffineHom_of_flat_of_surjective

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_toDescentData_map_bijective_of_isAffineHom_of_flat_of_surjective.AlgebraicGeometry Opposite Bicategory CategoryTheory.Bicategory"

noncomputable section

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.Modules.pseudofunctor Surjective morphismRestrict_ι Scheme.Modules.pullback QuasiCompact Scheme Flat Scheme.Modules.pullbackCongr Scheme.Modules IsAffineHom Scheme.Modules.pullbackComp Scheme.Modules.IsInvertible Scheme.Modules.pullbackUnitIso Scheme.Modules.toDescentData_map_bijective_of_openCover Scheme.Modules.toDescentData_map_bijective_unit_of_flat_of_surjective"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "Modules.pseudofunctor ringCatSheaf Modules.pullback Hom mk Modules.pullbackCongr Modules Opens homOfLE_ι restrict Modules.pullbackComp Modules.IsInvertible Modules.pullbackUnitIso Modules.toDescentData_map_bijective_of_openCover Modules.toDescentData_map_bijective_unit_of_flat_of_surjective"
namespace Modules
p2m_export "AlgebraicGeometry.Scheme.Modules" "pseudofunctor pushforward pullback presheaf Hom pullbackCongr restrict pullbackComp IsInvertible pullbackUnitIso toDescentData_map_bijective_of_openCover toDescentData_map_bijective_unit_of_flat_of_surjective"
namespace HomDescentFullyFaithful
p2m_open "AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme AlgebraicGeometry"

abbrev MOD : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat :=
  (AlgebraicGeometry.Scheme.Modules.pseudofunctor.{u}).comp Bicategory.Adj.forget₁

theorem isSeparatedFor_of_le {C : Type*} [Category C] {P : Cᵒᵖ ⥤ Type*} {X : C}
    {R R' : Presieve X} (h : R ≤ R') (hR : Presieve.IsSeparatedFor P R) :
    Presieve.IsSeparatedFor P R' := by
  intro x t₁ t₂ ht₁ ht₂
  exact hR (x.restrict h) t₁ t₂ (Presieve.isAmalgamation_restrict h x t₁ ht₁)
    (Presieve.isAmalgamation_restrict h x t₂ ht₂)

theorem bijective_map_iff_of_iso {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {M M' N N' : C} (eM : M ≅ M') (eN : N ≅ N') :
    Function.Bijective (F.map : (M ⟶ N) → _) ↔ Function.Bijective (F.map : (M' ⟶ N') → _) := by
  have hcomp : (F.map : (M' ⟶ N') → _) ∘ (Iso.homCongr eM eN) =
      (Iso.homCongr (F.mapIso eM) (F.mapIso eN)) ∘ (F.map : (M ⟶ N) → _) := by
    funext f
    simp [Iso.homCongr_apply, Functor.map_comp]
  constructor
  · intro h
    have h1 : Function.Bijective ((Iso.homCongr (F.mapIso eM) (F.mapIso eN)) ∘ (F.map : (M ⟶ N) → _)) :=
      (Function.Bijective.of_comp_iff' (Iso.homCongr (F.mapIso eM) (F.mapIso eN)).bijective _).mpr h
    rw [← hcomp] at h1
    exact (Function.Bijective.of_comp_iff _ (Iso.homCongr eM eN).bijective).mp h1
  · intro h
    have h1 : Function.Bijective ((F.map : (M' ⟶ N') → _) ∘ (Iso.homCongr eM eN)) :=
      (Function.Bijective.of_comp_iff _ (Iso.homCongr eM eN).bijective).mpr h
    rw [hcomp] at h1
    exact (Function.Bijective.of_comp_iff' (Iso.homCongr (F.mapIso eM) (F.mapIso eN)).bijective _).mp h1

def trivOfFac {X T U : Scheme.{u}} {L : X.Modules} (g : U ⟶ X) (t : T ⟶ X) (a : T ⟶ U) (h : a ≫ g = t)
    (e : (Scheme.Modules.pullback g).obj L ≅ SheafOfModules.unit U.ringCatSheaf) :
    (Scheme.Modules.pullback t).obj L ≅ SheafOfModules.unit T.ringCatSheaf :=
  (Scheme.Modules.pullbackCongr h.symm).app L ≪≫
    ((Scheme.Modules.pullbackComp a g).app L).symm ≪≫
    (Scheme.Modules.pullback a).mapIso e ≪≫
    Scheme.Modules.pullbackUnitIso a

variable {Y Y' : Scheme.{u}} (q : Y' ⟶ Y) (L₁ L₂ : Y.Modules)

theorem pullback_sieve_eq (Z : Over Y) (f : Z ⟶ Over.mk (𝟙 Y)) :
    Sieve.pullback (Over.isoMk (Iso.refl Z.left) (by simp) :
        (Over.map Z.hom).obj (Over.mk (𝟙 Z.left)) ≅ Z).inv
      (Sieve.functorPushforward (Over.map Z.hom)
        (Sieve.generate (Presieve.ofArrows (fun _ : Unit => Over.mk (pullback.snd q Z.hom))
          (fun _ : Unit => Over.homMk (pullback.snd q Z.hom))))) =
    Sieve.pullback f (Sieve.generate (Presieve.ofArrows (fun _ : Unit => Over.mk q)
          (fun _ : Unit => Over.homMk q))) := by
  have hf : f.left = Z.hom := by simpa using Over.w f
  ext W k
  have hkw : k.left ≫ Z.hom = W.hom := Over.w k
  constructor
  · rintro ⟨Z'', g, h, ⟨Y₃, m, f', ⟨i⟩, rfl⟩, fac⟩

    have hm : m.left ≫ pullback.snd q Z.hom = Z''.hom := Over.w m
    have hh : h.left ≫ (Z''.hom ≫ Z.hom) = W.hom := Over.w h
    have hk : k.left = h.left ≫ m.left ≫ pullback.snd q Z.hom := by
      have := congr_arg CommaMorphism.left fac
      simpa using this
    have key : (h.left ≫ m.left ≫ pullback.fst q Z.hom) ≫ q = k.left ≫ Z.hom := by
      rw [hk]
      simp only [Category.assoc]
      erw [pullback.condition]
      try rfl
    refine ⟨Over.mk q, Over.homMk (h.left ≫ m.left ≫ pullback.fst q Z.hom) (key.trans hkw), Over.homMk q,
      ⟨()⟩, ?_⟩
    ext
    simp only [Over.comp_left, Over.homMk_left]
    erw [key, hf]
    try rfl
  · rintro ⟨Y₃, b, f', ⟨i⟩, fac⟩

    have hb : b.left ≫ q = k.left ≫ Z.hom := by
      have := congr_arg CommaMorphism.left fac
      simpa [hf] using this
    have hl : pullback.lift b.left k.left hb ≫ pullback.snd q Z.hom = k.left := pullback.lift_snd _ _ _
    refine ⟨Over.mk (pullback.snd q Z.hom), Over.homMk (pullback.snd q Z.hom),
      Over.homMk (pullback.lift b.left k.left hb) ?_, ?_, ?_⟩
    · change pullback.lift b.left k.left hb ≫ (pullback.snd q Z.hom ≫ Z.hom) = W.hom
      rw [← Category.assoc]
      erw [hl]
      exact hkw
    · exact ⟨Over.mk (pullback.snd q Z.hom), 𝟙 _, Over.homMk (pullback.snd q Z.hom), ⟨()⟩,
        Category.id_comp _⟩
    · ext
      change k.left ≫ 𝟙 _ = pullback.lift b.left k.left hb ≫ pullback.snd q Z.hom
      erw [hl]
      simp

theorem isSheafFor_pullback_of_trivial [QuasiCompact q] [Flat q] [Surjective q]
    (Z : Over Y) (f : Z ⟶ Over.mk (𝟙 Y))
    (e₁ : (Scheme.Modules.pullback Z.hom).obj L₁ ≅ SheafOfModules.unit Z.left.ringCatSheaf)
    (e₂ : (Scheme.Modules.pullback Z.hom).obj L₂ ≅ SheafOfModules.unit Z.left.ringCatSheaf) :
    Presieve.IsSheafFor (MOD.presheafHom L₁ L₂)
      (Sieve.pullback f (Sieve.generate (Presieve.ofArrows (fun _ : Unit => Over.mk q)
          (fun _ : Unit => Over.homMk q)))).arrows := by
  have hB := AlgebraicGeometry.Scheme.Modules.toDescentData_map_bijective_unit_of_flat_of_surjective
    (pullback.snd q Z.hom)
  have hB' : Function.Bijective ((MOD.toDescentData (fun _ : Unit => pullback.snd q Z.hom)).map :
      ((Scheme.Modules.pullback Z.hom).obj L₁ ⟶ (Scheme.Modules.pullback Z.hom).obj L₂) → _) :=
    (bijective_map_iff_of_iso (C := Z.left.Modules)
      (MOD.toDescentData (fun _ : Unit => pullback.snd q Z.hom)) e₁ e₂).mpr hB
  have hB'' := (Pseudofunctor.bijective_toDescentData_map_iff (F := MOD)
    (fun _ : Unit => pullback.snd q Z.hom)
    ((Scheme.Modules.pullback Z.hom).obj L₁) ((Scheme.Modules.pullback Z.hom).obj L₂)).mp hB'
  have h2 := Presieve.isSheafFor_iso (MOD.overMapCompPresheafHomIso L₁ L₂ Z.hom).symm hB''
  rw [Presieve.isSheafFor_iff_generate,
    Presieve.isSheafFor_over_map_op_comp_iff Z.hom (MOD.presheafHom L₁ L₂) _
      (e := (Over.isoMk (Iso.refl Z.left) (by simp) : (Over.map Z.hom).obj (Over.mk (𝟙 Z.left)) ≅ Z)),
    pullback_sieve_eq q Z f] at h2
  exact h2

theorem isSeparatedFor_pullback_cover {ι : Type u} (W : ι → Y.Opens) (hW : ∀ y : Y, ∃ i, y ∈ W i)
    (Z : Over Y) (f : Z ⟶ Over.mk (𝟙 Y)) :
    Presieve.IsSeparatedFor (MOD.presheafHom L₁ L₂)
      (Sieve.pullback f (Sieve.generate (Presieve.ofArrows (fun i => Over.mk (W i).ι)
          (fun i => Over.homMk (W i).ι)))).arrows := by
  have hcov : ∀ x : Z.left, ∃ i, x ∈ Set.range ((Z.hom ⁻¹ᵁ (W i)).ι).base := by
    intro x
    obtain ⟨i, hi⟩ := hW (Z.hom.base x)
    exact ⟨i, by simpa using hi⟩
  have hZ := AlgebraicGeometry.Scheme.Modules.toDescentData_map_bijective_of_openCover
    (fun i => (Z.hom ⁻¹ᵁ (W i)).ι) hcov
    ((Scheme.Modules.pullback Z.hom).obj L₁) ((Scheme.Modules.pullback Z.hom).obj L₂)
  have hZ' := (Pseudofunctor.bijective_toDescentData_map_iff (F := MOD)
    (fun i => (Z.hom ⁻¹ᵁ (W i)).ι)
    ((Scheme.Modules.pullback Z.hom).obj L₁) ((Scheme.Modules.pullback Z.hom).obj L₂)).mp hZ
  have h2 := Presieve.isSheafFor_iso (MOD.overMapCompPresheafHomIso L₁ L₂ Z.hom).symm hZ'
  rw [Presieve.isSheafFor_iff_generate,
    Presieve.isSheafFor_over_map_op_comp_iff Z.hom (MOD.presheafHom L₁ L₂) _
      (e := (Over.isoMk (Iso.refl Z.left) (by simp) : (Over.map Z.hom).obj (Over.mk (𝟙 Z.left)) ≅ Z))] at h2
  refine isSeparatedFor_of_le ?_ h2.isSeparatedFor
  have hf : f.left = Z.hom := by simpa using Over.w f
  rintro W' k ⟨Z'', g, h, ⟨Y₃, m, f', ⟨i⟩, rfl⟩, fac⟩
  have hm : m.left ≫ (Z.hom ⁻¹ᵁ (W i)).ι = Z''.hom := Over.w m
  have hh : h.left ≫ (Z''.hom ≫ Z.hom) = W'.hom := Over.w h
  have hk : k.left = h.left ≫ m.left ≫ (Z.hom ⁻¹ᵁ (W i)).ι := by
    have := congr_arg CommaMorphism.left fac
    simpa using this
  have hkw : k.left ≫ Z.hom = W'.hom := Over.w k
  have key : (h.left ≫ m.left ≫ (Z.hom ∣_ (W i))) ≫ (W i).ι = k.left ≫ Z.hom := by
    rw [hk]
    simp only [Category.assoc]
    erw [morphismRestrict_ι]
    try rfl
  refine ⟨Over.mk (W i).ι, Over.homMk (h.left ≫ m.left ≫ (Z.hom ∣_ (W i))) (key.trans hkw),
    Over.homMk (W i).ι, ⟨i⟩, ?_⟩
  ext
  simp only [Over.comp_left, Over.homMk_left]
  erw [key, hf]
  try rfl

end AlgebraicGeometry.Scheme.Modules.HomDescentFullyFaithful

open AlgebraicGeometry.Scheme.Modules.HomDescentFullyFaithful in

theorem solution
    {Y Y' : Scheme.{u}} (q : Y' ⟶ Y) [IsAffineHom q] [Flat q] [Surjective q]
    (L₁ L₂ : Y.Modules) (h₁ : Scheme.Modules.IsInvertible L₁) (h₂ : Scheme.Modules.IsInvertible L₂) :
    Function.Bijective
      ((((Scheme.Modules.pseudofunctor.{u}).comp Bicategory.Adj.forget₁).toDescentData
        (fun _ : Unit => q)).map : (L₁ ⟶ L₂) → _) := by
  choose U₁ hU₁ e₁ using h₁.exists_trivialization
  choose U₂ hU₂ e₂ using h₂.exists_trivialization
  let W : Y → Y.Opens := fun y => U₁ y ⊓ U₂ y
  have hW : ∀ y : Y, ∃ i, y ∈ W i := fun y => ⟨y, hU₁ y, hU₂ y⟩
  have eW₁ : ∀ y, Nonempty ((Scheme.Modules.pullback (W y).ι).obj L₁ ≅
      SheafOfModules.unit (W y : Scheme.{u}).ringCatSheaf) := fun y =>
    ⟨trivOfFac (U₁ y).ι (W y).ι (Y.homOfLE inf_le_left) (Y.homOfLE_ι _) (e₁ y).some⟩
  have eW₂ : ∀ y, Nonempty ((Scheme.Modules.pullback (W y).ι).obj L₂ ≅
      SheafOfModules.unit (W y : Scheme.{u}).ringCatSheaf) := fun y =>
    ⟨trivOfFac (U₂ y).ι (W y).ι (Y.homOfLE inf_le_right) (Y.homOfLE_ι _) (e₂ y).some⟩
  rw [Pseudofunctor.bijective_toDescentData_map_iff, Presieve.isSheafFor_iff_generate]
  refine Presieve.isSheafFor_trans _
    (Sieve.generate (Presieve.ofArrows (fun y => Over.mk (W y).ι)
      (fun y => Over.homMk (U := Over.mk (W y).ι) (V := Over.mk (𝟙 Y)) (W y).ι))) _
    ?_ ?_ ?_
  · have hcov : ∀ y : Y, ∃ i, y ∈ Set.range ((W i).ι).base := fun y =>
      ⟨y, by simpa using (show y ∈ W y from ⟨hU₁ y, hU₂ y⟩)⟩
    have hZ := AlgebraicGeometry.Scheme.Modules.toDescentData_map_bijective_of_openCover
      (fun y => (W y).ι) hcov L₁ L₂
    rw [Pseudofunctor.bijective_toDescentData_map_iff, Presieve.isSheafFor_iff_generate] at hZ
    exact hZ
  · intro Z f _
    exact isSeparatedFor_pullback_cover L₁ L₂ W hW Z f
  · rintro Z f ⟨Y₃, a, f', ⟨y⟩, rfl⟩
    have ha : a.left ≫ (W y).ι = Z.hom := Over.w a
    exact isSheafFor_pullback_of_trivial q L₁ L₂ Z _
      (trivOfFac (W y).ι Z.hom a.left ha (eW₁ y).some)
      (trivOfFac (W y).ι Z.hom a.left ha (eW₂ y).some)
end
end S_AlgebraicGeometry_Scheme_Modules_IsInvertible_toDescentData_map_bijective_of_isAffineHom_of_flat_of_surjective
end FermatProofs
end
section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.IsInvertible.toDescentData_map_bijective_of_isAffineHom_of_flat_of_surjective
    {Y Y' : Scheme.{u}} (q : Y' ⟶ Y) [IsAffineHom q] [Flat q] [Surjective q]
    (L₁ L₂ : Y.Modules) (h₁ : Scheme.Modules.IsInvertible L₁) (h₂ : Scheme.Modules.IsInvertible L₂) :
    Function.Bijective
      ((((Scheme.Modules.pseudofunctor.{u}).comp Bicategory.Adj.forget₁).toDescentData
        (fun _ : Unit => q)).map : (L₁ ⟶ L₂) → _) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_toDescentData_map_bijective_of_isAffineHom_of_flat_of_surjective.solution
end
