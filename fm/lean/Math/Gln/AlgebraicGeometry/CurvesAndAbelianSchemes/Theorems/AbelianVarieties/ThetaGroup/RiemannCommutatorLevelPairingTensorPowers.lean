import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.RiemannForm
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativePicardZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.Functor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ThetaGroups.ThetaGroup
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CerednikDrinfeld.FakeEllipticModuli
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheafOfModules.MonoidalLocalization
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisationType
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ThetaGroup.RiemannTensorHomomorphism
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ThetaGroup.RiemannIsomorphismInvariance
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisationRosati
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawKernel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModels.EndomorphismExtension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.PullbackMonoidalBasic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ThetaGroup.RiemannCommutatorLevelPairingLift
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ThetaGroup.RiemannCentralKernel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ThetaGroup.RiemannScalarElements
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannForm.MultiplicationPullbackTranslationInvariant
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannForm.TorsionTranslationMultiplication
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannForm.MultiplicationTranslationCommute
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.GroupTheory.Commutators.CentralCommutatorBilinear
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MultiplicationMap.JacobianDivisibilityOfAlgebraPoints
section
namespace FermatProofs.S_AlgebraicGeometry_RiemannForm_thetaGroup_exists_monoidHom_pullback_pt_eq_and_isScalarElt

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.RiemannForm

noncomputable section

namespace ThetaGroupPullbackHom
set_option backward.isDefEq.respectTransparency false

section Geom

variable {k : Type} [Field k] {A B : Scheme.{0}}
  {f : A ⟶ Spec (CommRingCat.of k)} {g : B ⟶ Spec (CommRingCat.of k)}
variable (L : RelativeGroupLaw k f) (LB : RelativeGroupLaw k g) (φ : A ⟶ B) (hφ : φ ≫ g = f)
  (hφhom : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of k)) (P Q : SchemeHomOver t f),
    CerednikDrinfeld.QM.mapPt φ hφ (L.mul t P Q) =
      LB.mul t (CerednikDrinfeld.QM.mapPt φ hφ P) (CerednikDrinfeld.QM.mapPt φ hφ Q))

include hφhom in
theorem translation_comp_eq_comp_translation (x : Pt f) :
    translation f L x ≫ φ = φ ≫ translation g LB (CerednikDrinfeld.QM.mapPt φ hφ x) := by
  have h1 : translation f L x ≫ φ =
      (CerednikDrinfeld.QM.mapPt φ hφ (L.mul f RelativeGroupLaw.idPoint (constPt f x))).1 := rfl
  have h2 : φ ≫ translation g LB (CerednikDrinfeld.QM.mapPt φ hφ x) =
      (schemeHomOverComp φ hφ (LB.mul g RelativeGroupLaw.idPoint (constPt g (CerednikDrinfeld.QM.mapPt φ hφ x)))).1 := rfl
  rw [h1, h2, hφhom, LB.mul_natural g f φ hφ]
  have e1 : CerednikDrinfeld.QM.mapPt φ hφ (RelativeGroupLaw.idPoint : SchemeHomOver f f) =
      schemeHomOverComp φ hφ (RelativeGroupLaw.idPoint : SchemeHomOver g g) :=
    Subtype.ext (by simp)
  have e2 : CerednikDrinfeld.QM.mapPt φ hφ (constPt f x) =
      schemeHomOverComp φ hφ (constPt g (CerednikDrinfeld.QM.mapPt φ hφ x)) := by
    apply Subtype.ext
    show (f ≫ x.1) ≫ φ = φ ≫ (g ≫ (x.1 ≫ φ))
    rw [← Category.assoc φ g, hφ, Category.assoc]
  rw [e1, e2]

end Geom

namespace ConstPullback

open Opposite

variable {X : Scheme.{0}}

def res (r : Γ(X, ⊤)) (U : (X.Opens)ᵒᵖ) : ↑(X.ringCatSheaf.obj.obj U) :=
  (X.ringCatSheaf.obj.map (homOfLE (le_top (a := U.unop))).op) (show ↑(X.ringCatSheaf.obj.obj (op ⊤)) from r)

theorem res_map (r : Γ(X, ⊤)) {U V : (X.Opens)ᵒᵖ} (i : U ⟶ V) :
    X.ringCatSheaf.obj.map i (res r U) = res r V := by
  change (X.ringCatSheaf.obj.map (homOfLE (le_top (a := U.unop))).op ≫ X.ringCatSheaf.obj.map i) _ = _
  rw [← Functor.map_comp]
  rfl

theorem res_comm (r : Γ(X, ⊤)) (U : (X.Opens)ᵒᵖ) (a : ↑(X.ringCatSheaf.obj.obj U)) :
    res r U * a = a * res r U := by
  change (res r U : Γ(X, U.unop)) * (a : Γ(X, U.unop)) = (a : Γ(X, U.unop)) * (res r U : Γ(X, U.unop))
  exact @mul_comm Γ(X, U.unop) _ _ _

def homothety (M : X.Modules) (r : Γ(X, ⊤)) : M ⟶ M :=
  ⟨{ app := fun U => ModuleCat.ofHom
        { toFun := fun s => (res r U) • s
          map_add' := fun a b => smul_add _ a b
          map_smul' := fun a s => by
            change res r U • (a • s) = a • (res r U • s)
            rw [smul_smul, smul_smul, res_comm] }
     naturality := fun {U V} i => by
        ext s
        change res r V • (M.val.map i s) = M.val.map i (res r U • s)
        rw [PresheafOfModules.map_smul, res_map] }⟩

def res' (r : Γ(X, ⊤)) (U : X.Opens) : Γ(X, U) := X.presheaf.map (homOfLE (le_top (a := U))).op r

theorem homothety_app (M : X.Modules) (r : Γ(X, ⊤)) (U : X.Opens) (s : Γ(M, U)) :
    (homothety M r).app U s = res' r U • s := rfl

theorem homothety_comm {M N : X.Modules} (φ : M ⟶ N) (r : Γ(X, ⊤)) :
    φ ≫ homothety N r = homothety M r ≫ φ := by
  refine Scheme.Modules.hom_ext _ _ fun U => ?_
  ext s
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app]
  change (homothety N r).app U (φ.app U s) = φ.app U ((homothety M r).app U s)
  rw [homothety_app, homothety_app, Scheme.Modules.Hom.app_smul]

variable {Y : Scheme.{0}} (g : X ⟶ Y)

theorem app_res' (r : Γ(Y, ⊤)) (U : Y.Opens) : g.app U (res' r U) = res' (g.appTop r) (g ⁻¹ᵁ U) := by
  change (Y.presheaf.map (homOfLE (le_top (a := U))).op ≫ g.app U) r = (g.appTop ≫ X.presheaf.map _) r
  rw [Scheme.Hom.naturality]
  rfl

theorem pushforward_map_homothety (N : X.Modules) (r : Γ(Y, ⊤)) :
    (Scheme.Modules.pushforward g).map (homothety N (g.appTop r)) =
      homothety ((Scheme.Modules.pushforward g).obj N) r := by
  refine Scheme.Modules.hom_ext _ _ fun U => ?_
  ext s
  rw [Scheme.Modules.pushforward_map_app]
  change res' (g.appTop r) (g ⁻¹ᵁ U) • (show Γ(N, g ⁻¹ᵁ U) from s) =
    (homothety ((Scheme.Modules.pushforward g).obj N) r).app U s
  rw [← app_res']
  rfl

theorem pullback_map_homothety (M : Y.Modules) (r : Γ(Y, ⊤)) :
    (Scheme.Modules.pullback g).map (homothety M r) =
      homothety ((Scheme.Modules.pullback g).obj M) (g.appTop r) := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction g
  apply (adj.homEquiv _ _).injective
  rw [adj.homEquiv_unit, adj.homEquiv_unit, pushforward_map_homothety]
  have h1 := adj.unit.naturality (homothety M r)
  dsimp at h1 ⊢
  rw [← h1]
  exact (homothety_comm (adj.unit.app M) r).symm

variable {k : Type} [Field k]

theorem isConstScalar_pullback {A B : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k)) (g : B ⟶ Spec (CommRingCat.of k))
    (φ : A ⟶ B) (hφ : φ ≫ g = f) {M : B.Modules} {σ : M ⟶ M} {c : k} (hσ : IsConstScalar g σ c) :
    IsConstScalar f ((Scheme.Modules.pullback φ).map σ) c := by
  set r : Γ(B, ⊤) := g.appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c) with hr
  have hσeq : σ = homothety M r := by
    refine Scheme.Modules.hom_ext _ _ fun U => ?_
    ext s
    exact hσ U s
  have hgr : φ.appTop r = f.appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c) := by
    change (g.appTop ≫ φ.appTop) ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c) = _
    rw [← Scheme.Hom.comp_appTop, hφ]
  rw [hσeq, pullback_map_homothety, hgr]
  intro U s
  exact homothety_app _ _ U s

end ConstPullback

section Core

variable {A B : Scheme.{0}} (φ : A ⟶ B) (M : B.Modules)

theorem fib_mapComp_inv_app {X Y Z : Scheme.{0}} (a : X ⟶ Y) (b : Y ⟶ Z) (N : Z.Modules) :
    (Scheme.Modules.fibration.mapComp b.op.toLoc a.op.toLoc).inv.toNatTrans.app N =
      (Scheme.Modules.pullbackComp a b).hom.app N := by
  simp [Scheme.Modules.fibration, Scheme.Modules.pseudofunctor, Pseudofunctor.comp, Bicategory.Adj.forget₁,
    LocallyDiscrete.mkPseudofunctor]
  rfl

theorem fib_mapId_inv_app {X : Scheme.{0}} (N : X.Modules) :
    (Scheme.Modules.fibration.mapId ⟨Opposite.op X⟩).inv.toNatTrans.app N = (Scheme.Modules.pullbackId X).inv.app N := by
  simp [Scheme.Modules.fibration, Scheme.Modules.pseudofunctor, Pseudofunctor.comp, Bicategory.Adj.forget₁,
    LocallyDiscrete.mkPseudofunctor]

def PhiT : modulePair (A := A) ((Scheme.Modules.pullback φ).obj M) ⟶ modulePair (A := B) M :=
  Pseudofunctor.CoGrothendieck.homMk φ (𝟙 ((Scheme.Modules.pullback φ).obj M))

@[scoped simp] theorem PhiT_base : (PhiT φ M).base = φ := rfl
@[scoped simp] theorem PhiT_fiber : (PhiT φ M).fiber = 𝟙 ((Scheme.Modules.pullback φ).obj M) := rfl

def pullbackFiberMap (b : A ⟶ A) (b' : B ⟶ B) (h : b ≫ φ = φ ≫ b') (ψ : M ⟶ (Scheme.Modules.pullback b').obj M) :
    (Scheme.Modules.pullback φ).obj M ⟶ (Scheme.Modules.pullback b).obj ((Scheme.Modules.pullback φ).obj M) :=
  (Scheme.Modules.pullback φ).map ψ ≫ (Scheme.Modules.pullbackComp φ b').hom.app M ≫
    (Scheme.Modules.pullbackCongr h).inv.app M ≫ (Scheme.Modules.pullbackComp b φ).inv.app M

def pl (b : A ⟶ A) (v : modulePair (A := B) M ⟶ modulePair (A := B) M) (h : b ≫ φ = φ ≫ v.base) :
    modulePair (A := A) ((Scheme.Modules.pullback φ).obj M) ⟶ modulePair (A := A) ((Scheme.Modules.pullback φ).obj M) :=
  Pseudofunctor.CoGrothendieck.homMk b (pullbackFiberMap φ M b v.base h v.fiber)

@[scoped simp] theorem pl_base_eq (b : A ⟶ A) (v : modulePair (A := B) M ⟶ modulePair (A := B) M) (h : b ≫ φ = φ ≫ v.base) :
    (pl φ M b v h).base = b := rfl

theorem comp_PhiT_fiber (u : modulePair (A := A) ((Scheme.Modules.pullback φ).obj M) ⟶
    modulePair (A := A) ((Scheme.Modules.pullback φ).obj M)) :
    (u ≫ PhiT φ M).fiber = u.fiber ≫ (Scheme.Modules.pullbackComp u.base φ).hom.app M := by
  simp only [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber, PhiT_base, PhiT_fiber, modulePair_fiber,
    Scheme.Modules.fibration_map_toFunctor, fib_mapComp_inv_app]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]

theorem PhiT_comp_fiber (v : modulePair (A := B) M ⟶ modulePair (A := B) M) :
    (PhiT φ M ≫ v).fiber = (Scheme.Modules.pullback φ).map v.fiber ≫ (Scheme.Modules.pullbackComp φ v.base).hom.app M := by
  simp only [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber, PhiT_base, PhiT_fiber, modulePair_fiber,
    Scheme.Modules.fibration_map_toFunctor, fib_mapComp_inv_app, Category.id_comp]

theorem uniq (u u' : modulePair (A := A) ((Scheme.Modules.pullback φ).obj M) ⟶
      modulePair (A := A) ((Scheme.Modules.pullback φ).obj M))
    (hb : u.base = u'.base) (h : u ≫ PhiT φ M = u' ≫ PhiT φ M) : u = u' := by
  obtain ⟨b, ψ⟩ := u
  obtain ⟨b', ψ'⟩ := u'
  change b = b' at hb
  subst hb
  have hc := Pseudofunctor.CoGrothendieck.Hom.congr h
  rw [comp_PhiT_fiber, comp_PhiT_fiber] at hc
  simp only [eqToHom_refl, Category.comp_id] at hc
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
  simp only [eqToHom_refl, Category.comp_id]
  exact (cancel_mono ((Scheme.Modules.pullbackComp b φ).hom.app M)).1 hc

set_option maxHeartbeats 6400000 in

theorem pl_sq (b : A ⟶ A) (v : modulePair (A := B) M ⟶ modulePair (A := B) M) (h : b ≫ φ = φ ≫ v.base) :
    pl φ M b v h ≫ PhiT φ M = PhiT φ M ≫ v := by
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (show b ≫ φ = φ ≫ v.base from h) ?_
  rw [comp_PhiT_fiber, PhiT_comp_fiber]
  simp only [pl, Pseudofunctor.CoGrothendieck.homMk_base, Pseudofunctor.CoGrothendieck.homMk_fiber, pullbackFiberMap,
    Category.assoc, Iso.inv_hom_id_app, Category.comp_id, Scheme.Modules.pullbackCongr, eqToIso.inv, eqToHom_app]

theorem pl_square_assoc (b : A ⟶ A) (v : modulePair (A := B) M ⟶ modulePair (A := B) M) (h : b ≫ φ = φ ≫ v.base)
    {Z : Pseudofunctor.CoGrothendieck Scheme.Modules.fibration} (w : modulePair (A := B) M ⟶ Z) :
    pl φ M b v h ≫ PhiT φ M ≫ w = PhiT φ M ≫ v ≫ w := by
  rw [← Category.assoc, pl_sq, Category.assoc]

end Core

section AutLevel

variable {A B : Scheme.{0}} (φ : A ⟶ B) (M : B.Modules)

def pullbackModulePairAut (e : A ≅ A) (a : Aut (modulePair (A := B) M)) (h : e.hom ≫ φ = φ ≫ a.hom.base)
    (h' : e.inv ≫ φ = φ ≫ a.inv.base) : Aut (modulePair (A := A) ((Scheme.Modules.pullback φ).obj M)) where
  hom := pl φ M e.hom a.hom h
  inv := pl φ M e.inv a.inv h'
  hom_inv_id := by
    apply uniq φ M
    · exact e.hom_inv_id
    · simp only [Category.assoc, pl_sq, pl_square_assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    apply uniq φ M
    · exact e.inv_hom_id
    · simp only [Category.assoc, pl_sq, pl_square_assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]

theorem pullbackModulePairAut_hom (e : A ≅ A) (a : Aut (modulePair (A := B) M)) (h : e.hom ≫ φ = φ ≫ a.hom.base)
    (h' : e.inv ≫ φ = φ ≫ a.inv.base) : (pullbackModulePairAut φ M e a h h').hom = pl φ M e.hom a.hom h := rfl

def rd {X : Scheme.{0}} (N : X.Modules) (u : modulePair (A := X) N ⟶ modulePair (A := X) N) (h : u.base = 𝟙 X) :
    N ⟶ N :=
  u.fiber ≫ (Scheme.Modules.pullbackCongr h).hom.app N ≫ (Scheme.Modules.pullbackId X).hom.app N

theorem rd_congr {X : Scheme.{0}} (N : X.Modules) {u v : modulePair (A := X) N ⟶ modulePair (A := X) N} (e : u = v)
    (h : u.base = 𝟙 X) (h' : v.base = 𝟙 X) : rd N u h = rd N v h' := by
  subst e
  rfl

theorem modulePair_identity_eq {X : Scheme.{0}} (N : X.Modules)
    (h : (𝟙 (modulePair (A := X) N) : modulePair (A := X) N ⟶ modulePair (A := X) N).base = 𝟙 X) :
    rd N (𝟙 _) h = 𝟙 N := by
  simp only [rd, Pseudofunctor.CoGrothendieck.categoryStruct_id_fiber, modulePair_fiber, modulePair_base, fib_mapId_inv_app,
    Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app]
  erw [Category.id_comp]
  exact (Scheme.Modules.pullbackId X).inv_hom_id_app N

theorem h0 : 𝟙 A ≫ φ = φ ≫ 𝟙 B := by simp

def Theta : (Scheme.Modules.pullback φ).obj M ⟶ (Scheme.Modules.pullback φ).obj M :=
  (Scheme.Modules.pullback φ).map ((Scheme.Modules.pullbackId B).inv.app M) ≫
    (Scheme.Modules.pullbackComp φ (𝟙 B)).hom.app M ≫ (Scheme.Modules.pullbackCongr (h0 φ)).inv.app M ≫
    (Scheme.Modules.pullbackComp (𝟙 A) φ).inv.app M ≫ (Scheme.Modules.pullbackId A).hom.app ((Scheme.Modules.pullback φ).obj M)

theorem rd_pl_eq (b : A ⟶ A) (v : modulePair (A := B) M ⟶ modulePair (A := B) M) (h : b ≫ φ = φ ≫ v.base)
    (hb : b = 𝟙 A) (hv : v.base = 𝟙 B) :
    rd ((Scheme.Modules.pullback φ).obj M) (pl φ M b v h) hb = (Scheme.Modules.pullback φ).map (rd M v hv) ≫ Theta φ M := by
  obtain ⟨bv, ψ⟩ := v
  change bv = 𝟙 B at hv
  subst hv
  subst hb
  have e1 : rd M ⟨𝟙 B, ψ⟩ rfl ≫ (Scheme.Modules.pullbackId B).inv.app M = ψ := by
    simp only [rd, Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.assoc,
      Iso.hom_inv_id_app]
    erw [Category.id_comp, Category.comp_id]
  rw [Theta, ← CategoryTheory.Functor.map_comp_assoc, e1]
  simp only [rd, pl, pullbackFiberMap, Pseudofunctor.CoGrothendieck.homMk_fiber, Category.assoc]
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app, eqToIso.inv, eqToIso.hom]
  erw [Category.id_comp]

end AutLevel

section Group

variable {k : Type} [Field k] {A B : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k)) (g : B ⟶ Spec (CommRingCat.of k))
  (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (LB : RelativeGroupLaw k g) (hcB : LB.IsCommutative)
  (φ : A ⟶ B) (hφ : φ ≫ g = f)
  (hφhom : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of k)) (P Q : SchemeHomOver t f),
    CerednikDrinfeld.QM.mapPt φ hφ (L.mul t P Q) = LB.mul t (CerednikDrinfeld.QM.mapPt φ hφ P) (CerednikDrinfeld.QM.mapPt φ hφ Q))
  (φpt : Multiplicative (L.AlgPoints hc k) →* Multiplicative (LB.AlgPoints hcB k))
  (hφpt : ∀ z : Multiplicative (L.AlgPoints hc k),
    RelativeGroupLaw.AlgPoints.toPoint (Multiplicative.toAdd (φpt z)) =
      CerednikDrinfeld.QM.mapPt φ hφ (RelativeGroupLaw.AlgPoints.toPoint (Multiplicative.toAdd z)))
  (M : B.Modules)

abbrev H : Subgroup (thetaGroup g LB hcB M × Multiplicative (L.AlgPoints hc k)) :=
  MonoidHom.eqLocus
    ((thetaGroup.pt g LB hcB M).comp (MonoidHom.fst (thetaGroup g LB hcB M) (Multiplicative (L.AlgPoints hc k))))
    (φpt.comp (MonoidHom.snd (thetaGroup g LB hcB M) (Multiplicative (L.AlgPoints hc k))))

include hφhom hφpt in

theorem base_intertwine (q : thetaGroup g LB hcB M) (x : Multiplicative (L.AlgPoints hc k))
    (hq : thetaGroup.pt g LB hcB M q = φpt x) :
    translation f L (RelativeGroupLaw.AlgPoints.toPoint (Multiplicative.toAdd x)) ≫ φ = φ ≫ q.1.1.hom.base := by
  rw [thetaGroup.base_eq g LB hcB M q, ← thetaGroup.pt_apply g LB hcB M q, hq, hφpt,
    translation_comp_eq_comp_translation L LB φ hφ hφhom]

include hφhom hφpt in
theorem base_intertwine_inv (q : thetaGroup g LB hcB M) (x : Multiplicative (L.AlgPoints hc k))
    (hq : thetaGroup.pt g LB hcB M q = φpt x) :
    translation f L (RelativeGroupLaw.AlgPoints.toPoint (-Multiplicative.toAdd x)) ≫ φ = φ ≫ q.1.1.inv.base := by
  have := base_intertwine f g L hc LB hcB φ hφ hφhom φpt hφpt M q⁻¹ x⁻¹ (by rw [map_inv, map_inv, hq])
  exact this

def psi (p : H f g L hc LB hcB φpt M) : thetaGroup f L hc ((Scheme.Modules.pullback φ).obj M) :=
  ⟨(pullbackModulePairAut φ M (translationIso f L hc (Multiplicative.toAdd p.1.2)) p.1.1.1.1
      (base_intertwine f g L hc LB hcB φ hφ hφhom φpt hφpt M p.1.1 p.1.2 p.2)
      (base_intertwine_inv f g L hc LB hcB φ hφ hφhom φpt hφpt M p.1.1 p.1.2 p.2),
    p.1.2), rfl⟩

theorem psi_hom (p : H f g L hc LB hcB φpt M) :
    (psi f g L hc LB hcB φ hφ hφhom φpt hφpt M p).1.1.hom =
      pl φ M (translation f L (RelativeGroupLaw.AlgPoints.toPoint (Multiplicative.toAdd p.1.2))) p.1.1.1.1.hom
        (base_intertwine f g L hc LB hcB φ hφ hφhom φpt hφpt M p.1.1 p.1.2 p.2) := rfl

theorem psi_mul (p q : H f g L hc LB hcB φpt M) :
    psi f g L hc LB hcB φ hφ hφhom φpt hφpt M (p * q) =
      psi f g L hc LB hcB φ hφ hφhom φpt hφpt M p * psi f g L hc LB hcB φ hφ hφhom φpt hφpt M q := by
  refine Subtype.ext (Prod.ext (Iso.ext ?_) rfl)
  change pl φ M _ (q.1.1.1.1.hom ≫ p.1.1.1.1.hom) _ = pl φ M _ q.1.1.1.1.hom _ ≫ pl φ M _ p.1.1.1.1.hom _
  apply uniq φ M
  · change translation f L (RelativeGroupLaw.AlgPoints.toPoint (Multiplicative.toAdd (p.1.2 * q.1.2))) =
      translation f L (RelativeGroupLaw.AlgPoints.toPoint (Multiplicative.toAdd q.1.2)) ≫
        translation f L (RelativeGroupLaw.AlgPoints.toPoint (Multiplicative.toAdd p.1.2))
    rw [toAdd_mul, add_comm, translation_toPoint_add f L hc]
  · simp only [Category.assoc, pl_sq, pl_square_assoc]

def psiHom : H f g L hc LB hcB φpt M →* thetaGroup f L hc ((Scheme.Modules.pullback φ).obj M) :=
  MonoidHom.mk' (psi f g L hc LB hcB φ hφ hφhom φpt hφpt M) (psi_mul f g L hc LB hcB φ hφ hφhom φpt hφpt M)

theorem pt_psi (p : H f g L hc LB hcB φpt M) :
    thetaGroup.pt f L hc ((Scheme.Modules.pullback φ).obj M) (psi f g L hc LB hcB φ hφ hφhom φpt hφpt M p) = p.1.2 := rfl

include f g L hc LB hcB hφ hφhom φpt hφpt in
theorem theta_eq_id : Theta φ M = 𝟙 _ := by
  have h1 : psi f g L hc LB hcB φ hφ hφhom φpt hφpt M 1 = 1 := map_one (psiHom f g L hc LB hcB φ hφ hφhom φpt hφpt M)
  have hB : translation f L (RelativeGroupLaw.AlgPoints.toPoint (Multiplicative.toAdd (1 : H f g L hc LB hcB φpt M).1.2)) = 𝟙 A := by
    rw [show (1 : H f g L hc LB hcB φpt M).1.2 = 1 from rfl, toAdd_one, translation_toPoint_zero]
  have e1 : rd ((Scheme.Modules.pullback φ).obj M) (psi f g L hc LB hcB φ hφ hφhom φpt hφpt M 1).1.1.hom hB = Theta φ M := by
    refine (rd_pl_eq φ M _ _ _ hB rfl).trans ?_
    change (Scheme.Modules.pullback φ).map (rd M (𝟙 (modulePair (A := B) M)) rfl) ≫ Theta φ M = Theta φ M
    rw [modulePair_identity_eq, CategoryTheory.Functor.map_id, Category.id_comp]
  have e2 : rd ((Scheme.Modules.pullback φ).obj M) (psi f g L hc LB hcB φ hφ hφhom φpt hφpt M 1).1.1.hom hB = 𝟙 _ := by
    rw [rd_congr _ (congrArg (fun q => q.1.1.hom) h1) hB rfl]
    exact modulePair_identity_eq _ _
  rw [← e1, e2]

theorem isScalarElement_psi (p : H f g L hc LB hcB φpt M) (c : k)
    (hsc : thetaGroup.IsScalarElement g LB hcB M p.1.1 c) (h1 : p.1.2 = 1) :
    thetaGroup.IsScalarElement f L hc ((Scheme.Modules.pullback φ).obj M) (psi f g L hc LB hcB φ hφ hφhom φpt hφpt M p) c := by
  obtain ⟨hpt, hσ⟩ := hsc
  have hpt' : thetaGroup.pt f L hc ((Scheme.Modules.pullback φ).obj M) (psi f g L hc LB hcB φ hφ hφhom φpt hφpt M p) = 1 := h1
  refine ⟨hpt', ?_⟩
  have hBv := thetaGroup.base_eq_id_of_pt_eq_one g LB hcB M p.1.1 hpt
  have key : thetaGroup.unitReading ((Scheme.Modules.pullback φ).obj M)
      (thetaGroup.base_eq_id_of_pt_eq_one f L hc ((Scheme.Modules.pullback φ).obj M)
        (psi f g L hc LB hcB φ hφ hφhom φpt hφpt M p) hpt') =
      (Scheme.Modules.pullback φ).map (thetaGroup.unitReading M hBv) := by
    change rd ((Scheme.Modules.pullback φ).obj M) (psi f g L hc LB hcB φ hφ hφhom φpt hφpt M p).1.1.hom _ =
      (Scheme.Modules.pullback φ).map (rd M p.1.1.1.1.hom hBv)
    refine (rd_pl_eq φ M _ _ _ _ hBv).trans ?_
    rw [theta_eq_id f g L hc LB hcB φ hφ hφhom φpt hφpt M, Category.comp_id]
  rw [key]
  exact ConstPullback.isConstScalar_pullback f g φ hφ hσ

end Group
end ThetaGroupPullbackHom
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_RiemannForm_thetaGroup_exists_monoidHom_pullback_pt_eq_and_isScalarElt.ThetaGroupPullbackHom"

end
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_RiemannForm_thetaGroup_exists_monoidHom_pullback_pt_eq_and_isScalarElt.ThetaGroupPullbackHom"

theorem solution
    (k : Type) [Field k] {A B : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k)) (g : B ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (LB : RelativeGroupLaw k g) (hcB : LB.IsCommutative)
    (φ : A ⟶ B) (hφ : φ ≫ g = f)
    (hφhom : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of k)) (P Q : SchemeHomOver t f),
      CerednikDrinfeld.QM.mapPt φ hφ (L.mul t P Q) = LB.mul t (CerednikDrinfeld.QM.mapPt φ hφ P) (CerednikDrinfeld.QM.mapPt φ hφ Q))
    (φpt : Multiplicative (L.AlgPoints hc k) →* Multiplicative (LB.AlgPoints hcB k))
    (hφpt : ∀ z : Multiplicative (L.AlgPoints hc k),
      RelativeGroupLaw.AlgPoints.toPoint (Multiplicative.toAdd (φpt z)) =
        CerednikDrinfeld.QM.mapPt φ hφ (RelativeGroupLaw.AlgPoints.toPoint (Multiplicative.toAdd z)))
    (M : B.Modules) :
    ∃ Ψ : MonoidHom.eqLocus
          ((thetaGroup.pt g LB hcB M).comp (MonoidHom.fst (thetaGroup g LB hcB M) (Multiplicative (L.AlgPoints hc k))))
          (φpt.comp (MonoidHom.snd (thetaGroup g LB hcB M) (Multiplicative (L.AlgPoints hc k)))) →*
        thetaGroup f L hc ((Scheme.Modules.pullback φ).obj M),
      (∀ p, thetaGroup.pt f L hc ((Scheme.Modules.pullback φ).obj M) (Ψ p) = p.1.2) ∧
      (∀ p (c : k), thetaGroup.IsScalarElement g LB hcB M p.1.1 c → p.1.2 = 1 →
        thetaGroup.IsScalarElement f L hc ((Scheme.Modules.pullback φ).obj M) (Ψ p) c) :=
  ⟨ThetaGroupPullbackHom.psiHom f g L hc LB hcB φ hφ hφhom φpt hφpt M, ThetaGroupPullbackHom.pt_psi f g L hc LB hcB φ hφ hφhom φpt hφpt M,
    ThetaGroupPullbackHom.isScalarElement_psi f g L hc LB hcB φ hφ hφhom φpt hφpt M⟩
end S_AlgebraicGeometry_RiemannForm_thetaGroup_exists_monoidHom_pullback_pt_eq_and_isScalarElt
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.RiemannForm

theorem AlgebraicGeometry.RiemannForm.thetaGroup.exists_monoidHom_pullback_pt_eq_and_isScalarElement
    (k : Type) [Field k] {A B : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k)) (g : B ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (LB : RelativeGroupLaw k g) (hcB : LB.IsCommutative)
    (φ : A ⟶ B) (hφ : φ ≫ g = f)
    (hφhom : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of k)) (P Q : SchemeHomOver t f),
      CerednikDrinfeld.QM.mapPt φ hφ (L.mul t P Q) = LB.mul t (CerednikDrinfeld.QM.mapPt φ hφ P) (CerednikDrinfeld.QM.mapPt φ hφ Q))
    (φpt : Multiplicative (L.AlgPoints hc k) →* Multiplicative (LB.AlgPoints hcB k))
    (hφpt : ∀ z : Multiplicative (L.AlgPoints hc k),
      RelativeGroupLaw.AlgPoints.toPoint (Multiplicative.toAdd (φpt z)) =
        CerednikDrinfeld.QM.mapPt φ hφ (RelativeGroupLaw.AlgPoints.toPoint (Multiplicative.toAdd z)))
    (M : B.Modules) :
    ∃ Ψ : MonoidHom.eqLocus
          ((thetaGroup.pt g LB hcB M).comp (MonoidHom.fst (thetaGroup g LB hcB M) (Multiplicative (L.AlgPoints hc k))))
          (φpt.comp (MonoidHom.snd (thetaGroup g LB hcB M) (Multiplicative (L.AlgPoints hc k)))) →*
        thetaGroup f L hc ((Scheme.Modules.pullback φ).obj M),
      (∀ p, thetaGroup.pt f L hc ((Scheme.Modules.pullback φ).obj M) (Ψ p) = p.1.2) ∧
      (∀ p (c : k), thetaGroup.IsScalarElement g LB hcB M p.1.1 c → p.1.2 = 1 →
        thetaGroup.IsScalarElement f L hc ((Scheme.Modules.pullback φ).obj M) (Ψ p) c) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_RiemannForm_thetaGroup_exists_monoidHom_pullback_pt_eq_and_isScalarElt.solution
end
section
namespace FermatProofs.RiemannThetaGroupTensorPowerHom
attribute [-instance] PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback
attribute [-simp] PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.RiemannForm"

noncomputable section

namespace TgTpow

variable {k : Type} [Field k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
variable (L : RelativeGroupLaw k f) (hc : L.IsCommutative)

abbrev H (M₁ M₂ : A.Modules) : Subgroup (thetaGroup f L hc M₁ × thetaGroup f L hc M₂) :=
  MonoidHom.eqLocus
    ((thetaGroup.pt f L hc M₁).comp (MonoidHom.fst (thetaGroup f L hc M₁) (thetaGroup f L hc M₂)))
    ((thetaGroup.pt f L hc M₂).comp (MonoidHom.snd (thetaGroup f L hc M₁) (thetaGroup f L hc M₂)))

def Over {G : Type} [Group G] (M : A.Modules) (π : G →* Multiplicative (L.AlgPoints hc k))
    {C : Type} (S : G → C → Prop) (φ : C → k) : Prop :=
  ∃ α : G →* thetaGroup f L hc M, (∀ g, thetaGroup.pt f L hc M (α g) = π g) ∧
    (∀ g c, S g c → thetaGroup.IsScalarElement f L hc M (α g) (φ c))

def pairHom {G : Type} [Group G] (M₁ M₂ : A.Modules) (π : G →* Multiplicative (L.AlgPoints hc k))
    (α : G →* thetaGroup f L hc M₁) (β : G →* thetaGroup f L hc M₂)
    (hα : ∀ g, thetaGroup.pt f L hc M₁ (α g) = π g) (hβ : ∀ g, thetaGroup.pt f L hc M₂ (β g) = π g) :
    G →* H f L hc M₁ M₂ :=
  (α.prod β).codRestrict _ (fun g => show thetaGroup.pt f L hc M₁ (α g) = thetaGroup.pt f L hc M₂ (β g) by
    rw [hα, hβ])

theorem pairHom_fst {G : Type} [Group G] (M₁ M₂ : A.Modules) (π : G →* Multiplicative (L.AlgPoints hc k))
    (α : G →* thetaGroup f L hc M₁) (β : G →* thetaGroup f L hc M₂)
    (hα : ∀ g, thetaGroup.pt f L hc M₁ (α g) = π g) (hβ : ∀ g, thetaGroup.pt f L hc M₂ (β g) = π g) (g : G) :
    (pairHom f L hc M₁ M₂ π α β hα hβ g).1.1 = α g := rfl

theorem pairHom_snd {G : Type} [Group G] (M₁ M₂ : A.Modules) (π : G →* Multiplicative (L.AlgPoints hc k))
    (α : G →* thetaGroup f L hc M₁) (β : G →* thetaGroup f L hc M₂)
    (hα : ∀ g, thetaGroup.pt f L hc M₁ (α g) = π g) (hβ : ∀ g, thetaGroup.pt f L hc M₂ (β g) = π g) (g : G) :
    (pairHom f L hc M₁ M₂ π α β hα hβ g).1.2 = β g := rfl

theorem tensor_of {G : Type} [Group G] (M₁ M₂ : A.Modules) (π : G →* Multiplicative (L.AlgPoints hc k))
    {C : Type} (S : G → C → Prop) (φ₁ φ₂ : C → k)
    (h₁ : Over f L hc M₁ π S φ₁) (h₂ : Over f L hc M₂ π S φ₂) :
    Over f L hc (M₁ ⊗ M₂) π S (fun c => φ₁ c * φ₂ c) := by
  obtain ⟨α, hα, hαs⟩ := h₁
  obtain ⟨β, hβ, hβs⟩ := h₂
  obtain ⟨τ, τpt, τsc⟩ := thetaGroup.exists_monoidHom_tensor_pt_eq_and_isScalarElement_mul k f L hc M₁ M₂
  refine ⟨τ.comp (pairHom f L hc M₁ M₂ π α β hα hβ), fun g => ?_, fun g c hg => ?_⟩
  · rw [MonoidHom.comp_apply, τpt, pairHom_fst, hα]
  · rw [MonoidHom.comp_apply]
    exact τsc _ _ _ (hαs g c hg) (hβs g c hg)

theorem transport_of {G : Type} [Group G] (M₁ M₂ : A.Modules) (ι : M₁ ≅ M₂)
    (π : G →* Multiplicative (L.AlgPoints hc k)) {C : Type} (S : G → C → Prop) (φ : C → k)
    (h₁ : Over f L hc M₁ π S φ) : Over f L hc M₂ π S φ := by
  obtain ⟨α, hα, hαs⟩ := h₁
  obtain ⟨τ, τpt, τsc⟩ := thetaGroup.exists_mulEquiv_pt_eq_and_isScalarElement_iff_of_iso k f L hc M₁ M₂ ι
  refine ⟨τ.toMonoidHom.comp α, fun g => ?_, fun g c hg => ?_⟩
  · rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, τpt, hα]
  · rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    exact (τsc _ _).1 (hαs g c hg)

theorem over_congr {G : Type} [Group G] (M : A.Modules) (π : G →* Multiplicative (L.AlgPoints hc k))
    {C : Type} (S : G → C → Prop) {φ ψ : C → k} (e : ∀ c, φ c = ψ c) (h : Over f L hc M π S φ) :
    Over f L hc M π S ψ := by
  obtain ⟨α, hα, hαs⟩ := h
  exact ⟨α, hα, fun g c hg => (e c) ▸ hαs g c hg⟩

theorem tensorPower_succ_of_over {G : Type} [Group G] (M : A.Modules) (π : G →* Multiplicative (L.AlgPoints hc k))
    {C : Type} (S : G → C → Prop) (φ : C → k) (h : Over f L hc M π S φ) : ∀ n : ℕ,
    Over f L hc (Scheme.Modules.moduleTensorPower M (n + 1)) π S (fun c => φ c ^ (n + 1))
  | 0 => by
      have h' : Over f L hc (𝟙_ _ ⊗ M) π S φ := transport_of f L hc M (𝟙_ _ ⊗ M) (λ_ M).symm π S φ h
      exact over_congr f L hc _ π S (fun c => (pow_one (φ c)).symm) h'
  | n + 1 => by
      have h' := tensor_of f L hc (Scheme.Modules.moduleTensorPower M (n + 1)) M π S (fun c => φ c ^ (n + 1)) φ
        (tensorPower_succ_of_over M π S φ h n) h
      exact over_congr f L hc _ π S (fun c => (pow_succ (φ c) (n + 1)).symm) h'

theorem exists_tensorPower_hom (M : A.Modules) (n : ℕ) (hn : 1 ≤ n) :
    ∃ ρ : thetaGroup f L hc M →* thetaGroup f L hc (Scheme.Modules.moduleTensorPower M n),
      (∀ g, thetaGroup.pt f L hc (Scheme.Modules.moduleTensorPower M n) (ρ g) = thetaGroup.pt f L hc M g) ∧
      (∀ g c, thetaGroup.IsScalarElement f L hc M g c →
        thetaGroup.IsScalarElement f L hc (Scheme.Modules.moduleTensorPower M n) (ρ g) (c ^ n)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact tensorPower_succ_of_over f L hc M (thetaGroup.pt f L hc M) (fun g c => thetaGroup.IsScalarElement f L hc M g c) (fun c => c)
    ⟨MonoidHom.id _, fun _ => rfl, fun _ _ hg => hg⟩ m

theorem exists_tensorPower_tensor_hom (𝓜 𝓝 : A.Modules) (a b : ℕ) (hab : 1 ≤ a + b) :
    ∃ ρ : H f L hc 𝓜 𝓝 →* thetaGroup f L hc (Scheme.Modules.moduleTensorPower 𝓜 a ⊗ Scheme.Modules.moduleTensorPower 𝓝 b),
      (∀ p, thetaGroup.pt f L hc (Scheme.Modules.moduleTensorPower 𝓜 a ⊗ Scheme.Modules.moduleTensorPower 𝓝 b) (ρ p) =
        thetaGroup.pt f L hc 𝓜 p.1.1) ∧
      (∀ p (c₁ c₂ : k), thetaGroup.IsScalarElement f L hc 𝓜 p.1.1 c₁ → thetaGroup.IsScalarElement f L hc 𝓝 p.1.2 c₂ →
        thetaGroup.IsScalarElement f L hc (Scheme.Modules.moduleTensorPower 𝓜 a ⊗ Scheme.Modules.moduleTensorPower 𝓝 b) (ρ p) (c₁ ^ a * c₂ ^ b)) := by
  let π : H f L hc 𝓜 𝓝 →* Multiplicative (L.AlgPoints hc k) :=
    (thetaGroup.pt f L hc 𝓜).comp ((MonoidHom.fst _ _).comp (H f L hc 𝓜 𝓝).subtype)
  let S : H f L hc 𝓜 𝓝 → k × k → Prop := fun p c =>
    thetaGroup.IsScalarElement f L hc 𝓜 p.1.1 c.1 ∧ thetaGroup.IsScalarElement f L hc 𝓝 p.1.2 c.2
  have h𝓜 : Over f L hc 𝓜 π S (fun c => c.1) :=
    ⟨(MonoidHom.fst _ _).comp (H f L hc 𝓜 𝓝).subtype, fun _ => rfl, fun _ _ hg => hg.1⟩
  have h𝓝 : Over f L hc 𝓝 π S (fun c => c.2) :=
    ⟨(MonoidHom.snd _ _).comp (H f L hc 𝓜 𝓝).subtype, fun p => p.2.symm, fun _ _ hg => hg.2⟩

  suffices hO : Over f L hc (Scheme.Modules.moduleTensorPower 𝓜 a ⊗ Scheme.Modules.moduleTensorPower 𝓝 b) π S (fun c => c.1 ^ a * c.2 ^ b) by
    obtain ⟨ρ, hρ, hρs⟩ := hO
    exact ⟨ρ, hρ, fun p c₁ c₂ h₁ h₂ => hρs p (c₁, c₂) ⟨h₁, h₂⟩⟩
  rcases Nat.eq_zero_or_pos a with ha | ha
  ·
    subst ha
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    have hB := tensorPower_succ_of_over f L hc 𝓝 π S (fun c => c.2) h𝓝 b'
    have hT := transport_of f L hc _ (𝟙_ _ ⊗ Scheme.Modules.moduleTensorPower 𝓝 (b' + 1)) (λ_ _).symm π S _ hB
    exact over_congr f L hc _ π S (fun c => by simp only [pow_zero, one_mul]) hT
  rcases Nat.eq_zero_or_pos b with hb | hb
  ·
    subst hb
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    have hA := tensorPower_succ_of_over f L hc 𝓜 π S (fun c => c.1) h𝓜 a'
    have hT := transport_of f L hc _ (Scheme.Modules.moduleTensorPower 𝓜 (a' + 1) ⊗ 𝟙_ _) (ρ_ _).symm π S _ hA
    exact over_congr f L hc _ π S (fun c => by simp only [pow_zero, mul_one]) hT
  · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    exact tensor_of f L hc _ _ π S _ _ (tensorPower_succ_of_over f L hc 𝓜 π S (fun c => c.1) h𝓜 a')
      (tensorPower_succ_of_over f L hc 𝓝 π S (fun c => c.2) h𝓝 b')

end TgTpow

end

theorem solution
    (k : Type) [Field k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (M : A.Modules) (n : ℕ) (hn : 1 ≤ n) :
    ∃ ρ : thetaGroup f L hc M →* thetaGroup f L hc (Scheme.Modules.moduleTensorPower M n),
      (∀ g : thetaGroup f L hc M, thetaGroup.pt f L hc (Scheme.Modules.moduleTensorPower M n) (ρ g) = thetaGroup.pt f L hc M g) ∧
      (∀ (g : thetaGroup f L hc M) (c : k), thetaGroup.IsScalarElement f L hc M g c →
        thetaGroup.IsScalarElement f L hc (Scheme.Modules.moduleTensorPower M n) (ρ g) (c ^ n)) :=
  TgTpow.exists_tensorPower_hom f L hc M n hn
end RiemannThetaGroupTensorPowerHom
end FermatProofs
end
section
attribute [-instance] PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback
attribute [-simp] PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.RiemannForm

theorem AlgebraicGeometry.RiemannForm.thetaGroup.exists_monoidHom_tensorPow_isScalarElement_pow
    (k : Type) [Field k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (M : A.Modules) (n : ℕ) (hn : 1 ≤ n) :
    ∃ ρ : thetaGroup f L hc M →* thetaGroup f L hc (Scheme.Modules.moduleTensorPower M n),
      (∀ g : thetaGroup f L hc M, thetaGroup.pt f L hc (Scheme.Modules.moduleTensorPower M n) (ρ g) = thetaGroup.pt f L hc M g) ∧
      (∀ (g : thetaGroup f L hc M) (c : k), thetaGroup.IsScalarElement f L hc M g c →
        thetaGroup.IsScalarElement f L hc (Scheme.Modules.moduleTensorPower M n) (ρ g) (c ^ n)) := by p2m_exact_reverting @_root_.FermatProofs.RiemannThetaGroupTensorPowerHom.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_mapPt_schemeNsmul_mul

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

namespace NsmulNegationOnPoints

variable {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)

theorem inv_natural {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (t' : T' ⟶ Spec (CommRingCat.of R))
    (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (x : SchemeHomOver t f) :
    schemeHomOverComp ψ hψ (L.inv t x) = L.inv t' (schemeHomOverComp ψ hψ x) := by
  letI := L.pointGroup t'
  have h : schemeHomOverComp ψ hψ (L.inv t x) * schemeHomOverComp ψ hψ x = 1 := by
    change L.mul t' _ _ = L.one t'
    rw [← L.mul_natural t t' ψ hψ, L.inv_mul_cancel, L.one_natural t t' ψ hψ]
  exact eq_inv_of_mul_eq_one_left h

theorem schemeHomOverComp_idPoint {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (P : SchemeHomOver t f) :
    schemeHomOverComp P.1 P.2 (RelativeGroupLaw.idPoint (f := f)) = P :=
  Subtype.ext (Category.comp_id _)

theorem mapPt_schemeNsmul (m : ℕ) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (P : SchemeHomOver t f) :
    CerednikDrinfeld.QM.mapPt (L.schemeNsmul m) (L.schemeNsmul_over m) P = L.nsmul t m P := by
  have h := L.nsmul_natural f t P.1 P.2 m (RelativeGroupLaw.idPoint (f := f))
  rw [schemeHomOverComp_idPoint] at h
  rw [← h]
  rfl

theorem mapPt_negMor {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (P : SchemeHomOver t f) :
    CerednikDrinfeld.QM.mapPt (Polarisation.negMor f L) (Polarisation.negMor_over f L) P = L.inv t P := by
  have h := inv_natural L f t P.1 P.2 (Polarisation.idPt f)
  have h2 : schemeHomOverComp P.1 P.2 (Polarisation.idPt f) = P := Subtype.ext (Category.comp_id _)
  rw [h2] at h
  rw [← h]
  rfl

theorem nsmul_mul (hc : L.IsCommutative) (m : ℕ) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (P Q : SchemeHomOver t f) :
    L.nsmul t m (L.mul t P Q) = L.mul t (L.nsmul t m P) (L.nsmul t m Q) := by
  letI : CommGroup (SchemeHomOver t f) := { L.pointGroup t with mul_comm := fun x y => hc t x y }
  have hpow : ∀ (x : SchemeHomOver t f) (n : ℕ), L.nsmul t n x = x ^ n := by
    intro x n
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n ih => rw [RelativeGroupLaw.nsmul_succ, ih, pow_succ]; rfl
  rw [hpow, hpow, hpow]
  exact mul_pow P Q m

end NsmulNegationOnPoints

open NsmulNegationOnPoints in
theorem solution
    {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f) (hc : L.IsCommutative) (m : ℕ)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (P Q : SchemeHomOver t f) :
    CerednikDrinfeld.QM.mapPt (L.schemeNsmul m) (L.schemeNsmul_over m) (L.mul t P Q) =
      L.mul t (CerednikDrinfeld.QM.mapPt (L.schemeNsmul m) (L.schemeNsmul_over m) P)
        (CerednikDrinfeld.QM.mapPt (L.schemeNsmul m) (L.schemeNsmul_over m) Q) := by
  rw [mapPt_schemeNsmul, mapPt_schemeNsmul, mapPt_schemeNsmul]
  exact nsmul_mul L hc m t P Q
end S_GoodReductionJacobian_RelativeGroupLaw_mapPt_schemeNsmul_mul
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem GoodReductionJacobian.RelativeGroupLaw.mapPt_schemeNsmul_mul
    {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f) (hc : L.IsCommutative) (m : ℕ)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (P Q : SchemeHomOver t f) :
    CerednikDrinfeld.QM.mapPt (L.schemeNsmul m) (L.schemeNsmul_over m) (L.mul t P Q) =
      L.mul t (CerednikDrinfeld.QM.mapPt (L.schemeNsmul m) (L.schemeNsmul_over m) P)
        (CerednikDrinfeld.QM.mapPt (L.schemeNsmul m) (L.schemeNsmul_over m) Q) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_mapPt_schemeNsmul_mul.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_mapPt_negMor_mul

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

namespace NsmulNegationOnPoints

variable {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)

theorem inv_natural {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (t' : T' ⟶ Spec (CommRingCat.of R))
    (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (x : SchemeHomOver t f) :
    schemeHomOverComp ψ hψ (L.inv t x) = L.inv t' (schemeHomOverComp ψ hψ x) := by
  letI := L.pointGroup t'
  have h : schemeHomOverComp ψ hψ (L.inv t x) * schemeHomOverComp ψ hψ x = 1 := by
    change L.mul t' _ _ = L.one t'
    rw [← L.mul_natural t t' ψ hψ, L.inv_mul_cancel, L.one_natural t t' ψ hψ]
  exact eq_inv_of_mul_eq_one_left h

theorem schemeHomOverComp_idPoint {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (P : SchemeHomOver t f) :
    schemeHomOverComp P.1 P.2 (RelativeGroupLaw.idPoint (f := f)) = P :=
  Subtype.ext (Category.comp_id _)

theorem mapPt_schemeNsmul (m : ℕ) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (P : SchemeHomOver t f) :
    CerednikDrinfeld.QM.mapPt (L.schemeNsmul m) (L.schemeNsmul_over m) P = L.nsmul t m P := by
  have h := L.nsmul_natural f t P.1 P.2 m (RelativeGroupLaw.idPoint (f := f))
  rw [schemeHomOverComp_idPoint] at h
  rw [← h]
  rfl

theorem mapPt_negMor {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (P : SchemeHomOver t f) :
    CerednikDrinfeld.QM.mapPt (Polarisation.negMor f L) (Polarisation.negMor_over f L) P = L.inv t P := by
  have h := inv_natural L f t P.1 P.2 (Polarisation.idPt f)
  have h2 : schemeHomOverComp P.1 P.2 (Polarisation.idPt f) = P := Subtype.ext (Category.comp_id _)
  rw [h2] at h
  rw [← h]
  rfl

theorem nsmul_mul (hc : L.IsCommutative) (m : ℕ) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (P Q : SchemeHomOver t f) :
    L.nsmul t m (L.mul t P Q) = L.mul t (L.nsmul t m P) (L.nsmul t m Q) := by
  letI : CommGroup (SchemeHomOver t f) := { L.pointGroup t with mul_comm := fun x y => hc t x y }
  have hpow : ∀ (x : SchemeHomOver t f) (n : ℕ), L.nsmul t n x = x ^ n := by
    intro x n
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n ih => rw [RelativeGroupLaw.nsmul_succ, ih, pow_succ]; rfl
  rw [hpow, hpow, hpow]
  exact mul_pow P Q m

end NsmulNegationOnPoints

open NsmulNegationOnPoints in
theorem solution
    {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f) (hc : L.IsCommutative)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (P Q : SchemeHomOver t f) :
    CerednikDrinfeld.QM.mapPt (Polarisation.negMor f L) (Polarisation.negMor_over f L) (L.mul t P Q) =
      L.mul t (CerednikDrinfeld.QM.mapPt (Polarisation.negMor f L) (Polarisation.negMor_over f L) P)
        (CerednikDrinfeld.QM.mapPt (Polarisation.negMor f L) (Polarisation.negMor_over f L) Q) := by
  rw [mapPt_negMor, mapPt_negMor, mapPt_negMor]
  letI : CommGroup (SchemeHomOver t f) := { L.pointGroup t with mul_comm := fun x y => hc t x y }
  change (P * Q)⁻¹ = P⁻¹ * Q⁻¹
  exact mul_inv P Q
end S_AlgebraicGeometry_Polarisation_mapPt_negMor_mul
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem AlgebraicGeometry.Polarisation.mapPt_negMor_mul
    {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f) (hc : L.IsCommutative)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (P Q : SchemeHomOver t f) :
    CerednikDrinfeld.QM.mapPt (Polarisation.negMor f L) (Polarisation.negMor_over f L) (L.mul t P Q) =
      L.mul t (CerednikDrinfeld.QM.mapPt (Polarisation.negMor f L) (Polarisation.negMor_over f L) P)
        (CerednikDrinfeld.QM.mapPt (Polarisation.negMor f L) (Polarisation.negMor_over f L) Q) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_mapPt_negMor_mul.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_schemeNsmul_comp_eq_comp_schemeNsmul_of_hom

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

namespace GroupSchemeHomPoints

theorem mono_iff_forall_injective_schemeHomOverComp
    {B Y X : Scheme.{u}} {g : Y ⟶ B} {f : X ⟶ B} (u : SchemeHomOver g f) :
    Mono u.1 ↔ ∀ ⦃T : Scheme.{u}⦄ (t : T ⟶ B),
      Function.Injective (fun x : SchemeHomOver t g => NeronModelInfra.schemeHomOverComp x u) := by
  constructor
  · intro hm T t x y hxy
    apply Subtype.ext
    have h := congrArg Subtype.val hxy
    simp only [NeronModelInfra.schemeHomOverComp_coe] at h
    exact (cancel_mono u.1).mp h
  · intro h
    refine ⟨fun {T} a b hab => ?_⟩
    have hb : b ≫ g = a ≫ g := by
      rw [← u.2, ← Category.assoc, ← hab, Category.assoc]
    have key := @h T (a ≫ g) ⟨a, rfl⟩ ⟨b, hb⟩ (Subtype.ext (by simpa using hab))
    exact congrArg Subtype.val key

section Hom
variable {R : Type u} [CommRing R]
    {B : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)} (LB : RelativeGroupLaw R g)
    {J : Scheme.{u}} {f : J ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)
    (u : SchemeHomOver g f)
    (hu : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t g),
      NeronModelInfra.schemeHomOverComp (LB.mul t x y) u =
        L.mul t (NeronModelInfra.schemeHomOverComp x u) (NeronModelInfra.schemeHomOverComp y u))

include hu in
theorem hom_one {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) :
    NeronModelInfra.schemeHomOverComp (LB.one t) u = L.one t := by

  set a := NeronModelInfra.schemeHomOverComp (LB.one t) u with ha
  have haa : L.mul t a a = a := by
    rw [ha, ← hu, LB.one_mul]
  calc a = L.mul t (L.one t) a := (L.one_mul t a).symm
    _ = L.mul t (L.mul t (L.inv t a) a) a := by rw [L.inv_mul_cancel]
    _ = L.mul t (L.inv t a) (L.mul t a a) := L.mul_assoc t _ _ _
    _ = L.mul t (L.inv t a) a := by rw [haa]
    _ = L.one t := L.inv_mul_cancel t a

include hu in
theorem hom_nsmul {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (n : ℕ)
    (x : SchemeHomOver t g) :
    NeronModelInfra.schemeHomOverComp (LB.nsmul t n x) u =
      L.nsmul t n (NeronModelInfra.schemeHomOverComp x u) := by
  induction n with
  | zero => simpa using hom_one LB L u hu t
  | succ n ih => rw [LB.nsmul_succ, L.nsmul_succ, hu, ih]

omit hu in
theorem nsmul_coe_eq_comp_schemeNsmul {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    (n : ℕ) (x : SchemeHomOver t f) :
    (L.nsmul t n x).1 = x.1 ≫ L.schemeNsmul n := by
  have h : GoodReductionJacobian.schemeHomOverComp x.1 x.2 (L.nsmul f n RelativeGroupLaw.idPoint)
      = L.nsmul t n (GoodReductionJacobian.schemeHomOverComp x.1 x.2 RelativeGroupLaw.idPoint) :=
    L.nsmul_natural f t x.1 x.2 n RelativeGroupLaw.idPoint
  have hid : GoodReductionJacobian.schemeHomOverComp x.1 x.2 (RelativeGroupLaw.idPoint (f := f)) = x :=
    Subtype.ext (Category.comp_id x.1)
  rw [hid] at h
  exact (congrArg Subtype.val h).symm

include hu in
theorem schemeNsmul_comp (n : ℕ) : LB.schemeNsmul n ≫ u.1 = u.1 ≫ L.schemeNsmul n := by
  have h := hom_nsmul LB L u hu g n RelativeGroupLaw.idPoint
  have hid : NeronModelInfra.schemeHomOverComp (RelativeGroupLaw.idPoint (f := g)) u = ⟨u.1, u.2⟩ :=
    Subtype.ext (Category.id_comp u.1)
  rw [hid] at h
  have h1 := congrArg Subtype.val h
  rw [NeronModelInfra.schemeHomOverComp_coe, nsmul_coe_eq_comp_schemeNsmul L n ⟨u.1, u.2⟩] at h1
  exact h1

include hu in
theorem schemeNsmul_comp_eq_comp_schemeNsmul_of_hom :
    (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)),
        NeronModelInfra.schemeHomOverComp (LB.one t) u = L.one t) ∧
    (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (n : ℕ) (x : SchemeHomOver t g),
        NeronModelInfra.schemeHomOverComp (LB.nsmul t n x) u =
          L.nsmul t n (NeronModelInfra.schemeHomOverComp x u)) ∧
    (∀ n : ℕ, LB.schemeNsmul n ≫ u.1 = u.1 ≫ L.schemeNsmul n) :=
  ⟨fun t => hom_one LB L u hu t, fun t n x => hom_nsmul LB L u hu t n x,
    fun n => schemeNsmul_comp LB L u hu n⟩

include hu in
theorem isFinite_schemeNsmul_of_isFinite_hom (hufin : IsFinite u.1) (n : ℕ)
    (hfin : IsFinite (L.schemeNsmul n)) : IsFinite (LB.schemeNsmul n) := by
  haveI := hufin; haveI := hfin
  haveI : IsFinite (LB.schemeNsmul n ≫ u.1) := by
    rw [schemeNsmul_comp LB L u hu n]; infer_instance
  haveI : IsSeparated u.1 := inferInstance
  exact IsFinite.of_comp (LB.schemeNsmul n) u.1

omit hu in
theorem one_coe_eq_comp_one {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) :
    (L.one t).1 = t ≫ (L.one (𝟙 (Spec (CommRingCat.of R)))).1 := by
  have h : GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) (L.one (𝟙 _)) = L.one t :=
    L.one_natural (𝟙 _) t t (Category.comp_id t)
  exact (congrArg Subtype.val h).symm

omit hu LB in
theorem exists_schemeHomOver_pullback_unit_equiv_ker :
    ∃ e : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)),
        SchemeHomOver t (pullback.snd u.1 (L.one (𝟙 (Spec (CommRingCat.of R)))).1) ≃
          {x : SchemeHomOver t g // NeronModelInfra.schemeHomOverComp x u = L.one t},
      ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
        (y : SchemeHomOver t (pullback.snd u.1 (L.one (𝟙 (Spec (CommRingCat.of R)))).1)),
        ((e t y : {x : SchemeHomOver t g // _}) : SchemeHomOver t g).1 =
          y.1 ≫ pullback.fst u.1 (L.one (𝟙 (Spec (CommRingCat.of R)))).1 := by
  refine ⟨fun {T} t =>
    { toFun := fun y => ⟨⟨y.1 ≫ pullback.fst u.1 (L.one (𝟙 (Spec (CommRingCat.of R)))).1, by
          have h1 : pullback.fst u.1 (L.one (𝟙 (Spec (CommRingCat.of R)))).1 ≫ g =
              pullback.fst u.1 (L.one (𝟙 (Spec (CommRingCat.of R)))).1 ≫ u.1 ≫ f := by rw [u.2]
          rw [Category.assoc, h1, ← Category.assoc (pullback.fst _ _), pullback.condition,
            Category.assoc, (L.one (𝟙 (Spec (CommRingCat.of R)))).2, Category.comp_id, y.2]⟩, by
          apply Subtype.ext
          rw [NeronModelInfra.schemeHomOverComp_coe, one_coe_eq_comp_one L t, Category.assoc,
            pullback.condition, ← Category.assoc, y.2]⟩
      invFun := fun x => ⟨pullback.lift x.1.1 t (by
          have hx := congrArg Subtype.val x.2
          rw [NeronModelInfra.schemeHomOverComp_coe, one_coe_eq_comp_one L t] at hx
          exact hx), pullback.lift_snd _ _ _⟩
      left_inv := fun y => by
        apply Subtype.ext
        apply pullback.hom_ext
        · exact pullback.lift_fst _ _ _
        · rw [pullback.lift_snd]; exact y.2.symm
      right_inv := fun x => by
        apply Subtype.ext; apply Subtype.ext
        exact pullback.lift_fst _ _ _ }, fun {T} t y => rfl⟩

end Hom

theorem injective_schemeHomOverComp_of_mono_genericFibreRestrict
    (R K : Type u) [CommRing R] [Field K] [Algebra R K]
    {X Y : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) (g : Y ⟶ Spec (CommRingCat.of R))
    (u : SchemeHomOver g f) [Mono (genericFibreRestrict R K f g u).1]
    {T : Scheme.{u}} (tK : T ⟶ Spec (CommRingCat.of K)) :
    Function.Injective (fun x : SchemeHomOver (tK ≫ specGenericFibreInclusion R K) g =>
      NeronModelInfra.schemeHomOverComp x u) := by
  intro x y hxy
  have h := congrArg Subtype.val hxy
  simp only [NeronModelInfra.schemeHomOverComp_coe] at h
  let lx : T ⟶ pullback g (specGenericFibreInclusion R K) := pullback.lift x.1 tK x.2
  let ly : T ⟶ pullback g (specGenericFibreInclusion R K) := pullback.lift y.1 tK y.2
  have key : lx ≫ (genericFibreRestrict R K f g u).1 = ly ≫ (genericFibreRestrict R K f g u).1 := by
    apply pullback.hom_ext
    · simp only [genericFibreRestrict, Category.assoc, pullback.lift_fst]
      rw [← Category.assoc, ← Category.assoc, pullback.lift_fst, pullback.lift_fst, h]
    · simp only [genericFibreRestrict, Category.assoc, pullback.lift_snd]
      rw [pullback.lift_snd, pullback.lift_snd]
  have hl : lx = ly := (cancel_mono _).mp key
  apply Subtype.ext
  have := congrArg (fun m => m ≫ pullback.fst g (specGenericFibreInclusion R K)) hl
  simp only [lx, ly, pullback.lift_fst] at this
  exact this

end GroupSchemeHomPoints

theorem solution
    {R : Type u} [CommRing R]
    {B : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)} (LB : RelativeGroupLaw R g)
    {J : Scheme.{u}} {f : J ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)
    (u : SchemeHomOver g f)
    (hu : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t g),
      NeronModelInfra.schemeHomOverComp (LB.mul t x y) u =
        L.mul t (NeronModelInfra.schemeHomOverComp x u) (NeronModelInfra.schemeHomOverComp y u)) :
    (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)),
        NeronModelInfra.schemeHomOverComp (LB.one t) u = L.one t) ∧
    (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (n : ℕ) (x : SchemeHomOver t g),
        NeronModelInfra.schemeHomOverComp (LB.nsmul t n x) u =
          L.nsmul t n (NeronModelInfra.schemeHomOverComp x u)) ∧
    (∀ n : ℕ, LB.schemeNsmul n ≫ u.1 = u.1 ≫ L.schemeNsmul n) :=
  GroupSchemeHomPoints.schemeNsmul_comp_eq_comp_schemeNsmul_of_hom LB L u hu
end S_GoodReductionJacobian_RelativeGroupLaw_schemeNsmul_comp_eq_comp_schemeNsmul_of_hom
end FermatProofs
end
section
attribute [-simp] GoodReductionJacobian.RelativePic0Candidate.mk.sizeOf_spec GoodReductionJacobian.Pic0PointsComparison.mk.injEq JacobianVarietyScheme.JacobianSchemeData.mk.injEq GoodReductionJacobian.Pic0PointsComparison.mk.sizeOf_spec JacobianVarietyScheme.JacobianSchemeData.mk.sizeOf_spec GoodReductionJacobian.RelativePic0Candidate.mk.injEq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.RelativeGroupLaw.schemeNsmul_comp_eq_comp_schemeNsmul_of_hom
    {R : Type u} [CommRing R]
    {B : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)} (LB : RelativeGroupLaw R g)
    {J : Scheme.{u}} {f : J ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)
    (u : SchemeHomOver g f)
    (hu : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t g),
      NeronModelInfra.schemeHomOverComp (LB.mul t x y) u =
        L.mul t (NeronModelInfra.schemeHomOverComp x u) (NeronModelInfra.schemeHomOverComp y u)) :
    (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)),
        NeronModelInfra.schemeHomOverComp (LB.one t) u = L.one t) ∧
    (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (n : ℕ) (x : SchemeHomOver t g),
        NeronModelInfra.schemeHomOverComp (LB.nsmul t n x) u =
          L.nsmul t n (NeronModelInfra.schemeHomOverComp x u)) ∧
    (∀ n : ℕ, LB.schemeNsmul n ≫ u.1 = u.1 ≫ L.schemeNsmul n) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_schemeNsmul_comp_eq_comp_schemeNsmul_of_hom.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_schemeNsmul_comp_negMor

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

namespace NsmulNegationOnPoints

variable {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)

theorem inv_natural {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (t' : T' ⟶ Spec (CommRingCat.of R))
    (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (x : SchemeHomOver t f) :
    schemeHomOverComp ψ hψ (L.inv t x) = L.inv t' (schemeHomOverComp ψ hψ x) := by
  letI := L.pointGroup t'
  have h : schemeHomOverComp ψ hψ (L.inv t x) * schemeHomOverComp ψ hψ x = 1 := by
    change L.mul t' _ _ = L.one t'
    rw [← L.mul_natural t t' ψ hψ, L.inv_mul_cancel, L.one_natural t t' ψ hψ]
  exact eq_inv_of_mul_eq_one_left h

theorem schemeHomOverComp_idPoint {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (P : SchemeHomOver t f) :
    schemeHomOverComp P.1 P.2 (RelativeGroupLaw.idPoint (f := f)) = P :=
  Subtype.ext (Category.comp_id _)

theorem mapPt_schemeNsmul (m : ℕ) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (P : SchemeHomOver t f) :
    CerednikDrinfeld.QM.mapPt (L.schemeNsmul m) (L.schemeNsmul_over m) P = L.nsmul t m P := by
  have h := L.nsmul_natural f t P.1 P.2 m (RelativeGroupLaw.idPoint (f := f))
  rw [schemeHomOverComp_idPoint] at h
  rw [← h]
  rfl

theorem mapPt_negMor {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (P : SchemeHomOver t f) :
    CerednikDrinfeld.QM.mapPt (Polarisation.negMor f L) (Polarisation.negMor_over f L) P = L.inv t P := by
  have h := inv_natural L f t P.1 P.2 (Polarisation.idPt f)
  have h2 : schemeHomOverComp P.1 P.2 (Polarisation.idPt f) = P := Subtype.ext (Category.comp_id _)
  rw [h2] at h
  rw [← h]
  rfl

theorem nsmul_mul (hc : L.IsCommutative) (m : ℕ) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (P Q : SchemeHomOver t f) :
    L.nsmul t m (L.mul t P Q) = L.mul t (L.nsmul t m P) (L.nsmul t m Q) := by
  letI : CommGroup (SchemeHomOver t f) := { L.pointGroup t with mul_comm := fun x y => hc t x y }
  have hpow : ∀ (x : SchemeHomOver t f) (n : ℕ), L.nsmul t n x = x ^ n := by
    intro x n
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n ih => rw [RelativeGroupLaw.nsmul_succ, ih, pow_succ]; rfl
  rw [hpow, hpow, hpow]
  exact mul_pow P Q m

end NsmulNegationOnPoints

open NsmulNegationOnPoints in
theorem solution
    {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f) (hc : L.IsCommutative) (m : ℕ) :
    L.schemeNsmul m ≫ Polarisation.negMor f L = Polarisation.negMor f L ≫ L.schemeNsmul m := by
  have key := (GoodReductionJacobian.RelativeGroupLaw.schemeNsmul_comp_eq_comp_schemeNsmul_of_hom L L ⟨Polarisation.negMor f L, Polarisation.negMor_over f L⟩ ?_).2.2 m
  · exact key
  · intro T t x y
    apply Subtype.ext
    have h1 := congrArg Subtype.val (mapPt_negMor L t (L.mul t x y))
    have h2 := congrArg Subtype.val (mapPt_negMor L t x)
    have h3 := congrArg Subtype.val (mapPt_negMor L t y)
    change (L.mul t x y).1 ≫ Polarisation.negMor f L = (L.mul t ⟨x.1 ≫ Polarisation.negMor f L, _⟩ ⟨y.1 ≫ Polarisation.negMor f L, _⟩).1
    change (L.mul t x y).1 ≫ Polarisation.negMor f L = _ at h1
    rw [h1]
    letI : CommGroup (SchemeHomOver t f) := { L.pointGroup t with mul_comm := fun a b => hc t a b }
    have : L.inv t (L.mul t x y) = L.mul t (L.inv t x) (L.inv t y) := by
      change (x * y)⁻¹ = x⁻¹ * y⁻¹; exact mul_inv x y
    rw [this]
    congr 1
    congr 1
    · exact Subtype.ext h2.symm
    · exact Subtype.ext h3.symm
end S_AlgebraicGeometry_Polarisation_schemeNsmul_comp_negMor
end FermatProofs
end
section
attribute [-simp] NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm NeronModelInfra.schemeHomOverComp_coe

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem AlgebraicGeometry.Polarisation.schemeNsmul_comp_negMor
    {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f) (hc : L.IsCommutative) (m : ℕ) :
    L.schemeNsmul m ≫ Polarisation.negMor f L = Polarisation.negMor f L ≫ L.schemeNsmul m := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_schemeNsmul_comp_negMor.solution
end
section
namespace FermatProofs.RiemannThetaCommutatorLevelPairing
attribute [-instance] AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.SmoothOfRelativeDimension.fiberToSpecResidueField AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd AlgebraicGeometry.SmoothOfRelativeDimension.pullback_fst AlgebraicGeometry.SmoothOfRelativeDimension.smooth_one AlgebraicGeometry.SmoothProperCurve.isIntegral_pullback_Spec_field AlgebraicGeometry.IsProper.fiberToSpecResidueField
attribute [-instance] AlgebraicCurve.CurveModel.isProper AlgebraicCurve.CurveModel.isIntegral AlgebraicCurve.CurveModel.smooth AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsLocallyInjectiveFunUliftYonedaGluedToSheaf AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsLocallySurjectiveFunUliftYonedaGluedToSheafOfIsLocallySurjectiveZariskiTopologyDescFunctorOppositeType AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsOpenImmersionToGlued AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsIsoSheafZariskiTopologyTypeUliftYonedaGluedToSheaf AlgebraicGeometry.RelPicard.instIsOpenImmersionToGlued AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.RationalFunctionField.instNontrivialSubtypeUnitsWithZeroMultiplicativeIntMemSubgroupValueGroupRatFuncValuationInftyValuation_definitions PresheafOfModules.ExteriorPower.instModulePresheafAb AlgebraicGeometry.RelEffCartierDiv.subsingleton_of_degree_zero AlgebraicGeometry.RelEffCartierDiv.isIso_subschemeIota_snd_of_degree_one AlgebraicGeometry.isIso_ker_graphOver_subschemeIota_snd AlgebraicGeometry.isClosedImmersion_graphOver AlgebraicGeometry.FGSubalgebra.instIsDirectedLe AlgebraicGeometry.FGSubalgebra.instQuasiSeparatedSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsCofilteredOpposite AlgebraicGeometry.FGSubalgebra.instIsAffineObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instNonempty AlgebraicGeometry.FGSubalgebra.instNonemptySubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instCompactSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsDirectedSubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instIsAffineHomMapOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsFiltered AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instNeg AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulInt AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAddCommGroup AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAdd AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSub
attribute [-instance] AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulNat AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instZero AlgebraicCurve.instHasLocalResidue_of_hasCanonicalLocalResidueK AlgebraicCurve.instHasCanonicalLocalResidueK_of_hasCanonicalLocalResidueKStar AlgebraicCurve.Place.finiteDimensional_adicCompletion instAlgebraSubtypeMemValuationSubring AlgebraicCurve.Place.isScalarTower_integers_integers ModularCurve.TateResidue.instAlgebraKAdicCompletionIntegers AlgebraicCurve.Place.continuousSMul_adicCompletionComap AlgebraicCurve.Place.isScalarTower_integers_completion IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.adicCompletion.instDimensionLEOneSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.instLiesOverSubtypeAdicCompletionMemValuationSubringAdicCompletionIntegersCompletionIdealAsIdeal IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsPrincipalIdealRingSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt IsDedekindDomain.HeightOneSpectrum.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicCompletionV_algebraicGeometry AlgebraicCurve.instHasCanonicalLocalResidueK AlgebraicCurve.Place.instAlgebra_restrictResidueField AlgebraicCurve.Place.instIsScalarTower_restrictResidueField AlgebraicCurve.instHasLocalResidue AlgebraicCurve.HasSeparableResidue.of_perfectField_of_isCurveOver AlgebraicCurve.HasSeparableResidue.of_perfectField AlgebraicCurve.Place.instIsLocalHom_restrictSubringHom AlgebraicCurve.instHasCanonicalLocalResidueKStar ModularCurve.CanonicalLocalResidue.isLocalRing_completion SheafOfModules.isIso_ihomModelToIhom AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicGeometry.FGSubalgebra.tensorStage_directedSystem AlgebraicGeometry.RelEffCartierDiv.isClosedImmersion_subschemeι_resProdMap AlgebraicGeometry.RelEffCartierDiv.isOpenImmersion_resProdMap AlgebraicCurve.CurveModel.locallyOfFiniteType_gluedToBase AlgebraicCurve.CurveModel.isFractionRing_overlap AlgebraicCurve.CurveModel.isLocallyNoetherian_glued AlgebraicCurve.CurveModel.jacobsonSpace_glued AlgebraicCurve.CurveModel.isOpenImmersion_ι₀ AlgebraicCurve.CurveModel.isIntegral_glued AlgebraicCurve.CurveModel.quasiSeparated_gluedToBase AlgebraicCurve.CurveModel.compactSpace_glued AlgebraicCurve.CurveModel.isIntegral_adjoin_chartRing AlgebraicCurve.CurveModel.isFractionRing_overlap_functionField
attribute [-instance] AlgebraicCurve.CurveModel.isProper_gluedToBase AlgebraicCurve.CurveModel.isOpenImmersion_ιU AlgebraicCurve.CurveModel.isOpenImmersion_f₀ AlgebraicCurve.CurveModel.isOpenImmersion_fInf AlgebraicCurve.CurveModel.isOpenImmersion_ιInf AlgebraicCurve.CurveModel.algebra_overlap_functionField AlgebraicCurve.CurveModel.quasiCompact_gluedToBase AlgebraicCurve.CurveModel.algebraAdjoin AlgebraicCurve.CurveModel.isDedekindDomain_chartRing AlgebraicCurve.CurveModel.isIntegralClosure AlgebraicCurve.CurveModel.finite_chartRing AlgebraicCurve.CurveModel.centre_isPrime AlgebraicCurve.CurveModel.isFractionRing_chartRing AlgebraicCurve.CurveModel.finiteType_chartRing AlgebraicCurve.CurveModel.isNoetherianRing_chartRing AlgebraicCurve.CurveModel.isScalarTower_base_adjoin AlgebraicCurve.CurveModel.isScalarTower_adjoin AlgebraicCurve.CurveModel.chartRing_finitePresentation
attribute [-simp] AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq RegularLocalRingQuotientAscent.dualNumberFst_apply GoodReductionJacobian.RelativeGroupLaw.sndPoint_coe GoodReductionJacobian.RelativeGroupLaw.fstPoint_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_inv GoodReductionJacobian.relativeGroupLawOfGrpObj_mul GoodReductionJacobian.overHomEquivSchemeHomOver_apply_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_one GoodReductionJacobian.overHomEquivSchemeHomOver_symm_apply_left AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.sizeOf_spec
attribute [-simp] AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.sizeOf_spec AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_snd AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_fst AlgebraicCurve.CurveModel.mk.injEq AlgebraicCurve.CurveModel.mk.sizeOf_spec AlgebraicCurve.mulAdele_apply AlgebraicCurve.residuePairing_apply_coe AlgebraicCurve.mem_adeleBdd AlgebraicCurve.weilSmul_one AlgebraicCurve.diagonalHom_apply AlgebraicCurve.weilSmul_apply AlgebraicCurve.adeleSpaceMul_coe AlgebraicCurve.mulAdele_one AlgebraicGeometry.SmoothProperCurve.FiniteMapData.twoAffineOpenCover_U1 AlgebraicGeometry.SmoothProperCurve.FiniteMapData.mk.injEq AlgebraicGeometry.SmoothProperCurve.FiniteMapData.mk.sizeOf_spec AlgebraicGeometry.SmoothProperCurve.FiniteMapData.twoAffineOpenCover_U0 AlgebraicGeometry.RelPicard.SubPicCondition.onClasses_mk AlgebraicGeometry.RelPicard.relSubPicPresheaf_map_coe CategoryTheory.Functor.OverTotal.ofFibre_fst CategoryTheory.Functor.overTotal_map_fst AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_J AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYoneda_toGlued_uliftYonedaGluedToSheaf AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_t' AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYoneda_toGlued_uliftYonedaGluedToSheaf_assoc AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYonedaGluedToSheaf_app_toGlued AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_openCover_map AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYonedaGluedToSheaf_app_comp AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_V AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_t AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_U AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_f AlgebraicGeometry.RelPicard.pic0CandidateOfRepresentableBy_P AlgebraicGeometry.RelPicard.pic0CandidateOfRepresentableBy_toBase AlgebraicGeometry.RelPicard.rigSection_snd AlgebraicGeometry.RelPicard.RigidifiedLineBundle.ofInvertible_L AlgebraicGeometry.RelPicard.rigSection_snd_assoc AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.sizeOf_spec AlgebraicCurve.coe_cechH0Equiv_apply
attribute [-simp] AlgebraicCurve.cechH1ToH1_mk AlgebraicCurve.lSpaceOn_univ AlgebraicCurve.lSpaceOn_empty AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence
attribute [-simp] AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.jExpansionAtQPowOverField_one ModularCurve.reduceBivariateMod_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceBivariateMod_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jExpansionAtQPowZMod_one AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one AlgebraicCurve.Place.differentialCoeff_zero AlgebraicCurve.Place.differentialCoeff_dCoord AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.injEq AlgebraicCurve.TranscendenceTower.mk.injEq AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq AlgebraicGeometry.RelPicard.thetaBundle_def AlgebraicGeometry.RelPicard.picardBundle_def AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_ofRelEffDivisor AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_I AlgebraicGeometry.mapOnProdOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.mk.sizeOf_spec AlgebraicGeometry.RelEffCartierDiv.mk.injEq AlgebraicGeometry.mapOnProdOver_snd AlgebraicGeometry.mapOnProdOver_fst AlgebraicGeometry.mapOnProdOver_snd_assoc AlgebraicGeometry.mapOnProdOver_id AlgebraicCurve.RelEffDivisor.mk.sizeOf_spec AlgebraicCurve.mapOnProd_fst AlgebraicCurve.mapOnProd_fst_assoc
attribute [-simp] AlgebraicCurve.mapOnProd_snd AlgebraicCurve.UnivDivisorPack.mk.injEq AlgebraicCurve.RelEffDivisor.mk.injEq AlgebraicCurve.UnivDivisorPack.mk.sizeOf_spec AlgebraicCurve.mapOnProd_snd_assoc AlgebraicGeometry.Scheme.Modules.exteriorPower_obj PresheafOfModules.exteriorPower_map_ιMulti PresheafOfModules.ExteriorPower.appₗ_apply AlgebraicGeometry.prodKerGraph_one AlgebraicGeometry.fibrePowOver.proj_comp AlgebraicGeometry.prodKerGraph_zero AlgebraicGeometry.RelEffCartierDiv.empty_I AlgebraicGeometry.fibrePowOver.proj_comp_assoc AlgebraicGeometry.graphOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.toPoint_comp AlgebraicGeometry.RelEffCartierDiv.toPoint_comp_assoc AlgebraicGeometry.graphOver_fst AlgebraicGeometry.RelEffCartierDiv.ofPoint_I AlgebraicGeometry.graphOver_snd AlgebraicGeometry.graphOver_snd_assoc AlgebraicCurve.SymmetricPowerPackage.mk.sizeOf_spec AlgebraicCurve.SymmetricPowerPackage.mk.injEq AlgebraicGeometry.FGSubalgebra.cocone_ι_app_apply AlgebraicGeometry.RelPicard.fst_toProdSpec AlgebraicGeometry.RelPicard.toProdSpec_fst_assoc AlgebraicGeometry.RelPicard.pointsSubBasepointModule_cons AlgebraicGeometry.RelPicard.pointsSubBasepointModule_nil AlgebraicGeometry.RelPicard.fst_toProdSpec_assoc AlgebraicGeometry.RelPicard.toProdSpec_fst AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.sub_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_restrictGlobalSections AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.add_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.sizeOf_spec AlgebraicGeometry.Scheme.IdealSheafData.coe_resLE AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.smul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_ofLE_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.ideal_range AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zero_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_sectionRestrict AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.comp_app
attribute [-simp] AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.neg_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.id_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_mulRight_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.nsmul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.injEq AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zsmul_app AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.sizeOf_spec AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.injEq AlgebraicCurve.adeleSingle_coe AlgebraicCurve.kaehlerResidueTermKFam_apply AlgebraicCurve.Place.LocalResidueData.mk.injEq AlgebraicCurve.Place.LocalResidueData.mk.sizeOf_spec AlgebraicCurve.Place.placeCompletionIntegersComap_coe AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.sizeOf_spec AlgebraicCurve.Place.mem_simplePoleSubmodule AlgebraicCurve.Place.coe_uniformizerSubring ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.injEq AlgebraicCurve.Place.CoefficientFieldSection.mk.injEq AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.injEq ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.sizeOf_spec AlgebraicCurve.Place.CoefficientFieldSection.mk.sizeOf_spec AlgebraicCurve.Place.poleSubmodule_one AlgebraicCurve.Place.mem_poleSubmodule AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection AlgebraicGeometry.Scheme.Modules.pullbackSection_def AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U
attribute [-simp] AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec
attribute [-simp] ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq TwoChartCech.Mumford.dK_apply TwoChartCech.Mumford.ι0_apply TwoChartCech.Mumford.ι1_apply TwoChartCech.KerCoprod.dK_apply TwoChartCech.KerCoprod.ι1_apply TwoChartCech.KerCoprod.ι0_apply AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app AlgebraicGeometry.RelPicard.algEquivZeroGroupCut_toSubPicCondition AlgebraicGeometry.RelPicard.LocallyOfFinitePresentation₂.stageHom_val AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_hom_app_coe AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_inv_app_coe AlgebraicGeometry.RelPicard.BaseChange.restrict_P AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp AlgebraicGeometry.RelEffCartierDiv.functor_map_fst AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_apply AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_pullbackAlong AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_symm_apply AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp_assoc AlgebraicGeometry.RelEffCartierDiv.supportedIn_top AlgebraicGeometry.RelEffCartierDiv.mem_supportedIn_iff AlgebraicGeometry.RelEffCartierDiv.supportedIn_top_eq AlgebraicGeometry.RelEffCartierDiv.restrictAlong_extendAlong AlgebraicGeometry.RelEffCartierDiv.extendAlong_I AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd AlgebraicGeometry.RelEffCartierDiv.restrictAlong_I AlgebraicGeometry.RelEffCartierDiv.extendAlong_restrictAlong AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst CoherentBaseChange.FibreH0Family.mk.sizeOf_spec CoherentBaseChange.FibreH0Family.mk.injEq AlgebraicCurve.CurveModel.coe_gInf AlgebraicCurve.CurveModel.coe_tInvChart
attribute [-simp] AlgebraicCurve.CurveModel.ιInf_gluedToBase_assoc AlgebraicCurve.CurveModel.ιInf_gluedToBase AlgebraicCurve.CurveModel.primeOfι₀_asIdeal AlgebraicCurve.CurveModel.coe_tChart AlgebraicCurve.CurveModel.ι₀_gluedToBase_assoc AlgebraicCurve.CurveModel.primeOfιInf_asIdeal AlgebraicCurve.CurveModel.ι₀_gluedToBase AlgebraicCurve.CurveModel.coe_parameterSubConst AlgebraicCurve.CurveModel.coe_primeEquivChartPlaces

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.RiemannForm CategoryTheory.MonoidalCategory"

open scoped commutatorElement

noncomputable section

namespace TgTpow

variable {k : Type} [Field k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
variable (L : RelativeGroupLaw k f) (hc : L.IsCommutative)

abbrev H (M₁ M₂ : A.Modules) : Subgroup (thetaGroup f L hc M₁ × thetaGroup f L hc M₂) :=
  MonoidHom.eqLocus
    ((thetaGroup.pt f L hc M₁).comp (MonoidHom.fst (thetaGroup f L hc M₁) (thetaGroup f L hc M₂)))
    ((thetaGroup.pt f L hc M₂).comp (MonoidHom.snd (thetaGroup f L hc M₁) (thetaGroup f L hc M₂)))

def Over {G : Type} [Group G] (M : A.Modules) (π : G →* Multiplicative (L.AlgPoints hc k))
    {C : Type} (S : G → C → Prop) (φ : C → k) : Prop :=
  ∃ α : G →* thetaGroup f L hc M, (∀ g, thetaGroup.pt f L hc M (α g) = π g) ∧
    (∀ g c, S g c → thetaGroup.IsScalarElement f L hc M (α g) (φ c))

def pairHom {G : Type} [Group G] (M₁ M₂ : A.Modules) (π : G →* Multiplicative (L.AlgPoints hc k))
    (α : G →* thetaGroup f L hc M₁) (β : G →* thetaGroup f L hc M₂)
    (hα : ∀ g, thetaGroup.pt f L hc M₁ (α g) = π g) (hβ : ∀ g, thetaGroup.pt f L hc M₂ (β g) = π g) :
    G →* H f L hc M₁ M₂ :=
  (α.prod β).codRestrict _ (fun g => show thetaGroup.pt f L hc M₁ (α g) = thetaGroup.pt f L hc M₂ (β g) by
    rw [hα, hβ])

theorem pairHom_fst {G : Type} [Group G] (M₁ M₂ : A.Modules) (π : G →* Multiplicative (L.AlgPoints hc k))
    (α : G →* thetaGroup f L hc M₁) (β : G →* thetaGroup f L hc M₂)
    (hα : ∀ g, thetaGroup.pt f L hc M₁ (α g) = π g) (hβ : ∀ g, thetaGroup.pt f L hc M₂ (β g) = π g) (g : G) :
    (pairHom f L hc M₁ M₂ π α β hα hβ g).1.1 = α g := rfl

theorem pairHom_snd {G : Type} [Group G] (M₁ M₂ : A.Modules) (π : G →* Multiplicative (L.AlgPoints hc k))
    (α : G →* thetaGroup f L hc M₁) (β : G →* thetaGroup f L hc M₂)
    (hα : ∀ g, thetaGroup.pt f L hc M₁ (α g) = π g) (hβ : ∀ g, thetaGroup.pt f L hc M₂ (β g) = π g) (g : G) :
    (pairHom f L hc M₁ M₂ π α β hα hβ g).1.2 = β g := rfl

theorem tensor_of {G : Type} [Group G] (M₁ M₂ : A.Modules) (π : G →* Multiplicative (L.AlgPoints hc k))
    {C : Type} (S : G → C → Prop) (φ₁ φ₂ : C → k)
    (h₁ : Over f L hc M₁ π S φ₁) (h₂ : Over f L hc M₂ π S φ₂) :
    Over f L hc (M₁ ⊗ M₂) π S (fun c => φ₁ c * φ₂ c) := by
  obtain ⟨α, hα, hαs⟩ := h₁
  obtain ⟨β, hβ, hβs⟩ := h₂
  obtain ⟨τ, τpt, τsc⟩ := thetaGroup.exists_monoidHom_tensor_pt_eq_and_isScalarElement_mul k f L hc M₁ M₂
  refine ⟨τ.comp (pairHom f L hc M₁ M₂ π α β hα hβ), fun g => ?_, fun g c hg => ?_⟩
  · rw [MonoidHom.comp_apply, τpt, pairHom_fst, hα]
  · rw [MonoidHom.comp_apply]
    exact τsc _ _ _ (hαs g c hg) (hβs g c hg)

theorem transport_of {G : Type} [Group G] (M₁ M₂ : A.Modules) (ι : M₁ ≅ M₂)
    (π : G →* Multiplicative (L.AlgPoints hc k)) {C : Type} (S : G → C → Prop) (φ : C → k)
    (h₁ : Over f L hc M₁ π S φ) : Over f L hc M₂ π S φ := by
  obtain ⟨α, hα, hαs⟩ := h₁
  obtain ⟨τ, τpt, τsc⟩ := thetaGroup.exists_mulEquiv_pt_eq_and_isScalarElement_iff_of_iso k f L hc M₁ M₂ ι
  refine ⟨τ.toMonoidHom.comp α, fun g => ?_, fun g c hg => ?_⟩
  · rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, τpt, hα]
  · rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    exact (τsc _ _).1 (hαs g c hg)

theorem over_congr {G : Type} [Group G] (M : A.Modules) (π : G →* Multiplicative (L.AlgPoints hc k))
    {C : Type} (S : G → C → Prop) {φ ψ : C → k} (e : ∀ c, φ c = ψ c) (h : Over f L hc M π S φ) :
    Over f L hc M π S ψ := by
  obtain ⟨α, hα, hαs⟩ := h
  exact ⟨α, hα, fun g c hg => (e c) ▸ hαs g c hg⟩

theorem tensorPower_succ_of_over {G : Type} [Group G] (M : A.Modules) (π : G →* Multiplicative (L.AlgPoints hc k))
    {C : Type} (S : G → C → Prop) (φ : C → k) (h : Over f L hc M π S φ) : ∀ n : ℕ,
    Over f L hc (Scheme.Modules.moduleTensorPower M (n + 1)) π S (fun c => φ c ^ (n + 1))
  | 0 => by
      have h' : Over f L hc (𝟙_ _ ⊗ M) π S φ := transport_of f L hc M (𝟙_ _ ⊗ M) (λ_ M).symm π S φ h
      exact over_congr f L hc _ π S (fun c => (pow_one (φ c)).symm) h'
  | n + 1 => by
      have h' := tensor_of f L hc (Scheme.Modules.moduleTensorPower M (n + 1)) M π S (fun c => φ c ^ (n + 1)) φ
        (tensorPower_succ_of_over M π S φ h n) h
      exact over_congr f L hc _ π S (fun c => (pow_succ (φ c) (n + 1)).symm) h'

theorem exists_tensorPower_hom (M : A.Modules) (n : ℕ) (hn : 1 ≤ n) :
    ∃ ρ : thetaGroup f L hc M →* thetaGroup f L hc (Scheme.Modules.moduleTensorPower M n),
      (∀ g, thetaGroup.pt f L hc (Scheme.Modules.moduleTensorPower M n) (ρ g) = thetaGroup.pt f L hc M g) ∧
      (∀ g c, thetaGroup.IsScalarElement f L hc M g c →
        thetaGroup.IsScalarElement f L hc (Scheme.Modules.moduleTensorPower M n) (ρ g) (c ^ n)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact tensorPower_succ_of_over f L hc M (thetaGroup.pt f L hc M) (fun g c => thetaGroup.IsScalarElement f L hc M g c) (fun c => c)
    ⟨MonoidHom.id _, fun _ => rfl, fun _ _ hg => hg⟩ m

theorem exists_tensorPower_tensor_hom (𝓜 𝓝 : A.Modules) (a b : ℕ) (hab : 1 ≤ a + b) :
    ∃ ρ : H f L hc 𝓜 𝓝 →* thetaGroup f L hc (Scheme.Modules.moduleTensorPower 𝓜 a ⊗ Scheme.Modules.moduleTensorPower 𝓝 b),
      (∀ p, thetaGroup.pt f L hc (Scheme.Modules.moduleTensorPower 𝓜 a ⊗ Scheme.Modules.moduleTensorPower 𝓝 b) (ρ p) =
        thetaGroup.pt f L hc 𝓜 p.1.1) ∧
      (∀ p (c₁ c₂ : k), thetaGroup.IsScalarElement f L hc 𝓜 p.1.1 c₁ → thetaGroup.IsScalarElement f L hc 𝓝 p.1.2 c₂ →
        thetaGroup.IsScalarElement f L hc (Scheme.Modules.moduleTensorPower 𝓜 a ⊗ Scheme.Modules.moduleTensorPower 𝓝 b) (ρ p) (c₁ ^ a * c₂ ^ b)) := by
  let π : H f L hc 𝓜 𝓝 →* Multiplicative (L.AlgPoints hc k) :=
    (thetaGroup.pt f L hc 𝓜).comp ((MonoidHom.fst _ _).comp (H f L hc 𝓜 𝓝).subtype)
  let S : H f L hc 𝓜 𝓝 → k × k → Prop := fun p c =>
    thetaGroup.IsScalarElement f L hc 𝓜 p.1.1 c.1 ∧ thetaGroup.IsScalarElement f L hc 𝓝 p.1.2 c.2
  have h𝓜 : Over f L hc 𝓜 π S (fun c => c.1) :=
    ⟨(MonoidHom.fst _ _).comp (H f L hc 𝓜 𝓝).subtype, fun _ => rfl, fun _ _ hg => hg.1⟩
  have h𝓝 : Over f L hc 𝓝 π S (fun c => c.2) :=
    ⟨(MonoidHom.snd _ _).comp (H f L hc 𝓜 𝓝).subtype, fun p => p.2.symm, fun _ _ hg => hg.2⟩

  suffices hO : Over f L hc (Scheme.Modules.moduleTensorPower 𝓜 a ⊗ Scheme.Modules.moduleTensorPower 𝓝 b) π S (fun c => c.1 ^ a * c.2 ^ b) by
    obtain ⟨ρ, hρ, hρs⟩ := hO
    exact ⟨ρ, hρ, fun p c₁ c₂ h₁ h₂ => hρs p (c₁, c₂) ⟨h₁, h₂⟩⟩
  rcases Nat.eq_zero_or_pos a with ha | ha
  ·
    subst ha
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    have hB := tensorPower_succ_of_over f L hc 𝓝 π S (fun c => c.2) h𝓝 b'
    have hT := transport_of f L hc _ (𝟙_ _ ⊗ Scheme.Modules.moduleTensorPower 𝓝 (b' + 1)) (λ_ _).symm π S _ hB
    exact over_congr f L hc _ π S (fun c => by simp only [pow_zero, one_mul]) hT
  rcases Nat.eq_zero_or_pos b with hb | hb
  ·
    subst hb
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    have hA := tensorPower_succ_of_over f L hc 𝓜 π S (fun c => c.1) h𝓜 a'
    have hT := transport_of f L hc _ (Scheme.Modules.moduleTensorPower 𝓜 (a' + 1) ⊗ 𝟙_ _) (ρ_ _).symm π S _ hA
    exact over_congr f L hc _ π S (fun c => by simp only [pow_zero, mul_one]) hT
  · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    exact tensor_of f L hc _ _ π S _ _ (tensorPower_succ_of_over f L hc 𝓜 π S (fun c => c.1) h𝓜 a')
      (tensorPower_succ_of_over f L hc 𝓝 π S (fun c => c.2) h𝓝 b')

end TgTpow

namespace CommutatorLevelPairing

variable {k : Type} [Field k] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of k)} (L : RelativeGroupLaw k f)

theorem inv_natural {T T' : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of k)) (t' : T' ⟶ Spec (CommRingCat.of k))
    (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (x : SchemeHomOver t f) :
    schemeHomOverComp ψ hψ (L.inv t x) = L.inv t' (schemeHomOverComp ψ hψ x) := by
  letI := L.pointGroup t'
  have h : schemeHomOverComp ψ hψ (L.inv t x) * schemeHomOverComp ψ hψ x = 1 := by
    change L.mul t' _ _ = L.one t'
    rw [← L.mul_natural t t' ψ hψ, L.inv_mul_cancel, L.one_natural t t' ψ hψ]
  exact eq_inv_of_mul_eq_one_left h

theorem mapPt_schemeNsmul (m : ℕ) {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of k)) (P : SchemeHomOver t f) :
    CerednikDrinfeld.QM.mapPt (L.schemeNsmul m) (L.schemeNsmul_over m) P = L.nsmul t m P := by
  have h := L.nsmul_natural f t P.1 P.2 m (RelativeGroupLaw.idPoint (f := f))
  have h2 : schemeHomOverComp P.1 P.2 (RelativeGroupLaw.idPoint (f := f)) = P := Subtype.ext (Category.comp_id _)
  rw [h2] at h
  rw [← h]
  rfl

theorem mapPt_negMor {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of k)) (P : SchemeHomOver t f) :
    CerednikDrinfeld.QM.mapPt (Polarisation.negMor f L) (Polarisation.negMor_over f L) P = L.inv t P := by
  have h := inv_natural L f t P.1 P.2 (Polarisation.idPt f)
  have h2 : schemeHomOverComp P.1 P.2 (Polarisation.idPt f) = P := Subtype.ext (Category.comp_id _)
  rw [h2] at h
  rw [← h]
  rfl

theorem hφpt_nsmul (hc : L.IsCommutative) (m : ℕ) (z : Multiplicative (L.AlgPoints hc k)) :
    RelativeGroupLaw.AlgPoints.toPoint (Multiplicative.toAdd (powMonoidHom m z)) =
      CerednikDrinfeld.QM.mapPt (L.schemeNsmul m) (L.schemeNsmul_over m)
        (RelativeGroupLaw.AlgPoints.toPoint (Multiplicative.toAdd z)) := by
  rw [mapPt_schemeNsmul, powMonoidHom_apply, toAdd_pow, RelativeGroupLaw.AlgPoints.toPoint_nsmul]

theorem hφpt_neg (hc : L.IsCommutative) (z : Multiplicative (L.AlgPoints hc k)) :
    RelativeGroupLaw.AlgPoints.toPoint (Multiplicative.toAdd (invMonoidHom z)) =
      CerednikDrinfeld.QM.mapPt (Polarisation.negMor f L) (Polarisation.negMor_over f L)
        (RelativeGroupLaw.AlgPoints.toPoint (Multiplicative.toAdd z)) := by
  rw [mapPt_negMor, invMonoidHom_apply, toAdd_inv, RelativeGroupLaw.AlgPoints.toPoint_neg]

theorem isInvertible_of_iso {M N : A.Modules} (e : M ≅ N) (hM : Scheme.Modules.IsInvertible M) :
    Scheme.Modules.IsInvertible N := by
  refine ⟨fun x => ?_⟩
  obtain ⟨U, hxU, ⟨eU⟩⟩ := hM.1 x
  exact ⟨U, hxU, ⟨((Scheme.Modules.pullback U.ι).mapIso e).symm ≪≫ eU⟩⟩

def tensorPowPullbackIso {X Y : Scheme.{0}} (φ : X ⟶ Y) (M : Y.Modules) :
    ∀ n : ℕ, (Scheme.Modules.pullback φ).obj (Scheme.Modules.moduleTensorPower M n) ≅ Scheme.Modules.moduleTensorPower ((Scheme.Modules.pullback φ).obj M) n
  | 0 => Scheme.Modules.pullbackTensorUnitObjIso φ
  | n + 1 => Scheme.Modules.pullbackTensorObjIso φ (Scheme.Modules.moduleTensorPower M n) M ≪≫ (tensorPowPullbackIso φ M n ⊗ᵢ Iso.refl _)

def tensorPowCongrOfIso {X : Scheme.{0}} {M N : X.Modules} (e : M ≅ N) : ∀ n : ℕ, Scheme.Modules.moduleTensorPower M n ≅ Scheme.Modules.moduleTensorPower N n
  | 0 => Iso.refl _
  | n + 1 => tensorPowCongrOfIso e n ⊗ᵢ e

theorem nonempty_iso_pullback_schemeNsmul_tensorPow_tensor
    (k : Type) [Field k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (𝓛₀ : A.Modules) (a b m : ℕ) :
    Nonempty ((Scheme.Modules.pullback (L.schemeNsmul m)).obj
        (Scheme.Modules.moduleTensorPower 𝓛₀ a ⊗ Scheme.Modules.moduleTensorPower ((Scheme.Modules.pullback (Polarisation.negMor f L)).obj 𝓛₀) b) ≅
      Scheme.Modules.moduleTensorPower ((Scheme.Modules.pullback (L.schemeNsmul m)).obj 𝓛₀) a ⊗
        Scheme.Modules.moduleTensorPower ((Scheme.Modules.pullback (Polarisation.negMor f L)).obj
          ((Scheme.Modules.pullback (L.schemeNsmul m)).obj 𝓛₀)) b) := by

  let inner : (Scheme.Modules.pullback (L.schemeNsmul m)).obj ((Scheme.Modules.pullback (Polarisation.negMor f L)).obj 𝓛₀) ≅
      (Scheme.Modules.pullback (Polarisation.negMor f L)).obj ((Scheme.Modules.pullback (L.schemeNsmul m)).obj 𝓛₀) :=
    (Scheme.Modules.pullbackComp (L.schemeNsmul m) (Polarisation.negMor f L)).app 𝓛₀ ≪≫
      (Scheme.Modules.pullbackCongr (Polarisation.schemeNsmul_comp_negMor L hc m)).app 𝓛₀ ≪≫
      ((Scheme.Modules.pullbackComp (Polarisation.negMor f L) (L.schemeNsmul m)).app 𝓛₀).symm
  exact ⟨Scheme.Modules.pullbackTensorObjIso _ _ _ ≪≫
    (tensorPowPullbackIso (L.schemeNsmul m) 𝓛₀ a ⊗ᵢ
      (tensorPowPullbackIso (L.schemeNsmul m) _ b ≪≫ tensorPowCongrOfIso inner b))⟩

theorem exists_lift_pullback_schemeNsmul
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓛₀ : A.Modules) (h𝓛₀ : Scheme.Modules.IsInvertible 𝓛₀) (m : ℕ) (z₁ : L.AlgPoints hc k)
    (hz : m • (m • z₁) = 0) :
    ∃ G : RiemannForm.thetaGroup f L hc ((Scheme.Modules.pullback (L.schemeNsmul m)).obj 𝓛₀),
      RiemannForm.thetaGroup.pt f L hc _ G = Multiplicative.ofAdd z₁ := by
  obtain ⟨β⟩ := RiemannForm.nonempty_pullback_schemeNsmul_pullback_translation_iso k f L hc hA 𝓛₀ h𝓛₀ m (m • z₁) hz
  have hcomm := (RiemannForm.schemeNsmul_mul_and_translation_comp_schemeNsmul k f L hc m m z₁).2
  let φ : (Scheme.Modules.pullback (RiemannForm.translation f L (RelativeGroupLaw.AlgPoints.toPoint z₁))).obj
      ((Scheme.Modules.pullback (L.schemeNsmul m)).obj 𝓛₀) ≅ (Scheme.Modules.pullback (L.schemeNsmul m)).obj 𝓛₀ :=
    (Scheme.Modules.pullbackComp (RiemannForm.translation f L (RelativeGroupLaw.AlgPoints.toPoint z₁)) (L.schemeNsmul m)).app 𝓛₀ ≪≫
      (Scheme.Modules.pullbackCongr hcomm).app 𝓛₀ ≪≫
      ((Scheme.Modules.pullbackComp (L.schemeNsmul m)
        (RiemannForm.translation f L (RelativeGroupLaw.AlgPoints.toPoint (m • z₁)))).app 𝓛₀).symm ≪≫ β
  exact ⟨RiemannForm.thetaGroup.liftOfIso f L hc _ z₁ φ, RiemannForm.thetaGroup.pt_liftOfIso f L hc _ z₁ φ⟩

theorem exists_monoidHom_tensorPow_tensor_isScalarElement (k : Type) [Field k] {A : Scheme.{0}}
    (f : A ⟶ Spec (CommRingCat.of k)) (L : RelativeGroupLaw k f) (hc : L.IsCommutative)
    (M₁ M₂ : A.Modules) (a b : ℕ) (hab : 1 ≤ a + b) :
    ∃ τ : MonoidHom.eqLocus
          ((thetaGroup.pt f L hc M₁).comp (MonoidHom.fst (thetaGroup f L hc M₁) (thetaGroup f L hc M₂)))
          ((thetaGroup.pt f L hc M₂).comp (MonoidHom.snd (thetaGroup f L hc M₁) (thetaGroup f L hc M₂))) →*
        thetaGroup f L hc (Scheme.Modules.moduleTensorPower M₁ a ⊗ Scheme.Modules.moduleTensorPower M₂ b),
      (∀ p, thetaGroup.pt f L hc _ (τ p) = thetaGroup.pt f L hc M₁ p.1.1) ∧
      (∀ p (c₁ c₂ : k), thetaGroup.IsScalarElement f L hc M₁ p.1.1 c₁ → thetaGroup.IsScalarElement f L hc M₂ p.1.2 c₂ →
        thetaGroup.IsScalarElement f L hc _ (τ p) (c₁ ^ a * c₂ ^ b)) := by
  exact TgTpow.exists_tensorPower_tensor_hom f L hc M₁ M₂ a b hab

theorem comm_inv_inv {G : Type} [Group G] (Z : Subgroup G) (hZ : Z ≤ Subgroup.center G)
    (hcomm : ∀ g h : G, ⁅g, h⁆ ∈ Z) (g h : G) : ⁅g⁻¹, h⁻¹⁆ = ⁅g, h⁆ := by
  obtain ⟨-, hmulL, hmulR, -, -, -⟩ :=
    Subgroup.commutatorElement_eq_and_mul_and_pow_of_forall_commutatorElement_mem_of_le_center Z hZ hcomm
  have h1 : ⁅g⁻¹, h⁻¹⁆ * ⁅g, h⁻¹⁆ = 1 := by rw [← hmulL, inv_mul_cancel, commutatorElement_one_left]
  have h2 : ⁅g, h⁻¹⁆ * ⁅g, h⁆ = 1 := by rw [← hmulR, inv_mul_cancel, commutatorElement_one_right]
  rw [eq_inv_of_mul_eq_one_left h1, eq_inv_of_mul_eq_one_left h2, inv_inv]

theorem isScalarElement_pow (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}}
    (f : A ⟶ Spec (CommRingCat.of k)) (L : RelativeGroupLaw k f) (hc : L.IsCommutative)
    (hA : AbelianSchemePropertyBundle k f) (M : A.Modules) (hM : Scheme.Modules.IsInvertible M)
    (g : thetaGroup f L hc M) (e : k) (hg : thetaGroup.IsScalarElement f L hc M g e) (n : ℕ) :
    thetaGroup.IsScalarElement f L hc M (g ^ n) (e ^ n) := by
  obtain ⟨-, hmul, hone, -⟩ := thetaGroup.existsUnique_isScalarElement_and_isScalarElement_mul k f L hc hA M hM
  induction n with
  | zero => simpa using hone
  | succ n ih => rw [pow_succ, pow_succ]; exact hmul _ _ _ _ ih hg

end CommutatorLevelPairing

open CommutatorLevelPairing in
theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (g : ℕ) (hdim : ∀ s : ↥(Spec (CommRingCat.of k)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = g)
    (𝓛 𝓛₀ : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) (h𝓛₀ : Scheme.Modules.IsInvertible 𝓛₀)
    (a b : ℕ) (hab : 1 ≤ a + b) (hm : ((a + b : ℕ) : k) ≠ 0)
    (ι : 𝓛 ≅ Scheme.Modules.moduleTensorPower 𝓛₀ a ⊗ Scheme.Modules.moduleTensorPower ((Scheme.Modules.pullback (Polarisation.negMor f L)).obj 𝓛₀) b)
    (g₁ g₂ : thetaGroup f L hc 𝓛)
    (hP : (a + b) • Multiplicative.toAdd (thetaGroup.pt f L hc 𝓛 g₁) = 0)
    (hQ : (a + b) • Multiplicative.toAdd (thetaGroup.pt f L hc 𝓛 g₂) = 0)
    (c : k) (h : thetaGroup.IsScalarElement f L hc 𝓛 ⁅g₁, g₂⁆ c) :
    IsLevelPairingValue f L 𝓛₀ (a + b)
      (RelativeGroupLaw.AlgPoints.toPoint (Multiplicative.toAdd (thetaGroup.pt f L hc 𝓛 g₁)))
      (RelativeGroupLaw.AlgPoints.toPoint (Multiplicative.toAdd (thetaGroup.pt f L hc 𝓛 g₂))) c := by
  classical

  set x := Multiplicative.toAdd (thetaGroup.pt f L hc 𝓛 g₁) with hx
  set y := Multiplicative.toAdd (thetaGroup.pt f L hc 𝓛 g₂) with hy
  obtain ⟨x₁, hx₁⟩ := RelativeGroupLaw.AlgPoints.exists_nsmul_eq_of_isAlgClosed k f L hc hA (a + b) hm x
  obtain ⟨y₁, hy₁⟩ := RelativeGroupLaw.AlgPoints.exists_nsmul_eq_of_isAlgClosed k f L hc hA (a + b) hm y

  let 𝓜 : A.Modules := (Scheme.Modules.pullback (L.schemeNsmul (a + b))).obj 𝓛₀
  let 𝓜n : A.Modules := (Scheme.Modules.pullback (Polarisation.negMor f L)).obj 𝓜
  let 𝓝 : A.Modules := Scheme.Modules.moduleTensorPower 𝓜 a ⊗ Scheme.Modules.moduleTensorPower 𝓜n b
  have h𝓜 : Scheme.Modules.IsInvertible 𝓜 := h𝓛₀.pullback _
  have h𝓜n : Scheme.Modules.IsInvertible 𝓜n := h𝓜.pullback _
  obtain ⟨ιPB⟩ := nonempty_iso_pullback_schemeNsmul_tensorPow_tensor k f L hc 𝓛₀ a b (a + b)
  let ιm : (Scheme.Modules.pullback (L.schemeNsmul (a + b))).obj 𝓛 ≅ 𝓝 :=
    (Scheme.Modules.pullback (L.schemeNsmul (a + b))).mapIso ι ≪≫ ιPB
  have h𝓝 : Scheme.Modules.IsInvertible 𝓝 := isInvertible_of_iso ιm (h𝓛.pullback _)

  obtain ⟨Ψ, hΨpt, hΨsc⟩ := thetaGroup.exists_monoidHom_pullback_pt_eq_and_isScalarElement k f f L hc L hc
    (L.schemeNsmul (a + b)) (L.schemeNsmul_over (a + b))
    (fun t P Q => RelativeGroupLaw.mapPt_schemeNsmul_mul L hc (a + b) t P Q)
    (powMonoidHom (a + b)) (hφpt_nsmul L hc (a + b)) 𝓛
  have hp₁ : (g₁, Multiplicative.ofAdd x₁) ∈ MonoidHom.eqLocus
      ((thetaGroup.pt f L hc 𝓛).comp (MonoidHom.fst _ (Multiplicative (L.AlgPoints hc k))))
      ((powMonoidHom (a + b)).comp (MonoidHom.snd (thetaGroup f L hc 𝓛) _)) := by
    show thetaGroup.pt f L hc 𝓛 g₁ = (Multiplicative.ofAdd x₁) ^ (a + b)
    rw [← ofAdd_nsmul, hx₁, hx, ofAdd_toAdd]
  have hp₂ : (g₂, Multiplicative.ofAdd y₁) ∈ MonoidHom.eqLocus
      ((thetaGroup.pt f L hc 𝓛).comp (MonoidHom.fst _ (Multiplicative (L.AlgPoints hc k))))
      ((powMonoidHom (a + b)).comp (MonoidHom.snd (thetaGroup f L hc 𝓛) _)) := by
    show thetaGroup.pt f L hc 𝓛 g₂ = (Multiplicative.ofAdd y₁) ^ (a + b)
    rw [← ofAdd_nsmul, hy₁, hy, ofAdd_toAdd]
  let p₁ : ↥(MonoidHom.eqLocus
      ((thetaGroup.pt f L hc 𝓛).comp (MonoidHom.fst _ (Multiplicative (L.AlgPoints hc k))))
      ((powMonoidHom (a + b)).comp (MonoidHom.snd (thetaGroup f L hc 𝓛) _))) := ⟨_, hp₁⟩
  let p₂ : ↥(MonoidHom.eqLocus
      ((thetaGroup.pt f L hc 𝓛).comp (MonoidHom.fst _ (Multiplicative (L.AlgPoints hc k))))
      ((powMonoidHom (a + b)).comp (MonoidHom.snd (thetaGroup f L hc 𝓛) _))) := ⟨_, hp₂⟩
  have hcomm₁ : thetaGroup.IsScalarElement f L hc _ ⁅Ψ p₁, Ψ p₂⁆ c := by
    rw [← map_commutatorElement]
    refine hΨsc ⁅p₁, p₂⁆ c ?_ ?_
    · exact h
    · show ⁅Multiplicative.ofAdd x₁, Multiplicative.ofAdd y₁⁆ = 1
      exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)

  obtain ⟨τ, hτpt, hτsc⟩ := thetaGroup.exists_mulEquiv_pt_eq_and_isScalarElement_iff_of_iso k f L hc _ 𝓝 ιm
  have hcomm₂ : thetaGroup.IsScalarElement f L hc 𝓝 ⁅τ (Ψ p₁), τ (Ψ p₂)⁆ c := by
    rw [← map_commutatorElement]; exact (hτsc _ c).mp hcomm₁

  have hxx : (a + b) • ((a + b) • x₁) = 0 := by rw [hx₁]; exact hP
  have hyy : (a + b) • ((a + b) • y₁) = 0 := by rw [hy₁]; exact hQ
  obtain ⟨Gx, hGx⟩ := exists_lift_pullback_schemeNsmul k f L hc hA 𝓛₀ h𝓛₀ (a + b) x₁ hxx
  obtain ⟨Gy, hGy⟩ := exists_lift_pullback_schemeNsmul k f L hc hA 𝓛₀ h𝓛₀ (a + b) y₁ hyy
  obtain ⟨Gnx, hGnx⟩ := exists_lift_pullback_schemeNsmul k f L hc hA 𝓛₀ h𝓛₀ (a + b) (-x₁)
    (by rw [smul_neg, smul_neg, hxx, neg_zero])
  obtain ⟨Gny, hGny⟩ := exists_lift_pullback_schemeNsmul k f L hc hA 𝓛₀ h𝓛₀ (a + b) (-y₁)
    (by rw [smul_neg, smul_neg, hyy, neg_zero])

  obtain ⟨Ψn, hΨnpt, hΨnsc⟩ := thetaGroup.exists_monoidHom_pullback_pt_eq_and_isScalarElement k f f L hc L hc
    (Polarisation.negMor f L) (Polarisation.negMor_over f L)
    (fun t P Q => Polarisation.mapPt_negMor_mul L hc t P Q)
    invMonoidHom (hφpt_neg L hc) 𝓜
  have hq₁ : (Gnx, Multiplicative.ofAdd x₁) ∈ MonoidHom.eqLocus
      ((thetaGroup.pt f L hc 𝓜).comp (MonoidHom.fst _ (Multiplicative (L.AlgPoints hc k))))
      (invMonoidHom.comp (MonoidHom.snd (thetaGroup f L hc 𝓜) _)) := by
    show thetaGroup.pt f L hc 𝓜 Gnx = (Multiplicative.ofAdd x₁)⁻¹
    rw [hGnx, ofAdd_neg]
  have hq₂ : (Gny, Multiplicative.ofAdd y₁) ∈ MonoidHom.eqLocus
      ((thetaGroup.pt f L hc 𝓜).comp (MonoidHom.fst _ (Multiplicative (L.AlgPoints hc k))))
      (invMonoidHom.comp (MonoidHom.snd (thetaGroup f L hc 𝓜) _)) := by
    show thetaGroup.pt f L hc 𝓜 Gny = (Multiplicative.ofAdd y₁)⁻¹
    rw [hGny, ofAdd_neg]
  let q₁ : ↥(MonoidHom.eqLocus
      ((thetaGroup.pt f L hc 𝓜).comp (MonoidHom.fst _ (Multiplicative (L.AlgPoints hc k))))
      (invMonoidHom.comp (MonoidHom.snd (thetaGroup f L hc 𝓜) _))) := ⟨_, hq₁⟩
  let q₂ : ↥(MonoidHom.eqLocus
      ((thetaGroup.pt f L hc 𝓜).comp (MonoidHom.fst _ (Multiplicative (L.AlgPoints hc k))))
      (invMonoidHom.comp (MonoidHom.snd (thetaGroup f L hc 𝓜) _))) := ⟨_, hq₂⟩

  obtain ⟨ρ, hρpt, hρsc⟩ := exists_monoidHom_tensorPow_tensor_isScalarElement k f L hc 𝓜 𝓜n a b hab
  have hr₁ : (Gx, Ψn q₁) ∈ MonoidHom.eqLocus
      ((thetaGroup.pt f L hc 𝓜).comp (MonoidHom.fst _ (thetaGroup f L hc 𝓜n)))
      ((thetaGroup.pt f L hc 𝓜n).comp (MonoidHom.snd (thetaGroup f L hc 𝓜) _)) := by
    show thetaGroup.pt f L hc 𝓜 Gx = thetaGroup.pt f L hc 𝓜n (Ψn q₁)
    rw [hGx, hΨnpt]
  have hr₂ : (Gy, Ψn q₂) ∈ MonoidHom.eqLocus
      ((thetaGroup.pt f L hc 𝓜).comp (MonoidHom.fst _ (thetaGroup f L hc 𝓜n)))
      ((thetaGroup.pt f L hc 𝓜n).comp (MonoidHom.snd (thetaGroup f L hc 𝓜) _)) := by
    show thetaGroup.pt f L hc 𝓜 Gy = thetaGroup.pt f L hc 𝓜n (Ψn q₂)
    rw [hGy, hΨnpt]
  let r₁ : ↥(MonoidHom.eqLocus
      ((thetaGroup.pt f L hc 𝓜).comp (MonoidHom.fst _ (thetaGroup f L hc 𝓜n)))
      ((thetaGroup.pt f L hc 𝓜n).comp (MonoidHom.snd (thetaGroup f L hc 𝓜) _))) := ⟨_, hr₁⟩
  let r₂ : ↥(MonoidHom.eqLocus
      ((thetaGroup.pt f L hc 𝓜).comp (MonoidHom.fst _ (thetaGroup f L hc 𝓜n)))
      ((thetaGroup.pt f L hc 𝓜n).comp (MonoidHom.snd (thetaGroup f L hc 𝓜) _))) := ⟨_, hr₂⟩

  obtain ⟨hZ𝓝, hC𝓝⟩ := thetaGroup.ker_pt_le_center_and_commutatorElement_mem_ker k f L hc hA 𝓝 h𝓝
  obtain ⟨hsame𝓝, -, -, -, -, -⟩ :=
    Subgroup.commutatorElement_eq_and_mul_and_pow_of_forall_commutatorElement_mem_of_le_center _ hZ𝓝 hC𝓝
  have e₁ : thetaGroup.pt f L hc 𝓝 (τ (Ψ p₁)) = Multiplicative.ofAdd x₁ := by rw [hτpt, hΨpt]
  have e₂ : thetaGroup.pt f L hc 𝓝 (τ (Ψ p₂)) = Multiplicative.ofAdd y₁ := by rw [hτpt, hΨpt]
  have e₃ : thetaGroup.pt f L hc 𝓝 (ρ r₁) = Multiplicative.ofAdd x₁ := by rw [hρpt]; exact hGx
  have e₄ : thetaGroup.pt f L hc 𝓝 (ρ r₂) = Multiplicative.ofAdd y₁ := by rw [hρpt]; exact hGy
  have hk₁ : (τ (Ψ p₁))⁻¹ * ρ r₁ ∈ (thetaGroup.pt f L hc 𝓝).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, e₁, e₃, inv_mul_cancel]
  have hk₂ : (τ (Ψ p₂))⁻¹ * ρ r₂ ∈ (thetaGroup.pt f L hc 𝓝).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, e₂, e₄, inv_mul_cancel]
  have hKeq : ⁅τ (Ψ p₁), τ (Ψ p₂)⁆ = ⁅ρ r₁, ρ r₂⁆ := hsame𝓝 _ _ _ _ hk₁ hk₂
  have hcomm₃ : thetaGroup.IsScalarElement f L hc 𝓝 ⁅ρ r₁, ρ r₂⁆ c := hKeq ▸ hcomm₂

  obtain ⟨hZ𝓜, hC𝓜⟩ := thetaGroup.ker_pt_le_center_and_commutatorElement_mem_ker k f L hc hA 𝓜 h𝓜
  obtain ⟨huniq𝓜, -, -, -⟩ := thetaGroup.existsUnique_isScalarElement_and_isScalarElement_mul k f L hc hA 𝓜 h𝓜
  obtain ⟨e, he, -⟩ := huniq𝓜 ⁅Gx, Gy⁆ (hC𝓜 Gx Gy)
  have hnn : ⁅Gnx, Gny⁆ = ⁅Gx, Gy⁆ := by
    obtain ⟨hsame𝓜, -, -, -, -, -⟩ :=
      Subgroup.commutatorElement_eq_and_mul_and_pow_of_forall_commutatorElement_mem_of_le_center _ hZ𝓜 hC𝓜
    have hk₃ : Gnx⁻¹ * Gx⁻¹ ∈ (thetaGroup.pt f L hc 𝓜).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_inv, hGnx, hGx, ofAdd_neg, inv_mul_cancel]
    have hk₄ : Gny⁻¹ * Gy⁻¹ ∈ (thetaGroup.pt f L hc 𝓜).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_inv, hGny, hGy, ofAdd_neg, inv_mul_cancel]
    rw [hsame𝓜 Gnx Gx⁻¹ Gny Gy⁻¹ hk₃ hk₄, comm_inv_inv _ hZ𝓜 hC𝓜]
  have heneg : thetaGroup.IsScalarElement f L hc 𝓜n ⁅Ψn q₁, Ψn q₂⁆ e := by
    rw [← map_commutatorElement]
    refine hΨnsc ⁅q₁, q₂⁆ e ?_ ?_
    · show thetaGroup.IsScalarElement f L hc 𝓜 ⁅Gnx, Gny⁆ e
      rw [hnn]; exact he
    · show ⁅Multiplicative.ofAdd x₁, Multiplicative.ofAdd y₁⁆ = 1
      exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)
  have hK : thetaGroup.IsScalarElement f L hc 𝓝 ⁅ρ r₁, ρ r₂⁆ (e ^ a * e ^ b) := by
    rw [← map_commutatorElement]
    exact hρsc ⁅r₁, r₂⁆ e e he heneg

  obtain ⟨huniq𝓝, -, -, -⟩ := thetaGroup.existsUnique_isScalarElement_and_isScalarElement_mul k f L hc hA 𝓝 h𝓝
  have hce : c = e ^ (a + b) := by
    rw [pow_add]; exact (huniq𝓝 _ (hC𝓝 _ _)).unique hcomm₃ hK

  have hxT : translation f L (RelativeGroupLaw.AlgPoints.toPoint x) ≫ L.schemeNsmul (a + b) = L.schemeNsmul (a + b) :=
    translation_comp_schemeNsmul_of_nsmul_eq_zero k f L hc x (a + b) hP
  have hLL : ⁅levelLift f L hc 𝓛₀ (a + b) x hxT, Gy⁆ = ⁅Gx, Gy⁆ ^ (a + b) := by
    obtain ⟨hsame𝓜, -, -, -, -, hpow⟩ :=
      Subgroup.commutatorElement_eq_and_mul_and_pow_of_forall_commutatorElement_mem_of_le_center _ hZ𝓜 hC𝓜
    have hk₅ : (levelLift f L hc 𝓛₀ (a + b) x hxT)⁻¹ * Gx ^ (a + b) ∈ (thetaGroup.pt f L hc 𝓜).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_pow, pt_levelLift, hGx, ← ofAdd_nsmul, hx₁, inv_mul_cancel]
    have hk₆ : Gy⁻¹ * Gy ∈ (thetaGroup.pt f L hc 𝓜).ker := by rw [inv_mul_cancel]; exact one_mem _
    rw [hsame𝓜 (levelLift f L hc 𝓛₀ (a + b) x hxT) (Gx ^ (a + b)) Gy Gy hk₅ hk₆, (hpow Gx Gy (a + b)).1]
  have hscal : thetaGroup.IsScalarElement f L hc 𝓜 ⁅levelLift f L hc 𝓛₀ (a + b) x hxT, Gy⁆ c := by
    rw [hLL, hce]; exact isScalarElement_pow k f L hc hA 𝓜 h𝓜 _ e he (a + b)

  have key := (thetaGroup.isLevelPairingValue_of_isScalarElement_commutatorElement_levelLift k f L hc 𝓛₀ (a + b) x hxT c).1
    Gy hscal
  rwa [hGy, toAdd_ofAdd, hy₁] at key
end
end RiemannThetaCommutatorLevelPairing
end FermatProofs
end
section
attribute [-instance] CerednikDrinfeld.ShimuraCurveModel.instFieldComplex CerednikDrinfeld.ShimuraCurveModel.isCurveOverC CerednikDrinfeld.ShimuraCurveModel.essFiniteTypeF CerednikDrinfeld.ShimuraCurveModel.instFieldF CerednikDrinfeld.ShimuraCurveModel.instAlgebraGeometric CerednikDrinfeld.ShimuraCurveModel.instAlgebraOverComplex CerednikDrinfeld.ShimuraCurveModel.instFieldGeometric CerednikDrinfeld.ShimuraCurveModel.essFiniteTypeC CerednikDrinfeld.ShimuraCurveModel.instFiniteTors CerednikDrinfeld.ShimuraCurveModel.isCurveOverF CerednikDrinfeld.ShimuraCurveModel.essFiniteTypeBar CerednikDrinfeld.ShimuraCurveModel.isCurveOverBar CerednikDrinfeld.ShimuraCurveModel.instAlgebraF IsDedekindDomain.HeightOneSpectrum.instAlgebraRatAdicCompletion IsDedekindDomain.HeightOneSpectrum.instModuleRatAdicCompletion AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Divisor.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instSMulAlgEquiv AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Pic0.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instMulActionAlgEquiv AlgebraicCurve.Pic0.instSMulAlgEquiv AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor AlgebraicCurve.Pic0.instModuleZModTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instSMulTorsion AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup AlgebraicCurve.IsCurveOver.instNontrivialKaehler AlgebraicCurve.IsCurveOver.instFreeKaehler AlgebraicCurve.IsCurveOver.toHasPrincipalDivisors AlgebraicCurve.IsCurveOver.instFiniteResidue CerednikDrinfeld.TwoPlaceTorsionDatum.instAddCommGroup CerednikDrinfeld.TwoPlaceTorsionDatum.instFinite
attribute [-instance] CerednikDrinfeld.JPrimeTorsionDatum.instAddCommGroup CerednikDrinfeld.JPrimeTorsionDatum.instFinite PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA
attribute [-instance] TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.SmoothOfRelativeDimension.fiberToSpecResidueField AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd AlgebraicGeometry.SmoothOfRelativeDimension.pullback_fst AlgebraicGeometry.SmoothOfRelativeDimension.smooth_one AlgebraicGeometry.SmoothProperCurve.isIntegral_pullback_Spec_field AlgebraicGeometry.IsProper.fiberToSpecResidueField AlgebraicCurve.CurveModel.isProper AlgebraicCurve.CurveModel.isIntegral AlgebraicCurve.CurveModel.smooth AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsLocallyInjectiveFunUliftYonedaGluedToSheaf AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsLocallySurjectiveFunUliftYonedaGluedToSheafOfIsLocallySurjectiveZariskiTopologyDescFunctorOppositeType AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsOpenImmersionToGlued AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsIsoSheafZariskiTopologyTypeUliftYonedaGluedToSheaf AlgebraicGeometry.RelPicard.instIsOpenImmersionToGlued AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.RationalFunctionField.instNontrivialSubtypeUnitsWithZeroMultiplicativeIntMemSubgroupValueGroupRatFuncValuationInftyValuation_definitions PresheafOfModules.ExteriorPower.instModulePresheafAb
attribute [-instance] AlgebraicGeometry.RelEffCartierDiv.subsingleton_of_degree_zero AlgebraicGeometry.RelEffCartierDiv.isIso_subschemeIota_snd_of_degree_one AlgebraicGeometry.isIso_ker_graphOver_subschemeIota_snd AlgebraicGeometry.isClosedImmersion_graphOver AlgebraicGeometry.FGSubalgebra.instIsDirectedLe AlgebraicGeometry.FGSubalgebra.instQuasiSeparatedSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsCofilteredOpposite AlgebraicGeometry.FGSubalgebra.instIsAffineObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instNonempty AlgebraicGeometry.FGSubalgebra.instNonemptySubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instCompactSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsDirectedSubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instIsAffineHomMapOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsFiltered AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instNeg AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulInt AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAddCommGroup AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAdd AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSub AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulNat AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instZero AlgebraicCurve.instHasLocalResidue_of_hasCanonicalLocalResidueK AlgebraicCurve.instHasCanonicalLocalResidueK_of_hasCanonicalLocalResidueKStar AlgebraicCurve.Place.finiteDimensional_adicCompletion instAlgebraSubtypeMemValuationSubring AlgebraicCurve.Place.isScalarTower_integers_integers ModularCurve.TateResidue.instAlgebraKAdicCompletionIntegers AlgebraicCurve.Place.continuousSMul_adicCompletionComap AlgebraicCurve.Place.isScalarTower_integers_completion IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.adicCompletion.instDimensionLEOneSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.instLiesOverSubtypeAdicCompletionMemValuationSubringAdicCompletionIntegersCompletionIdealAsIdeal IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsPrincipalIdealRingSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt IsDedekindDomain.HeightOneSpectrum.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicCompletionV_algebraicGeometry AlgebraicCurve.instHasCanonicalLocalResidueK AlgebraicCurve.Place.instAlgebra_restrictResidueField AlgebraicCurve.Place.instIsScalarTower_restrictResidueField
attribute [-instance] AlgebraicCurve.instHasLocalResidue AlgebraicCurve.HasSeparableResidue.of_perfectField_of_isCurveOver AlgebraicCurve.HasSeparableResidue.of_perfectField AlgebraicCurve.Place.instIsLocalHom_restrictSubringHom AlgebraicCurve.instHasCanonicalLocalResidueKStar ModularCurve.CanonicalLocalResidue.isLocalRing_completion SheafOfModules.isIso_ihomModelToIhom AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module
attribute [-instance] ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicGeometry.FGSubalgebra.tensorStage_directedSystem AlgebraicGeometry.RelEffCartierDiv.isClosedImmersion_subschemeι_resProdMap AlgebraicGeometry.RelEffCartierDiv.isOpenImmersion_resProdMap AlgebraicCurve.CurveModel.locallyOfFiniteType_gluedToBase AlgebraicCurve.CurveModel.isFractionRing_overlap AlgebraicCurve.CurveModel.isLocallyNoetherian_glued AlgebraicCurve.CurveModel.jacobsonSpace_glued AlgebraicCurve.CurveModel.isOpenImmersion_ι₀ AlgebraicCurve.CurveModel.isIntegral_glued AlgebraicCurve.CurveModel.quasiSeparated_gluedToBase AlgebraicCurve.CurveModel.compactSpace_glued AlgebraicCurve.CurveModel.isIntegral_adjoin_chartRing AlgebraicCurve.CurveModel.isFractionRing_overlap_functionField AlgebraicCurve.CurveModel.isProper_gluedToBase AlgebraicCurve.CurveModel.isOpenImmersion_ιU AlgebraicCurve.CurveModel.isOpenImmersion_f₀ AlgebraicCurve.CurveModel.isOpenImmersion_fInf AlgebraicCurve.CurveModel.isOpenImmersion_ιInf AlgebraicCurve.CurveModel.algebra_overlap_functionField AlgebraicCurve.CurveModel.quasiCompact_gluedToBase AlgebraicCurve.CurveModel.algebraAdjoin AlgebraicCurve.CurveModel.isDedekindDomain_chartRing AlgebraicCurve.CurveModel.isIntegralClosure AlgebraicCurve.CurveModel.finite_chartRing AlgebraicCurve.CurveModel.centre_isPrime AlgebraicCurve.CurveModel.isFractionRing_chartRing AlgebraicCurve.CurveModel.finiteType_chartRing AlgebraicCurve.CurveModel.isNoetherianRing_chartRing AlgebraicCurve.CurveModel.isScalarTower_base_adjoin AlgebraicCurve.CurveModel.isScalarTower_adjoin AlgebraicCurve.CurveModel.chartRing_finitePresentation
attribute [-simp] CerednikDrinfeld.ShimuraCurveModel.ModuliWitness.mk.injEq CerednikDrinfeld.QM.mapPt_coe CerednikDrinfeld.QM.FakeEllipticCurve.mk.injEq CerednikDrinfeld.QM.FakeEllipticCurve.mk.sizeOf_spec CerednikDrinfeld.ShimuraCurveModel.ModuliWitness.mk.sizeOf_spec CerednikDrinfeld.ShimuraCurveModel.mk.injEq CerednikDrinfeld.ShimuraCurveModel.coe_torsionHecke_apply CerednikDrinfeld.ShimuraCurveModel.galJ_apply CerednikDrinfeld.ShimuraCurveModel.heckeGenJ_apply CerednikDrinfeld.ShimuraCurveModel.coe_torsionGal_apply CerednikDrinfeld.ShimuraCurveModel.mk.sizeOf_spec CerednikDrinfeld.ShimuraCurveModel.signTwist_heckeGen CerednikDrinfeld.ShimuraCurveModel.coe_restrictTors_apply Submodule.finiteAdeleEvalAt_tmul Submodule.val_finiteIdeleDiagonal_apply QuaternionAlgebra.reducedNorm_coe QuaternionAlgebra.reducedNorm_one₂ QuaternionAlgebra.reducedTrace_mk QuaternionAlgebra.reducedNorm_mk QuaternionAlgebra.reducedNorm_neg QuaternionAlgebra.reducedNorm_zero₅ QuaternionAlgebra.reducedNorm_star ModularCurve.UniformizedHeckeCurve.mk.sizeOf_spec ModularCurve.UniformizedHeckeCurve.mk.injEq ModularCurve.ComplexPlaceCorrespondence.mk.injEq ModularCurve.ComplexPlaceCorrespondence.mk.sizeOf_spec ModularCurve.qExpand_coeff_mul ModularCurve.qExpandₐ_apply ModularCurve.jExpansionLevel_one ModularCurve.qExpand_single ModularCurve.dedekindPsi_one ModularCurve.ModularPolynomialData.mk.sizeOf_spec ModularCurve.evalAtJ_X ModularCurve.ModularPolynomialData.mk.injEq ModularCurve.constantCoeff_jNum ModularCurve.constantCoeff_eisenstein4 ModularCurve.qExpand_C ModularCurve.coeff_jQExpansion_neg_one ModularCurve.constantCoeff_jNumeratorSeriesRat ModularCurve.coeffEmb_coeff
attribute [-simp] ModularCurve.coeffMap_coeff ModularCurve.coeffMap_id ModularCurve.coeffMap_single AlgebraicCurve.Place.mk.injEq AlgebraicCurve.Divisor.degree_single AlgebraicCurve.Divisor.smul_single AlgebraicCurve.Place.smul_toValuationSubring AlgebraicCurve.Place.heightOneSpectrum_asIdeal AlgebraicCurve.Place.coe_algebraMap AlgebraicCurve.Place.ord_one AlgebraicCurve.Place.coe_smulRingEquiv_apply AlgebraicCurve.Pic0.coe_degZeroSMulHom AlgebraicCurve.Place.deg_smul AlgebraicCurve.Pic0.mk_zero AlgebraicCurve.Place.mk.sizeOf_spec AlgebraicCurve.Divisor.degree_smul AlgebraicCurve.Pic0.mk_add AlgebraicCurve.Place.ord_zero AlgebraicCurve.Place.ofHeightOneSpectrum_toValuationSubring ModularForm.val_heckeDiagMatrix ModularForm.heckeU_zero ModularForm.heckeU_zero_left ModularForm.heckeT_zero ModularForm.val_heckeMatrix ModularForm.heckeMatrix_zero ModularForm.heckeT_zero_left ModularForm.heckeDiagMatrix_zero ModularForm.val_upperTriangularGL AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.torsionRep_apply AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom
attribute [-simp] AlgebraicCurve.SemilinearAut.baseAut_mul AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul CerednikDrinfeld.TwoPlaceTorsionDatum.snd_T CerednikDrinfeld.TwoPlaceTorsionDatum.snd_toric CerednikDrinfeld.TwoPlaceTorsionDatum.mk.injEq CerednikDrinfeld.TwoPlaceTorsionDatum.fst_T CerednikDrinfeld.TwoPlaceTorsionDatum.mk.sizeOf_spec CerednikDrinfeld.TwoPlaceTorsionDatum.fst_D CerednikDrinfeld.TwoPlaceTorsionDatum.snd_D CerednikDrinfeld.TwoPlaceTorsionDatum.fst_toric CerednikDrinfeld.HeckeData.mk.sizeOf_spec CerednikDrinfeld.Matching.mk.injEq CerednikDrinfeld.DegeneracyData.mk.sizeOf_spec CerednikDrinfeld.DegeneracyData.mk.injEq CerednikDrinfeld.ribbonGram_apply CerednikDrinfeld.HeckeData.mk.injEq CerednikDrinfeld.Matching.mk.sizeOf_spec ModularCurve.widthPairing_apply ModularCurve.gramMap_apply ModularCurve.degreeOn_apply ModularCurve.aeval_heckeGen ModularCurve.coe_mTorsionGaloisRep_apply ModularCurve.eisensteinSystem_of_dvd ModularCurve.eisensteinSystem_of_not_dvd PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub
attribute [-simp] AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq RegularLocalRingQuotientAscent.dualNumberFst_apply GoodReductionJacobian.RelativeGroupLaw.sndPoint_coe GoodReductionJacobian.RelativeGroupLaw.fstPoint_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_inv GoodReductionJacobian.relativeGroupLawOfGrpObj_mul GoodReductionJacobian.overHomEquivSchemeHomOver_apply_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_one GoodReductionJacobian.overHomEquivSchemeHomOver_symm_apply_left AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.sizeOf_spec AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_snd AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_fst AlgebraicCurve.CurveModel.mk.injEq AlgebraicCurve.CurveModel.mk.sizeOf_spec AlgebraicCurve.mulAdele_apply AlgebraicCurve.residuePairing_apply_coe AlgebraicCurve.mem_adeleBdd AlgebraicCurve.weilSmul_one AlgebraicCurve.diagonalHom_apply
attribute [-simp] AlgebraicCurve.weilSmul_apply AlgebraicCurve.adeleSpaceMul_coe AlgebraicCurve.mulAdele_one AlgebraicGeometry.SmoothProperCurve.FiniteMapData.twoAffineOpenCover_U1 AlgebraicGeometry.SmoothProperCurve.FiniteMapData.mk.injEq AlgebraicGeometry.SmoothProperCurve.FiniteMapData.mk.sizeOf_spec AlgebraicGeometry.SmoothProperCurve.FiniteMapData.twoAffineOpenCover_U0 AlgebraicGeometry.RelPicard.SubPicCondition.onClasses_mk AlgebraicGeometry.RelPicard.relSubPicPresheaf_map_coe CategoryTheory.Functor.OverTotal.ofFibre_fst CategoryTheory.Functor.overTotal_map_fst AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_J AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYoneda_toGlued_uliftYonedaGluedToSheaf AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_t' AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYoneda_toGlued_uliftYonedaGluedToSheaf_assoc AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYonedaGluedToSheaf_app_toGlued AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_openCover_map AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYonedaGluedToSheaf_app_comp AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_V AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_t AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_U AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_f AlgebraicGeometry.RelPicard.pic0CandidateOfRepresentableBy_P AlgebraicGeometry.RelPicard.pic0CandidateOfRepresentableBy_toBase AlgebraicGeometry.RelPicard.rigSection_snd AlgebraicGeometry.RelPicard.RigidifiedLineBundle.ofInvertible_L AlgebraicGeometry.RelPicard.rigSection_snd_assoc AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.sizeOf_spec AlgebraicCurve.coe_cechH0Equiv_apply AlgebraicCurve.cechH1ToH1_mk AlgebraicCurve.lSpaceOn_univ AlgebraicCurve.lSpaceOn_empty AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicCurve.Divisor.mapRestrict_single
attribute [-simp] AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.jExpansionAtQPowOverField_one ModularCurve.reduceBivariateMod_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceBivariateMod_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X
attribute [-simp] ModularCurve.jExpansionAtQPowZMod_one AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one AlgebraicCurve.Place.differentialCoeff_zero AlgebraicCurve.Place.differentialCoeff_dCoord AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.injEq AlgebraicCurve.TranscendenceTower.mk.injEq AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq AlgebraicGeometry.RelPicard.thetaBundle_def AlgebraicGeometry.RelPicard.picardBundle_def AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_ofRelEffDivisor AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_I AlgebraicGeometry.mapOnProdOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.mk.sizeOf_spec AlgebraicGeometry.RelEffCartierDiv.mk.injEq AlgebraicGeometry.mapOnProdOver_snd AlgebraicGeometry.mapOnProdOver_fst AlgebraicGeometry.mapOnProdOver_snd_assoc AlgebraicGeometry.mapOnProdOver_id AlgebraicCurve.RelEffDivisor.mk.sizeOf_spec AlgebraicCurve.mapOnProd_fst AlgebraicCurve.mapOnProd_fst_assoc AlgebraicCurve.mapOnProd_snd AlgebraicCurve.UnivDivisorPack.mk.injEq AlgebraicCurve.RelEffDivisor.mk.injEq AlgebraicCurve.UnivDivisorPack.mk.sizeOf_spec AlgebraicCurve.mapOnProd_snd_assoc AlgebraicGeometry.Scheme.Modules.exteriorPower_obj PresheafOfModules.exteriorPower_map_ιMulti PresheafOfModules.ExteriorPower.appₗ_apply AlgebraicGeometry.prodKerGraph_one AlgebraicGeometry.fibrePowOver.proj_comp
attribute [-simp] AlgebraicGeometry.prodKerGraph_zero AlgebraicGeometry.RelEffCartierDiv.empty_I AlgebraicGeometry.fibrePowOver.proj_comp_assoc AlgebraicGeometry.graphOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.toPoint_comp AlgebraicGeometry.RelEffCartierDiv.toPoint_comp_assoc AlgebraicGeometry.graphOver_fst AlgebraicGeometry.RelEffCartierDiv.ofPoint_I AlgebraicGeometry.graphOver_snd AlgebraicGeometry.graphOver_snd_assoc AlgebraicCurve.SymmetricPowerPackage.mk.sizeOf_spec AlgebraicCurve.SymmetricPowerPackage.mk.injEq AlgebraicGeometry.FGSubalgebra.cocone_ι_app_apply AlgebraicGeometry.RelPicard.fst_toProdSpec AlgebraicGeometry.RelPicard.toProdSpec_fst_assoc AlgebraicGeometry.RelPicard.pointsSubBasepointModule_cons AlgebraicGeometry.RelPicard.pointsSubBasepointModule_nil AlgebraicGeometry.RelPicard.fst_toProdSpec_assoc AlgebraicGeometry.RelPicard.toProdSpec_fst AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.sub_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_restrictGlobalSections AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.add_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.sizeOf_spec AlgebraicGeometry.Scheme.IdealSheafData.coe_resLE AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.smul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_ofLE_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.ideal_range AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zero_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_sectionRestrict AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.comp_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.neg_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.id_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_mulRight_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.nsmul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.injEq AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zsmul_app AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.sizeOf_spec AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.injEq AlgebraicCurve.adeleSingle_coe AlgebraicCurve.kaehlerResidueTermKFam_apply
attribute [-simp] AlgebraicCurve.Place.LocalResidueData.mk.injEq AlgebraicCurve.Place.LocalResidueData.mk.sizeOf_spec AlgebraicCurve.Place.placeCompletionIntegersComap_coe AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.sizeOf_spec AlgebraicCurve.Place.mem_simplePoleSubmodule AlgebraicCurve.Place.coe_uniformizerSubring ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.injEq AlgebraicCurve.Place.CoefficientFieldSection.mk.injEq AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.injEq ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.sizeOf_spec AlgebraicCurve.Place.CoefficientFieldSection.mk.sizeOf_spec AlgebraicCurve.Place.poleSubmodule_one AlgebraicCurve.Place.mem_poleSubmodule AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection AlgebraicGeometry.Scheme.Modules.pullbackSection_def AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app
attribute [-simp] AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq TwoChartCech.Mumford.dK_apply TwoChartCech.Mumford.ι0_apply TwoChartCech.Mumford.ι1_apply
attribute [-simp] TwoChartCech.KerCoprod.dK_apply TwoChartCech.KerCoprod.ι1_apply TwoChartCech.KerCoprod.ι0_apply AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app AlgebraicGeometry.RelPicard.algEquivZeroGroupCut_toSubPicCondition AlgebraicGeometry.RelPicard.LocallyOfFinitePresentation₂.stageHom_val AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_hom_app_coe AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_inv_app_coe AlgebraicGeometry.RelPicard.BaseChange.restrict_P AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp AlgebraicGeometry.RelEffCartierDiv.functor_map_fst AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_apply AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_pullbackAlong AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_symm_apply AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp_assoc AlgebraicGeometry.RelEffCartierDiv.supportedIn_top AlgebraicGeometry.RelEffCartierDiv.mem_supportedIn_iff AlgebraicGeometry.RelEffCartierDiv.supportedIn_top_eq AlgebraicGeometry.RelEffCartierDiv.restrictAlong_extendAlong AlgebraicGeometry.RelEffCartierDiv.extendAlong_I AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd AlgebraicGeometry.RelEffCartierDiv.restrictAlong_I AlgebraicGeometry.RelEffCartierDiv.extendAlong_restrictAlong AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst CoherentBaseChange.FibreH0Family.mk.sizeOf_spec CoherentBaseChange.FibreH0Family.mk.injEq AlgebraicCurve.CurveModel.coe_gInf AlgebraicCurve.CurveModel.coe_tInvChart AlgebraicCurve.CurveModel.ιInf_gluedToBase_assoc AlgebraicCurve.CurveModel.ιInf_gluedToBase AlgebraicCurve.CurveModel.primeOfι₀_asIdeal AlgebraicCurve.CurveModel.coe_tChart AlgebraicCurve.CurveModel.ι₀_gluedToBase_assoc AlgebraicCurve.CurveModel.primeOfιInf_asIdeal AlgebraicCurve.CurveModel.ι₀_gluedToBase AlgebraicCurve.CurveModel.coe_parameterSubConst AlgebraicCurve.CurveModel.coe_primeEquivChartPlaces

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.RiemannForm MonoidalCategory
open scoped commutatorElement

theorem AlgebraicGeometry.RiemannForm.thetaGroup.isLevelPairingValue_of_isScalarElement_commutator
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (g : ℕ) (hdim : ∀ s : ↥(Spec (CommRingCat.of k)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = g)
    (𝓛 𝓛₀ : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) (h𝓛₀ : Scheme.Modules.IsInvertible 𝓛₀)
    (a b : ℕ) (hab : 1 ≤ a + b) (hm : ((a + b : ℕ) : k) ≠ 0)
    (ι : 𝓛 ≅ Scheme.Modules.moduleTensorPower 𝓛₀ a ⊗ Scheme.Modules.moduleTensorPower ((Scheme.Modules.pullback (Polarisation.negMor f L)).obj 𝓛₀) b)
    (g₁ g₂ : thetaGroup f L hc 𝓛)
    (hP : (a + b) • Multiplicative.toAdd (thetaGroup.pt f L hc 𝓛 g₁) = 0)
    (hQ : (a + b) • Multiplicative.toAdd (thetaGroup.pt f L hc 𝓛 g₂) = 0)
    (c : k) (h : thetaGroup.IsScalarElement f L hc 𝓛 ⁅g₁, g₂⁆ c) :
    IsLevelPairingValue f L 𝓛₀ (a + b)
      (RelativeGroupLaw.AlgPoints.toPoint (Multiplicative.toAdd (thetaGroup.pt f L hc 𝓛 g₁)))
      (RelativeGroupLaw.AlgPoints.toPoint (Multiplicative.toAdd (thetaGroup.pt f L hc 𝓛 g₂))) c := by p2m_exact_reverting @_root_.FermatProofs.RiemannThetaCommutatorLevelPairing.solution
end
