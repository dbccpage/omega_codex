import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SheavesOfModules.FibreProduct
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SheavesOfModules.IsomorphismOnCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.TwoAffineOpenCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicGeometry.TwoChartCechSections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.Functor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.QuasiCoherent.TildeOfLocallyTrivial
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.TwoAffineOpenCover.OverlapSectionsBaseChange
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_hom_ext_of_isIso_fromTildeGamma

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry Opposite

theorem solution {R : CommRingCat.{u}}
    {M N : (Spec (.of R)).Modules} [IsIso (Scheme.Modules.fromTildeΓ M)] (φ ψ : M ⟶ N)
    (h : ∀ m : Γ(M, ⊤), φ.app ⊤ m = ψ.app ⊤ m) : φ = ψ := by
  have hΓ : (moduleSpecΓFunctor (R := R)).map φ = (moduleSpecΓFunctor (R := R)).map ψ := by
    ext m
    exact h m
  have n1 := (Scheme.Modules.fromTildeΓNatTrans (R := R)).naturality φ
  have n2 := (Scheme.Modules.fromTildeΓNatTrans (R := R)).naturality ψ
  simp only [Functor.comp_map, Functor.id_map] at n1 n2
  rw [← cancel_epi (Scheme.Modules.fromTildeΓ M)]
  change (Scheme.Modules.fromTildeΓNatTrans (R := R)).app M ≫ φ =
    (Scheme.Modules.fromTildeΓNatTrans (R := R)).app M ≫ ψ
  refine n1.symm.trans ?_
  rw [hΓ]
  exact n2
end S_AlgebraicGeometry_Scheme_Modules_hom_ext_of_isIso_fromTildeGamma
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.hom_ext_of_isIso_fromTildeGamma {R : CommRingCat.{u}}
    {M N : (Spec (.of R)).Modules} [IsIso (Scheme.Modules.fromTildeΓ M)] (φ ψ : M ⟶ N)
    (h : ∀ m : Γ(M, ⊤), φ.app ⊤ m = ψ.app ⊤ m) : φ = ψ := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_hom_ext_of_isIso_fromTildeGamma.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_hom_restrict_eq_of_isOpenImmersion

set_option autoImplicit false

universe u v

noncomputable section

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.Modules.hom_ext Scheme.Modules.Hom.app_smul Surjective Scheme.Hom.opensRange_comp Scheme.Hom Scheme.Modules.Hom.comp_app Scheme.Modules.Hom Scheme.Hom.image_preimage_eq_opensRange_inf Scheme.Modules.restrictFunctorCongr Scheme Scheme.Modules.restrictFunctor Scheme.Modules.Hom.id_app Scheme.Modules.Hom.app IsOpenImmersion Scheme.Modules.restrictFunctorComp Scheme.Modules Scheme.Modules.map_smul Scheme.Hom.image_le_opensRange Scheme.Modules.exists_fibreProduct_sections_bijective Scheme.Modules.Hom.isIso_of_isIso_app_of_iSup_eq_top"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "Modules.hom_ext Modules.Hom.app_smul Hom.opensRange_comp Hom.id_app Hom Γ Modules.Hom.comp_app Hom.app Modules.Hom Hom.image_preimage_eq_opensRange_inf Modules.restrictFunctorCongr Modules.restrictFunctor Modules.Hom.id_app Modules.Hom.app restrictFunctor Hom.comp_app Modules.restrictFunctorComp Modules Opens Modules.map_smul restrict Hom.image_le_opensRange PresheafOfModules Modules.exists_fibreProduct_sections_bijective Modules.Hom.isIso_of_isIso_app_of_iSup_eq_top"
namespace Modules
p2m_export "AlgebraicGeometry.Scheme.Modules" "hom_ext Hom.app_smul pushforward presheaf Hom.comp_app Hom restrictFunctorCongr restrictFunctor Hom.id_app Hom.app restrictAdjunction restrictFunctorComp restrict map_smul exists_fibreProduct_sections_bijective Hom.isIso_of_isIso_app_of_iSup_eq_top"
namespace GlueHom
p2m_open "AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme AlgebraicGeometry"

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_hom_restrict_eq_of_isOpenImmersion.AlgebraicGeometry Opposite TopologicalSpace AlgebraicGeometry.Scheme.Modules FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_hom_restrict_eq_of_isOpenImmersion.AlgebraicGeometry.Scheme.Modules"

section Generic

variable {Y : Scheme.{u}}

theorem op_hom_eq {U V : Y.Opens} (i j : op U ⟶ op V) : i = j :=
  Quiver.Hom.unop_inj (Subsingleton.elim _ _)

theorem map_endo (M : Y.Modules) {U : Y.Opens} (i : op U ⟶ op U) (x : Γ(M, U)) :
    M.presheaf.map i x = x := by
  rw [op_hom_eq i (𝟙 _), CategoryTheory.Functor.map_id]; rfl

theorem map_map (M : Y.Modules) {U V W : Y.Opens} (i : op U ⟶ op V) (j : op V ⟶ op W) (x : Γ(M, U)) :
    M.presheaf.map j (M.presheaf.map i x) = M.presheaf.map (i ≫ j) x := by
  rw [Functor.map_comp]; rfl

theorem map_irrel (M : Y.Modules) {U V : Y.Opens} (i j : op U ⟶ op V) (x : Γ(M, U)) :
    M.presheaf.map i x = M.presheaf.map j x := by rw [op_hom_eq i j]

theorem ring_map_endo {U : Y.Opens} (i : op U ⟶ op U) (x : Y.presheaf.obj (op U)) :
    Y.presheaf.map i x = x := by
  rw [op_hom_eq i (𝟙 _), CategoryTheory.Functor.map_id]; rfl

theorem ring_map_map {U V W : Y.Opens} (i : op U ⟶ op V) (j : op V ⟶ op W) (x : Y.presheaf.obj (op U)) :
    Y.presheaf.map j (Y.presheaf.map i x) = Y.presheaf.map (i ≫ j) x := by
  rw [Functor.map_comp]; rfl

theorem map_comp_eq (M : Y.Modules) {U V W : Y.Opens} (i : op U ⟶ op V) (j : op V ⟶ op W) (k : op U ⟶ op W) :
    M.presheaf.map i ≫ M.presheaf.map j = M.presheaf.map k := by
  rw [← Functor.map_comp, op_hom_eq (i ≫ j) k]

theorem app_naturality {M N : Y.Modules} (φ : M ⟶ N) {U V : Y.Opens} (i : op U ⟶ op V) (x : Γ(M, U)) :
    φ.app V (M.presheaf.map i x) = N.presheaf.map i (φ.app U x) :=
  ConcreteCategory.congr_hom (φ.mapPresheaf.naturality i) x

theorem bijective_app_of_iso {M N : Y.Modules} (e : M ≅ N) (U : Y.Opens) :
    Function.Bijective (e.hom.app U) := by
  rw [← ConcreteCategory.isIso_iff_bijective]
  exact ⟨⟨e.inv.app U, by rw [← Scheme.Modules.Hom.comp_app, e.hom_inv_id, Scheme.Modules.Hom.id_app],
    by rw [← Scheme.Modules.Hom.comp_app, e.inv_hom_id, Scheme.Modules.Hom.id_app]⟩⟩

theorem bijective_app_comp {M N K : Y.Modules} (φ : M ⟶ N) (ψ : N ⟶ K) (U : Y.Opens)
    (hφ : Function.Bijective (φ.app U)) (hψ : Function.Bijective (ψ.app U)) :
    Function.Bijective ((φ ≫ ψ).app U) := by
  rw [Scheme.Modules.Hom.comp_app]; exact hψ.comp hφ

theorem bijective_map_of_eq (M : Y.Modules) {U V : Y.Opens} (h : U = V) (i : op U ⟶ op V) :
    Function.Bijective (M.presheaf.map i) := by
  subst h
  have : (M.presheaf.map i : Γ(M, U) → Γ(M, U)) = id := funext fun x => map_endo M i x
  rw [this]; exact Function.bijective_id

theorem pushforward_map_apply {Z : Scheme.{u}} (f : Y ⟶ Z) (M : Y.Modules) {U V : Z.Opens} (i : op U ⟶ op V)
    (x : Γ((pushforward f).obj M, U)) :
    ((pushforward f).obj M).presheaf.map i x = M.presheaf.map ((Opens.map f.base).map i.unop).op x := rfl

end Generic

section Lift

variable {X : Scheme.{u}} {N₀ N₁ N₀₁ G M : X.Modules} (a : N₀ ⟶ N₀₁) (b : N₁ ⟶ N₀₁)
  (π₀ : G ⟶ N₀) (π₁ : G ⟶ N₁)
  (hinj : ∀ U : X.Opens, Function.Injective fun s : Γ(G, U) => (π₀.app U s, π₁.app U s))
  (hlift : ∀ (U : X.Opens) (s₀ : Γ(N₀, U)) (s₁ : Γ(N₁, U)), a.app U s₀ = b.app U s₁ →
    ∃ s : Γ(G, U), π₀.app U s = s₀ ∧ π₁.app U s = s₁)
  (u₀ : M ⟶ N₀) (u₁ : M ⟶ N₁) (hu : u₀ ≫ a = u₁ ≫ b)

include hu in
theorem app_comp_app_comm (U : X.Opens) (s : Γ(M, U)) : a.app U (u₀.app U s) = b.app U (u₁.app U s) := by
  have h := congrArg (fun φ => Scheme.Modules.Hom.app φ U s) hu
  simp only [Scheme.Modules.Hom.comp_app] at h
  exact h

def liftFun (U : X.Opens) (s : Γ(M, U)) : Γ(G, U) :=
  (hlift U (u₀.app U s) (u₁.app U s) (app_comp_app_comm a b u₀ u₁ hu U s)).choose

theorem π₀_liftFun (U : X.Opens) (s : Γ(M, U)) : π₀.app U (liftFun a b π₀ π₁ hlift u₀ u₁ hu U s) = u₀.app U s :=
  (hlift U (u₀.app U s) (u₁.app U s) (app_comp_app_comm a b u₀ u₁ hu U s)).choose_spec.1

theorem π₁_liftFun (U : X.Opens) (s : Γ(M, U)) : π₁.app U (liftFun a b π₀ π₁ hlift u₀ u₁ hu U s) = u₁.app U s :=
  (hlift U (u₀.app U s) (u₁.app U s) (app_comp_app_comm a b u₀ u₁ hu U s)).choose_spec.2

include hinj in
theorem liftFun_eq_of (U : X.Opens) (s : Γ(M, U)) (t : Γ(G, U)) (h₀ : π₀.app U t = u₀.app U s)
    (h₁ : π₁.app U t = u₁.app U s) : liftFun a b π₀ π₁ hlift u₀ u₁ hu U s = t := by
  apply hinj U
  refine Prod.ext ?_ ?_
  · exact (π₀_liftFun a b π₀ π₁ hlift u₀ u₁ hu U s).trans h₀.symm
  · exact (π₁_liftFun a b π₀ π₁ hlift u₀ u₁ hu U s).trans h₁.symm

include hinj in
theorem liftFun_add (U : X.Opens) (s t : Γ(M, U)) :
    liftFun a b π₀ π₁ hlift u₀ u₁ hu U (s + t) =
      liftFun a b π₀ π₁ hlift u₀ u₁ hu U s + liftFun a b π₀ π₁ hlift u₀ u₁ hu U t := by
  apply liftFun_eq_of a b π₀ π₁ hinj hlift u₀ u₁ hu
  · rw [map_add, map_add, π₀_liftFun, π₀_liftFun]
  · rw [map_add, map_add, π₁_liftFun, π₁_liftFun]

include hinj in
theorem liftFun_smul (U : X.Opens) (r : X.presheaf.obj (op U)) (s : Γ(M, U)) :
    liftFun a b π₀ π₁ hlift u₀ u₁ hu U (r • s) = r • liftFun a b π₀ π₁ hlift u₀ u₁ hu U s := by
  apply liftFun_eq_of a b π₀ π₁ hinj hlift u₀ u₁ hu
  · rw [Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul, π₀_liftFun]
  · rw [Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul, π₁_liftFun]

include hinj in
theorem liftFun_map {U V : X.Opens} (i : op U ⟶ op V) (s : Γ(M, U)) :
    liftFun a b π₀ π₁ hlift u₀ u₁ hu V (M.presheaf.map i s) =
      G.presheaf.map i (liftFun a b π₀ π₁ hlift u₀ u₁ hu U s) := by
  apply liftFun_eq_of a b π₀ π₁ hinj hlift u₀ u₁ hu
  · rw [app_naturality, π₀_liftFun, app_naturality]
  · rw [app_naturality, π₁_liftFun, app_naturality]

def liftPresheafHom : M.presheaf ⟶ G.presheaf where
  app U := AddCommGrpCat.ofHom
    { toFun := fun s => liftFun a b π₀ π₁ hlift u₀ u₁ hu U.unop s
      map_zero' := by
        have h := liftFun_add a b π₀ π₁ hinj hlift u₀ u₁ hu U.unop 0 0
        rw [add_zero] at h
        exact left_eq_add.mp h
      map_add' := fun s t => liftFun_add a b π₀ π₁ hinj hlift u₀ u₁ hu U.unop s t }
  naturality U V i := by
    ext s
    exact liftFun_map a b π₀ π₁ hinj hlift u₀ u₁ hu i s

def lift : M ⟶ G :=
  ⟨PresheafOfModules.homMk (liftPresheafHom a b π₀ π₁ hinj hlift u₀ u₁ hu)
    (fun U r s => liftFun_smul a b π₀ π₁ hinj hlift u₀ u₁ hu U.unop r s)⟩

theorem lift_app (U : X.Opens) (s : Γ(M, U)) :
    (lift a b π₀ π₁ hinj hlift u₀ u₁ hu).app U s = liftFun a b π₀ π₁ hlift u₀ u₁ hu U s := rfl

theorem lift_π₀ : lift a b π₀ π₁ hinj hlift u₀ u₁ hu ≫ π₀ = u₀ := by
  apply Scheme.Modules.hom_ext; intro U; ext s
  rw [Scheme.Modules.Hom.comp_app, CategoryTheory.comp_apply, lift_app, π₀_liftFun]

theorem lift_π₁ : lift a b π₀ π₁ hinj hlift u₀ u₁ hu ≫ π₁ = u₁ := by
  apply Scheme.Modules.hom_ext; intro U; ext s
  rw [Scheme.Modules.Hom.comp_app, CategoryTheory.comp_apply, lift_app, π₁_liftFun]

theorem lift_app_π₀ (U : X.Opens) (s : Γ(M, U)) :
    π₀.app U ((lift a b π₀ π₁ hinj hlift u₀ u₁ hu).app U s) = u₀.app U s := by
  rw [lift_app, π₀_liftFun]

theorem lift_app_π₁ (U : X.Opens) (s : Γ(M, U)) :
    π₁.app U ((lift a b π₀ π₁ hinj hlift u₀ u₁ hu).app U s) = u₁.app U s := by
  rw [lift_app, π₁_liftFun]

end Lift

section ResHom

variable {X A B : Scheme.{u}} (p : A ⟶ X) (q : B ⟶ X) [IsOpenImmersion p] [IsOpenImmersion q]

theorem comp_app_apply {M N K : X.Modules} (φ : M ⟶ N) (ψ : N ⟶ K) (U : X.Opens) (x : Γ(M, U)) :
    (φ ≫ ψ).app U x = ψ.app U (φ.app U x) := rfl

def resHom (hle : ∀ W : X.Opens, q ''ᵁ (q ⁻¹ᵁ W) ≤ p ''ᵁ (p ⁻¹ᵁ W)) (N : X.Modules) :
    (pushforward p).obj (N.restrict p) ⟶ (pushforward q).obj (N.restrict q) :=
  ⟨PresheafOfModules.homMk
    { app := fun W => N.presheaf.map (homOfLE (hle W.unop)).op
      naturality := fun W W' i => by
        change N.presheaf.map _ ≫ N.presheaf.map _ = N.presheaf.map _ ≫ N.presheaf.map _
        rw [← Functor.map_comp, ← Functor.map_comp]
        rfl }
    (fun W r m => by
      obtain ⟨W⟩ := W
      show N.presheaf.map (homOfLE (hle W)).op
          (((p.appIso (p ⁻¹ᵁ W)).inv (p.app W r)) • (show Γ(N, p ''ᵁ (p ⁻¹ᵁ W)) from m)) =
        ((q.appIso (q ⁻¹ᵁ W)).inv (q.app W r)) •
          N.presheaf.map (homOfLE (hle W)).op (show Γ(N, p ''ᵁ (p ⁻¹ᵁ W)) from m)
      rw [Scheme.Modules.map_smul]
      congr 1
      have hp : (p.appIso (p ⁻¹ᵁ W)).inv (p.app W r) =
          X.presheaf.map (homOfLE (Set.image_preimage_subset p W.1)).op r :=
        congrArg (fun t => (CommRingCat.Hom.hom t) r) (p.app_appIso_inv W)
      have hq : (q.appIso (q ⁻¹ᵁ W)).inv (q.app W r) =
          X.presheaf.map (homOfLE (Set.image_preimage_subset q W.1)).op r :=
        congrArg (fun t => (CommRingCat.Hom.hom t) r) (q.app_appIso_inv W)
      rw [hp, hq, ring_map_map]
      rfl)⟩

theorem resHom_apply (hle : ∀ W : X.Opens, q ''ᵁ (q ⁻¹ᵁ W) ≤ p ''ᵁ (p ⁻¹ᵁ W)) (N : X.Modules) (W : X.Opens)
    (s : Γ((pushforward p).obj (N.restrict p), W)) :
    (resHom p q hle N).app W s = N.presheaf.map (homOfLE (hle W)).op s := rfl

theorem bijective_resHom_app (hle : ∀ W : X.Opens, q ''ᵁ (q ⁻¹ᵁ W) ≤ p ''ᵁ (p ⁻¹ᵁ W)) (N : X.Modules)
    {W : X.Opens} (h : q ''ᵁ (q ⁻¹ᵁ W) = p ''ᵁ (p ⁻¹ᵁ W)) :
    Function.Bijective ((resHom p q hle N).app W) :=
  bijective_map_of_eq N h.symm _

omit [IsOpenImmersion q] in

theorem unit_apply (N : X.Modules) (W : X.Opens) (s : Γ(N, W)) :
    ((restrictAdjunction p).unit.app N).app W s = N.presheaf.map (homOfLE (p.image_preimage_le W)).op s := rfl

omit [IsOpenImmersion q] in
theorem bijective_unit_app (N : X.Modules) {W : X.Opens} (hW : W ≤ p.opensRange) :
    Function.Bijective (((restrictAdjunction p).unit.app N).app W) := by
  rw [show ((restrictAdjunction p).unit.app N).app W = N.presheaf.map (homOfLE (p.image_preimage_le W)).op from rfl]
  refine bijective_map_of_eq N ?_ _
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf]
  exact (inf_eq_right.mpr hW).symm

omit [IsOpenImmersion p] [IsOpenImmersion q] in
theorem pushforward_app_apply {M N : A.Modules} (φ : M ⟶ N) (W : X.Opens) (x : Γ((pushforward p).obj M, W)) :
    ((pushforward p).map φ).app W x = φ.app (p ⁻¹ᵁ W) x := rfl

omit [IsOpenImmersion q] in
theorem restrict_map_apply (M : X.Modules) {U V : A.Opens} (i : op U ⟶ op V) (x : Γ(M.restrict p, U)) :
    (M.restrict p).presheaf.map i x = M.presheaf.map (p.opensFunctor.map i.unop).op x := rfl

omit [IsOpenImmersion p] [IsOpenImmersion q] in
theorem image_comp_eq {C : Scheme.{u}} (g : C ⟶ A) (f : A ⟶ X) [IsOpenImmersion g] [IsOpenImmersion f]
    (U : C.Opens) : (g ≫ f) ''ᵁ U = f ''ᵁ (g ''ᵁ U) := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨g.base x, ⟨x, hx, rfl⟩, by simp⟩
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, by simp⟩

omit [IsOpenImmersion p] [IsOpenImmersion q] in
theorem image_eq_of_eq {p' q' : A ⟶ X} [IsOpenImmersion p'] [IsOpenImmersion q'] (h : p' = q') (V : A.Opens) :
    p' ''ᵁ V = q' ''ᵁ V := by subst h; rfl

omit [IsOpenImmersion p] [IsOpenImmersion q] in
theorem opensRange_eq_of_eq {p' q' : A ⟶ X} [IsOpenImmersion p'] [IsOpenImmersion q'] (h : p' = q') :
    p'.opensRange = q'.opensRange := by subst h; rfl

omit [IsOpenImmersion p] [IsOpenImmersion q] in
theorem preimage_eq_of_eq {p' q' : A ⟶ X} (h : p' = q') (W : X.Opens) : p' ⁻¹ᵁ W = q' ⁻¹ᵁ W := by subst h; rfl

omit [IsOpenImmersion q] in
theorem restrictComp_hom_apply {C : Scheme.{u}} (g : C ⟶ A) [IsOpenImmersion g] (M : X.Modules) (V : C.Opens)
    (t : Γ(M.restrict (g ≫ p), V)) :
    (((restrictFunctorComp g p).hom.app M).app V t : Γ(M, p ''ᵁ (g ''ᵁ V))) =
      M.presheaf.map (eqToHom (image_comp_eq g p V).symm).op (show Γ(M, (g ≫ p) ''ᵁ V) from t) := rfl

omit [IsOpenImmersion q] in
theorem restrictComp_inv_apply {C : Scheme.{u}} (g : C ⟶ A) [IsOpenImmersion g] (M : X.Modules) (V : C.Opens)
    (t : Γ((M.restrict p).restrict g, V)) :
    (((restrictFunctorComp g p).inv.app M).app V t : Γ(M, (g ≫ p) ''ᵁ V)) =
      M.presheaf.map (eqToHom (image_comp_eq g p V)).op (show Γ(M, p ''ᵁ (g ''ᵁ V)) from t) := rfl

omit [IsOpenImmersion p] [IsOpenImmersion q] in
theorem restrictCongr_hom_apply {p' q' : A ⟶ X} [IsOpenImmersion p'] [IsOpenImmersion q'] (h : p' = q')
    (M : X.Modules) (V : A.Opens) (t : Γ(M.restrict p', V)) :
    (((restrictFunctorCongr h).hom.app M).app V t : Γ(M, q' ''ᵁ V)) =
      M.presheaf.map (eqToHom (image_eq_of_eq h V).symm).op (show Γ(M, p' ''ᵁ V) from t) := rfl

omit [IsOpenImmersion p] [IsOpenImmersion q] in
theorem restrictCongr_inv_apply {p' q' : A ⟶ X} [IsOpenImmersion p'] [IsOpenImmersion q'] (h : p' = q')
    (M : X.Modules) (V : A.Opens) (t : Γ(M.restrict q', V)) :
    (((restrictFunctorCongr h).inv.app M).app V t : Γ(M, p' ''ᵁ V)) =
      M.presheaf.map (eqToHom (image_eq_of_eq h V)).op (show Γ(M, q' ''ᵁ V) from t) := rfl

omit [IsOpenImmersion p] in
theorem restrict_app_apply {M N : X.Modules} (φ : M ⟶ N) (V : B.Opens) (x : Γ(M.restrict q, V)) :
    ((restrictFunctor q).map φ).app V x = φ.app (q ''ᵁ V) x := rfl

end ResHom

section Glue

variable {X Y₀ Y₁ Y₀₁ : Scheme.{u}} (f₀ : Y₀ ⟶ X) (f₁ : Y₁ ⟶ X) [IsOpenImmersion f₀] [IsOpenImmersion f₁]
  (g₀ : Y₀₁ ⟶ Y₀) (g₁ : Y₀₁ ⟶ Y₁) [IsOpenImmersion g₀] [IsOpenImmersion g₁]
  (hg : g₀ ≫ f₀ = g₁ ≫ f₁)

abbrev N0 (N : X.Modules) : X.Modules := (pushforward f₀).obj (N.restrict f₀)
abbrev N1 (N : X.Modules) : X.Modules := (pushforward f₁).obj (N.restrict f₁)
abbrev N01 (N : X.Modules) : X.Modules := (pushforward (g₀ ≫ f₀)).obj (N.restrict (g₀ ≫ f₀))

theorem le_a (W : X.Opens) : (g₀ ≫ f₀) ''ᵁ ((g₀ ≫ f₀) ⁻¹ᵁ W) ≤ f₀ ''ᵁ (f₀ ⁻¹ᵁ W) := by
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Hom.image_preimage_eq_opensRange_inf]
  refine inf_le_inf_right W ?_
  rw [Scheme.Hom.opensRange_comp]
  exact Scheme.Hom.image_le_opensRange f₀ _

include hg in
theorem le_b (W : X.Opens) : (g₀ ≫ f₀) ''ᵁ ((g₀ ≫ f₀) ⁻¹ᵁ W) ≤ f₁ ''ᵁ (f₁ ⁻¹ᵁ W) := by
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Hom.image_preimage_eq_opensRange_inf,
    opensRange_eq_of_eq hg]
  refine inf_le_inf_right W ?_
  rw [Scheme.Hom.opensRange_comp]
  exact Scheme.Hom.image_le_opensRange f₁ _

def a (N : X.Modules) : N0 f₀ N ⟶ N01 f₀ g₀ N := resHom f₀ (g₀ ≫ f₀) (le_a f₀ g₀) N

def b (N : X.Modules) : N1 f₁ N ⟶ N01 f₀ g₀ N := resHom f₁ (g₀ ≫ f₀) (le_b f₀ f₁ g₀ g₁ hg) N

theorem a_apply (N : X.Modules) (W : X.Opens) (s : Γ(N0 f₀ N, W)) :
    (a f₀ g₀ N).app W s = N.presheaf.map (homOfLE (le_a f₀ g₀ W)).op s := rfl
theorem b_apply (N : X.Modules) (W : X.Opens) (s : Γ(N1 f₁ N, W)) :
    (b f₀ f₁ g₀ g₁ hg N).app W s =
      N.presheaf.map (homOfLE (le_b f₀ f₁ g₀ g₁ hg W)).op s := rfl

variable (hov : f₀.opensRange ⊓ f₁.opensRange ≤ (g₀ ≫ f₀).opensRange)

include hg hov in
theorem opensRange_g₀f₀ : (g₀ ≫ f₀).opensRange = f₀.opensRange ⊓ f₁.opensRange := by
  refine le_antisymm (le_inf ?_ ?_) hov
  · rw [Scheme.Hom.opensRange_comp]; exact Scheme.Hom.image_le_opensRange f₀ _
  · rw [opensRange_eq_of_eq hg, Scheme.Hom.opensRange_comp]; exact Scheme.Hom.image_le_opensRange f₁ _

include g₁ hg hov in
theorem eq_a {W : X.Opens} (hW : W ≤ f₁.opensRange) : (g₀ ≫ f₀) ''ᵁ ((g₀ ≫ f₀) ⁻¹ᵁ W) = f₀ ''ᵁ (f₀ ⁻¹ᵁ W) := by
  have h := opensRange_g₀f₀ f₀ f₁ g₀ g₁ hg hov
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Hom.image_preimage_eq_opensRange_inf, h, inf_assoc,
    inf_eq_right.mpr hW]

include g₁ hg hov in
theorem eq_b {W : X.Opens} (hW : W ≤ f₀.opensRange) : (g₀ ≫ f₀) ''ᵁ ((g₀ ≫ f₀) ⁻¹ᵁ W) = f₁ ''ᵁ (f₁ ⁻¹ᵁ W) := by
  have h := opensRange_g₀f₀ f₀ f₁ g₀ g₁ hg hov
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Hom.image_preimage_eq_opensRange_inf, h,
    inf_right_comm, inf_eq_right.mpr hW, inf_comm]

include g₁ hg hov in
theorem bijective_a_app (N : X.Modules) {W : X.Opens} (hW : W ≤ f₁.opensRange) :
    Function.Bijective ((a f₀ g₀ N).app W) :=
  bijective_resHom_app _ _ _ N (eq_a f₀ f₁ g₀ g₁ hg hov hW)

include hov in
theorem bijective_b_app (N : X.Modules) {W : X.Opens} (hW : W ≤ f₀.opensRange) :
    Function.Bijective ((b f₀ f₁ g₀ g₁ hg N).app W) :=
  bijective_resHom_app _ _ _ N (eq_b f₀ f₁ g₀ g₁ hg hov hW)

variable (N : X.Modules)

theorem glue_exists : ∃ (G : X.Modules) (π₀ : G ⟶ N0 f₀ N) (π₁ : G ⟶ N1 f₁ N),
    π₀ ≫ a f₀ g₀ N = π₁ ≫ b f₀ f₁ g₀ g₁ hg N ∧
      (∀ U : X.Opens, Function.Injective fun s : Γ(G, U) => (π₀.app U s, π₁.app U s)) ∧
      (∀ (U : X.Opens) (s₀ : Γ(N0 f₀ N, U)) (s₁ : Γ(N1 f₁ N, U)),
        (a f₀ g₀ N).app U s₀ = (b f₀ f₁ g₀ g₁ hg N).app U s₁ →
        ∃ s : Γ(G, U), π₀.app U s = s₀ ∧ π₁.app U s = s₁) :=
  Scheme.Modules.exists_fibreProduct_sections_bijective _ _

def G : X.Modules := (glue_exists f₀ f₁ g₀ g₁ hg N).choose
def π₀ : G f₀ f₁ g₀ g₁ hg N ⟶ N0 f₀ N := (glue_exists f₀ f₁ g₀ g₁ hg N).choose_spec.choose
def π₁ : G f₀ f₁ g₀ g₁ hg N ⟶ N1 f₁ N := (glue_exists f₀ f₁ g₀ g₁ hg N).choose_spec.choose_spec.choose
theorem π_comm : π₀ f₀ f₁ g₀ g₁ hg N ≫ a f₀ g₀ N = π₁ f₀ f₁ g₀ g₁ hg N ≫ b f₀ f₁ g₀ g₁ hg N :=
  (glue_exists f₀ f₁ g₀ g₁ hg N).choose_spec.choose_spec.choose_spec.1
theorem π_inj (U : X.Opens) : Function.Injective fun s : Γ(G f₀ f₁ g₀ g₁ hg N, U) =>
    ((π₀ f₀ f₁ g₀ g₁ hg N).app U s, (π₁ f₀ f₁ g₀ g₁ hg N).app U s) :=
  (glue_exists f₀ f₁ g₀ g₁ hg N).choose_spec.choose_spec.choose_spec.2.1 U
theorem π_lift (U : X.Opens) (s₀ : Γ(N0 f₀ N, U)) (s₁ : Γ(N1 f₁ N, U))
    (h : (a f₀ g₀ N).app U s₀ = (b f₀ f₁ g₀ g₁ hg N).app U s₁) :
    ∃ s : Γ(G f₀ f₁ g₀ g₁ hg N, U), (π₀ f₀ f₁ g₀ g₁ hg N).app U s = s₀ ∧ (π₁ f₀ f₁ g₀ g₁ hg N).app U s = s₁ :=
  (glue_exists f₀ f₁ g₀ g₁ hg N).choose_spec.choose_spec.choose_spec.2.2 U s₀ s₁ h

theorem π_comm_app (W : X.Opens) (s : Γ(G f₀ f₁ g₀ g₁ hg N, W)) :
    (a f₀ g₀ N).app W ((π₀ f₀ f₁ g₀ g₁ hg N).app W s) =
      (b f₀ f₁ g₀ g₁ hg N).app W ((π₁ f₀ f₁ g₀ g₁ hg N).app W s) := by
  have h := congrArg (fun φ => Scheme.Modules.Hom.app φ W s) (π_comm f₀ f₁ g₀ g₁ hg N)
  simp only [Scheme.Modules.Hom.comp_app] at h
  exact h

include hov in
theorem bijective_π₀_app {W : X.Opens} (hW : W ≤ f₀.opensRange) :
    Function.Bijective ((π₀ f₀ f₁ g₀ g₁ hg N).app W) := by
  obtain ⟨binj, bsurj⟩ := bijective_b_app f₀ f₁ g₀ g₁ hg hov N hW
  constructor
  · intro s t hst
    apply π_inj f₀ f₁ g₀ g₁ hg N W
    refine Prod.ext hst (binj ?_)
    rw [← π_comm_app, ← π_comm_app, hst]
  · intro s₀
    obtain ⟨s₁, hs₁⟩ := bsurj ((a f₀ g₀ N).app W s₀)
    obtain ⟨s, hs, -⟩ := π_lift f₀ f₁ g₀ g₁ hg N W s₀ s₁ hs₁.symm
    exact ⟨s, hs⟩

include hov in
theorem bijective_π₁_app {W : X.Opens} (hW : W ≤ f₁.opensRange) :
    Function.Bijective ((π₁ f₀ f₁ g₀ g₁ hg N).app W) := by
  obtain ⟨ainj, asurj⟩ := bijective_a_app f₀ f₁ g₀ g₁ hg hov N hW
  constructor
  · intro s t hst
    apply π_inj f₀ f₁ g₀ g₁ hg N W
    refine Prod.ext (ainj ?_) hst
    rw [π_comm_app, π_comm_app, hst]
  · intro s₁
    obtain ⟨s₀, hs₀⟩ := asurj ((b f₀ f₁ g₀ g₁ hg N).app W s₁)
    obtain ⟨s, -, hs⟩ := π_lift f₀ f₁ g₀ g₁ hg N W s₀ s₁ hs₀
    exact ⟨s, hs⟩

def η₀ : N ⟶ N0 f₀ N := (restrictAdjunction f₀).unit.app N

def η₁ : N ⟶ N1 f₁ N := (restrictAdjunction f₁).unit.app N

theorem η₀_apply (W : X.Opens) (s : Γ(N, W)) :
    (η₀ f₀ N).app W s = N.presheaf.map (homOfLE (f₀.image_preimage_le W)).op s := rfl
theorem η₁_apply (W : X.Opens) (s : Γ(N, W)) :
    (η₁ f₁ N).app W s = N.presheaf.map (homOfLE (f₁.image_preimage_le W)).op s := rfl

theorem η_comm : η₀ f₀ N ≫ a f₀ g₀ N = η₁ f₁ N ≫ b f₀ f₁ g₀ g₁ hg N := by
  apply Scheme.Modules.hom_ext; intro W; ext s
  rw [comp_app_apply, comp_app_apply, a_apply, b_apply, η₀_apply, η₁_apply, map_map, map_map]
  rfl

def can : N ⟶ G f₀ f₁ g₀ g₁ hg N :=
  lift (a f₀ g₀ N) (b f₀ f₁ g₀ g₁ hg N) (π₀ f₀ f₁ g₀ g₁ hg N) (π₁ f₀ f₁ g₀ g₁ hg N)
    (π_inj f₀ f₁ g₀ g₁ hg N) (π_lift f₀ f₁ g₀ g₁ hg N) (η₀ f₀ N) (η₁ f₁ N) (η_comm f₀ f₁ g₀ g₁ hg N)

theorem can_π₀ : can f₀ f₁ g₀ g₁ hg N ≫ π₀ f₀ f₁ g₀ g₁ hg N = η₀ f₀ N := lift_π₀ ..
theorem can_π₁ : can f₀ f₁ g₀ g₁ hg N ≫ π₁ f₀ f₁ g₀ g₁ hg N = η₁ f₁ N := lift_π₁ ..

theorem bijective_of_comp {A B C : X.Modules} (v : A ⟶ B) (p : B ⟶ C) (w : A ⟶ C) (h : v ≫ p = w) (W : X.Opens)
    (hp : Function.Bijective (p.app W)) (hw : Function.Bijective (w.app W)) : Function.Bijective (v.app W) := by
  have hc : Function.Bijective ((v ≫ p).app W) := by rw [h]; exact hw
  rw [Scheme.Modules.Hom.comp_app] at hc
  change Function.Bijective ((p.app W) ∘ (v.app W)) at hc
  exact ⟨hc.1.of_comp, (Function.Surjective.of_comp_iff' hp _).mp hc.2⟩

variable (hcov : f₀.opensRange ⊔ f₁.opensRange = ⊤)

include hov hcov in
theorem isIso_can : IsIso (can f₀ f₁ g₀ g₁ hg N) := by
  refine Scheme.Modules.Hom.isIso_of_isIso_app_of_iSup_eq_top (can f₀ f₁ g₀ g₁ hg N)
    (fun i : Bool => cond i f₀.opensRange f₁.opensRange) ?_ ?_
  · rw [iSup_bool_eq]; exact hcov
  · intro i V hV
    rw [ConcreteCategory.isIso_iff_bijective]
    cases i with
    | true =>
      exact bijective_of_comp _ _ _ (can_π₀ f₀ f₁ g₀ g₁ hg N) V (bijective_π₀_app f₀ f₁ g₀ g₁ hg hov N hV)
        (bijective_unit_app f₀ N hV)
    | false =>
      exact bijective_of_comp _ _ _ (can_π₁ f₀ f₁ g₀ g₁ hg N) V (bijective_π₁_app f₀ f₁ g₀ g₁ hg hov N hV)
        (bijective_unit_app f₁ N hV)

variable {M : X.Modules} (ψ₀ : M.restrict f₀ ⟶ N.restrict f₀) (ψ₁ : M.restrict f₁ ⟶ N.restrict f₁)
  (hψ : (restrictFunctorComp g₀ f₀).hom.app M ≫ (restrictFunctor g₀).map ψ₀ ≫ (restrictFunctorComp g₀ f₀).inv.app N =
    (restrictFunctorCongr hg).hom.app M ≫ (restrictFunctorComp g₁ f₁).hom.app M ≫ (restrictFunctor g₁).map ψ₁ ≫
      (restrictFunctorComp g₁ f₁).inv.app N ≫ (restrictFunctorCongr hg).inv.app N)

def u₀ : M ⟶ N0 f₀ N := η₀ f₀ M ≫ (pushforward f₀).map ψ₀
def u₁ : M ⟶ N1 f₁ N := η₁ f₁ M ≫ (pushforward f₁).map ψ₁

theorem u₀_apply (W : X.Opens) (s : Γ(M, W)) :
    (u₀ f₀ N ψ₀).app W s = ψ₀.app (f₀ ⁻¹ᵁ W) (M.presheaf.map (homOfLE (f₀.image_preimage_le W)).op s) := rfl
theorem u₁_apply (W : X.Opens) (s : Γ(M, W)) :
    (u₁ f₁ N ψ₁).app W s = ψ₁.app (f₁ ⁻¹ᵁ W) (M.presheaf.map (homOfLE (f₁.image_preimage_le W)).op s) := rfl

omit [IsOpenImmersion f₀] in
theorem g₀_image_le (W : X.Opens) : g₀ ''ᵁ ((g₀ ≫ f₀) ⁻¹ᵁ W) ≤ f₀ ⁻¹ᵁ W := by
  rintro y ⟨z, hz, rfl⟩
  simpa using hz

omit [IsOpenImmersion f₀] [IsOpenImmersion f₁] [IsOpenImmersion g₀] in
include hg in
theorem g₁_image_le (W : X.Opens) : g₁ ''ᵁ ((g₀ ≫ f₀) ⁻¹ᵁ W) ≤ f₁ ⁻¹ᵁ W := by
  rintro y ⟨z, hz, rfl⟩
  rw [preimage_eq_of_eq hg] at hz
  simpa using hz

theorem u₀_a_apply (W : X.Opens) (s : Γ(M, W))
    (k₁ : op W ⟶ op (f₀ ''ᵁ (g₀ ''ᵁ ((g₀ ≫ f₀) ⁻¹ᵁ W))))
    (k₂ : op (f₀ ''ᵁ (g₀ ''ᵁ ((g₀ ≫ f₀) ⁻¹ᵁ W))) ⟶ op ((g₀ ≫ f₀) ''ᵁ ((g₀ ≫ f₀) ⁻¹ᵁ W))) :
    (u₀ f₀ N ψ₀ ≫ a f₀ g₀ N).app W s =
      N.presheaf.map k₂ (ψ₀.app (g₀ ''ᵁ ((g₀ ≫ f₀) ⁻¹ᵁ W)) (M.presheaf.map k₁ s)) := by
  rw [comp_app_apply, a_apply, u₀_apply]
  have nat := app_naturality ψ₀ (homOfLE (g₀_image_le f₀ g₀ W)).op
    (M.presheaf.map (homOfLE (f₀.image_preimage_le W)).op s)
  have lhs : N.presheaf.map (homOfLE (le_a f₀ g₀ W)).op
      (ψ₀.app (f₀ ⁻¹ᵁ W) (M.presheaf.map (homOfLE (f₀.image_preimage_le W)).op s)) =
      N.presheaf.map k₂ ((N.restrict f₀).presheaf.map (homOfLE (g₀_image_le f₀ g₀ W)).op
        (ψ₀.app (f₀ ⁻¹ᵁ W) (M.presheaf.map (homOfLE (f₀.image_preimage_le W)).op s))) := by
    rw [restrict_map_apply, map_map]; rfl
  have hx : (M.restrict f₀).presheaf.map (homOfLE (g₀_image_le f₀ g₀ W)).op
      (M.presheaf.map (homOfLE (f₀.image_preimage_le W)).op s) = M.presheaf.map k₁ s := by
    rw [restrict_map_apply, map_map]; rfl
  refine lhs.trans ?_
  rw [← nat, hx]

theorem u₁_b_apply (W : X.Opens) (s : Γ(M, W))
    (k₁ : op W ⟶ op (f₁ ''ᵁ (g₁ ''ᵁ ((g₀ ≫ f₀) ⁻¹ᵁ W))))
    (k₂ : op (f₁ ''ᵁ (g₁ ''ᵁ ((g₀ ≫ f₀) ⁻¹ᵁ W))) ⟶ op ((g₀ ≫ f₀) ''ᵁ ((g₀ ≫ f₀) ⁻¹ᵁ W))) :
    (u₁ f₁ N ψ₁ ≫ b f₀ f₁ g₀ g₁ hg N).app W s =
      N.presheaf.map k₂ (ψ₁.app (g₁ ''ᵁ ((g₀ ≫ f₀) ⁻¹ᵁ W)) (M.presheaf.map k₁ s)) := by
  rw [comp_app_apply, b_apply, u₁_apply]
  have nat := app_naturality ψ₁ (homOfLE (g₁_image_le f₀ f₁ g₀ g₁ hg W)).op
    (M.presheaf.map (homOfLE (f₁.image_preimage_le W)).op s)
  have lhs : N.presheaf.map (homOfLE (le_b f₀ f₁ g₀ g₁ hg W)).op
      (ψ₁.app (f₁ ⁻¹ᵁ W) (M.presheaf.map (homOfLE (f₁.image_preimage_le W)).op s)) =
      N.presheaf.map k₂ ((N.restrict f₁).presheaf.map (homOfLE (g₁_image_le f₀ f₁ g₀ g₁ hg W)).op
        (ψ₁.app (f₁ ⁻¹ᵁ W) (M.presheaf.map (homOfLE (f₁.image_preimage_le W)).op s))) := by
    rw [restrict_map_apply, map_map]; rfl
  have hx : (M.restrict f₁).presheaf.map (homOfLE (g₁_image_le f₀ f₁ g₀ g₁ hg W)).op
      (M.presheaf.map (homOfLE (f₁.image_preimage_le W)).op s) = M.presheaf.map k₁ s := by
    rw [restrict_map_apply, map_map]; rfl
  refine lhs.trans ?_
  rw [← nat, hx]

include hψ in

theorem hψ_app (V : Y₀₁.Opens) (t : Γ(M, (g₀ ≫ f₀) ''ᵁ V))
    (e₁ : op ((g₀ ≫ f₀) ''ᵁ V) ⟶ op (f₀ ''ᵁ (g₀ ''ᵁ V)))
    (e₂ : op (f₀ ''ᵁ (g₀ ''ᵁ V)) ⟶ op ((g₀ ≫ f₀) ''ᵁ V))
    (e₃ : op ((g₀ ≫ f₀) ''ᵁ V) ⟶ op (f₁ ''ᵁ (g₁ ''ᵁ V)))
    (e₄ : op (f₁ ''ᵁ (g₁ ''ᵁ V)) ⟶ op ((g₀ ≫ f₀) ''ᵁ V)) :
    N.presheaf.map e₂ (ψ₀.app (g₀ ''ᵁ V) (M.presheaf.map e₁ t)) =
      N.presheaf.map e₄ (ψ₁.app (g₁ ''ᵁ V) (M.presheaf.map e₃ t)) := by
  have key := congrArg (fun T => Scheme.Modules.Hom.app T V (show Γ(M.restrict (g₀ ≫ f₀), V) from t)) hψ
  simp only [comp_app_apply] at key
  have key' : N.presheaf.map (eqToHom (image_comp_eq g₀ f₀ V)).op
      (ψ₀.app (g₀ ''ᵁ V) (M.presheaf.map (eqToHom (image_comp_eq g₀ f₀ V).symm).op t)) =
      N.presheaf.map (eqToHom (image_eq_of_eq hg V)).op (N.presheaf.map (eqToHom (image_comp_eq g₁ f₁ V)).op
        (ψ₁.app (g₁ ''ᵁ V) (M.presheaf.map (eqToHom (image_comp_eq g₁ f₁ V).symm).op
          (M.presheaf.map (eqToHom (image_eq_of_eq hg V).symm).op t)))) := key
  rw [map_map, map_map] at key'
  obtain rfl : e₁ = (eqToHom (image_comp_eq g₀ f₀ V).symm).op := op_hom_eq _ _
  obtain rfl : e₂ = (eqToHom (image_comp_eq g₀ f₀ V)).op := op_hom_eq _ _
  obtain rfl : e₃ = (eqToHom (image_eq_of_eq hg V).symm).op ≫ (eqToHom (image_comp_eq g₁ f₁ V).symm).op :=
    op_hom_eq _ _
  obtain rfl : e₄ = (eqToHom (image_comp_eq g₁ f₁ V)).op ≫ (eqToHom (image_eq_of_eq hg V)).op := op_hom_eq _ _
  exact key'

include hψ in
theorem u_comm : u₀ f₀ N ψ₀ ≫ a f₀ g₀ N = u₁ f₁ N ψ₁ ≫ b f₀ f₁ g₀ g₁ hg N := by
  apply Scheme.Modules.hom_ext; intro W; ext s
  have E0 : f₀ ''ᵁ (g₀ ''ᵁ ((g₀ ≫ f₀) ⁻¹ᵁ W)) = (g₀ ≫ f₀) ''ᵁ ((g₀ ≫ f₀) ⁻¹ᵁ W) :=
    (image_comp_eq g₀ f₀ _).symm
  have E1 : f₁ ''ᵁ (g₁ ''ᵁ ((g₀ ≫ f₀) ⁻¹ᵁ W)) = (g₀ ≫ f₀) ''ᵁ ((g₀ ≫ f₀) ⁻¹ᵁ W) := by
    rw [← image_comp_eq g₁ f₁, image_eq_of_eq hg]
  have h0 := u₀_a_apply f₀ g₀ N ψ₀ W s
    ((eqToHom E0 ≫ homOfLE ((g₀ ≫ f₀).image_preimage_le W)).op) (eqToHom E0.symm).op
  have h1 := u₁_b_apply f₀ f₁ g₀ g₁ hg N ψ₁ W s
    ((eqToHom E1 ≫ homOfLE ((g₀ ≫ f₀).image_preimage_le W)).op) (eqToHom E1.symm).op
  change (u₀ f₀ N ψ₀ ≫ a f₀ g₀ N).app W s = (u₁ f₁ N ψ₁ ≫ b f₀ f₁ g₀ g₁ hg N).app W s
  rw [h0, h1, op_comp, op_comp, ← map_map, ← map_map]
  exact hψ_app f₀ f₁ g₀ g₁ hg N ψ₀ ψ₁ hψ _ _ _ _ _ _

def v : M ⟶ G f₀ f₁ g₀ g₁ hg N :=
  lift (a f₀ g₀ N) (b f₀ f₁ g₀ g₁ hg N) (π₀ f₀ f₁ g₀ g₁ hg N) (π₁ f₀ f₁ g₀ g₁ hg N)
    (π_inj f₀ f₁ g₀ g₁ hg N) (π_lift f₀ f₁ g₀ g₁ hg N) (u₀ f₀ N ψ₀) (u₁ f₁ N ψ₁)
    (u_comm f₀ f₁ g₀ g₁ hg N ψ₀ ψ₁ hψ)

theorem v_π₀ : v f₀ f₁ g₀ g₁ hg N ψ₀ ψ₁ hψ ≫ π₀ f₀ f₁ g₀ g₁ hg N = u₀ f₀ N ψ₀ := lift_π₀ ..
theorem v_π₁ : v f₀ f₁ g₀ g₁ hg N ψ₀ ψ₁ hψ ≫ π₁ f₀ f₁ g₀ g₁ hg N = u₁ f₁ N ψ₁ := lift_π₁ ..

def φ : M ⟶ N :=
  haveI := isIso_can f₀ f₁ g₀ g₁ hg hov N hcov
  v f₀ f₁ g₀ g₁ hg N ψ₀ ψ₁ hψ ≫ inv (can f₀ f₁ g₀ g₁ hg N)

theorem φ_can : φ f₀ f₁ g₀ g₁ hg hov N hcov ψ₀ ψ₁ hψ ≫ can f₀ f₁ g₀ g₁ hg N = v f₀ f₁ g₀ g₁ hg N ψ₀ ψ₁ hψ := by
  haveI := isIso_can f₀ f₁ g₀ g₁ hg hov N hcov
  simp [φ]

theorem φ_η₀ : φ f₀ f₁ g₀ g₁ hg hov N hcov ψ₀ ψ₁ hψ ≫ η₀ f₀ N = u₀ f₀ N ψ₀ := by
  rw [← can_π₀ f₀ f₁ g₀ g₁ hg N, ← Category.assoc, φ_can, v_π₀]

theorem φ_η₁ : φ f₀ f₁ g₀ g₁ hg hov N hcov ψ₀ ψ₁ hψ ≫ η₁ f₁ N = u₁ f₁ N ψ₁ := by
  rw [← can_π₁ f₀ f₁ g₀ g₁ hg N, ← Category.assoc, φ_can, v_π₁]

theorem restrict_φ₀ : (restrictFunctor f₀).map (φ f₀ f₁ g₀ g₁ hg hov N hcov ψ₀ ψ₁ hψ) = ψ₀ := by
  apply Scheme.Modules.hom_ext; intro V; ext x
  rw [restrict_app_apply]
  have key := congrArg (fun T => Scheme.Modules.Hom.app T (f₀ ''ᵁ V) (show Γ(M, f₀ ''ᵁ V) from x))
    (φ_η₀ f₀ f₁ g₀ g₁ hg hov N hcov ψ₀ ψ₁ hψ)
  have key' : N.presheaf.map (homOfLE (f₀.image_preimage_le (f₀ ''ᵁ V))).op
      ((φ f₀ f₁ g₀ g₁ hg hov N hcov ψ₀ ψ₁ hψ).app (f₀ ''ᵁ V) x) =
      ψ₀.app (f₀ ⁻¹ᵁ (f₀ ''ᵁ V)) (M.presheaf.map (homOfLE (f₀.image_preimage_le (f₀ ''ᵁ V))).op x) := key
  have hV : f₀ ⁻¹ᵁ (f₀ ''ᵁ V) = V := f₀.preimage_image_eq V
  have nat := app_naturality ψ₀ (homOfLE hV.ge).op
    (M.presheaf.map (homOfLE (f₀.image_preimage_le (f₀ ''ᵁ V))).op x)
  have hx : (M.restrict f₀).presheaf.map (homOfLE hV.ge).op
      (M.presheaf.map (homOfLE (f₀.image_preimage_le (f₀ ''ᵁ V))).op x) = x := by
    rw [restrict_map_apply, map_map]; exact map_endo M _ x
  have hy : ∀ y : Γ(N, f₀ ''ᵁ V), (N.restrict f₀).presheaf.map (homOfLE hV.ge).op
      (N.presheaf.map (homOfLE (f₀.image_preimage_le (f₀ ''ᵁ V))).op y) = y := fun y => by
    rw [restrict_map_apply, map_map]; exact map_endo N _ y
  rw [hx, ← key', hy] at nat
  exact nat.symm

theorem restrict_φ₁ : (restrictFunctor f₁).map (φ f₀ f₁ g₀ g₁ hg hov N hcov ψ₀ ψ₁ hψ) = ψ₁ := by
  apply Scheme.Modules.hom_ext; intro V; ext x
  rw [restrict_app_apply]
  have key := congrArg (fun T => Scheme.Modules.Hom.app T (f₁ ''ᵁ V) (show Γ(M, f₁ ''ᵁ V) from x))
    (φ_η₁ f₀ f₁ g₀ g₁ hg hov N hcov ψ₀ ψ₁ hψ)
  have key' : N.presheaf.map (homOfLE (f₁.image_preimage_le (f₁ ''ᵁ V))).op
      ((φ f₀ f₁ g₀ g₁ hg hov N hcov ψ₀ ψ₁ hψ).app (f₁ ''ᵁ V) x) =
      ψ₁.app (f₁ ⁻¹ᵁ (f₁ ''ᵁ V)) (M.presheaf.map (homOfLE (f₁.image_preimage_le (f₁ ''ᵁ V))).op x) := key
  have hV : f₁ ⁻¹ᵁ (f₁ ''ᵁ V) = V := f₁.preimage_image_eq V
  have nat := app_naturality ψ₁ (homOfLE hV.ge).op
    (M.presheaf.map (homOfLE (f₁.image_preimage_le (f₁ ''ᵁ V))).op x)
  have hx : (M.restrict f₁).presheaf.map (homOfLE hV.ge).op
      (M.presheaf.map (homOfLE (f₁.image_preimage_le (f₁ ''ᵁ V))).op x) = x := by
    rw [restrict_map_apply, map_map]; exact map_endo M _ x
  have hy : ∀ y : Γ(N, f₁ ''ᵁ V), (N.restrict f₁).presheaf.map (homOfLE hV.ge).op
      (N.presheaf.map (homOfLE (f₁.image_preimage_le (f₁ ''ᵁ V))).op y) = y := fun y => by
    rw [restrict_map_apply, map_map]; exact map_endo N _ y
  rw [hx, ← key', hy] at nat
  exact nat.symm

end Glue

end AlgebraicGeometry.Scheme.Modules.GlueHom

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_hom_restrict_eq_of_isOpenImmersion.AlgebraicGeometry Opposite TopologicalSpace"

open AlgebraicGeometry.Scheme.Modules.GlueHom in
theorem solution
    {X Y₀ Y₁ Y₀₁ : Scheme.{u}} (f₀ : Y₀ ⟶ X) (f₁ : Y₁ ⟶ X) [IsOpenImmersion f₀] [IsOpenImmersion f₁]
    (g₀ : Y₀₁ ⟶ Y₀) (g₁ : Y₀₁ ⟶ Y₁) [IsOpenImmersion g₀] [IsOpenImmersion g₁]
    (hg : g₀ ≫ f₀ = g₁ ≫ f₁) (hcov : f₀.opensRange ⊔ f₁.opensRange = ⊤)
    (hov : f₀.opensRange ⊓ f₁.opensRange ≤ (g₀ ≫ f₀).opensRange)
    {M N : X.Modules} (ψ₀ : M.restrict f₀ ⟶ N.restrict f₀) (ψ₁ : M.restrict f₁ ⟶ N.restrict f₁)
    (hψ : (Scheme.Modules.restrictFunctorComp g₀ f₀).hom.app M ≫ (Scheme.Modules.restrictFunctor g₀).map ψ₀ ≫
            (Scheme.Modules.restrictFunctorComp g₀ f₀).inv.app N =
          (Scheme.Modules.restrictFunctorCongr hg).hom.app M ≫
            (Scheme.Modules.restrictFunctorComp g₁ f₁).hom.app M ≫ (Scheme.Modules.restrictFunctor g₁).map ψ₁ ≫
            (Scheme.Modules.restrictFunctorComp g₁ f₁).inv.app N ≫ (Scheme.Modules.restrictFunctorCongr hg).inv.app N) :
    ∃ φ : M ⟶ N, (Scheme.Modules.restrictFunctor f₀).map φ = ψ₀ ∧ (Scheme.Modules.restrictFunctor f₁).map φ = ψ₁ :=
  ⟨φ f₀ f₁ g₀ g₁ hg hov N hcov ψ₀ ψ₁ hψ, restrict_φ₀ .., restrict_φ₁ ..⟩
end
end S_AlgebraicGeometry_Scheme_Modules_exists_hom_restrict_eq_of_isOpenImmersion
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.exists_hom_restrict_eq_of_isOpenImmersion
    {X Y₀ Y₁ Y₀₁ : Scheme.{u}} (f₀ : Y₀ ⟶ X) (f₁ : Y₁ ⟶ X) [IsOpenImmersion f₀] [IsOpenImmersion f₁]
    (g₀ : Y₀₁ ⟶ Y₀) (g₁ : Y₀₁ ⟶ Y₁) [IsOpenImmersion g₀] [IsOpenImmersion g₁]
    (hg : g₀ ≫ f₀ = g₁ ≫ f₁) (hcov : f₀.opensRange ⊔ f₁.opensRange = ⊤)
    (hov : f₀.opensRange ⊓ f₁.opensRange ≤ (g₀ ≫ f₀).opensRange)
    {M N : X.Modules} (ψ₀ : M.restrict f₀ ⟶ N.restrict f₀) (ψ₁ : M.restrict f₁ ⟶ N.restrict f₁)
    (hψ : (Scheme.Modules.restrictFunctorComp g₀ f₀).hom.app M ≫ (Scheme.Modules.restrictFunctor g₀).map ψ₀ ≫
            (Scheme.Modules.restrictFunctorComp g₀ f₀).inv.app N =
          (Scheme.Modules.restrictFunctorCongr hg).hom.app M ≫
            (Scheme.Modules.restrictFunctorComp g₁ f₁).hom.app M ≫ (Scheme.Modules.restrictFunctor g₁).map ψ₁ ≫
            (Scheme.Modules.restrictFunctorComp g₁ f₁).inv.app N ≫ (Scheme.Modules.restrictFunctorCongr hg).inv.app N) :
    ∃ φ : M ⟶ N, (Scheme.Modules.restrictFunctor f₀).map φ = ψ₀ ∧ (Scheme.Modules.restrictFunctor f₁).map φ = ψ₁ := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_hom_restrict_eq_of_isOpenImmersion.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible

set_option autoImplicit false

universe u

noncomputable section

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "tilde.map Scheme.Modules.Hom.app_smul IsOpenImmersion.of_comp Scheme.Modules.pullback tilde.toOpen_map_app Scheme.Hom Scheme.Modules.Hom.comp_app Scheme.Modules.Hom Scheme.Hom.image_preimage_eq_opensRange_inf Scheme.Hom.image_top_eq_opensRange moduleSpecΓFunctor Scheme.Modules.restrictFunctorCongr Spec Spec.map Scheme Scheme.Modules.restrictFunctor IsAffineOpen.fromSpec_app_self Scheme.Modules.Hom.id_app Scheme.Modules.restrictFunctorIsoPullback IsOpenImmersion Scheme.Modules.fromTildeΓ modulesSpecToSheaf tilde.functor Scheme.Modules.toOpen_fromTildeΓ_app Scheme.Modules.restrictFunctorComp StructureSheaf.globalSectionsIso IsAffineOpen Scheme.Modules tilde Scheme.Modules.map_smul tilde.toOpen Scheme.ΓSpecIso Scheme.TwoAffineOpenCover Scheme.Modules.IsInvertible Scheme.Modules.isIso_fromTildeGamma_of_locallyTrivial Scheme.Modules.hom_ext_of_isIso_fromTildeGamma Scheme.Modules.exists_hom_restrict_eq_of_isOpenImmersion Scheme.Modules.Hom.isIso_of_isIso_app_of_iSup_eq_top Scheme.TwoAffineOpenCover.exists_sectionsOf_overlap_linearEquiv_baseChange_of_isInvertible"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "Modules.Hom.app_smul ringCatSheaf Modules.pullback Hom.id_app Hom Γ Modules.Hom.comp_app Modules.Hom Hom.image_preimage_eq_opensRange_inf Hom.image_top_eq_opensRange Modules.restrictFunctorCongr Modules.restrictFunctor Modules.Hom.id_app Modules.restrictFunctorIsoPullback Modules.fromTildeΓ restrictFunctor Hom.comp_app Modules.toOpen_fromTildeΓ_app Modules.restrictFunctorComp Modules Opens Modules.map_smul restrict ΓSpecIso TwoAffineOpenCover Modules.IsInvertible Modules.isIso_fromTildeGamma_of_locallyTrivial Modules.hom_ext_of_isIso_fromTildeGamma Modules.exists_hom_restrict_eq_of_isOpenImmersion Modules.Hom.isIso_of_isIso_app_of_iSup_eq_top TwoAffineOpenCover.exists_sectionsOf_overlap_linearEquiv_baseChange_of_isInvertible"
namespace TwoAffineOpenCover
p2m_export "AlgebraicGeometry.Scheme.TwoAffineOpenCover" "cover pullback isAffineOpen_U0 isAffineOpen_inf U1 U0 sup_eq_top isAffineOpen_U1 sectionsOf exists_sectionsOf_overlap_linearEquiv_baseChange_of_isInvertible"
namespace GlueIso
p2m_open "AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicGeometry.Scheme AlgebraicGeometry"

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry Opposite TopologicalSpace TensorProduct AlgebraicGeometry.Scheme.Modules"

section Generic

variable {Y : Scheme.{u}}

theorem op_hom_eq {U V : Y.Opens} (i j : op U ⟶ op V) : i = j :=
  Quiver.Hom.unop_inj (Subsingleton.elim _ _)

theorem map_endo (M : Y.Modules) {U : Y.Opens} (i : op U ⟶ op U) (x : Γ(M, U)) :
    M.presheaf.map i x = x := by
  rw [op_hom_eq i (𝟙 _), CategoryTheory.Functor.map_id]; rfl

theorem map_map (M : Y.Modules) {U V W : Y.Opens} (i : op U ⟶ op V) (j : op V ⟶ op W) (x : Γ(M, U)) :
    M.presheaf.map j (M.presheaf.map i x) = M.presheaf.map (i ≫ j) x := by
  rw [Functor.map_comp]; rfl

theorem map_irrel (M : Y.Modules) {U V : Y.Opens} (i j : op U ⟶ op V) (x : Γ(M, U)) :
    M.presheaf.map i x = M.presheaf.map j x := by rw [op_hom_eq i j]

theorem ring_map_endo {U : Y.Opens} (i : op U ⟶ op U) (x : Y.presheaf.obj (op U)) :
    Y.presheaf.map i x = x := by
  rw [op_hom_eq i (𝟙 _), CategoryTheory.Functor.map_id]; rfl

theorem ring_map_map {U V W : Y.Opens} (i : op U ⟶ op V) (j : op V ⟶ op W) (x : Y.presheaf.obj (op U)) :
    Y.presheaf.map j (Y.presheaf.map i x) = Y.presheaf.map (i ≫ j) x := by
  rw [Functor.map_comp]; rfl

theorem ring_map_irrel {U V : Y.Opens} (i j : op U ⟶ op V) (x : Y.presheaf.obj (op U)) :
    Y.presheaf.map i x = Y.presheaf.map j x := by rw [op_hom_eq i j]

theorem app_naturality {M N : Y.Modules} (φ : M ⟶ N) {U V : Y.Opens} (i : op U ⟶ op V) (x : Γ(M, U)) :
    φ.app V (M.presheaf.map i x) = N.presheaf.map i (φ.app U x) :=
  ConcreteCategory.congr_hom (φ.mapPresheaf.naturality i) x

theorem comp_app_apply {M N K : Y.Modules} (φ : M ⟶ N) (ψ : N ⟶ K) (U : Y.Opens) (x : Γ(M, U)) :
    (φ ≫ ψ).app U x = ψ.app U (φ.app U x) := rfl

def restrictSectionToImage {X A : Scheme.{u}} (p : A ⟶ X) [IsOpenImmersion p] (M : X.Modules) (V : A.Opens)
    (x : Γ(M.restrict p, V)) : Γ(M, p ''ᵁ V) := x
def imageSectionToRestrict {X A : Scheme.{u}} (p : A ⟶ X) [IsOpenImmersion p] (M : X.Modules) (V : A.Opens)
    (x : Γ(M, p ''ᵁ V)) : Γ(M.restrict p, V) := x

section RSec

variable {X A : Scheme.{u}} (p : A ⟶ X) [IsOpenImmersion p] (M : X.Modules) (V : A.Opens)

theorem restrictSectionToImage_imageSectionToRestrict (x : Γ(M, p ''ᵁ V)) : restrictSectionToImage p M V (imageSectionToRestrict p M V x) = x := rfl
theorem imageSectionToRestrict_restrictSectionToImage (x : Γ(M.restrict p, V)) : imageSectionToRestrict p M V (restrictSectionToImage p M V x) = x := rfl
theorem restrictSectionToImage_injective : Function.Injective (restrictSectionToImage p M V) := fun _ _ h => h
theorem restrictSectionToImage_add (x y : Γ(M.restrict p, V)) : restrictSectionToImage p M V (x + y) = restrictSectionToImage p M V x + restrictSectionToImage p M V y := rfl
theorem imageSectionToRestrict_add (x y : Γ(M, p ''ᵁ V)) : imageSectionToRestrict p M V (x + y) = imageSectionToRestrict p M V x + imageSectionToRestrict p M V y := rfl

theorem restrictSectionToImage_smul (ρ : A.presheaf.obj (op V)) (z : Γ(M.restrict p, V)) :
    restrictSectionToImage p M V (ρ • z) = ((p.appIso V).inv ρ) • restrictSectionToImage p M V z := rfl
theorem imageSectionToRestrict_smul (a : X.presheaf.obj (op (p ''ᵁ V))) (y : Γ(M, p ''ᵁ V)) :
    imageSectionToRestrict p M V (a • y) = ((p.appIso V).hom a) • imageSectionToRestrict p M V y := by
  apply restrictSectionToImage_injective p M V
  rw [restrictSectionToImage_smul, restrictSectionToImage_imageSectionToRestrict, restrictSectionToImage_imageSectionToRestrict, ← CommRingCat.comp_apply, Iso.hom_inv_id]
  rfl
theorem restrictSectionToImage_map {V' : A.Opens} (i : op V ⟶ op V') (z : Γ(M.restrict p, V)) :
    restrictSectionToImage p M V' ((M.restrict p).presheaf.map i z) = M.presheaf.map (p.opensFunctor.map i.unop).op (restrictSectionToImage p M V z) := rfl
theorem imageSectionToRestrict_map {V' : A.Opens} (i : op V ⟶ op V') (y : Γ(M, p ''ᵁ V)) :
    (M.restrict p).presheaf.map i (imageSectionToRestrict p M V y) = imageSectionToRestrict p M V' (M.presheaf.map (p.opensFunctor.map i.unop).op y) := rfl

end RSec

theorem locallyTrivial_of_iso {M N : Y.Modules} (e : M ≅ N) (hM : Scheme.Modules.IsInvertible M) :
    ∀ y : Y, ∃ (V : Y.Opens), y ∈ V ∧
      Nonempty ((Scheme.Modules.pullback V.ι).obj N ≅ SheafOfModules.unit V.toScheme.ringCatSheaf) := by
  intro y
  obtain ⟨V, hy, ⟨eV⟩⟩ := hM.1 y
  exact ⟨V, hy, ⟨((Scheme.Modules.pullback V.ι).mapIso e).symm ≪≫ eV⟩⟩

end Generic

section SpecGeneric

variable {R : CommRingCat.{u}}

theorem tilde_map_app_toOpen {M N : ModuleCat.{u} R} (f : M ⟶ N) (U : (Spec R).Opens) (m : M) :
    (tilde.map f).app U (tilde.toOpen M U m : Γ(tilde M, U)) = tilde.toOpen N U (f m) := by
  have h := tilde.toOpen_map_app f U
  exact ConcreteCategory.congr_hom h m

theorem fromTildeΓ_app_top_toOpen (M : (Spec (.of R)).Modules)
    (m : (modulesSpecToSheaf.obj M).presheaf.obj (op ⊤)) :
    (Scheme.Modules.fromTildeΓ M).app ⊤
      (show Γ(tilde ((modulesSpecToSheaf.obj M).presheaf.obj (op ⊤)), ⊤) from tilde.toOpen _ ⊤ m) =
      (show Γ(M, ⊤) from m) := by
  have h := Scheme.Modules.toOpen_fromTildeΓ_app M ⊤
  have h' := ConcreteCategory.congr_hom h m
  refine h'.trans ?_
  exact map_endo M _ _

end SpecGeneric

section Chart

variable {X : Scheme.{u}} (U : X.Opens) (hU : IsAffineOpen U)

theorem image_top : hU.fromSpec ''ᵁ ⊤ = U := by
  rw [Scheme.Hom.image_top_eq_opensRange, hU.opensRange_fromSpec]

abbrev ιd : op U ⟶ op (hU.fromSpec ''ᵁ ⊤) := (eqToHom (image_top U hU)).op

abbrev ιu : op (hU.fromSpec ''ᵁ ⊤) ⟶ op U := (eqToHom (image_top U hU).symm).op

theorem appIso_inv_ΓSpecIso_inv (r : X.presheaf.obj (op U)) :
    (hU.fromSpec.appIso ⊤).inv ((Scheme.ΓSpecIso (X.presheaf.obj (op U))).inv r) =
      X.presheaf.map (ιd U hU) r := by
  have h1 : (Scheme.ΓSpecIso (X.presheaf.obj (op U))).inv r =
      (Spec (X.presheaf.obj (op U))).presheaf.map
        (homOfLE (show (⊤ : (Spec (X.presheaf.obj (op U))).Opens) ≤ hU.fromSpec ⁻¹ᵁ U from
          hU.fromSpec_preimage_self.ge)).op (hU.fromSpec.app U r) := by
    rw [IsAffineOpen.fromSpec_app_self, CommRingCat.comp_apply, ring_map_map, ring_map_endo]
  rw [h1]
  have h2 := congrArg (fun t => (CommRingCat.Hom.hom t) (hU.fromSpec.app U r))
    (hU.fromSpec.appIso_inv_naturality
      (homOfLE (show (⊤ : (Spec (X.presheaf.obj (op U))).Opens) ≤ hU.fromSpec ⁻¹ᵁ U from
        hU.fromSpec_preimage_self.ge)).op)
  have h2' : (hU.fromSpec.appIso ⊤).inv ((Spec (X.presheaf.obj (op U))).presheaf.map
      (homOfLE (show (⊤ : (Spec (X.presheaf.obj (op U))).Opens) ≤ hU.fromSpec ⁻¹ᵁ U from
        hU.fromSpec_preimage_self.ge)).op (hU.fromSpec.app U r)) =
      X.presheaf.map (hU.fromSpec.opensFunctor.op.map
        (homOfLE (show (⊤ : (Spec (X.presheaf.obj (op U))).Opens) ≤ hU.fromSpec ⁻¹ᵁ U from
          hU.fromSpec_preimage_self.ge)).op)
        ((hU.fromSpec.appIso (hU.fromSpec ⁻¹ᵁ U)).inv (hU.fromSpec.app U r)) := h2
  rw [h2']
  have h3 : (hU.fromSpec.appIso (hU.fromSpec ⁻¹ᵁ U)).inv (hU.fromSpec.app U r) =
      X.presheaf.map (homOfLE (Set.image_preimage_subset hU.fromSpec U.1)).op r :=
    congrArg (fun t => (CommRingCat.Hom.hom t) r) (hU.fromSpec.app_appIso_inv U)
  rw [h3]
  exact (ring_map_map _ _ r).trans (ring_map_irrel _ _ r)

variable (L : X.Modules)

abbrev RL : (Spec (X.presheaf.obj (op U))).Modules := L.restrict hU.fromSpec

abbrev ΓR : ModuleCat (X.presheaf.obj (op U)) :=
  (moduleSpecΓFunctor (R := X.presheaf.obj (op U))).obj (RL U hU L)

def toΓ : ΓR U hU L → Γ(L, hU.fromSpec ''ᵁ ⊤) := fun s => s
def ofΓ : Γ(L, hU.fromSpec ''ᵁ ⊤) → ΓR U hU L := fun s => s

theorem toΓ_ofΓ (x : Γ(L, hU.fromSpec ''ᵁ ⊤)) : toΓ U hU L (ofΓ U hU L x) = x := rfl
theorem ofΓ_toΓ (s : ΓR U hU L) : ofΓ U hU L (toΓ U hU L s) = s := rfl
theorem toΓ_add (s t : ΓR U hU L) : toΓ U hU L (s + t) = toΓ U hU L s + toΓ U hU L t := rfl
theorem ofΓ_add (s t : Γ(L, hU.fromSpec ''ᵁ ⊤)) : ofΓ U hU L (s + t) = ofΓ U hU L s + ofΓ U hU L t := rfl
theorem toΓ_injective : Function.Injective (toΓ U hU L) := fun _ _ h => h

theorem toΓ_eq (s : ΓR U hU L) : (show Γ(RL U hU L, ⊤) from s) = toΓ U hU L s := rfl

theorem toΓ_smul (r : X.presheaf.obj (op U)) (s : ΓR U hU L) :
    toΓ U hU L (r • s) = (X.presheaf.map (ιd U hU) r) • toΓ U hU L s := by
  have h1 : toΓ U hU L (r • s) = ((hU.fromSpec.appIso ⊤).inv
      ((Spec (X.presheaf.obj (op U))).presheaf.map
        (homOfLE (le_top : (⊤ : (Spec (X.presheaf.obj (op U))).Opens) ≤ ⊤)).op
          ((StructureSheaf.globalSectionsIso (X.presheaf.obj (op U))).hom r))) • toΓ U hU L s := rfl
  rw [h1, ring_map_endo]
  change ((hU.fromSpec.appIso ⊤).inv ((Scheme.ΓSpecIso (X.presheaf.obj (op U))).inv r)) • toΓ U hU L s = _
  rw [appIso_inv_ΓSpecIso_inv]

def τ (s : ΓR U hU L) : Γ(L, U) := L.presheaf.map (ιu U hU) (toΓ U hU L s)

def τ' (m : Γ(L, U)) : ΓR U hU L := ofΓ U hU L (L.presheaf.map (ιd U hU) m)

theorem toΓ_τ' (m : Γ(L, U)) : toΓ U hU L (τ' U hU L m) = L.presheaf.map (ιd U hU) m := rfl

theorem τ_τ' (m : Γ(L, U)) : τ U hU L (τ' U hU L m) = m := by
  show L.presheaf.map (ιu U hU) (L.presheaf.map (ιd U hU) m) = m
  rw [map_map, map_endo]

theorem τ'_τ (s : ΓR U hU L) : τ' U hU L (τ U hU L s) = s := by
  show ofΓ U hU L (L.presheaf.map (ιd U hU) (L.presheaf.map (ιu U hU) (toΓ U hU L s))) = s
  rw [map_map, map_endo]; rfl

theorem τ_add (s t : ΓR U hU L) : τ U hU L (s + t) = τ U hU L s + τ U hU L t := by
  show L.presheaf.map (ιu U hU) (toΓ U hU L (s + t)) = _
  rw [toΓ_add, map_add]; rfl

theorem τ'_add (m n : Γ(L, U)) : τ' U hU L (m + n) = τ' U hU L m + τ' U hU L n := by
  show ofΓ U hU L (L.presheaf.map (ιd U hU) (m + n)) = _
  rw [map_add]; rfl

theorem τ_smul (r : X.presheaf.obj (op U)) (s : ΓR U hU L) : τ U hU L (r • s) = r • τ U hU L s := by
  show L.presheaf.map (ιu U hU) (toΓ U hU L (r • s)) = r • L.presheaf.map (ιu U hU) (toΓ U hU L s)
  rw [toΓ_smul, Scheme.Modules.map_smul, ring_map_map, ring_map_endo]

theorem τ'_smul (r : X.presheaf.obj (op U)) (m : Γ(L, U)) : τ' U hU L (r • m) = r • τ' U hU L m := by
  apply toΓ_injective U hU L
  rw [toΓ_smul, toΓ_τ', toΓ_τ', Scheme.Modules.map_smul]

end Chart

end AlgebraicGeometry.Scheme.TwoAffineOpenCover.GlueIso

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "tilde.map Scheme.Modules.Hom.app_smul IsOpenImmersion.of_comp Scheme.Modules.pullback tilde.toOpen_map_app Scheme.Hom Scheme.Modules.Hom.comp_app Scheme.Modules.Hom Scheme.Hom.image_preimage_eq_opensRange_inf Scheme.Hom.image_top_eq_opensRange moduleSpecΓFunctor Scheme.Modules.restrictFunctorCongr Spec Spec.map Scheme Scheme.Modules.restrictFunctor IsAffineOpen.fromSpec_app_self Scheme.Modules.Hom.id_app Scheme.Modules.restrictFunctorIsoPullback IsOpenImmersion Scheme.Modules.fromTildeΓ modulesSpecToSheaf tilde.functor Scheme.Modules.toOpen_fromTildeΓ_app Scheme.Modules.restrictFunctorComp StructureSheaf.globalSectionsIso IsAffineOpen Scheme.Modules tilde Scheme.Modules.map_smul tilde.toOpen Scheme.ΓSpecIso Scheme.TwoAffineOpenCover Scheme.Modules.IsInvertible Scheme.Modules.isIso_fromTildeGamma_of_locallyTrivial Scheme.Modules.hom_ext_of_isIso_fromTildeGamma Scheme.Modules.exists_hom_restrict_eq_of_isOpenImmersion Scheme.Modules.Hom.isIso_of_isIso_app_of_iSup_eq_top Scheme.TwoAffineOpenCover.exists_sectionsOf_overlap_linearEquiv_baseChange_of_isInvertible"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "Modules.Hom.app_smul ringCatSheaf Modules.pullback Hom.id_app Hom Γ Modules.Hom.comp_app Modules.Hom Hom.image_preimage_eq_opensRange_inf Hom.image_top_eq_opensRange Modules.restrictFunctorCongr Modules.restrictFunctor Modules.Hom.id_app Modules.restrictFunctorIsoPullback Modules.fromTildeΓ restrictFunctor Hom.comp_app Modules.toOpen_fromTildeΓ_app Modules.restrictFunctorComp Modules Opens Modules.map_smul restrict ΓSpecIso TwoAffineOpenCover Modules.IsInvertible Modules.isIso_fromTildeGamma_of_locallyTrivial Modules.hom_ext_of_isIso_fromTildeGamma Modules.exists_hom_restrict_eq_of_isOpenImmersion Modules.Hom.isIso_of_isIso_app_of_iSup_eq_top TwoAffineOpenCover.exists_sectionsOf_overlap_linearEquiv_baseChange_of_isInvertible"
namespace TwoAffineOpenCover
p2m_export "AlgebraicGeometry.Scheme.TwoAffineOpenCover" "cover pullback isAffineOpen_U0 isAffineOpen_inf U1 U0 sup_eq_top isAffineOpen_U1 sectionsOf exists_sectionsOf_overlap_linearEquiv_baseChange_of_isInvertible"
namespace GlueIso
p2m_open "AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicGeometry.Scheme AlgebraicGeometry"

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry Opposite TopologicalSpace TensorProduct AlgebraicGeometry.Scheme.Modules"

section ChartHom

variable {X : Scheme.{u}} (U : X.Opens) (hU : IsAffineOpen U) (L L' : X.Modules)
  (hL : Scheme.Modules.IsInvertible L) (hL' : Scheme.Modules.IsInvertible L')
  (e : Γ(L, U) ≃ₗ[X.presheaf.obj (op U)] Γ(L', U))

def eL : ΓR U hU L ≃ₗ[X.presheaf.obj (op U)] ΓR U hU L' where
  toFun s := τ' U hU L' (e (τ U hU L s))
  invFun s' := τ' U hU L (e.symm (τ U hU L' s'))
  map_add' s t := by rw [τ_add, map_add, τ'_add]
  map_smul' r s := by rw [τ_smul, LinearEquiv.map_smul, τ'_smul]; rfl
  left_inv s := by simp only [τ_τ', LinearEquiv.symm_apply_apply, τ'_τ]
  right_inv s' := by simp only [τ_τ', LinearEquiv.apply_symm_apply, τ'_τ]

def eR : ΓR U hU L ≅ ΓR U hU L' := (eL U hU L L' e).toModuleIso

theorem sectionsModuleIso_hom_apply (s : ΓR U hU L) : (eR U hU L L' e).hom s = τ' U hU L' (e (τ U hU L s)) := rfl

include hL in

theorem isIso_fromTildeΓ :
    IsIso (Scheme.Modules.fromTildeΓ (R := X.presheaf.obj (op U)) (RL U hU L)) := by
  refine Scheme.Modules.isIso_fromTildeGamma_of_locallyTrivial _ ?_
  have h := locallyTrivial_of_iso ((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).app L).symm (hL.pullback hU.fromSpec)
  exact h

def ψiso : RL U hU L ≅ RL U hU L' :=
  haveI := isIso_fromTildeΓ U hU L hL
  haveI := isIso_fromTildeΓ U hU L' hL'
  (@asIso _ _ _ _ (Scheme.Modules.fromTildeΓ (R := X.presheaf.obj (op U)) (RL U hU L))
      (isIso_fromTildeΓ U hU L hL)).symm ≪≫
    (tilde.functor (X.presheaf.obj (op U))).mapIso (eR U hU L L' e) ≪≫
    @asIso _ _ _ _ (Scheme.Modules.fromTildeΓ (R := X.presheaf.obj (op U)) (RL U hU L'))
      (isIso_fromTildeΓ U hU L' hL')

def ψ : RL U hU L ⟶ RL U hU L' := (ψiso U hU L L' hL hL' e).hom

scoped instance isIso_ψ : IsIso (ψ U hU L L' hL hL' e) := by unfold ψ; infer_instance

theorem ψ_eq : ψ U hU L L' hL hL' e =
    (haveI := isIso_fromTildeΓ U hU L hL
     inv (Scheme.Modules.fromTildeΓ (R := X.presheaf.obj (op U)) (RL U hU L)) ≫
      (tilde.functor (X.presheaf.obj (op U))).map (eR U hU L L' e).hom ≫
      Scheme.Modules.fromTildeΓ (R := X.presheaf.obj (op U)) (RL U hU L')) := rfl

theorem ψ_app_top_τ' (m : Γ(L, U)) :
    (ψ U hU L L' hL hL' e).app ⊤ (imageSectionToRestrict hU.fromSpec L ⊤ (L.presheaf.map (ιd U hU) m)) =
      imageSectionToRestrict hU.fromSpec L' ⊤ (L'.presheaf.map (ιd U hU) (e m)) := by
  haveI := isIso_fromTildeΓ U hU L hL

  have h1 : (inv (Scheme.Modules.fromTildeΓ (R := X.presheaf.obj (op U)) (RL U hU L))).app ⊤
      (imageSectionToRestrict hU.fromSpec L ⊤ (L.presheaf.map (ιd U hU) m)) =
      tilde.toOpen (ΓR U hU L) ⊤ (τ' U hU L m) := by
    have h := fromTildeΓ_app_top_toOpen (R := X.presheaf.obj (op U)) (RL U hU L) (τ' U hU L m)
    have h2 := congrArg ((inv (Scheme.Modules.fromTildeΓ (R := X.presheaf.obj (op U)) (RL U hU L))).app ⊤) h
    rw [← comp_app_apply, IsIso.hom_inv_id, Scheme.Modules.Hom.id_app] at h2
    exact h2.symm
  have h2 : ((tilde.functor (X.presheaf.obj (op U))).map (eR U hU L L' e).hom).app ⊤
      (tilde.toOpen (ΓR U hU L) ⊤ (τ' U hU L m)) = tilde.toOpen (ΓR U hU L') ⊤ (τ' U hU L' (e m)) := by
    have h := tilde_map_app_toOpen (eR U hU L L' e).hom ⊤ (τ' U hU L m)
    rw [sectionsModuleIso_hom_apply, τ_τ'] at h
    exact h
  rw [ψ_eq, comp_app_apply, comp_app_apply, h1]
  refine (congrArg ((Scheme.Modules.fromTildeΓ (R := X.presheaf.obj (op U)) (RL U hU L')).app ⊤) h2).trans ?_
  exact fromTildeΓ_app_top_toOpen (R := X.presheaf.obj (op U)) (RL U hU L') _

end ChartHom

end AlgebraicGeometry.Scheme.TwoAffineOpenCover.GlueIso
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry.Scheme FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry.Scheme.TwoAffineOpenCover FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry.Scheme.TwoAffineOpenCover.GlueIso"
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry.Scheme FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry.Scheme.TwoAffineOpenCover"
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry.Scheme"
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry"

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "tilde.map Scheme.Modules.Hom.app_smul IsOpenImmersion.of_comp Scheme.Modules.pullback tilde.toOpen_map_app Scheme.Hom Scheme.Modules.Hom.comp_app Scheme.Modules.Hom Scheme.Hom.image_preimage_eq_opensRange_inf Scheme.Hom.image_top_eq_opensRange moduleSpecΓFunctor Scheme.Modules.restrictFunctorCongr Spec Spec.map Scheme Scheme.Modules.restrictFunctor IsAffineOpen.fromSpec_app_self Scheme.Modules.Hom.id_app Scheme.Modules.restrictFunctorIsoPullback IsOpenImmersion Scheme.Modules.fromTildeΓ modulesSpecToSheaf tilde.functor Scheme.Modules.toOpen_fromTildeΓ_app Scheme.Modules.restrictFunctorComp StructureSheaf.globalSectionsIso IsAffineOpen Scheme.Modules tilde Scheme.Modules.map_smul tilde.toOpen Scheme.ΓSpecIso Scheme.TwoAffineOpenCover Scheme.Modules.IsInvertible Scheme.Modules.isIso_fromTildeGamma_of_locallyTrivial Scheme.Modules.hom_ext_of_isIso_fromTildeGamma Scheme.Modules.exists_hom_restrict_eq_of_isOpenImmersion Scheme.Modules.Hom.isIso_of_isIso_app_of_iSup_eq_top Scheme.TwoAffineOpenCover.exists_sectionsOf_overlap_linearEquiv_baseChange_of_isInvertible"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "Modules.Hom.app_smul ringCatSheaf Modules.pullback Hom.id_app Hom Γ Modules.Hom.comp_app Modules.Hom Hom.image_preimage_eq_opensRange_inf Hom.image_top_eq_opensRange Modules.restrictFunctorCongr Modules.restrictFunctor Modules.Hom.id_app Modules.restrictFunctorIsoPullback Modules.fromTildeΓ restrictFunctor Hom.comp_app Modules.toOpen_fromTildeΓ_app Modules.restrictFunctorComp Modules Opens Modules.map_smul restrict ΓSpecIso TwoAffineOpenCover Modules.IsInvertible Modules.isIso_fromTildeGamma_of_locallyTrivial Modules.hom_ext_of_isIso_fromTildeGamma Modules.exists_hom_restrict_eq_of_isOpenImmersion Modules.Hom.isIso_of_isIso_app_of_iSup_eq_top TwoAffineOpenCover.exists_sectionsOf_overlap_linearEquiv_baseChange_of_isInvertible"
namespace TwoAffineOpenCover
p2m_export "AlgebraicGeometry.Scheme.TwoAffineOpenCover" "cover pullback isAffineOpen_U0 isAffineOpen_inf U1 U0 sup_eq_top isAffineOpen_U1 sectionsOf exists_sectionsOf_overlap_linearEquiv_baseChange_of_isInvertible"
namespace GlueIso
p2m_open "AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicGeometry.Scheme AlgebraicGeometry"

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry Opposite TopologicalSpace TensorProduct AlgebraicGeometry.Scheme.Modules"

section MoreGeneric

variable {X : Scheme.{u}}

theorem image_comp_eq {C A : Scheme.{u}} (g : C ⟶ A) (f : A ⟶ X) [IsOpenImmersion g] [IsOpenImmersion f]
    (U : C.Opens) : (g ≫ f) ''ᵁ U = f ''ᵁ (g ''ᵁ U) := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨g.base x, ⟨x, hx, rfl⟩, by simp⟩
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, by simp⟩

theorem map_congr_hom {Y : Scheme.{u}} (M : Y.Modules) {U V : Y.Opens} (i j : op U ⟶ op V) (x y : Γ(M, U))
    (h : x = y) : M.presheaf.map i x = M.presheaf.map j y := by rw [h, op_hom_eq i j]

theorem image_eq_of_eq {A : Scheme.{u}} {p q : A ⟶ X} [IsOpenImmersion p] [IsOpenImmersion q] (h : p = q)
    (V : A.Opens) : p ''ᵁ V = q ''ᵁ V := by subst h; rfl

theorem opensRange_eq_of_eq {A : Scheme.{u}} {p q : A ⟶ X} [IsOpenImmersion p] [IsOpenImmersion q] (h : p = q) :
    p.opensRange = q.opensRange := by subst h; rfl

theorem restrict_app_apply {A : Scheme.{u}} (p : A ⟶ X) [IsOpenImmersion p] {M N : X.Modules} (φ : M ⟶ N)
    (V : A.Opens) (x : Γ(M.restrict p, V)) :
    ((Scheme.Modules.restrictFunctor p).map φ).app V x = φ.app (p ''ᵁ V) x := rfl

theorem bijective_app_of_iso {Y : Scheme.{u}} {M N : Y.Modules} (e : M ≅ N) (U : Y.Opens) :
    Function.Bijective (e.hom.app U) := by
  rw [← ConcreteCategory.isIso_iff_bijective]
  exact ⟨⟨e.inv.app U, by rw [← Scheme.Modules.Hom.comp_app, e.hom_inv_id, Scheme.Modules.Hom.id_app],
    by rw [← Scheme.Modules.Hom.comp_app, e.inv_hom_id, Scheme.Modules.Hom.id_app]⟩⟩

theorem isIso_fromTildeΓ_restrict {A : CommRingCat.{u}} (f : Spec A ⟶ X) [IsOpenImmersion f] (L : X.Modules)
    (hL : Scheme.Modules.IsInvertible L) :
    IsIso (Scheme.Modules.fromTildeΓ (R := A) (show (Spec (.of A)).Modules from L.restrict f)) := by
  refine Scheme.Modules.isIso_fromTildeGamma_of_locallyTrivial _ ?_
  have h := locallyTrivial_of_iso ((Scheme.Modules.restrictFunctorIsoPullback f).app L).symm (hL.pullback f)
  exact h

end MoreGeneric
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry.Scheme FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry.Scheme.TwoAffineOpenCover FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry.Scheme.TwoAffineOpenCover.GlueIso"

section Charts

variable {X : Scheme.{u}} (U0 U1 : X.Opens)

private abbrev _root_.AlgebraicGeometry.Scheme.TwoAffineOpenCover.GlueIso.ρ0 : X.presheaf.obj (op U0) ⟶ X.presheaf.obj (op (U0 ⊓ U1)) := X.presheaf.map (homOfLE inf_le_left).op
p2m_export "AlgebraicGeometry.Scheme.TwoAffineOpenCover.GlueIso" "ρ0"
private abbrev _root_.AlgebraicGeometry.Scheme.TwoAffineOpenCover.GlueIso.ρ1 : X.presheaf.obj (op U1) ⟶ X.presheaf.obj (op (U0 ⊓ U1)) := X.presheaf.map (homOfLE inf_le_right).op
p2m_export "AlgebraicGeometry.Scheme.TwoAffineOpenCover.GlueIso" "ρ1"
abbrev g0 : Spec (X.presheaf.obj (op (U0 ⊓ U1))) ⟶ Spec (X.presheaf.obj (op U0)) := Spec.map (ρ0 U0 U1)
abbrev g1 : Spec (X.presheaf.obj (op (U0 ⊓ U1))) ⟶ Spec (X.presheaf.obj (op U1)) := Spec.map (ρ1 U0 U1)

variable (hU0 : IsAffineOpen U0) (hU1 : IsAffineOpen U1) (hU01 : IsAffineOpen (U0 ⊓ U1))

theorem g0_f0 : g0 U0 U1 ≫ hU0.fromSpec = hU01.fromSpec := hU0.map_fromSpec hU01 (homOfLE inf_le_left).op
theorem g1_f1 : g1 U0 U1 ≫ hU1.fromSpec = hU01.fromSpec := hU1.map_fromSpec hU01 (homOfLE inf_le_right).op

include hU01 in
theorem hg : g0 U0 U1 ≫ hU0.fromSpec = g1 U0 U1 ≫ hU1.fromSpec :=
  (g0_f0 U0 U1 hU0 hU01).trans (g1_f1 U0 U1 hU1 hU01).symm

include hU0 hU01 in
theorem isOpenImmersion_g0 : IsOpenImmersion (g0 U0 U1) := by
  have : IsOpenImmersion (g0 U0 U1 ≫ hU0.fromSpec) := by rw [g0_f0 U0 U1 hU0 hU01]; infer_instance
  exact IsOpenImmersion.of_comp _ hU0.fromSpec

include hU1 hU01 in
theorem isOpenImmersion_g1 : IsOpenImmersion (g1 U0 U1) := by
  have : IsOpenImmersion (g1 U0 U1 ≫ hU1.fromSpec) := by rw [g1_f1 U0 U1 hU1 hU01]; infer_instance
  exact IsOpenImmersion.of_comp _ hU1.fromSpec

end Charts
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry.Scheme FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry.Scheme.TwoAffineOpenCover FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry.Scheme.TwoAffineOpenCover.GlueIso"

section OneChart

variable {X : Scheme.{u}} (U W : X.Opens) (hU : IsAffineOpen U) (hWU : W ≤ U)
  {B : Scheme.{u}} (g : B ⟶ Spec (X.presheaf.obj (op U))) [IsOpenImmersion g]
  (hgW : hU.fromSpec ''ᵁ (g ''ᵁ ⊤) = W)
  (L L' : X.Modules) (hL : Scheme.Modules.IsInvertible L) (hL' : Scheme.Modules.IsInvertible L')
  (e : Γ(L, U) ≃ₗ[X.presheaf.obj (op U)] Γ(L', U))

abbrev cW : op W ⟶ op (hU.fromSpec ''ᵁ (g ''ᵁ ⊤)) := (eqToHom hgW).op
abbrev cW' : op (hU.fromSpec ''ᵁ (g ''ᵁ ⊤)) ⟶ op W := (eqToHom hgW.symm).op

def Θ (x : Γ(L, W)) : Γ(L', W) :=
  L'.presheaf.map (cW' U W hU g hgW) (restrictSectionToImage hU.fromSpec L' (g ''ᵁ ⊤)
    ((ψ U hU L L' hL hL' e).app (g ''ᵁ ⊤) (imageSectionToRestrict hU.fromSpec L (g ''ᵁ ⊤) (L.presheaf.map (cW U W hU g hgW) x))))

theorem Θ_add (x y : Γ(L, W)) :
    Θ U W hU g hgW L L' hL hL' e (x + y) = Θ U W hU g hgW L L' hL hL' e x + Θ U W hU g hgW L L' hL hL' e y := by
  unfold Θ; rw [map_add, imageSectionToRestrict_add, map_add, restrictSectionToImage_add, map_add]

theorem Θ_smul (a : X.presheaf.obj (op W)) (x : Γ(L, W)) :
    Θ U W hU g hgW L L' hL hL' e (a • x) = a • Θ U W hU g hgW L L' hL hL' e x := by
  unfold Θ
  rw [Scheme.Modules.map_smul, imageSectionToRestrict_smul, Scheme.Modules.Hom.app_smul, restrictSectionToImage_smul, ← CommRingCat.comp_apply,
    Iso.hom_inv_id, CommRingCat.id_apply, Scheme.Modules.map_smul, ring_map_map, ring_map_endo]

def Θₗ : Γ(L, W) →ₗ[X.presheaf.obj (op W)] Γ(L', W) where
  toFun := Θ U W hU g hgW L L' hL hL' e
  map_add' := Θ_add U W hU g hgW L L' hL hL' e
  map_smul' := Θ_smul U W hU g hgW L L' hL hL' e

theorem Θₗ_apply (x : Γ(L, W)) : Θₗ U W hU g hgW L L' hL hL' e x = Θ U W hU g hgW L L' hL hL' e x := rfl

theorem Θ_res (m : Γ(L, U)) :
    Θ U W hU g hgW L L' hL hL' e (L.presheaf.map (homOfLE hWU).op m) = L'.presheaf.map (homOfLE hWU).op (e m) := by
  unfold Θ
  have h1 : imageSectionToRestrict hU.fromSpec L (g ''ᵁ ⊤) (L.presheaf.map (cW U W hU g hgW) (L.presheaf.map (homOfLE hWU).op m)) =
      (RL U hU L).presheaf.map (homOfLE (le_top : g ''ᵁ ⊤ ≤ ⊤)).op
        (imageSectionToRestrict hU.fromSpec L ⊤ (L.presheaf.map (ιd U hU) m)) := by
    rw [imageSectionToRestrict_map, map_map, map_map]; rfl
  rw [h1, app_naturality, ψ_app_top_τ', restrictSectionToImage_map, restrictSectionToImage_imageSectionToRestrict, map_map, map_map]
  rfl

theorem ψ_app_normal (t : Γ(L, hU.fromSpec ''ᵁ (g ''ᵁ ⊤)))
    (k : op (hU.fromSpec ''ᵁ (g ''ᵁ ⊤)) ⟶ op W) (k' : op W ⟶ op (hU.fromSpec ''ᵁ (g ''ᵁ ⊤))) :
    restrictSectionToImage hU.fromSpec L' (g ''ᵁ ⊤) ((ψ U hU L L' hL hL' e).app (g ''ᵁ ⊤) (imageSectionToRestrict hU.fromSpec L (g ''ᵁ ⊤) t)) =
      L'.presheaf.map k' (Θ U W hU g hgW L L' hL hL' e (L.presheaf.map k t)) := by
  unfold Θ
  rw [map_map, map_map, map_endo, map_endo]

end OneChart
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry.Scheme FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry.Scheme.TwoAffineOpenCover FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry.Scheme.TwoAffineOpenCover.GlueIso"

section Agreement

variable {X : Scheme.{u}} (U0 U1 : X.Opens)
  (hU0 : IsAffineOpen U0) (hU1 : IsAffineOpen U1) (hU01 : IsAffineOpen (U0 ⊓ U1))
  [IsOpenImmersion (g0 U0 U1)] [IsOpenImmersion (g1 U0 U1)]
  (L L' : X.Modules) (hL : Scheme.Modules.IsInvertible L) (hL' : Scheme.Modules.IsInvertible L')
  (e0 : Γ(L, U0) ≃ₗ[X.presheaf.obj (op U0)] Γ(L', U0))
  (e1 : Γ(L, U1) ≃ₗ[X.presheaf.obj (op U1)] Γ(L', U1))
  (e01 : Γ(L, U0 ⊓ U1) ≃ₗ[X.presheaf.obj (op (U0 ⊓ U1))] Γ(L', U0 ⊓ U1))
  (he0 : ∀ m, e01 (L.presheaf.map (homOfLE (inf_le_left : U0 ⊓ U1 ≤ U0)).op m) =
    L'.presheaf.map (homOfLE (inf_le_left : U0 ⊓ U1 ≤ U0)).op (e0 m))
  (he1 : ∀ m, e01 (L.presheaf.map (homOfLE (inf_le_right : U0 ⊓ U1 ≤ U1)).op m) =
    L'.presheaf.map (homOfLE (inf_le_right : U0 ⊓ U1 ≤ U1)).op (e1 m))
  (span0 : Submodule.span (X.presheaf.obj (op (U0 ⊓ U1)))
    (Set.range fun m : Γ(L, U0) => L.presheaf.map (homOfLE (inf_le_left : U0 ⊓ U1 ≤ U0)).op m) = ⊤)
  (span1 : Submodule.span (X.presheaf.obj (op (U0 ⊓ U1)))
    (Set.range fun m : Γ(L, U1) => L.presheaf.map (homOfLE (inf_le_right : U0 ⊓ U1 ≤ U1)).op m) = ⊤)

omit [IsOpenImmersion (g1 U0 U1)] in
include hU01 in
theorem f0_g0_top : hU0.fromSpec ''ᵁ ((g0 U0 U1) ''ᵁ ⊤) = U0 ⊓ U1 := by
  rw [← image_comp_eq, Scheme.Hom.image_top_eq_opensRange, opensRange_eq_of_eq (g0_f0 U0 U1 hU0 hU01),
    hU01.opensRange_fromSpec]

omit [IsOpenImmersion (g0 U0 U1)] in
include hU01 in
theorem f1_g1_top : hU1.fromSpec ''ᵁ ((g1 U0 U1) ''ᵁ ⊤) = U0 ⊓ U1 := by
  rw [← image_comp_eq, Scheme.Hom.image_top_eq_opensRange, opensRange_eq_of_eq (g1_f1 U0 U1 hU1 hU01),
    hU01.opensRange_fromSpec]

abbrev Θ0 := Θₗ U0 (U0 ⊓ U1) hU0 (g0 U0 U1) (f0_g0_top U0 U1 hU0 hU01) L L' hL hL' e0
abbrev Θ1 := Θₗ U1 (U0 ⊓ U1) hU1 (g1 U0 U1) (f1_g1_top U0 U1 hU1 hU01) L L' hL hL' e1

include he0 span0 in
theorem Θ0_eq : Θ0 U0 U1 hU0 hU01 L L' hL hL' e0 = e01.toLinearMap := by
  refine LinearMap.ext_on span0 ?_
  rintro _ ⟨m, rfl⟩
  rw [Θₗ_apply, LinearEquiv.coe_coe, Θ_res U0 (U0 ⊓ U1) hU0 inf_le_left, he0]

include he1 span1 in
theorem Θ1_eq : Θ1 U0 U1 hU1 hU01 L L' hL hL' e1 = e01.toLinearMap := by
  refine LinearMap.ext_on span1 ?_
  rintro _ ⟨m, rfl⟩
  rw [Θₗ_apply, LinearEquiv.coe_coe, Θ_res U1 (U0 ⊓ U1) hU1 inf_le_right, he1]

def T0 : L.restrict (g0 U0 U1 ≫ hU0.fromSpec) ⟶ L'.restrict (g0 U0 U1 ≫ hU0.fromSpec) :=
  (Scheme.Modules.restrictFunctorComp (g0 U0 U1) hU0.fromSpec).hom.app L ≫
    (Scheme.Modules.restrictFunctor (g0 U0 U1)).map (ψ U0 hU0 L L' hL hL' e0) ≫
    (Scheme.Modules.restrictFunctorComp (g0 U0 U1) hU0.fromSpec).inv.app L'

def T1 : L.restrict (g0 U0 U1 ≫ hU0.fromSpec) ⟶ L'.restrict (g0 U0 U1 ≫ hU0.fromSpec) :=
  (Scheme.Modules.restrictFunctorCongr (hg U0 U1 hU0 hU1 hU01)).hom.app L ≫
    (Scheme.Modules.restrictFunctorComp (g1 U0 U1) hU1.fromSpec).hom.app L ≫
    (Scheme.Modules.restrictFunctor (g1 U0 U1)).map (ψ U1 hU1 L L' hL hL' e1) ≫
    (Scheme.Modules.restrictFunctorComp (g1 U0 U1) hU1.fromSpec).inv.app L' ≫
    (Scheme.Modules.restrictFunctorCongr (hg U0 U1 hU0 hU1 hU01)).inv.app L'

include hU01 in
theorem P_top : (g0 U0 U1 ≫ hU0.fromSpec) ''ᵁ ⊤ = U0 ⊓ U1 := by
  rw [Scheme.Hom.image_top_eq_opensRange, opensRange_eq_of_eq (g0_f0 U0 U1 hU0 hU01), hU01.opensRange_fromSpec]

abbrev dd : op ((g0 U0 U1 ≫ hU0.fromSpec) ''ᵁ ⊤) ⟶ op (U0 ⊓ U1) := (eqToHom (P_top U0 U1 hU0 hU01).symm).op
abbrev dd' : op (U0 ⊓ U1) ⟶ op ((g0 U0 U1 ≫ hU0.fromSpec) ''ᵁ ⊤) := (eqToHom (P_top U0 U1 hU0 hU01)).op

theorem T0_app_top (t : Γ(L.restrict (g0 U0 U1 ≫ hU0.fromSpec), ⊤)) :
    restrictSectionToImage (g0 U0 U1 ≫ hU0.fromSpec) L' ⊤ ((T0 U0 U1 hU0 L L' hL hL' e0).app ⊤ t) =
      L'.presheaf.map (dd' U0 U1 hU0 hU01)
        (Θ0 U0 U1 hU0 hU01 L L' hL hL' e0 (L.presheaf.map (dd U0 U1 hU0 hU01)
          (restrictSectionToImage (g0 U0 U1 ≫ hU0.fromSpec) L ⊤ t))) := by
  have key : restrictSectionToImage (g0 U0 U1 ≫ hU0.fromSpec) L' ⊤ ((T0 U0 U1 hU0 L L' hL hL' e0).app ⊤ t) =
      L'.presheaf.map (eqToHom (image_comp_eq (g0 U0 U1) hU0.fromSpec ⊤)).op
        (restrictSectionToImage hU0.fromSpec L' ((g0 U0 U1) ''ᵁ ⊤) ((ψ U0 hU0 L L' hL hL' e0).app ((g0 U0 U1) ''ᵁ ⊤)
          (imageSectionToRestrict hU0.fromSpec L ((g0 U0 U1) ''ᵁ ⊤)
            (L.presheaf.map (eqToHom (image_comp_eq (g0 U0 U1) hU0.fromSpec ⊤).symm).op
              (restrictSectionToImage (g0 U0 U1 ≫ hU0.fromSpec) L ⊤ t))))) := rfl
  rw [key, Θₗ_apply, ψ_app_normal U0 (U0 ⊓ U1) hU0 (g0 U0 U1) (f0_g0_top U0 U1 hU0 hU01) L L' hL hL' e0 _
    ((eqToHom (image_comp_eq (g0 U0 U1) hU0.fromSpec ⊤)).op ≫ dd U0 U1 hU0 hU01)
    (dd' U0 U1 hU0 hU01 ≫ (eqToHom (image_comp_eq (g0 U0 U1) hU0.fromSpec ⊤).symm).op), map_map, map_map]
  exact map_congr_hom L' _ _ _ _ (congrArg (Θ U0 (U0 ⊓ U1) hU0 (g0 U0 U1) (f0_g0_top U0 U1 hU0 hU01) L L' hL hL' e0)
    (map_irrel L _ _ _))

theorem T1_app_top (t : Γ(L.restrict (g0 U0 U1 ≫ hU0.fromSpec), ⊤)) :
    restrictSectionToImage (g0 U0 U1 ≫ hU0.fromSpec) L' ⊤ ((T1 U0 U1 hU0 hU1 hU01 L L' hL hL' e1).app ⊤ t) =
      L'.presheaf.map (dd' U0 U1 hU0 hU01)
        (Θ1 U0 U1 hU1 hU01 L L' hL hL' e1 (L.presheaf.map (dd U0 U1 hU0 hU01)
          (restrictSectionToImage (g0 U0 U1 ≫ hU0.fromSpec) L ⊤ t))) := by
  have key : restrictSectionToImage (g0 U0 U1 ≫ hU0.fromSpec) L' ⊤ ((T1 U0 U1 hU0 hU1 hU01 L L' hL hL' e1).app ⊤ t) =
      L'.presheaf.map (eqToHom (image_eq_of_eq (hg U0 U1 hU0 hU1 hU01) ⊤)).op
        (L'.presheaf.map (eqToHom (image_comp_eq (g1 U0 U1) hU1.fromSpec ⊤)).op
          (restrictSectionToImage hU1.fromSpec L' ((g1 U0 U1) ''ᵁ ⊤) ((ψ U1 hU1 L L' hL hL' e1).app ((g1 U0 U1) ''ᵁ ⊤)
            (imageSectionToRestrict hU1.fromSpec L ((g1 U0 U1) ''ᵁ ⊤)
              (L.presheaf.map (eqToHom (image_comp_eq (g1 U0 U1) hU1.fromSpec ⊤).symm).op
                (L.presheaf.map (eqToHom (image_eq_of_eq (hg U0 U1 hU0 hU1 hU01) ⊤).symm).op
                  (restrictSectionToImage (g0 U0 U1 ≫ hU0.fromSpec) L ⊤ t))))))) := rfl
  rw [key, Θₗ_apply, ψ_app_normal U1 (U0 ⊓ U1) hU1 (g1 U0 U1) (f1_g1_top U0 U1 hU1 hU01) L L' hL hL' e1 _
    ((eqToHom (image_comp_eq (g1 U0 U1) hU1.fromSpec ⊤)).op ≫
      (eqToHom (image_eq_of_eq (hg U0 U1 hU0 hU1 hU01) ⊤)).op ≫ dd U0 U1 hU0 hU01)
    (dd' U0 U1 hU0 hU01 ≫ (eqToHom (image_eq_of_eq (hg U0 U1 hU0 hU1 hU01) ⊤).symm).op ≫
      (eqToHom (image_comp_eq (g1 U0 U1) hU1.fromSpec ⊤).symm).op),
    map_map, map_map, map_map, map_map]
  exact map_congr_hom L' _ _ _ _ (congrArg (Θ U1 (U0 ⊓ U1) hU1 (g1 U0 U1) (f1_g1_top U0 U1 hU1 hU01) L L' hL hL' e1)
    (map_irrel L _ _ _))

include he0 he1 span0 span1 in

theorem T0_eq_T1 : T0 U0 U1 hU0 L L' hL hL' e0 = T1 U0 U1 hU0 hU1 hU01 L L' hL hL' e1 := by
  haveI := isIso_fromTildeΓ_restrict (g0 U0 U1 ≫ hU0.fromSpec) L hL
  refine Scheme.Modules.hom_ext_of_isIso_fromTildeGamma (R := X.presheaf.obj (op (U0 ⊓ U1)))
    (M := show (Spec (.of (X.presheaf.obj (op (U0 ⊓ U1))))).Modules from L.restrict (g0 U0 U1 ≫ hU0.fromSpec))
    (N := show (Spec (.of (X.presheaf.obj (op (U0 ⊓ U1))))).Modules from L'.restrict (g0 U0 U1 ≫ hU0.fromSpec))
    _ _ (fun t => ?_)
  apply restrictSectionToImage_injective (g0 U0 U1 ≫ hU0.fromSpec) L' ⊤
  have h0 := T0_app_top U0 U1 hU0 hU01 L L' hL hL' e0 t
  have h1 := T1_app_top U0 U1 hU0 hU1 hU01 L L' hL hL' e1 t
  have hΘ : ∀ x, Θ0 U0 U1 hU0 hU01 L L' hL hL' e0 x = Θ1 U0 U1 hU1 hU01 L L' hL hL' e1 x := fun x => by
    rw [Θ0_eq U0 U1 hU0 hU01 L L' hL hL' e0 e01 he0 span0, Θ1_eq U0 U1 hU1 hU01 L L' hL hL' e1 e01 he1 span1]
  rw [hΘ] at h0
  exact h0.trans h1.symm

end Agreement
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry.Scheme FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry.Scheme.TwoAffineOpenCover FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry.Scheme.TwoAffineOpenCover.GlueIso"

end AlgebraicGeometry.Scheme.TwoAffineOpenCover.GlueIso
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry.Scheme FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry.Scheme.TwoAffineOpenCover FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry.Scheme.TwoAffineOpenCover.GlueIso"
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry.Scheme FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry.Scheme.TwoAffineOpenCover FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry.Scheme.TwoAffineOpenCover.GlueIso"
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry.Scheme FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry.Scheme.TwoAffineOpenCover FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry.Scheme.TwoAffineOpenCover.GlueIso"
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry.Scheme FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry.Scheme.TwoAffineOpenCover FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry.Scheme.TwoAffineOpenCover.GlueIso"

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "tilde.map Scheme.Modules.Hom.app_smul IsOpenImmersion.of_comp Scheme.Modules.pullback tilde.toOpen_map_app Scheme.Hom Scheme.Modules.Hom.comp_app Scheme.Modules.Hom Scheme.Hom.image_preimage_eq_opensRange_inf Scheme.Hom.image_top_eq_opensRange moduleSpecΓFunctor Scheme.Modules.restrictFunctorCongr Spec Spec.map Scheme Scheme.Modules.restrictFunctor IsAffineOpen.fromSpec_app_self Scheme.Modules.Hom.id_app Scheme.Modules.restrictFunctorIsoPullback IsOpenImmersion Scheme.Modules.fromTildeΓ modulesSpecToSheaf tilde.functor Scheme.Modules.toOpen_fromTildeΓ_app Scheme.Modules.restrictFunctorComp StructureSheaf.globalSectionsIso IsAffineOpen Scheme.Modules tilde Scheme.Modules.map_smul tilde.toOpen Scheme.ΓSpecIso Scheme.TwoAffineOpenCover Scheme.Modules.IsInvertible Scheme.Modules.isIso_fromTildeGamma_of_locallyTrivial Scheme.Modules.hom_ext_of_isIso_fromTildeGamma Scheme.Modules.exists_hom_restrict_eq_of_isOpenImmersion Scheme.Modules.Hom.isIso_of_isIso_app_of_iSup_eq_top Scheme.TwoAffineOpenCover.exists_sectionsOf_overlap_linearEquiv_baseChange_of_isInvertible"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "Modules.Hom.app_smul ringCatSheaf Modules.pullback Hom.id_app Hom Γ Modules.Hom.comp_app Modules.Hom Hom.image_preimage_eq_opensRange_inf Hom.image_top_eq_opensRange Modules.restrictFunctorCongr Modules.restrictFunctor Modules.Hom.id_app Modules.restrictFunctorIsoPullback Modules.fromTildeΓ restrictFunctor Hom.comp_app Modules.toOpen_fromTildeΓ_app Modules.restrictFunctorComp Modules Opens Modules.map_smul restrict ΓSpecIso TwoAffineOpenCover Modules.IsInvertible Modules.isIso_fromTildeGamma_of_locallyTrivial Modules.hom_ext_of_isIso_fromTildeGamma Modules.exists_hom_restrict_eq_of_isOpenImmersion Modules.Hom.isIso_of_isIso_app_of_iSup_eq_top TwoAffineOpenCover.exists_sectionsOf_overlap_linearEquiv_baseChange_of_isInvertible"
namespace TwoAffineOpenCover
p2m_export "AlgebraicGeometry.Scheme.TwoAffineOpenCover" "cover pullback isAffineOpen_U0 isAffineOpen_inf U1 U0 sup_eq_top isAffineOpen_U1 sectionsOf exists_sectionsOf_overlap_linearEquiv_baseChange_of_isInvertible"
namespace GlueIso
p2m_open "AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicGeometry.Scheme AlgebraicGeometry"

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry Opposite TopologicalSpace TensorProduct AlgebraicGeometry.Scheme.Modules"

section Main

variable {X : Scheme.{u}} (U0 U1 : X.Opens)
  (hU0 : IsAffineOpen U0) (hU1 : IsAffineOpen U1) (hU01 : IsAffineOpen (U0 ⊓ U1))
  [IsOpenImmersion (g0 U0 U1)] [IsOpenImmersion (g1 U0 U1)]
  (L L' : X.Modules) (hL : Scheme.Modules.IsInvertible L) (hL' : Scheme.Modules.IsInvertible L')
  (e0 : Γ(L, U0) ≃ₗ[X.presheaf.obj (op U0)] Γ(L', U0))
  (e1 : Γ(L, U1) ≃ₗ[X.presheaf.obj (op U1)] Γ(L', U1))
  (e01 : Γ(L, U0 ⊓ U1) ≃ₗ[X.presheaf.obj (op (U0 ⊓ U1))] Γ(L', U0 ⊓ U1))
  (he0 : ∀ m, e01 (L.presheaf.map (homOfLE (inf_le_left : U0 ⊓ U1 ≤ U0)).op m) =
    L'.presheaf.map (homOfLE (inf_le_left : U0 ⊓ U1 ≤ U0)).op (e0 m))
  (he1 : ∀ m, e01 (L.presheaf.map (homOfLE (inf_le_right : U0 ⊓ U1 ≤ U1)).op m) =
    L'.presheaf.map (homOfLE (inf_le_right : U0 ⊓ U1 ≤ U1)).op (e1 m))
  (span0 : Submodule.span (X.presheaf.obj (op (U0 ⊓ U1)))
    (Set.range fun m : Γ(L, U0) => L.presheaf.map (homOfLE (inf_le_left : U0 ⊓ U1 ≤ U0)).op m) = ⊤)
  (span1 : Submodule.span (X.presheaf.obj (op (U0 ⊓ U1)))
    (Set.range fun m : Γ(L, U1) => L.presheaf.map (homOfLE (inf_le_right : U0 ⊓ U1 ≤ U1)).op m) = ⊤)
  (hsup : U0 ⊔ U1 = ⊤)

omit [IsOpenImmersion (g0 U0 U1)] [IsOpenImmersion (g1 U0 U1)] in
include hsup in
theorem hcov : hU0.fromSpec.opensRange ⊔ hU1.fromSpec.opensRange = ⊤ := by
  rw [hU0.opensRange_fromSpec, hU1.opensRange_fromSpec, hsup]

omit [IsOpenImmersion (g1 U0 U1)] in
include hU01 in
theorem hov : hU0.fromSpec.opensRange ⊓ hU1.fromSpec.opensRange ≤ (g0 U0 U1 ≫ hU0.fromSpec).opensRange := by
  rw [opensRange_eq_of_eq (g0_f0 U0 U1 hU0 hU01), hU0.opensRange_fromSpec, hU1.opensRange_fromSpec,
    hU01.opensRange_fromSpec]

include hU01 he0 he1 span0 span1 hsup in
theorem exists_φ : ∃ φ : L ⟶ L', (Scheme.Modules.restrictFunctor hU0.fromSpec).map φ = ψ U0 hU0 L L' hL hL' e0 ∧
    (Scheme.Modules.restrictFunctor hU1.fromSpec).map φ = ψ U1 hU1 L L' hL hL' e1 := by
  have h := T0_eq_T1 U0 U1 hU0 hU1 hU01 L L' hL hL' e0 e1 e01 he0 he1 span0 span1
  unfold T0 T1 at h
  exact Scheme.Modules.exists_hom_restrict_eq_of_isOpenImmersion hU0.fromSpec hU1.fromSpec (g0 U0 U1) (g1 U0 U1)
    (hg U0 U1 hU0 hU1 hU01) (hcov U0 U1 hU0 hU1 hsup) (hov U0 U1 hU0 hU1 hU01) _ _ h

omit [IsOpenImmersion (g0 U0 U1)] [IsOpenImmersion (g1 U0 U1)] in
include hsup in
theorem isIso_of_restrict (φ : L ⟶ L') (h0 : (Scheme.Modules.restrictFunctor hU0.fromSpec).map φ = ψ U0 hU0 L L' hL hL' e0)
    (h1 : (Scheme.Modules.restrictFunctor hU1.fromSpec).map φ = ψ U1 hU1 L L' hL hL' e1) : IsIso φ := by
  refine Scheme.Modules.Hom.isIso_of_isIso_app_of_iSup_eq_top φ (fun i : Bool => cond i U0 U1) ?_ ?_
  · rw [iSup_bool_eq]; exact hsup
  · intro i V hV
    cases i with
    | true =>
      have hVeq : V = hU0.fromSpec ''ᵁ (hU0.fromSpec ⁻¹ᵁ V) := by
        rw [Scheme.Hom.image_preimage_eq_opensRange_inf, hU0.opensRange_fromSpec]
        exact (inf_eq_right.mpr hV).symm
      rw [hVeq]
      change IsIso (((Scheme.Modules.restrictFunctor hU0.fromSpec).map φ).app (hU0.fromSpec ⁻¹ᵁ V))
      rw [h0, ConcreteCategory.isIso_iff_bijective]
      exact bijective_app_of_iso (ψiso U0 hU0 L L' hL hL' e0) _
    | false =>
      have hVeq : V = hU1.fromSpec ''ᵁ (hU1.fromSpec ⁻¹ᵁ V) := by
        rw [Scheme.Hom.image_preimage_eq_opensRange_inf, hU1.opensRange_fromSpec]
        exact (inf_eq_right.mpr hV).symm
      rw [hVeq]
      change IsIso (((Scheme.Modules.restrictFunctor hU1.fromSpec).map φ).app (hU1.fromSpec ⁻¹ᵁ V))
      rw [h1, ConcreteCategory.isIso_iff_bijective]
      exact bijective_app_of_iso (ψiso U1 hU1 L L' hL hL' e1) _

include hU0 hU1 hU01 hL hL' e0 e1 e01 he0 he1 span0 span1 hsup in

theorem nonempty_iso : Nonempty (L ≅ L') := by
  obtain ⟨φ, h0, h1⟩ := exists_φ U0 U1 hU0 hU1 hU01 L L' hL hL' e0 e1 e01 he0 he1 span0 span1 hsup
  haveI := isIso_of_restrict U0 U1 hU0 hU1 L L' hL hL' e0 e1 hsup φ h0 h1
  exact ⟨asIso φ⟩

end Main
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry.Scheme FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry.Scheme.TwoAffineOpenCover FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry.Scheme.TwoAffineOpenCover.GlueIso"

end AlgebraicGeometry.Scheme.TwoAffineOpenCover.GlueIso
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry.Scheme FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry.Scheme.TwoAffineOpenCover FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry.Scheme.TwoAffineOpenCover.GlueIso"
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry.Scheme FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry.Scheme.TwoAffineOpenCover FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry.Scheme.TwoAffineOpenCover.GlueIso"
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry.Scheme FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry.Scheme.TwoAffineOpenCover FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry.Scheme.TwoAffineOpenCover.GlueIso"
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry.Scheme FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry.Scheme.TwoAffineOpenCover FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry.Scheme.TwoAffineOpenCover.GlueIso"

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "tilde.map Scheme.Modules.Hom.app_smul IsOpenImmersion.of_comp Scheme.Modules.pullback tilde.toOpen_map_app Scheme.Hom Scheme.Modules.Hom.comp_app Scheme.Modules.Hom Scheme.Hom.image_preimage_eq_opensRange_inf Scheme.Hom.image_top_eq_opensRange moduleSpecΓFunctor Scheme.Modules.restrictFunctorCongr Spec Spec.map Scheme Scheme.Modules.restrictFunctor IsAffineOpen.fromSpec_app_self Scheme.Modules.Hom.id_app Scheme.Modules.restrictFunctorIsoPullback IsOpenImmersion Scheme.Modules.fromTildeΓ modulesSpecToSheaf tilde.functor Scheme.Modules.toOpen_fromTildeΓ_app Scheme.Modules.restrictFunctorComp StructureSheaf.globalSectionsIso IsAffineOpen Scheme.Modules tilde Scheme.Modules.map_smul tilde.toOpen Scheme.ΓSpecIso Scheme.TwoAffineOpenCover Scheme.Modules.IsInvertible Scheme.Modules.isIso_fromTildeGamma_of_locallyTrivial Scheme.Modules.hom_ext_of_isIso_fromTildeGamma Scheme.Modules.exists_hom_restrict_eq_of_isOpenImmersion Scheme.Modules.Hom.isIso_of_isIso_app_of_iSup_eq_top Scheme.TwoAffineOpenCover.exists_sectionsOf_overlap_linearEquiv_baseChange_of_isInvertible"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "Modules.Hom.app_smul ringCatSheaf Modules.pullback Hom.id_app Hom Γ Modules.Hom.comp_app Modules.Hom Hom.image_preimage_eq_opensRange_inf Hom.image_top_eq_opensRange Modules.restrictFunctorCongr Modules.restrictFunctor Modules.Hom.id_app Modules.restrictFunctorIsoPullback Modules.fromTildeΓ restrictFunctor Hom.comp_app Modules.toOpen_fromTildeΓ_app Modules.restrictFunctorComp Modules Opens Modules.map_smul restrict ΓSpecIso TwoAffineOpenCover Modules.IsInvertible Modules.isIso_fromTildeGamma_of_locallyTrivial Modules.hom_ext_of_isIso_fromTildeGamma Modules.exists_hom_restrict_eq_of_isOpenImmersion Modules.Hom.isIso_of_isIso_app_of_iSup_eq_top TwoAffineOpenCover.exists_sectionsOf_overlap_linearEquiv_baseChange_of_isInvertible"
namespace TwoAffineOpenCover
p2m_export "AlgebraicGeometry.Scheme.TwoAffineOpenCover" "cover pullback isAffineOpen_U0 isAffineOpen_inf U1 U0 sup_eq_top isAffineOpen_U1 sectionsOf exists_sectionsOf_overlap_linearEquiv_baseChange_of_isInvertible"
namespace GlueIso
p2m_open "AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicGeometry.Scheme AlgebraicGeometry"

open TensorProduct in

theorem span_eq_top_of_baseChange {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] {M : Type*}
    [AddCommGroup M] [Module A M] {N : Type*} [AddCommGroup N] [Module B N]
    (r : M → N) (rbc : B ⊗[A] M ≃ₗ[B] N) (h : ∀ m, rbc (1 ⊗ₜ m) = r m) :
    Submodule.span B (Set.range r) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨t, rfl⟩ := rbc.surjective x
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | tmul b m =>
    have hb : b ⊗ₜ[A] m = b • ((1 : B) ⊗ₜ[A] m) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hb, LinearEquiv.map_smul, h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

end AlgebraicGeometry.Scheme.TwoAffineOpenCover.GlueIso
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry.Scheme FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry.Scheme.TwoAffineOpenCover FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry.Scheme.TwoAffineOpenCover.GlueIso"
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry.Scheme FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry.Scheme.TwoAffineOpenCover FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry.Scheme.TwoAffineOpenCover.GlueIso"
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry.Scheme FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry.Scheme.TwoAffineOpenCover FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry.Scheme.TwoAffineOpenCover.GlueIso"
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry.Scheme FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry.Scheme.TwoAffineOpenCover FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry.Scheme.TwoAffineOpenCover.GlueIso"

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry _root_.FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.AlgebraicGeometry TensorProduct Opposite AlgebraicGeometry.Scheme.TwoAffineOpenCover.GlueIso in

theorem solution
    {R : Type u} [CommRing R] {X : Scheme.{u}} (𝒱 : X.TwoAffineOpenCover) (c : X ⟶ Spec (.of R))
    (L L' : X.Modules) (hL : Scheme.Modules.IsInvertible L) (hL' : Scheme.Modules.IsInvertible L')
    (e0 : (𝒱.sectionsOf c L).M0 ≃ₗ[(𝒱.cover c).A0] (𝒱.sectionsOf c L').M0)
    (e1 : (𝒱.sectionsOf c L).M1 ≃ₗ[(𝒱.cover c).A1] (𝒱.sectionsOf c L').M1)
    (e01 : (𝒱.sectionsOf c L).M01 ≃ₗ[(𝒱.cover c).A01] (𝒱.sectionsOf c L').M01)
    (he0 : ∀ m, e01 ((𝒱.sectionsOf c L).r0 m) = (𝒱.sectionsOf c L').r0 (e0 m))
    (he1 : ∀ m, e01 ((𝒱.sectionsOf c L).r1 m) = (𝒱.sectionsOf c L').r1 (e1 m)) :
    Nonempty (L ≅ L') := by
  haveI := isOpenImmersion_g0 𝒱.U0 𝒱.U1 𝒱.isAffineOpen_U0 𝒱.isAffineOpen_inf
  haveI := isOpenImmersion_g1 𝒱.U0 𝒱.U1 𝒱.isAffineOpen_U1 𝒱.isAffineOpen_inf
  obtain ⟨rbc0, rbc1, h0, h1⟩ :=
    AlgebraicGeometry.Scheme.TwoAffineOpenCover.exists_sectionsOf_overlap_linearEquiv_baseChange_of_isInvertible
      𝒱 c L hL
  letI : Algebra (𝒱.cover c).A0 (𝒱.cover c).A01 := (𝒱.cover c).ρ0.toRingHom.toAlgebra
  letI : Algebra (𝒱.cover c).A1 (𝒱.cover c).A01 := (𝒱.cover c).ρ1.toRingHom.toAlgebra
  have span0 := span_eq_top_of_baseChange (fun m => (𝒱.sectionsOf c L).r0 m) rbc0 h0
  have span1 := span_eq_top_of_baseChange (fun m => (𝒱.sectionsOf c L).r1 m) rbc1 h1
  exact nonempty_iso 𝒱.U0 𝒱.U1 𝒱.isAffineOpen_U0 𝒱.isAffineOpen_U1 𝒱.isAffineOpen_inf L L' hL hL'
    e0 e1 e01 he0 he1 span0 span1 𝒱.sup_eq_top
end
end S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible
end FermatProofs
end
section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

set_option autoImplicit false

theorem AlgebraicGeometry.Scheme.TwoAffineOpenCover.nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible
    {R : Type u} [CommRing R] {X : Scheme.{u}} (𝒱 : X.TwoAffineOpenCover) (c : X ⟶ Spec (.of R))
    (L L' : X.Modules) (hL : Scheme.Modules.IsInvertible L) (hL' : Scheme.Modules.IsInvertible L')
    (e0 : (𝒱.sectionsOf c L).M0 ≃ₗ[(𝒱.cover c).A0] (𝒱.sectionsOf c L').M0)
    (e1 : (𝒱.sectionsOf c L).M1 ≃ₗ[(𝒱.cover c).A1] (𝒱.sectionsOf c L').M1)
    (e01 : (𝒱.sectionsOf c L).M01 ≃ₗ[(𝒱.cover c).A01] (𝒱.sectionsOf c L').M01)
    (he0 : ∀ m, e01 ((𝒱.sectionsOf c L).r0 m) = (𝒱.sectionsOf c L').r0 (e0 m))
    (he1 : ∀ m, e01 ((𝒱.sectionsOf c L).r1 m) = (𝒱.sectionsOf c L').r1 (e1 m)) :
    Nonempty (L ≅ L') := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible.solution
end
