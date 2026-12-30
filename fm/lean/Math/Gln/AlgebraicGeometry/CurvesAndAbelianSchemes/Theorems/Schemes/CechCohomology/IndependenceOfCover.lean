import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.LinearAlgebra.Quotient.Basic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.OrderedAffineCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.QuasicoherentExactness
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.OfModules
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.Hom
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.DifferentialSquareZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.HomologicalAlgebra.ModuleComplexes.QuasiIsoOfAcyclicKernel
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_subsingleton_HSucc_of_isQuasicoherent
attribute [-instance] AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx
attribute [-simp] AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

theorem solution
    {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)} [IsAffine V] [IsSeparated π]
    (F : OModulePresheaf π) (hF : F.IsQuasicoherent) (K : V.OrderedAffineCover) (i : ℕ) :
    Subsingleton (F.HSucc K i) := by
  have h := AlgebraicGeometry.OModulePresheaf.ker_d_succ_le_range_d_of_isQuasicoherent F hF K i
  refine subsingleton_of_forall_eq 0 (fun y => ?_)
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  simp only [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply]
  exact h x.2
end S_AlgebraicGeometry_OModulePresheaf_subsingleton_HSucc_of_isQuasicoherent
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx
attribute [-simp] AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq

universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.OModulePresheaf.subsingleton_HSucc_of_isQuasicoherent
    {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)} [IsAffine V] [IsSeparated π]
    (F : OModulePresheaf π) (hF : F.IsQuasicoherent) (K : V.OrderedAffineCover) (i : ℕ) :
    Subsingleton (F.HSucc K i) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_subsingleton_HSucc_of_isQuasicoherent.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_nonempty_cechEquiv_ofModules_of_orderEmbedding_of_forall_lt
attribute [-instance] AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx
attribute [-simp] AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open scoped Classical

universe u

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace CechAdjoinChart

section Restrict

variable {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)} (F : OModulePresheaf π) (U : V.Opens)

theorem appIso_inv_comp_algebraMap (W : (U : Scheme.{u}).Opens) :
    ((Scheme.ΓSpecIso (.of R)).inv ≫ (U.ι ≫ π).appLE ⊤ W le_top) ≫ (U.ι.appIso W).inv =
      (Scheme.ΓSpecIso (.of R)).inv ≫ π.appLE ⊤ (U.ι ''ᵁ W) le_top := by
  rw [Category.assoc, Scheme.Hom.comp_appLE, Category.assoc, Scheme.Hom.appLE_appIso_inv, Scheme.Hom.app_eq_appLE,
    Scheme.Hom.appLE_map]

theorem appIso_inv_algebraMap (W : (U : Scheme.{u}).Opens) (r : R) :
    (U.ι.appIso W).inv.hom ((Scheme.TwoAffineOpenCover.algebraOfHom (U.ι ≫ π) W).algebraMap r) =
      (Scheme.TwoAffineOpenCover.algebraOfHom π (U.ι ''ᵁ W)).algebraMap r := by
  rw [Scheme.TwoAffineOpenCover.algebraMap_algebraOfHom, Scheme.TwoAffineOpenCover.algebraMap_algebraOfHom]
  have := congrArg (fun φ => φ.hom r) (appIso_inv_comp_algebraMap (π := π) U W)
  simpa only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] using this

theorem appIso_inv_map {W W' : (U : Scheme.{u}).Opens} (h : W ≤ W') (a : Γ(↑U, W')) :
    (U.ι.appIso W).inv.hom (((U : Scheme.{u}).presheaf.map (homOfLE h).op).hom a) =
      (V.presheaf.map (homOfLE (U.ι.image_mono h)).op).hom ((U.ι.appIso W').inv.hom a) := by
  have := congrArg (fun φ => φ.hom a) (U.ι.appIso_inv_naturality (homOfLE h).op)
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at this
  rw [this]
  rfl

def restrictOpen : OModulePresheaf (U.ι ≫ π) where
  obj W := F.obj (U.ι ''ᵁ W)
  addCommGroup W := inferInstance
  module W := inferInstance
  moduleSections W := Module.compHom (F.obj (U.ι ''ᵁ W)) (U.ι.appIso W).inv.hom
  isScalarTower W := by
    letI : Module Γ(↑U, W) (F.obj (U.ι ''ᵁ W)) := Module.compHom (F.obj (U.ι ''ᵁ W)) (U.ι.appIso W).inv.hom
    letI := Scheme.TwoAffineOpenCover.algebraOfHom (U.ι ≫ π) W
    letI := Scheme.TwoAffineOpenCover.algebraOfHom π (U.ι ''ᵁ W)
    refine IsScalarTower.of_algebraMap_smul fun r x => ?_
    show (U.ι.appIso W).inv.hom (algebraMap R Γ(↑U, W) r) • x = r • x
    rw [appIso_inv_algebraMap, algebraMap_smul]
  res h := F.res (U.ι.image_mono h)
  res_smul {W W'} h a x := by
    show F.res (U.ι.image_mono h) ((U.ι.appIso W').inv.hom a • x) =
      (U.ι.appIso W).inv.hom (((U : Scheme.{u}).presheaf.map (homOfLE h).op).hom a) • F.res (U.ι.image_mono h) x
    rw [F.res_smul, appIso_inv_map]
  res_refl W := F.res_refl _
  res_comp h h' := F.res_comp _ _

theorem restrictOpen_res {W W' : (U : Scheme.{u}).Opens} (h : W ≤ W') (x : F.obj (U.ι ''ᵁ W')) :
    (restrictOpen F U).res h (show (restrictOpen F U).obj W' from x) = F.res (U.ι.image_mono h) x := rfl

theorem restrictOpen_smul (W : (U : Scheme.{u}).Opens) (a : Γ(↑U, W)) (x : F.obj (U.ι ''ᵁ W)) :
    (a • (show (restrictOpen F U).obj W from x)) =
      (show (restrictOpen F U).obj W from (U.ι.appIso W).inv.hom a • x) :=
  rfl

theorem res_irrel {A B : V.Opens} (h h' : A ≤ B) (x : F.obj B) : F.res h x = F.res h' x := rfl

theorem res_res_eq {A B : V.Opens} (e : A = B) (x : F.obj A) : F.res (le_of_eq e) (F.res (le_of_eq e.symm) x) = x := by
  rw [F.res_res, F.res_refl_apply]

theorem isQuasicoherent_restrictOpen (hF : F.IsQuasicoherent) : (restrictOpen F U).IsQuasicoherent := by
  intro W g
  have hW : IsAffineOpen (U.ι ''ᵁ W.1) := W.2.image_of_isOpenImmersion U.ι
  set g' : Γ(V, U.ι ''ᵁ W.1) := (U.ι.appIso W.1).inv.hom g with hg'
  have himg : U.ι ''ᵁ ((U : Scheme.{u}).basicOpen g) = V.basicOpen g' := Scheme.image_basicOpen U.ι g
  have hle : U.ι ''ᵁ ((U : Scheme.{u}).basicOpen g) ≤ U.ι ''ᵁ W.1 :=
    U.ι.image_mono ((U : Scheme.{u}).basicOpen_le g)
  obtain ⟨h1, h2⟩ := hF ⟨U.ι ''ᵁ W.1, hW⟩ g'

  have factA : ∀ y : F.obj (U.ι ''ᵁ W.1),
      F.res hle y = F.res (le_of_eq himg) (F.res (V.basicOpen_le g') y) := fun y => by
    rw [F.res_res]
  have hpow : ∀ n : ℕ, (U.ι.appIso W.1).inv.hom (g ^ n) = g' ^ n := fun n => by rw [map_pow]
  constructor
  · intro x
    obtain ⟨n, y, hy⟩ := h1 (F.res (le_of_eq himg.symm) x)
    refine ⟨n, y, ?_⟩
    rw [restrictOpen_res, restrictOpen_smul, res_irrel F _ hle, factA, hy, F.res_smul, res_res_eq F himg,
      ← CommRingCat.comp_apply, ← V.presheaf.map_comp, appIso_inv_map, hpow]
    rfl
  · intro y hy
    have hy0 : F.res hle y = 0 := hy
    have hy' : F.res (V.basicOpen_le g') y = 0 := by
      have := congrArg (F.res (le_of_eq himg.symm)) (factA y)
      rw [F.res_res (le_of_eq himg.symm) (le_of_eq himg), F.res_refl_apply, hy0, map_zero] at this
      exact this.symm
    obtain ⟨n, hn⟩ := h2 y hy'
    refine ⟨n, ?_⟩
    rw [restrictOpen_smul, hpow]
    exact hn

end Restrict

section Cover

variable {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R)) [IsSeparated π]
  (K : V.OrderedAffineCover) (U : V.Opens) (hUa : IsAffineOpen U)

theorem image_preimage (W : V.Opens) : U.ι ''ᵁ (U.ι ⁻¹ᵁ W) = U ⊓ W := by
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]

theorem mem_iInf_fin {X : Scheme.{u}} {n : ℕ} (W : Fin (n + 1) → X.Opens) (x : X) :
    x ∈ (⨅ j, W j) ↔ ∀ j, x ∈ W j := by
  constructor
  · exact fun hx j => (iInf_le W j) hx
  · intro hx
    have hopen : IsOpen (⋂ j, (W j : Set X)) := isOpen_iInter_of_finite fun j => (W j).isOpen
    have hle : (⟨⋂ j, (W j : Set X), hopen⟩ : X.Opens) ≤ ⨅ j, W j :=
      le_iInf fun j => fun y hy => Set.mem_iInter.mp hy j
    exact hle (Set.mem_iInter.mpr hx)

theorem preimage_iInf {n : ℕ} (W : Fin (n + 1) → V.Opens) : (⨅ j, U.ι ⁻¹ᵁ W j) = U.ι ⁻¹ᵁ (⨅ j, W j) := by
  ext x
  rw [SetLike.mem_coe, SetLike.mem_coe, mem_iInf_fin]
  show (∀ j, U.ι.base x ∈ W j) ↔ U.ι.base x ∈ (⨅ j, W j)
  rw [mem_iInf_fin]

include hUa in

def coverOn : (U : Scheme.{u}).OrderedAffineCover where
  ι := K.ι
  U i := U.ι ⁻¹ᵁ K.U i
  isAffineOpen i := by
    rw [← U.ι.isAffineOpen_iff_of_isOpenImmersion, image_preimage]
    exact Scheme.OrderedAffineCover.isAffineOpen_inf_of_isSeparated π hUa (K.isAffineOpen i)
  iSup_eq_top := by
    apply le_antisymm le_top
    intro x _
    have hx : (U.ι.base x) ∈ (⊤ : V.Opens) := trivial
    rw [← K.iSup_eq_top, Opens.mem_iSup] at hx
    obtain ⟨i, hi⟩ := hx
    exact Opens.mem_iSup.mpr ⟨i, hi⟩

theorem coverOn_U (i : K.ι) : (coverOn π K U hUa).U i = U.ι ⁻¹ᵁ K.U i := rfl

theorem image_inter {n : ℕ} (s : (coverOn π K U hUa).Idx n) :
    U.ι ''ᵁ ((coverOn π K U hUa).inter s) = U ⊓ K.inter ⟨s.1, s.2⟩ := by
  show U.ι ''ᵁ (⨅ j, U.ι ⁻¹ᵁ K.U (s.1 j)) = U ⊓ ⨅ j, K.U (s.1 j)
  rw [preimage_iInf, image_preimage]

end Cover

section Acyclic

variable {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R)) [IsSeparated π]
  (F : OModulePresheaf π) (K : V.OrderedAffineCover) (U : V.Opens) (hUa : IsAffineOpen U)

include hUa in
theorem subsingleton_HSucc_restrictOpen (hF : F.IsQuasicoherent) (n : ℕ) :
    Subsingleton ((restrictOpen F U).HSucc (coverOn π K U hUa) n) := by
  haveI : IsAffine (U : Scheme.{u}) := hUa
  haveI : IsSeparated (U.ι ≫ π) := inferInstance
  exact OModulePresheaf.subsingleton_HSucc_of_isQuasicoherent (restrictOpen F U)
    (isQuasicoherent_restrictOpen F U hF) (coverOn π K U hUa) n

theorem exists_d_eq_of_subsingleton_HSucc {W : Scheme.{u}} {ρ : W ⟶ Spec (.of R)} (G : OModulePresheaf ρ)
    (L : W.OrderedAffineCover) (n : ℕ) [Subsingleton (G.HSucc L n)] (x : G.cochain L (n + 1))
    (hx : G.d L (n + 1) x = 0) : ∃ y : G.cochain L n, G.d L n y = x := by
  have hmem : (⟨x, hx⟩ : LinearMap.ker (G.d L (n + 1))) ∈
      (LinearMap.range (G.d L n)).comap (LinearMap.ker (G.d L (n + 1))).subtype := by
    rw [← Submodule.Quotient.mk_eq_zero]
    exact Subsingleton.elim _ _
  simpa using hmem

end Acyclic

section Snoc

variable {α : Type u} {n : ℕ}

def snoc' (f : Fin (n + 1) → α) (a : α) : Fin (n + 2) → α := @Fin.snoc (n + 1) (fun _ => α) f a

theorem snoc'_castSucc (f : Fin (n + 1) → α) (a : α) (k : Fin (n + 1)) : snoc' f a (Fin.castSucc k) = f k :=
  Fin.snoc_castSucc (α := fun _ => α) a f k

theorem snoc'_last (f : Fin (n + 1) → α) (a : α) : snoc' f a (Fin.last _) = a :=
  Fin.snoc_last (α := fun _ => α) a f

theorem fin_one_eq (a b : Fin (0 + 1)) : a = b := by
  haveI : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
  exact Subsingleton.elim a b

end Snoc

section Chains

variable {V : Scheme.{u}} (K K' : V.OrderedAffineCover) (e : K.ι ↪o K'.ι) (j₀ : K'.ι)
  (hj₀ : ∀ j : K'.ι, j = j₀ ∨ j ∈ Set.range e) (hlt : ∀ i, e i < j₀)

def idxE (n : ℕ) (s : K.Idx n) : K'.Idx n := ⟨e ∘ s.1, e.strictMono.comp s.2⟩

theorem idxE_face {n : ℕ} (s : K.Idx (n + 1)) (j : Fin (n + 2)) :
    idxE K K' e n (K.face s j) = K'.face (idxE K K' e (n + 1) s) j := rfl

theorem idxE_injective (n : ℕ) : Function.Injective (idxE K K' e n) := fun _ _ h =>
  Subtype.ext (funext fun k => e.injective (congrFun (congrArg Subtype.val h) k))

include hlt in
theorem strictMono_snoc {n : ℕ} (s : K.Idx n) : StrictMono (snoc' (e ∘ s.1) j₀) := by
  intro a b hab
  induction b using Fin.lastCases with
  | last =>
    induction a using Fin.lastCases with
    | last => exact absurd hab (lt_irrefl _)
    | cast a => rw [snoc'_castSucc, snoc'_last]; exact hlt _
  | cast b =>
    induction a using Fin.lastCases with
    | last => exact absurd (Fin.castSucc_lt_last b) (not_lt.mpr hab.le)
    | cast a =>
      rw [snoc'_castSucc, snoc'_castSucc]
      exact e.strictMono (s.2 (Fin.castSucc_lt_castSucc_iff.mp hab))

def snocIdx (n : ℕ) (s : K.Idx n) : K'.Idx (n + 1) := ⟨snoc' (e ∘ s.1) j₀, strictMono_snoc K K' e j₀ hlt s⟩

theorem snocIdx_apply_castSucc {n : ℕ} (s : K.Idx n) (k : Fin (n + 1)) :
    (snocIdx K K' e j₀ hlt n s).1 (Fin.castSucc k) = e (s.1 k) := snoc'_castSucc _ _ k

theorem snocIdx_apply_last {n : ℕ} (s : K.Idx n) : (snocIdx K K' e j₀ hlt n s).1 (Fin.last _) = j₀ :=
  snoc'_last _ _

def vtx : K'.Idx 0 := ⟨fun _ => j₀, fun a b h => absurd h (by rw [fin_one_eq a b]; exact lt_irrefl _)⟩

theorem face_snocIdx_last {n : ℕ} (s : K.Idx (n + 1)) :
    K'.face (snocIdx K K' e j₀ hlt (n + 1) s) (Fin.last _) = idxE K K' e (n + 1) s := by
  apply Subtype.ext
  funext k
  show snoc' (e ∘ s.1) j₀ (Fin.succAbove (Fin.last _) k) = e (s.1 k)
  rw [Fin.succAbove_last, snoc'_castSucc]
  rfl

theorem face_snocIdx_castSucc {n : ℕ} (s : K.Idx (n + 1)) (j : Fin (n + 2)) :
    K'.face (snocIdx K K' e j₀ hlt (n + 1) s) (Fin.castSucc j) = snocIdx K K' e j₀ hlt n (K.face s j) := by
  apply Subtype.ext
  funext k
  show snoc' (e ∘ s.1) j₀ (Fin.succAbove (Fin.castSucc j) k) = snoc' (e ∘ (s.1 ∘ Fin.succAbove j)) j₀ k
  induction k using Fin.lastCases with
  | last => rw [Fin.succAbove_castSucc_of_le j (Fin.last _) (Fin.le_last j), Fin.succ_last, snoc'_last, snoc'_last]
  | cast k => rw [Fin.castSucc_succAbove_castSucc, snoc'_castSucc, snoc'_castSucc]; rfl

theorem face_snocIdx_zero (s : K.Idx 0) : K'.face (snocIdx K K' e j₀ hlt 0 s) 0 = vtx K' j₀ := by
  apply Subtype.ext
  funext k
  show snoc' (e ∘ s.1) j₀ (Fin.succAbove 0 k) = j₀
  rw [fin_one_eq k 0]
  exact snoc'_last (n := 0) _ _

theorem face_snocIdx_one (s : K.Idx 0) : K'.face (snocIdx K K' e j₀ hlt 0 s) 1 = idxE K K' e 0 s := by
  apply Subtype.ext
  funext k
  show snoc' (e ∘ s.1) j₀ (Fin.succAbove 1 k) = e (s.1 k)
  rw [fin_one_eq k 0]
  exact snoc'_castSucc (n := 0) _ _ 0

theorem snocIdx_injective (n : ℕ) : Function.Injective (snocIdx K K' e j₀ hlt n) := by
  intro s s' h
  apply Subtype.ext; funext k
  have := congrFun (congrArg Subtype.val h) (Fin.castSucc k)
  rw [snocIdx_apply_castSucc, snocIdx_apply_castSucc] at this
  exact e.injective this

include hlt in
theorem idxE_ne_snocIdx {n : ℕ} (s : K.Idx (n + 1)) (s' : K.Idx n) :
    idxE K K' e (n + 1) s ≠ snocIdx K K' e j₀ hlt n s' := by
  intro h
  have := congrFun (congrArg Subtype.val h) (Fin.last _)
  rw [snocIdx_apply_last] at this
  exact absurd this (ne_of_lt (hlt _))

include hlt in
theorem idxE_ne_vertex (s : K.Idx 0) : idxE K K' e 0 s ≠ vtx K' j₀ := by
  intro h
  have := congrFun (congrArg Subtype.val h) 0
  exact absurd this (ne_of_lt (hlt _))

include hj₀ hlt in

theorem idx_cases {n : ℕ} (t : K'.Idx (n + 1)) :
    (∃ s : K.Idx (n + 1), t = idxE K K' e (n + 1) s) ∨ (∃ s : K.Idx n, t = snocIdx K K' e j₀ hlt n s) := by
  have hbelow : ∀ k : Fin (n + 1), t.1 (Fin.castSucc k) ∈ Set.range e := by
    intro k
    rcases hj₀ (t.1 (Fin.castSucc k)) with h | h
    · exfalso
      have hlt' : t.1 (Fin.castSucc k) < t.1 (Fin.last _) := t.2 (Fin.castSucc_lt_last k)
      rcases hj₀ (t.1 (Fin.last _)) with h' | ⟨i, hi⟩
      · rw [h, h'] at hlt'; exact lt_irrefl _ hlt'
      · rw [h, ← hi] at hlt'; exact absurd (hlt i) (not_lt.mpr hlt'.le)
    · exact h
  choose g hg using hbelow
  have hgmono : StrictMono g := fun a b hab => by
    have : e (g a) < e (g b) := by rw [hg, hg]; exact t.2 (Fin.castSucc_lt_castSucc_iff.mpr hab)
    exact e.lt_iff_lt.mp this
  rcases hj₀ (t.1 (Fin.last _)) with htop | ⟨i, hi⟩
  · right
    refine ⟨⟨g, hgmono⟩, Subtype.ext (funext fun k => ?_)⟩
    induction k using Fin.lastCases with
    | last => rw [snocIdx_apply_last]; exact htop
    | cast k => rw [snocIdx_apply_castSucc]; exact (hg k).symm
  · left
    have key : ∀ k, e (snoc' g i k) = t.1 k := fun k => by
      induction k using Fin.lastCases with
      | last => rw [snoc'_last]; exact hi
      | cast k => rw [snoc'_castSucc]; exact hg k
    refine ⟨⟨snoc' g i, fun a b hab => ?_⟩, Subtype.ext (funext fun k => (key k).symm)⟩
    have : e (snoc' g i a) < e (snoc' g i b) := by rw [key, key]; exact t.2 hab
    exact e.lt_iff_lt.mp this

include hj₀ in
theorem idx_cases_zero (t : K'.Idx 0) : (∃ s : K.Idx 0, t = idxE K K' e 0 s) ∨ t = vtx K' j₀ := by
  rcases hj₀ (t.1 0) with h | ⟨i, hi⟩
  · right; apply Subtype.ext; funext k; rw [fin_one_eq k 0]; exact h
  · left
    refine ⟨⟨fun _ => i, fun a b hab => absurd hab (by rw [fin_one_eq a b]; exact lt_irrefl _)⟩,
      Subtype.ext (funext fun k => ?_)⟩
    rw [fin_one_eq k 0]; exact hi.symm

variable (hU : ∀ i, K'.U (e i) = K.U i)

include hU in
theorem inter_idxE {n : ℕ} (s : K.Idx n) : K'.inter (idxE K K' e n s) = K.inter s := by
  show (⨅ j, K'.U ((e ∘ s.1) j)) = ⨅ j, K.U (s.1 j)
  exact iInf_congr fun j => by rw [Function.comp_apply, hU]

include hU in
theorem inter_snocIdx {n : ℕ} (s : K.Idx n) : K'.inter (snocIdx K K' e j₀ hlt n s) = K'.U j₀ ⊓ K.inter s := by
  show (⨅ k, K'.U (snoc' (e ∘ s.1) j₀ k)) = K'.U j₀ ⊓ ⨅ j, K.U (s.1 j)
  apply le_antisymm
  · refine le_inf ?_ (le_iInf fun j => ?_)
    · exact (iInf_le _ (Fin.last _)).trans (by rw [snoc'_last])
    · exact (iInf_le _ (Fin.castSucc j)).trans (by rw [snoc'_castSucc, Function.comp_apply, hU])
  · refine le_iInf fun k => ?_
    induction k using Fin.lastCases with
    | last => rw [snoc'_last]; exact inf_le_left
    | cast j => rw [snoc'_castSucc, Function.comp_apply, hU]; exact inf_le_right.trans (iInf_le _ j)

theorem inter_vertex₂ : K'.inter (vtx K' j₀) = K'.U j₀ :=
  le_antisymm (iInf_le _ 0) (le_iInf fun _ => le_rfl)

end Chains

section Main

variable {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R)) [IsSeparated π] (M : V.Modules)
  (hq : (OModulePresheaf.ofModules π M).IsQuasicoherent)
  (K K' : V.OrderedAffineCover) (e : K.ι ↪o K'.ι) (hU : ∀ i, K'.U (e i) = K.U i)
  (j₀ : K'.ι) (hj₀ : ∀ j : K'.ι, j = j₀ ∨ j ∈ Set.range e) (hlt : ∀ i, e i < j₀)

local notation "𝓕" => OModulePresheaf.ofModules π M

theorem cochain_congr' {W : Scheme.{u}} {ρ : W ⟶ Spec (.of R)} (G : OModulePresheaf ρ) {L : W.OrderedAffineCover}
    {n : ℕ} (c : G.cochain L n) {t t' : L.Idx n} (htt : t = t') {A : W.Opens} (h : A ≤ L.inter t)
    (h' : A ≤ L.inter t') : G.res h (c t) = G.res h' (c t') := by
  subst htt; rfl

theorem res_apply_congr_index {α : Type u} (β : α → V.Opens) (c : ∀ a, (𝓕).obj (β a)) {a₁ a₂ : α} (h12 : a₁ = a₂)
    {A : V.Opens} (h₁ : A ≤ β a₁) (h₂ : A ≤ β a₂) : (𝓕).res h₁ (c a₁) = (𝓕).res h₂ (c a₂) := by
  subst h12; rfl

theorem res_zsmul_res {A B C : V.Opens} (h₁ : A ≤ B) (h₂ : B ≤ C) (z : ℤ) (v : (𝓕).obj C) :
    (𝓕).res h₁ (z • (𝓕).res h₂ v) = z • (𝓕).res (h₁.trans h₂) v := by
  rw [LinearMap.map_smul_of_tower, (𝓕).res_res]

theorem cochain_congr {L : V.OrderedAffineCover} {n : ℕ} (c : (𝓕).cochain L n) {t t' : L.Idx n} (htt : t = t')
    {A : V.Opens} (h : A ≤ L.inter t) (h' : A ≤ L.inter t') : (𝓕).res h (c t) = (𝓕).res h' (c t') := by
  subst htt; rfl

def fMap (n : ℕ) : (𝓕).cochain K' n →ₗ[R] (𝓕).cochain K n :=
  LinearMap.pi fun s => ((𝓕).res (le_of_eq (inter_idxE K K' e hU s).symm)).comp (LinearMap.proj (idxE K K' e n s))

theorem fMap_apply (n : ℕ) (c : (𝓕).cochain K' n) (s : K.Idx n) :
    fMap π M K K' e hU n c s = (𝓕).res (le_of_eq (inter_idxE K K' e hU s).symm) (c (idxE K K' e n s)) := rfl

theorem d_fMap (n : ℕ) (c : (𝓕).cochain K' n) :
    (𝓕).d K n (fMap π M K K' e hU n c) = fMap π M K K' e hU (n + 1) ((𝓕).d K' n c) := by
  funext s
  rw [fMap_apply, OModulePresheaf.d_apply, OModulePresheaf.d_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.map_smul_of_tower, fMap_apply, (𝓕).res_res, (𝓕).res_res]
  rfl

theorem fMap_surjective (n : ℕ) : Function.Surjective (fMap π M K K' e hU n) := by
  intro c'
  let c : (𝓕).cochain K' n := fun t =>
    if h : ∃ s, t = idxE K K' e n s then
      (𝓕).res (le_of_eq ((congrArg K'.inter h.choose_spec).trans (inter_idxE K K' e hU _))) (c' h.choose)
    else 0
  refine ⟨c, funext fun s => ?_⟩
  rw [fMap_apply]
  have h : ∃ s', idxE K K' e n s = idxE K K' e n s' := ⟨s, rfl⟩
  have hc : c (idxE K K' e n s) =
      (𝓕).res (le_of_eq ((congrArg K'.inter h.choose_spec).trans (inter_idxE K K' e hU _))) (c' h.choose) :=
    dif_pos h
  rw [hc, (𝓕).res_res]
  have hs : h.choose = s := (idxE_injective K K' e n h.choose_spec).symm
  rw [cochain_congr π M c' hs _ le_rfl, (𝓕).res_refl_apply]

theorem apply_idxE_eq_zero_of_fMap_eq_zero (n : ℕ) (c : (𝓕).cochain K' n) (hc : fMap π M K K' e hU n c = 0)
    (s : K.Idx n) : c (idxE K K' e n s) = 0 := by
  have h := congrFun hc s
  rw [fMap_apply] at h
  have := congrArg ((𝓕).res (le_of_eq (inter_idxE K K' e hU s))) h
  rwa [(𝓕).res_res, (𝓕).res_refl_apply, Pi.zero_apply, map_zero] at this

def sing (i : K.ι) : K.Idx 0 := ⟨fun _ => i, fun a b h => absurd h (by rw [fin_one_eq a b]; exact lt_irrefl _)⟩

theorem eq_sing (s : K.Idx 0) : s = sing K (s.1 0) := Subtype.ext (funext fun k => by rw [fin_one_eq k 0]; rfl)

include hU in

theorem cov_le (i : K.ι) : K'.inter (snocIdx K K' e j₀ hlt 0 (sing K i)) ≤ K'.inter (vtx K' j₀) :=
  (le_of_eq (inter_snocIdx K K' e j₀ hlt hU (sing K i))).trans (inf_le_left.trans (le_of_eq (inter_vertex₂ K' j₀).symm))

include hU in
theorem le_iSup_cov : K'.inter (vtx K' j₀) ≤ ⨆ i, K'.inter (snocIdx K K' e j₀ hlt 0 (sing K i)) := by
  intro x hx
  rw [inter_vertex₂] at hx
  have hx' : x ∈ (⊤ : V.Opens) := trivial
  rw [← K.iSup_eq_top, Opens.mem_iSup] at hx'
  obtain ⟨i, hi⟩ := hx'
  refine Opens.mem_iSup.mpr ⟨i, ?_⟩
  rw [inter_snocIdx K K' e j₀ hlt hU]
  refine ⟨hx, ?_⟩
  show x ∈ ((⨅ j, K.U ((sing K i).1 j) : V.Opens) : Set V)
  exact (mem_iInf_fin _ x).mpr fun _ => hi

def Msh : TopCat.Sheaf Ab V := ⟨M.presheaf, M.isSheaf⟩

include hj₀ hlt hU in

theorem eq_zero_of_refineMap_eq_zero_of_cocycle (x : (𝓕).cochain K' 0) (hf : fMap π M K K' e hU 0 x = 0) (hd : (𝓕).d K' 0 x = 0) : x = 0 := by
  have hE : ∀ s : K.Idx 0, x (idxE K K' e 0 s) = 0 := apply_idxE_eq_zero_of_fMap_eq_zero π M K K' e hU 0 x hf
  funext t
  rcases idx_cases_zero K K' e j₀ hj₀ t with ⟨s, rfl⟩ | rfl
  · exact hE s
  ·
    refine TopCat.Sheaf.eq_of_locally_eq' (Msh M) (fun i => K'.inter (snocIdx K K' e j₀ hlt 0 (sing K i)))
      (K'.inter (vtx K' j₀)) (fun i => homOfLE (cov_le K K' e hU j₀ hlt i)) (le_iSup_cov K K' e hU j₀ hlt)
      (x (vtx K' j₀)) 0 fun i => ?_
    rw [map_zero]

    have h := congrFun hd (snocIdx K K' e j₀ hlt 0 (sing K i))
    rw [OModulePresheaf.d_apply, Pi.zero_apply, Fin.sum_univ_two] at h
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul] at h
    rw [cochain_congr π M x (face_snocIdx_one K K' e j₀ hlt (sing K i)) _
        ((K'.inter_le_inter_face _ 1).trans (le_of_eq (congrArg K'.inter (face_snocIdx_one K K' e j₀ hlt (sing K i))))),
      hE, map_zero, neg_zero, add_zero,
      cochain_congr π M x (face_snocIdx_zero K K' e j₀ hlt (sing K i)) _ (cov_le K K' e hU j₀ hlt i)] at h
    exact h

def pairIdx {i i' : K.ι} (h : i < i') : K.Idx 1 :=
  ⟨![i, i'], Fin.strictMono_iff_lt_succ.mpr fun k => by rw [fin_one_eq k 0]; exact h⟩

theorem face_pairIdx_zero {i i' : K.ι} (h : i < i') : K.face (pairIdx K h) 0 = sing K i' :=
  Subtype.ext (funext fun k => by rw [fin_one_eq k 0]; rfl)

theorem face_pairIdx_one {i i' : K.ι} (h : i < i') : K.face (pairIdx K h) 1 = sing K i := by
  apply Subtype.ext; funext k
  rw [fin_one_eq k 0]
  show (![i, i'] : Fin 2 → K.ι) (Fin.succAbove 1 0) = i
  rw [Fin.succAbove_ne_zero_zero (ne_of_gt Fin.zero_lt_one)]
  rfl

include hU in

theorem inf_cov_le_inter_pair {i i' : K.ι} (h : i < i') :
    K'.inter (snocIdx K K' e j₀ hlt 0 (sing K i)) ⊓ K'.inter (snocIdx K K' e j₀ hlt 0 (sing K i')) ≤
      K'.inter (snocIdx K K' e j₀ hlt 1 (pairIdx K h)) := by
  rw [inter_snocIdx K K' e j₀ hlt hU, inter_snocIdx K K' e j₀ hlt hU, inter_snocIdx K K' e j₀ hlt hU]
  refine le_inf (inf_le_left.trans inf_le_left) (le_iInf fun k => ?_)
  show _ ≤ K.U ((![i, i'] : Fin 2 → K.ι) k)
  fin_cases k
  · exact inf_le_left.trans (inf_le_right.trans (iInf_le _ 0))
  · exact inf_le_right.trans (inf_le_right.trans (iInf_le _ 0))

theorem face_pair_zero {i i' : K.ι} (h : i < i') :
    K'.face (snocIdx K K' e j₀ hlt 1 (pairIdx K h)) 0 = snocIdx K K' e j₀ hlt 0 (sing K i') :=
  (face_snocIdx_castSucc K K' e j₀ hlt (pairIdx K h) 0).trans (congrArg _ (face_pairIdx_zero K h))

theorem face_pair_one {i i' : K.ι} (h : i < i') :
    K'.face (snocIdx K K' e j₀ hlt 1 (pairIdx K h)) 1 = snocIdx K K' e j₀ hlt 0 (sing K i) :=
  (face_snocIdx_castSucc K K' e j₀ hlt (pairIdx K h) 1).trans (congrArg _ (face_pairIdx_one K h))

theorem face_pair_two {i i' : K.ι} (h : i < i') :
    K'.face (snocIdx K K' e j₀ hlt 1 (pairIdx K h)) 2 = idxE K K' e 1 (pairIdx K h) :=
  face_snocIdx_last K K' e j₀ hlt (pairIdx K h)

include hj₀ hlt hU in

theorem res_pair_eq (x : (𝓕).cochain K' 1) (hE : ∀ s : K.Idx 1, x (idxE K K' e 1 s) = 0)
    (hd : (𝓕).d K' 1 x = 0) {i i' : K.ι} (h : i < i') :
    (𝓕).res ((K'.inter_le_inter_face _ 0).trans (le_of_eq (congrArg K'.inter (face_pair_zero K K' e j₀ hlt h))))
      (x (snocIdx K K' e j₀ hlt 0 (sing K i'))) =
    (𝓕).res ((K'.inter_le_inter_face _ 1).trans (le_of_eq (congrArg K'.inter (face_pair_one K K' e j₀ hlt h))))
      (x (snocIdx K K' e j₀ hlt 0 (sing K i))) := by
  have hc := congrFun hd (snocIdx K K' e j₀ hlt 1 (pairIdx K h))
  rw [OModulePresheaf.d_apply, Pi.zero_apply, Fin.sum_univ_three] at hc
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, Fin.val_two, neg_one_sq] at hc
  rw [cochain_congr π M x (face_pair_two K K' e j₀ hlt h) _
      ((K'.inter_le_inter_face _ 2).trans (le_of_eq (congrArg K'.inter (face_pair_two K K' e j₀ hlt h)))),
    hE, map_zero, add_zero, ← sub_eq_add_neg, sub_eq_zero,
    cochain_congr π M x (face_pair_zero K K' e j₀ hlt h) _
      ((K'.inter_le_inter_face _ 0).trans (le_of_eq (congrArg K'.inter (face_pair_zero K K' e j₀ hlt h)))),
    cochain_congr π M x (face_pair_one K K' e j₀ hlt h) _
      ((K'.inter_le_inter_face _ 1).trans (le_of_eq (congrArg K'.inter (face_pair_one K K' e j₀ hlt h))))] at hc
  exact hc

include hj₀ hlt hU in

theorem exists_primitive_mem_ker_fMap_degree_zero (x : (𝓕).cochain K' 1) (hf : fMap π M K K' e hU 1 x = 0) (hd : (𝓕).d K' 1 x = 0) :
    ∃ y : (𝓕).cochain K' 0, fMap π M K K' e hU 0 y = 0 ∧ (𝓕).d K' 0 y = x := by
  have hE : ∀ s : K.Idx 1, x (idxE K K' e 1 s) = 0 := apply_idxE_eq_zero_of_fMap_eq_zero π M K K' e hU 1 x hf

  let Uc : K.ι → V.Opens := fun i => K'.inter (snocIdx K K' e j₀ hlt 0 (sing K i))
  let sf : ∀ i, Γ(M, Uc i) := fun i => x (snocIdx K K' e j₀ hlt 0 (sing K i))
  have hcompat : TopCat.Presheaf.IsCompatible (Msh M).1 Uc sf := by
    intro i i'
    rcases lt_trichotomy i i' with h | rfl | h
    · have key := congrArg ((𝓕).res (inf_cov_le_inter_pair K K' e hU j₀ hlt h)) (res_pair_eq π M K K' e hU j₀ hj₀ hlt x hE hd h)
      rw [(𝓕).res_res, (𝓕).res_res] at key
      exact key.symm
    · rfl
    · have key := congrArg ((𝓕).res ((le_of_eq (inf_comm _ _)).trans (inf_cov_le_inter_pair K K' e hU j₀ hlt h)))
        (res_pair_eq π M K K' e hU j₀ hj₀ hlt x hE hd h)
      rw [(𝓕).res_res, (𝓕).res_res] at key
      exact key
  obtain ⟨y₀, hy₀, -⟩ := (Msh M).existsUnique_gluing' Uc (K'.inter (vtx K' j₀))
    (fun i => homOfLE (cov_le K K' e hU j₀ hlt i)) (le_iSup_cov K K' e hU j₀ hlt) sf hcompat

  let y : (𝓕).cochain K' 0 := fun t =>
    if h : t = vtx K' j₀ then (𝓕).res (le_of_eq (congrArg K'.inter h)) y₀ else 0
  have hyE : ∀ s : K.Idx 0, y (idxE K K' e 0 s) = 0 := fun s => dif_neg (idxE_ne_vertex K K' e j₀ hlt s)
  refine ⟨y, funext fun s => ?_, funext fun t => ?_⟩
  · rw [fMap_apply, hyE, map_zero]; rfl
  · rcases idx_cases K K' e j₀ hj₀ hlt t with ⟨s, rfl⟩ | ⟨s, rfl⟩
    ·
      rw [hE, OModulePresheaf.d_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [show y (K'.face (idxE K K' e (0 + 1) s) j) = 0 from hyE (K.face s j), map_zero, smul_zero]
    · obtain ⟨i, rfl⟩ : ∃ i, s = sing K i := ⟨_, eq_sing K s⟩
      rw [OModulePresheaf.d_apply, Fin.sum_univ_two]
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul]
      have h1 : y (K'.face (snocIdx K K' e j₀ hlt 0 (sing K i)) 1) = 0 := by
        rw [face_snocIdx_one]; exact hyE _
      have h0 : y (K'.face (snocIdx K K' e j₀ hlt 0 (sing K i)) 0) =
          (𝓕).res (le_of_eq (congrArg K'.inter (face_snocIdx_zero K K' e j₀ hlt (sing K i)))) y₀ :=
        dif_pos (face_snocIdx_zero K K' e j₀ hlt (sing K i))
      rw [h1, map_zero, neg_zero, add_zero, h0, (𝓕).res_res]
      exact hy₀ i

section Higher

variable (m : ℕ)

abbrev U₀ : V.Opens := K'.U j₀

abbrev KU : (U₀ K' j₀ : Scheme.{u}).OrderedAffineCover := coverOn π K (U₀ K' j₀) (K'.isAffineOpen j₀)

abbrev G : OModulePresheaf ((U₀ K' j₀).ι ≫ π) := restrictOpen (𝓕) (U₀ K' j₀)

include hU in

theorem eqA {n : ℕ} (s : K.Idx n) :
    (U₀ K' j₀).ι ''ᵁ ((KU π K K' j₀).inter s) = K'.inter (snocIdx K K' e j₀ hlt n s) :=
  (image_inter π K (U₀ K' j₀) (K'.isAffineOpen j₀) s).trans (inter_snocIdx K K' e j₀ hlt hU s).symm

include hj₀ hlt hU hq in

theorem exists_primitive_mem_ker_fMap_degree_succ (x : (𝓕).cochain K' (m + 2)) (hf : fMap π M K K' e hU (m + 2) x = 0)
    (hd : (𝓕).d K' (m + 2) x = 0) :
    ∃ y : (𝓕).cochain K' (m + 1), fMap π M K K' e hU (m + 1) y = 0 ∧ (𝓕).d K' (m + 1) y = x := by
  have hE : ∀ s : K.Idx (m + 2), x (idxE K K' e (m + 2) s) = 0 :=
    apply_idxE_eq_zero_of_fMap_eq_zero π M K K' e hU (m + 2) x hf

  let xt : (G π M K' j₀).cochain (KU π K K' j₀) (m + 1) := fun s =>
    (𝓕).res (le_of_eq (eqA π K K' e hU j₀ hlt s)) (x (snocIdx K K' e j₀ hlt (m + 1) s))

  have hxt : (G π M K' j₀).d (KU π K K' j₀) (m + 1) xt = 0 := by
    funext s'
    have hc := congrFun hd (snocIdx K K' e j₀ hlt (m + 2) s')
    rw [OModulePresheaf.d_apply, Pi.zero_apply, Fin.sum_univ_castSucc,
      cochain_congr π M x (face_snocIdx_last K K' e j₀ hlt s') _
        ((K'.inter_le_inter_face _ (Fin.last _)).trans (le_of_eq (congrArg K'.inter (face_snocIdx_last K K' e j₀ hlt s')))),
      hE, map_zero, smul_zero, add_zero] at hc
    have hc' := congrArg ((𝓕).res (le_of_eq (eqA π K K' e hU j₀ hlt s'))) hc
    rw [map_zero, map_sum] at hc'
    rw [OModulePresheaf.d_apply]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hc'
    rw [LinearMap.map_smul_of_tower, Fin.val_castSucc,
      cochain_congr π M x (face_snocIdx_castSucc K K' e j₀ hlt s' j) _
        ((K'.inter_le_inter_face _ (Fin.castSucc j)).trans
          (le_of_eq (congrArg K'.inter (face_snocIdx_castSucc K K' e j₀ hlt s' j)))),
      (𝓕).res_res]
    show _ • (𝓕).res _ ((𝓕).res _ (x (snocIdx K K' e j₀ hlt (m + 1) (K.face s' j)))) = _
    rw [(𝓕).res_res]
    rfl

  haveI := subsingleton_HSucc_restrictOpen π (𝓕) K (U₀ K' j₀) (K'.isAffineOpen j₀) hq m
  obtain ⟨yt, hyt⟩ := exists_d_eq_of_subsingleton_HSucc (G π M K' j₀) (KU π K K' j₀) m xt hxt

  let y : (𝓕).cochain K' (m + 1) := fun t =>
    if h : ∃ s, t = snocIdx K K' e j₀ hlt m s then
      (𝓕).res (le_of_eq ((congrArg K'.inter h.choose_spec).trans (eqA π K K' e hU j₀ hlt h.choose).symm))
        (yt h.choose)
    else 0
  have hyE : ∀ s : K.Idx (m + 1), y (idxE K K' e (m + 1) s) = 0 := fun s =>
    dif_neg fun ⟨s', hs'⟩ => idxE_ne_snocIdx K K' e j₀ hlt s s' hs'
  have hyS : ∀ (s : K.Idx m) (A : V.Opens) (h : A ≤ K'.inter (snocIdx K K' e j₀ hlt m s))
      (h' : A ≤ (U₀ K' j₀).ι ''ᵁ ((KU π K K' j₀).inter s)),
      (𝓕).res h (y (snocIdx K K' e j₀ hlt m s)) = (𝓕).res h' (yt s) := by
    intro s A h h'
    have hex : ∃ s', snocIdx K K' e j₀ hlt m s = snocIdx K K' e j₀ hlt m s' := ⟨s, rfl⟩
    have hs : hex.choose = s := (snocIdx_injective K K' e j₀ hlt m hex.choose_spec).symm
    have hy : y (snocIdx K K' e j₀ hlt m s) =
        (𝓕).res (le_of_eq ((congrArg K'.inter hex.choose_spec).trans (eqA π K K' e hU j₀ hlt hex.choose).symm))
          (yt hex.choose) := dif_pos hex
    rw [hy, (𝓕).res_res]
    exact res_apply_congr_index π M (fun s => (U₀ K' j₀).ι ''ᵁ ((KU π K K' j₀).inter s)) yt hs _ _
  refine ⟨y, funext fun s => ?_, funext fun t => ?_⟩
  · rw [fMap_apply, hyE, map_zero]; rfl
  · rcases idx_cases K K' e j₀ hj₀ hlt t with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · rw [hE, OModulePresheaf.d_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [show y (K'.face (idxE K K' e (m + 2) s) j) = 0 from hyE (K.face s j), map_zero, smul_zero]
    ·
      have hx : x (snocIdx K K' e j₀ hlt (m + 1) s) = (𝓕).res (le_of_eq (eqA π K K' e hU j₀ hlt s).symm) (xt s) := by
        show _ = (𝓕).res _ ((𝓕).res _ _)
        rw [(𝓕).res_res, (𝓕).res_refl_apply]
      rw [hx, ← hyt, OModulePresheaf.d_apply, OModulePresheaf.d_apply]
      refine Eq.trans ?_ (map_sum ((𝓕).res (le_of_eq (eqA π K K' e hU j₀ hlt s).symm)) _ _).symm
      rw [Fin.sum_univ_castSucc,
        show y (K'.face (snocIdx K K' e j₀ hlt (m + 1) s) (Fin.last _)) = 0 by
          rw [face_snocIdx_last]; exact hyE s,
        map_zero, smul_zero, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fin.val_castSucc,
        cochain_congr π M y (face_snocIdx_castSucc K K' e j₀ hlt s j) _
          ((K'.inter_le_inter_face _ (Fin.castSucc j)).trans
            (le_of_eq (congrArg K'.inter (face_snocIdx_castSucc K K' e j₀ hlt s j)))),
        hyS (K.face s j) _ _ (((K'.inter_le_inter_face _ (Fin.castSucc j)).trans
            (le_of_eq (congrArg K'.inter (face_snocIdx_castSucc K K' e j₀ hlt s j)))).trans
          (le_of_eq (eqA π K K' e hU j₀ hlt (K.face s j)).symm))]
      exact (res_zsmul_res π M _ _ ((-1 : ℤ) ^ (j : ℕ)) (yt (K.face s j))).symm

end Higher

include hj₀ hlt hU hq in
theorem main :
    Nonempty ((𝓕).H0 K' ≃ₗ[R] (𝓕).H0 K) ∧ ∀ i : ℕ, Nonempty ((𝓕).HSucc K' i ≃ₗ[R] (𝓕).HSucc K i) := by
  have key := LinearMap.exists_ker_linearEquiv_and_quotient_linearEquiv_of_surjective_of_forall_exact
    (R := R) (C := fun n => (𝓕).cochain K' n) (D := fun n => (𝓕).cochain K n)
    (fun n => (𝓕).d K' n) (fun n => (𝓕).d K n) (fun n => fMap π M K K' e hU n)
    (fun n x => (d_fMap π M K K' e hU n x).symm)
    (fun n x => by
      have := LinearMap.congr_fun ((𝓕).d_comp_d K' n) x
      exact this)
    (fun n => fMap_surjective π M K K' e hU n)
    (fun x hfx hdx => eq_zero_of_refineMap_eq_zero_of_cocycle π M K K' e hU j₀ hj₀ hlt x hfx hdx)
    (fun n => by
      cases n with
      | zero => exact fun x hfx hdx => exists_primitive_mem_ker_fMap_degree_zero π M K K' e hU j₀ hj₀ hlt x hfx hdx
      | succ m => exact fun x hfx hdx => exists_primitive_mem_ker_fMap_degree_succ π M hq K K' e hU j₀ hj₀ hlt m x hfx hdx)
  obtain ⟨⟨e0, -⟩, hS⟩ := key
  exact ⟨⟨e0⟩, fun i => by obtain ⟨eS, -⟩ := hS i; exact ⟨eS⟩⟩

end Main

end CechAdjoinChart

theorem solution
    {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R)) [IsSeparated π]
    (M : V.Modules) (hq : (OModulePresheaf.ofModules π M).IsQuasicoherent)
    (K K' : V.OrderedAffineCover) (e : K.ι ↪o K'.ι) (hU : ∀ i, K'.U (e i) = K.U i)
    (j₀ : K'.ι) (hj₀ : ∀ j : K'.ι, j = j₀ ∨ j ∈ Set.range e) (hlt : ∀ i, e i < j₀) :
    Nonempty ((OModulePresheaf.ofModules π M).H0 K' ≃ₗ[R] (OModulePresheaf.ofModules π M).H0 K) ∧
      ∀ i : ℕ, Nonempty ((OModulePresheaf.ofModules π M).HSucc K' i ≃ₗ[R]
        (OModulePresheaf.ofModules π M).HSucc K i) :=
  CechAdjoinChart.main π M hq K K' e hU j₀ hj₀ hlt

end
end S_AlgebraicGeometry_OModulePresheaf_nonempty_cechEquiv_ofModules_of_orderEmbedding_of_forall_lt
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx
attribute [-simp] AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.OModulePresheaf.nonempty_cechEquiv_ofModules_of_orderEmbedding_of_forall_lt
    {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R)) [IsSeparated π]
    (M : V.Modules) (hq : (OModulePresheaf.ofModules π M).IsQuasicoherent)
    (K K' : V.OrderedAffineCover) (e : K.ι ↪o K'.ι) (hU : ∀ i, K'.U (e i) = K.U i)
    (j₀ : K'.ι) (hj₀ : ∀ j : K'.ι, j = j₀ ∨ j ∈ Set.range e) (hlt : ∀ i, e i < j₀) :
    Nonempty ((OModulePresheaf.ofModules π M).H0 K' ≃ₗ[R] (OModulePresheaf.ofModules π M).H0 K) ∧
      ∀ i : ℕ, Nonempty ((OModulePresheaf.ofModules π M).HSucc K' i ≃ₗ[R]
        (OModulePresheaf.ofModules π M).HSucc K i) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_nonempty_cechEquiv_ofModules_of_orderEmbedding_of_forall_lt.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_nonempty_cechEquiv_of_orderIso

set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace CechReindexing

variable {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)} (F : OModulePresheaf π)
  (K K' : V.OrderedAffineCover) (e : K.ι ≃o K'.ι)

def idx (i : ℕ) : K.Idx i ≃ K'.Idx i where
  toFun s := ⟨e ∘ s.1, e.strictMono.comp s.2⟩
  invFun s' := ⟨e.symm ∘ s'.1, e.symm.strictMono.comp s'.2⟩
  left_inv s := Subtype.ext (funext fun j => e.symm_apply_apply (s.1 j))
  right_inv s' := Subtype.ext (funext fun j => e.apply_symm_apply (s'.1 j))

theorem idx_face {i : ℕ} (s : K.Idx (i + 1)) (j : Fin (i + 2)) :
    idx K K' e i (K.face s j) = K'.face (idx K K' e (i + 1) s) j := rfl

variable (hU : ∀ i, K'.U (e i) = K.U i)

include hU in
theorem inter_idx {i : ℕ} (s : K.Idx i) : K'.inter (idx K K' e i s) = K.inter s := by
  show (⨅ j, K'.U ((e ∘ s.1) j)) = ⨅ j, K.U (s.1 j)
  exact iInf_congr fun j => by rw [Function.comp_apply, hU]

include hU in
theorem inter_symm {i : ℕ} (s' : K'.Idx i) : K'.inter s' = K.inter ((idx K K' e i).symm s') := by
  conv_lhs => rw [← (idx K K' e i).apply_symm_apply s']
  exact inter_idx K K' e hU _

def phi (i : ℕ) : F.cochain K i →ₗ[R] F.cochain K' i :=
  LinearMap.pi fun s' => (F.res (le_of_eq (inter_symm K K' e hU s'))).comp (LinearMap.proj ((idx K K' e i).symm s'))

theorem phi_apply (i : ℕ) (c : F.cochain K i) (s' : K'.Idx i) :
    phi F K K' e hU i c s' = F.res (le_of_eq (inter_symm K K' e hU s')) (c ((idx K K' e i).symm s')) := rfl

theorem res_eq_of_eq {U W : V.Opens} (h : U ≤ W) (h' : W ≤ U) (x : F.obj U) : F.res h (F.res h' x) = x := by
  rw [F.res_res, F.res_refl_apply]

theorem phi_apply_idx (i : ℕ) (c : F.cochain K i) (s : K.Idx i) (h : K'.inter (idx K K' e i s) ≤ K.inter s) :
    phi F K K' e hU i c (idx K K' e i s) = F.res h (c s) := by
  rw [phi_apply]
  have hs : (idx K K' e i).symm (idx K K' e i s) = s := Equiv.symm_apply_apply _ _
  generalize_proofs h1
  revert h1
  rw [hs]
  intro h1
  rfl

theorem phi_surjective (i : ℕ) : Function.Surjective (phi F K K' e hU i) := by
  intro c'
  refine ⟨fun s => F.res (le_of_eq (inter_idx K K' e hU s).symm) (c' (idx K K' e i s)), funext fun s' => ?_⟩
  obtain ⟨s, rfl⟩ := (idx K K' e i).surjective s'
  rw [phi_apply_idx F K K' e hU i _ s (le_of_eq (inter_idx K K' e hU s)), res_eq_of_eq]

theorem phi_injective (i : ℕ) : Function.Injective (phi F K K' e hU i) := by
  intro c₁ c₂ h
  funext s
  have := congrFun h (idx K K' e i s)
  rw [phi_apply_idx F K K' e hU i _ s (le_of_eq (inter_idx K K' e hU s)),
    phi_apply_idx F K K' e hU i _ s (le_of_eq (inter_idx K K' e hU s))] at this
  have := congrArg (F.res (le_of_eq (inter_idx K K' e hU s).symm)) this
  rwa [res_eq_of_eq, res_eq_of_eq] at this

theorem phi_apply_face (i : ℕ) (c : F.cochain K i) (s : K.Idx (i + 1)) (j : Fin (i + 2))
    (h : K'.inter (K'.face (idx K K' e (i + 1) s) j) ≤ K.inter (K.face s j)) :
    phi F K K' e hU i c (K'.face (idx K K' e (i + 1) s) j) = F.res h (c (K.face s j)) :=
  phi_apply_idx F K K' e hU i c (K.face s j) h

theorem d_phi (i : ℕ) (c : F.cochain K i) :
    F.d K' i (phi F K K' e hU i c) = phi F K K' e hU (i + 1) (F.d K i c) := by
  funext s'
  obtain ⟨s, rfl⟩ := (idx K K' e (i + 1)).surjective s'
  rw [phi_apply_idx F K K' e hU (i + 1) _ s (le_of_eq (inter_idx K K' e hU s)), OModulePresheaf.d_apply,
    OModulePresheaf.d_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.map_smul_of_tower,
    phi_apply_face F K K' e hU i c s j (le_of_eq (inter_idx K K' e hU (K.face s j))), F.res_res, F.res_res]

include hU in

theorem main : Nonempty (F.H0 K ≃ₗ[R] F.H0 K') ∧ ∀ i : ℕ, Nonempty (F.HSucc K i ≃ₗ[R] F.HSucc K' i) := by
  have key := LinearMap.exists_ker_linearEquiv_and_quotient_linearEquiv_of_surjective_of_forall_exact
    (R := R) (C := fun n => F.cochain K n) (D := fun n => F.cochain K' n)
    (fun n => F.d K n) (fun n => F.d K' n) (fun n => phi F K K' e hU n)
    (fun n x => (d_phi F K K' e hU n x).symm)
    (fun n x => by
      have := LinearMap.congr_fun (F.d_comp_d K n) x
      exact this)
    (fun n => phi_surjective F K K' e hU n)
    (fun x hx _ => phi_injective F K K' e hU 0 (by rw [hx, map_zero]))
    (fun n x hx _ => ⟨0, map_zero _, by rw [map_zero]; exact (phi_injective F K K' e hU (n + 1) (by rw [hx, map_zero])).symm⟩)
  obtain ⟨⟨e0, -⟩, hS⟩ := key
  exact ⟨⟨e0⟩, fun i => by obtain ⟨eS, -⟩ := hS i; exact ⟨eS⟩⟩

end CechReindexing

theorem solution
    {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)} (F : OModulePresheaf π)
    (K K' : V.OrderedAffineCover) (e : K.ι ≃o K'.ι) (hU : ∀ i, K'.U (e i) = K.U i) :
    Nonempty (F.H0 K ≃ₗ[R] F.H0 K') ∧ ∀ i : ℕ, Nonempty (F.HSucc K i ≃ₗ[R] F.HSucc K' i) :=
  CechReindexing.main F K K' e hU

end
end S_AlgebraicGeometry_OModulePresheaf_nonempty_cechEquiv_of_orderIso
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.OModulePresheaf.nonempty_cechEquiv_of_orderIso
    {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)} (F : OModulePresheaf π)
    (K K' : V.OrderedAffineCover) (e : K.ι ≃o K'.ι) (hU : ∀ i, K'.U (e i) = K.U i) :
    Nonempty (F.H0 K ≃ₗ[R] F.H0 K') ∧ ∀ i : ℕ, Nonempty (F.HSucc K i ≃ₗ[R] F.HSucc K' i) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_nonempty_cechEquiv_of_orderIso.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_nonempty_cechEquiv_of_orderIso_orderDual

set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry OrderDual

namespace CechOrderReversal

variable {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)} (F : OModulePresheaf π)
  (K K' : V.OrderedAffineCover) (e : K.ι ≃o (K'.ι)ᵒᵈ)

def idx (i : ℕ) : K.Idx i ≃ K'.Idx i where
  toFun s := ⟨fun k => ofDual (e (s.1 (Fin.rev k))), fun k k' h =>
    ofDual_lt_ofDual.mpr (e.strictMono (s.2 (Fin.rev_lt_rev.mpr h)))⟩
  invFun s' := ⟨fun k => e.symm (toDual (s'.1 (Fin.rev k))), fun k k' h =>
    e.symm.strictMono (toDual_lt_toDual.mpr (s'.2 (Fin.rev_lt_rev.mpr h)))⟩
  left_inv s := Subtype.ext (funext fun j => by simp [Fin.rev_rev])
  right_inv s' := Subtype.ext (funext fun j => by simp [Fin.rev_rev])

theorem idx_apply {i : ℕ} (s : K.Idx i) (k : Fin (i + 1)) : (idx K K' e i s).1 k = ofDual (e (s.1 (Fin.rev k))) :=
  rfl

theorem idx_face {i : ℕ} (s : K.Idx (i + 1)) (j : Fin (i + 2)) :
    idx K K' e i (K.face s j) = K'.face (idx K K' e (i + 1) s) (Fin.rev j) := by
  apply Subtype.ext
  funext k
  show ofDual (e ((s.1 ∘ Fin.succAbove j) (Fin.rev k))) = ofDual (e (s.1 (Fin.rev (Fin.succAbove (Fin.rev j) k))))
  rw [Function.comp_apply, Fin.rev_succAbove, Fin.rev_rev]

variable (hU : ∀ i, K'.U (ofDual (e i)) = K.U i)

include hU in
theorem inter_idx {i : ℕ} (s : K.Idx i) : K'.inter (idx K K' e i s) = K.inter s := by
  show (⨅ k, K'.U (ofDual (e (s.1 (Fin.rev k))))) = ⨅ k, K.U (s.1 k)
  simp_rw [hU]
  exact Fin.rev_surjective.iInf_comp (fun k => K.U (s.1 k))

include hU in
theorem inter_symm {i : ℕ} (s' : K'.Idx i) : K'.inter s' = K.inter ((idx K K' e i).symm s') := by
  conv_lhs => rw [← (idx K K' e i).apply_symm_apply s']
  exact inter_idx K K' e hU _

def sgn : ℕ → ℤ
  | 0 => 1
  | n + 1 => (-1) ^ (n + 1) * sgn n

theorem sgn_succ (n : ℕ) : sgn (n + 1) = (-1) ^ (n + 1) * sgn n := rfl

theorem sgn_mul_self (n : ℕ) : sgn n * sgn n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sgn_succ, mul_mul_mul_comm, ih, mul_one, ← mul_pow, neg_mul_neg, one_mul, one_pow]

def phi (i : ℕ) : F.cochain K i →ₗ[R] F.cochain K' i :=
  (sgn i : ℤ) • LinearMap.pi fun s' =>
    (F.res (le_of_eq (inter_symm K K' e hU s'))).comp (LinearMap.proj ((idx K K' e i).symm s'))

theorem phi_apply (i : ℕ) (c : F.cochain K i) (s' : K'.Idx i) :
    phi F K K' e hU i c s' =
      (sgn i : ℤ) • F.res (le_of_eq (inter_symm K K' e hU s')) (c ((idx K K' e i).symm s')) := rfl

theorem res_eq_of_eq {U W : V.Opens} (h : U ≤ W) (h' : W ≤ U) (x : F.obj U) : F.res h (F.res h' x) = x := by
  rw [F.res_res, F.res_refl_apply]

theorem phi_apply_idx (i : ℕ) (c : F.cochain K i) (s : K.Idx i) (h : K'.inter (idx K K' e i s) ≤ K.inter s) :
    phi F K K' e hU i c (idx K K' e i s) = (sgn i : ℤ) • F.res h (c s) := by
  rw [phi_apply]
  have hs : (idx K K' e i).symm (idx K K' e i s) = s := Equiv.symm_apply_apply _ _
  generalize_proofs h1
  revert h1
  rw [hs]
  intro h1
  rfl

theorem phi_apply_face (i : ℕ) (c : F.cochain K i) (s : K.Idx (i + 1)) (j : Fin (i + 2))
    (h : K'.inter (K'.face (idx K K' e (i + 1) s) (Fin.rev j)) ≤ K.inter (K.face s j)) :
    phi F K K' e hU i c (K'.face (idx K K' e (i + 1) s) (Fin.rev j)) = (sgn i : ℤ) • F.res h (c (K.face s j)) := by
  have key : ∀ (t : K'.Idx i) (ht : t = idx K K' e i (K.face s j)) (h' : K'.inter t ≤ K.inter (K.face s j)),
      phi F K K' e hU i c t = (sgn i : ℤ) • F.res h' (c (K.face s j)) := by
    intro t ht h'
    subst ht
    exact phi_apply_idx F K K' e hU i c (K.face s j) h'
  exact key _ (idx_face K K' e s j).symm h

include hU in
theorem inter_face_le (i : ℕ) (s : K.Idx (i + 1)) (j : Fin (i + 2)) :
    K'.inter (K'.face (idx K K' e (i + 1) s) (Fin.rev j)) ≤ K.inter (K.face s j) := by
  rw [← idx_face]; exact le_of_eq (inter_idx K K' e hU (K.face s j))

theorem phi_surjective (i : ℕ) : Function.Surjective (phi F K K' e hU i) := by
  intro c'
  refine ⟨fun s => (sgn i : ℤ) • F.res (le_of_eq (inter_idx K K' e hU s).symm) (c' (idx K K' e i s)),
    funext fun s' => ?_⟩
  obtain ⟨s, rfl⟩ := (idx K K' e i).surjective s'
  rw [phi_apply_idx F K K' e hU i _ s (le_of_eq (inter_idx K K' e hU s)), LinearMap.map_smul_of_tower,
    res_eq_of_eq, smul_smul, sgn_mul_self, one_smul]

theorem phi_injective (i : ℕ) : Function.Injective (phi F K K' e hU i) := by
  intro c₁ c₂ h
  funext s
  have := congrFun h (idx K K' e i s)
  rw [phi_apply_idx F K K' e hU i _ s (le_of_eq (inter_idx K K' e hU s)),
    phi_apply_idx F K K' e hU i _ s (le_of_eq (inter_idx K K' e hU s))] at this
  have := congrArg (fun x => (sgn i : ℤ) • F.res (le_of_eq (inter_idx K K' e hU s).symm) x) this
  simp only [LinearMap.map_smul_of_tower, res_eq_of_eq, smul_smul, sgn_mul_self, one_smul] at this
  exact this

theorem neg_one_pow_rev {i : ℕ} (j : Fin (i + 2)) :
    ((-1 : ℤ) ^ ((Fin.rev j : Fin (i + 2)) : ℕ)) * sgn i = sgn (i + 1) * (-1) ^ (j : ℕ) := by
  rw [sgn_succ, Fin.val_rev]
  have hj : (j : ℕ) ≤ i + 1 := Nat.lt_succ_iff.mp j.2
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hj
  have h2 : i + 2 = m + ((j : ℕ) + 1) := by
    calc i + 2 = (i + 1) + 1 := rfl
      _ = ((j : ℕ) + m) + 1 := congrArg (· + 1) hm
      _ = m + ((j : ℕ) + 1) := by ring
  rw [Nat.sub_eq_of_eq_add h2, hm, pow_add]
  ring_nf
  rw [show (j : ℕ) * 2 = 2 * (j : ℕ) by ring, pow_mul, neg_one_sq, one_pow, mul_one]

theorem d_phi (i : ℕ) (c : F.cochain K i) :
    F.d K' i (phi F K K' e hU i c) = phi F K K' e hU (i + 1) (F.d K i c) := by
  funext s'
  obtain ⟨s, rfl⟩ := (idx K K' e (i + 1)).surjective s'
  rw [phi_apply_idx F K K' e hU (i + 1) _ s (le_of_eq (inter_idx K K' e hU s)), OModulePresheaf.d_apply,
    OModulePresheaf.d_apply, map_sum, Finset.smul_sum]

  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.revPerm_apply, LinearMap.map_smul_of_tower,
    phi_apply_face F K K' e hU i c s j (inter_face_le K K' e hU i s j),
    LinearMap.map_smul_of_tower, F.res_res, F.res_res, smul_smul, smul_smul, neg_one_pow_rev]

include hU in

theorem main : Nonempty (F.H0 K ≃ₗ[R] F.H0 K') ∧ ∀ i : ℕ, Nonempty (F.HSucc K i ≃ₗ[R] F.HSucc K' i) := by
  have key := LinearMap.exists_ker_linearEquiv_and_quotient_linearEquiv_of_surjective_of_forall_exact
    (R := R) (C := fun n => F.cochain K n) (D := fun n => F.cochain K' n)
    (fun n => F.d K n) (fun n => F.d K' n) (fun n => phi F K K' e hU n)
    (fun n x => (d_phi F K K' e hU n x).symm)
    (fun n x => by
      have := LinearMap.congr_fun (F.d_comp_d K n) x
      exact this)
    (fun n => phi_surjective F K K' e hU n)
    (fun x hx _ => phi_injective F K K' e hU 0 (by rw [hx, map_zero]))
    (fun n x hx _ => ⟨0, map_zero _, by rw [map_zero]; exact (phi_injective F K K' e hU (n + 1) (by rw [hx, map_zero])).symm⟩)
  obtain ⟨⟨e0, -⟩, hS⟩ := key
  exact ⟨⟨e0⟩, fun i => by obtain ⟨eS, -⟩ := hS i; exact ⟨eS⟩⟩

end CechOrderReversal

theorem solution
    {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)} (F : OModulePresheaf π)
    (K K' : V.OrderedAffineCover) (e : K.ι ≃o (K'.ι)ᵒᵈ) (hU : ∀ i, K'.U (OrderDual.ofDual (e i)) = K.U i) :
    Nonempty (F.H0 K ≃ₗ[R] F.H0 K') ∧ ∀ i : ℕ, Nonempty (F.HSucc K i ≃ₗ[R] F.HSucc K' i) :=
  CechOrderReversal.main F K K' e hU

end
end S_AlgebraicGeometry_OModulePresheaf_nonempty_cechEquiv_of_orderIso_orderDual
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.OModulePresheaf.nonempty_cechEquiv_of_orderIso_orderDual
    {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)} (F : OModulePresheaf π)
    (K K' : V.OrderedAffineCover) (e : K.ι ≃o (K'.ι)ᵒᵈ) (hU : ∀ i, K'.U (OrderDual.ofDual (e i)) = K.U i) :
    Nonempty (F.H0 K ≃ₗ[R] F.H0 K') ∧ ∀ i : ℕ, Nonempty (F.HSucc K i ≃ₗ[R] F.HSucc K' i) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_nonempty_cechEquiv_of_orderIso_orderDual.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_nonempty_cechEquiv_ofModules_of_isQuasicoherent_of_isSeparated
attribute [-instance] AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx
attribute [-simp] AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U

set_option autoImplicit false

noncomputable section

open scoped Classical

universe u

open CategoryTheory AlgebraicGeometry OrderDual

namespace CechCoverIndependence

variable {R : Type u} [CommRing R] {V : Scheme.{u}}

namespace Cover

variable (W : V.OrderedAffineCover)

def sub (p : W.ι → Prop) (hcov : ⨆ j : {j // p j}, W.U j.1 = ⊤) : V.OrderedAffineCover where
  ι := {j // p j}
  U j := W.U j.1
  isAffineOpen j := W.isAffineOpen j.1
  iSup_eq_top := hcov

theorem sub_U (p : W.ι → Prop) (hcov : ⨆ j : {j // p j}, W.U j.1 = ⊤) (j : {j // p j}) :
    (sub W p hcov).U j = W.U j.1 := rfl

def dual : V.OrderedAffineCover where
  ι := (W.ι)ᵒᵈ
  U j := W.U (ofDual j)
  isAffineOpen j := W.isAffineOpen (ofDual j)
  iSup_eq_top := by
    rw [← W.iSup_eq_top]
    exact le_antisymm (iSup_le fun j => le_iSup W.U (ofDual j)) (iSup_le fun i => le_iSup (fun j => W.U (ofDual j)) (toDual i))

theorem dual_U (j : (W.ι)ᵒᵈ) : (dual W).U j = W.U (ofDual j) := rfl

end Cover

def sumCover (K K' : V.OrderedAffineCover) : V.OrderedAffineCover where
  ι := K.ι ⊕ₗ K'.ι
  U j := Sum.elim K.U K'.U (ofLex j)
  isAffineOpen j := by
    rcases h : ofLex j with i | i'
    · exact K.isAffineOpen i
    · exact K'.isAffineOpen i'
  iSup_eq_top := by
    apply le_antisymm le_top
    rw [← K.iSup_eq_top]
    exact iSup_le fun i => le_iSup (fun j : K.ι ⊕ₗ K'.ι => Sum.elim K.U K'.U (ofLex j)) (toLex (Sum.inl i))

theorem sumCover_U_inl (K K' : V.OrderedAffineCover) (i : K.ι) :
    (sumCover K K').U (toLex (Sum.inl i)) = K.U i := rfl

theorem sumCover_U_inr (K K' : V.OrderedAffineCover) (i' : K'.ι) :
    (sumCover K K').U (toLex (Sum.inr i')) = K'.U i' := rfl

section Induction

variable (π : V ⟶ Spec (.of R)) [IsSeparated π] (M : V.Modules)
  (hq : (OModulePresheaf.ofModules π M).IsQuasicoherent)

def Same (K W : V.OrderedAffineCover) : Prop :=
  Nonempty ((OModulePresheaf.ofModules π M).H0 K ≃ₗ[R] (OModulePresheaf.ofModules π M).H0 W) ∧
    ∀ i : ℕ, Nonempty ((OModulePresheaf.ofModules π M).HSucc K i ≃ₗ[R] (OModulePresheaf.ofModules π M).HSucc W i)

omit [IsSeparated π] in
theorem Same.symm {K W : V.OrderedAffineCover} (h : Same π M K W) : Same π M W K :=
  ⟨⟨h.1.some.symm⟩, fun i => ⟨(h.2 i).some.symm⟩⟩

omit [IsSeparated π] in
theorem Same.trans {K W W' : V.OrderedAffineCover} (h : Same π M K W) (h' : Same π M W W') : Same π M K W' :=
  ⟨⟨h.1.some.trans h'.1.some⟩, fun i => ⟨(h.2 i).some.trans (h'.2 i).some⟩⟩

variable {π M}
variable (K W : V.OrderedAffineCover) (e : K.ι ↪o W.ι) (hU : ∀ i, W.U (e i) = K.U i)

def pT (T : Finset W.ι) (j : W.ι) : Prop := j ∈ Set.range e ∨ j ∈ T

include hU in
theorem cov_pT (T : Finset W.ι) : ⨆ j : {j // pT K W e T j}, W.U j.1 = ⊤ := by
  apply le_antisymm le_top
  rw [← K.iSup_eq_top]
  exact iSup_le fun i => by
    rw [← hU i]
    exact le_iSup (fun j : {j // pT K W e T j} => W.U j.1) ⟨e i, Or.inl ⟨i, rfl⟩⟩

def WT (T : Finset W.ι) : V.OrderedAffineCover := Cover.sub W (pT K W e T) (cov_pT K W e hU T)

omit [IsSeparated π] in

theorem same_WT_empty : Same π M K (WT K W e hU ∅) := by

  let f : K.ι → (WT K W e hU ∅).ι := fun i => ⟨e i, Or.inl ⟨i, rfl⟩⟩
  have hf : StrictMono f := fun a b h => e.strictMono h
  have hsurj : Function.Surjective f := by
    rintro ⟨j, hj⟩
    rcases hj with ⟨i, rfl⟩ | h
    · exact ⟨i, rfl⟩
    · exact absurd h (Finset.notMem_empty j)
  let eo : K.ι ≃o (WT K W e hU ∅).ι := hf.orderIsoOfSurjective f hsurj
  exact OModulePresheaf.nonempty_cechEquiv_of_orderIso (OModulePresheaf.ofModules π M) K (WT K W e hU ∅) eo
    (fun i => hU i)

include hq in

theorem same_WT_insert (T : Finset W.ι) (a : W.ι) (hmax : ∀ x ∈ T, x < a) (htop : ∀ i, e i < a) :
    Same π M (WT K W e hU (insert a T)) (WT K W e hU T) := by

  let incl : (WT K W e hU T).ι → (WT K W e hU (insert a T)).ι := fun j => ⟨j.1, j.2.imp id (Finset.mem_insert_of_mem)⟩
  let ε : (WT K W e hU T).ι ↪o (WT K W e hU (insert a T)).ι :=
    OrderEmbedding.ofMapLEIff incl (fun _ _ => Iff.rfl)
  refine OModulePresheaf.nonempty_cechEquiv_ofModules_of_orderEmbedding_of_forall_lt π M hq
    (WT K W e hU T) (WT K W e hU (insert a T)) ε (fun _ => rfl) ⟨a, Or.inr (Finset.mem_insert_self a T)⟩ ?_ ?_
  · rintro ⟨j, hj⟩
    by_cases hja : j = a
    · left; exact Subtype.ext hja
    · right
      have hj' : pT K W e T j := hj.imp id (fun h => (Finset.mem_insert.mp h).resolve_left hja)
      exact ⟨⟨j, hj'⟩, rfl⟩
  · rintro ⟨j, hj⟩
    show j < a
    rcases hj with ⟨i, rfl⟩ | h
    · exact htop i
    · exact hmax j h

include hq hU in

theorem same_of_forall_lt (hext : ∀ j, j ∉ Set.range e → ∀ i, e i < j) : Same π M K W := by

  let X : Finset W.ι := Finset.univ.filter fun j => j ∉ Set.range e
  have key : ∀ T : Finset W.ι, T ⊆ X → Same π M K (WT K W e hU T) := by
    intro T
    induction T using Finset.induction_on_max with
    | empty => exact fun _ => same_WT_empty K W e hU
    | insert a s hmax ih =>
      intro hsub
      have ha : a ∉ Set.range e := (Finset.mem_filter.mp (hsub (Finset.mem_insert_self a s))).2
      have hs : s ⊆ X := (Finset.subset_insert a s).trans hsub
      exact (ih hs).trans π M ((same_WT_insert hq K W e hU s a hmax (hext a ha)).symm π M)

  have hall : ∀ j : W.ι, pT K W e X j := fun j => by
    by_cases h : j ∈ Set.range e
    · exact Or.inl h
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
  let g : (WT K W e hU X).ι → W.ι := Subtype.val
  have hg : StrictMono g := Subtype.strictMono_coe _
  have hgs : Function.Surjective g := fun j => ⟨⟨j, hall j⟩, rfl⟩
  let eo : (WT K W e hU X).ι ≃o W.ι := hg.orderIsoOfSurjective g hgs
  have hlast : Same π M (WT K W e hU X) W :=
    OModulePresheaf.nonempty_cechEquiv_of_orderIso (OModulePresheaf.ofModules π M) (WT K W e hU X) W eo
      (fun j => rfl)
  exact (key X subset_rfl).trans π M hlast

end Induction

section Main

variable (π : V ⟶ Spec (.of R)) [IsSeparated π] (M : V.Modules)
  (hq : (OModulePresheaf.ofModules π M).IsQuasicoherent) (K K' : V.OrderedAffineCover)

include hq in

theorem same_left : Same π M K (sumCover K K') := by
  refine same_of_forall_lt hq K (sumCover K K')
    (OrderEmbedding.ofStrictMono (toLex ∘ Sum.inl) Sum.Lex.inl_strictMono) (fun i => rfl) ?_
  intro j hj i

  obtain ⟨x, rfl⟩ := toLex.surjective j
  rcases x with a | b
  · exact absurd ⟨a, rfl⟩ hj
  · exact Sum.Lex.inl_lt_inr i b

include hq in

theorem same_right : Same π M K' (sumCover K K') := by

  have h1 : Same π M K' (Cover.dual K') :=
    OModulePresheaf.nonempty_cechEquiv_of_orderIso_orderDual (OModulePresheaf.ofModules π M) K' (Cover.dual K')
      (OrderIso.dualDual K'.ι) (fun i => rfl)
  have h2 : Same π M (sumCover K K') (Cover.dual (sumCover K K')) :=
    OModulePresheaf.nonempty_cechEquiv_of_orderIso_orderDual (OModulePresheaf.ofModules π M) (sumCover K K')
      (Cover.dual (sumCover K K')) (OrderIso.dualDual (sumCover K K').ι) (fun i => rfl)

  let f : (K'.ι)ᵒᵈ → (K.ι ⊕ₗ K'.ι)ᵒᵈ := fun j => toDual (toLex (Sum.inr (ofDual j)))
  have hf : StrictMono f := fun j₁ j₂ h =>
    toDual_lt_toDual.mpr (Sum.Lex.inr_strictMono (ofDual_lt_ofDual.mpr h))
  let e : (Cover.dual K').ι ↪o (Cover.dual (sumCover K K')).ι := OrderEmbedding.ofStrictMono f hf
  have h3 : Same π M (Cover.dual K') (Cover.dual (sumCover K K')) := by
    refine same_of_forall_lt hq (Cover.dual K') (Cover.dual (sumCover K K')) e (fun i => rfl) ?_
    intro j hj i
    obtain ⟨x, hx⟩ := toLex.surjective (ofDual j)
    have hj' : j = toDual (toLex x) := by rw [hx, toDual_ofDual]
    rcases x with a | b
    ·
      have h : f i < toDual (toLex (Sum.inl a)) :=
        toDual_lt_toDual.mpr (Sum.Lex.inl_lt_inr (α := K.ι) (β := K'.ι) a (ofDual i))
      rw [hj']
      exact h
    · exact absurd ⟨toDual b, by rw [hj']; rfl⟩ hj
  exact (h1.trans π M h3).trans π M (h2.symm π M)

include hq in
theorem main :
    Nonempty ((OModulePresheaf.ofModules π M).H0 K ≃ₗ[R] (OModulePresheaf.ofModules π M).H0 K') ∧
      ∀ i : ℕ, Nonempty ((OModulePresheaf.ofModules π M).HSucc K i ≃ₗ[R]
        (OModulePresheaf.ofModules π M).HSucc K' i) :=
  (same_left π M hq K K').trans π M ((same_right π M hq K K').symm π M)

end Main

end CechCoverIndependence

theorem solution
    {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R)) [IsSeparated π]
    (M : V.Modules) (hq : (OModulePresheaf.ofModules π M).IsQuasicoherent)
    (K K' : V.OrderedAffineCover) :
    Nonempty ((OModulePresheaf.ofModules π M).H0 K ≃ₗ[R] (OModulePresheaf.ofModules π M).H0 K') ∧
      ∀ i : ℕ, Nonempty ((OModulePresheaf.ofModules π M).HSucc K i ≃ₗ[R]
        (OModulePresheaf.ofModules π M).HSucc K' i) :=
  CechCoverIndependence.main π M hq K K'

end
end S_AlgebraicGeometry_OModulePresheaf_nonempty_cechEquiv_ofModules_of_isQuasicoherent_of_isSeparated
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx
attribute [-simp] AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.OModulePresheaf.nonempty_cechEquiv_ofModules_of_isQuasicoherent_of_isSeparated
    {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R)) [IsSeparated π]
    (M : V.Modules) (hq : (OModulePresheaf.ofModules π M).IsQuasicoherent)
    (K K' : V.OrderedAffineCover) :
    Nonempty ((OModulePresheaf.ofModules π M).H0 K ≃ₗ[R] (OModulePresheaf.ofModules π M).H0 K') ∧
      ∀ i : ℕ, Nonempty ((OModulePresheaf.ofModules π M).HSucc K i ≃ₗ[R]
        (OModulePresheaf.ofModules π M).HSucc K' i) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_nonempty_cechEquiv_ofModules_of_isQuasicoherent_of_isSeparated.solution
end
