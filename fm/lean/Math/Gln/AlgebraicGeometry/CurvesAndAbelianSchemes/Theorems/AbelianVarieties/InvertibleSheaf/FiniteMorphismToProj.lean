import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheafOfModules.MonoidalLocalization
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.Functor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.TensorPower
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.SectionsTensorBasic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.ProjPresentation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.SectionZeroSchemeBasic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.Schemes.ProperIrreducibleBasicOpenMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ZeroScheme.FrameOffSupportMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ZeroScheme.CoefficientIdealMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RationalPoints.SectionThroughClosedPoint
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.TensorPowerMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ZeroScheme.VanishingIffSupportMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundles.CubeSectionSupportMonoidal
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Hom_exists_isClosed_irreducible_subset_fiber_of_not_quasiFiniteAt_monoidalV2

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry"

open scoped CategoryTheory.MonObj

attribute [local instance] MvPolynomial.gradedAlgebra

namespace NonIsolatedPointIrreducibleClosed

theorem exists_isClosed_isIrreducible_ne_singleton {T : Type*} [TopologicalSpace T] [TopologicalSpace.NoetherianSpace T]
    (p : T) (hp : ¬ IsOpen ({p} : Set T)) :
    ∃ W : Set T, IsClosed W ∧ IsIrreducible W ∧ p ∈ W ∧ W ≠ {p} := by
  by_contra h
  push Not at h
  apply hp
  set S : Set (Set T) := {C ∈ irreducibleComponents T | p ∉ C} with hS
  have hSfin : S.Finite := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.subset (Set.sep_subset _ _)
  have hC0 : IsClosed (⋃ C ∈ S, C) :=
    hSfin.isClosed_biUnion fun C hC => isClosed_of_mem_irreducibleComponents C hC.1
  have heq : ({p} : Set T) = (⋃ C ∈ S, C)ᶜ := by
    ext q
    simp only [Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion, exists_prop, not_exists, not_and]
    constructor
    · rintro rfl C hC
      exact hC.2
    · intro hq
      have hpD : p ∈ irreducibleComponent q := by
        by_contra hpD
        exact hq _ ⟨irreducibleComponent_mem_irreducibleComponents q, hpD⟩ mem_irreducibleComponent
      have hD := h _ isClosed_irreducibleComponent (isIrreducible_irreducibleComponent) hpD
      have : q ∈ irreducibleComponent q := mem_irreducibleComponent
      rw [hD] at this
      exact this
  rw [heq]
  exact hC0.isOpen_compl

end NonIsolatedPointIrreducibleClosed

open NonIsolatedPointIrreducibleClosed in

theorem solution
    {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f] (x : X) (hx : ¬ f.QuasiFiniteAt x) :
    ∃ Z : Set X, IsClosed Z ∧ IsIrreducible Z ∧ x ∈ Z ∧ Z ≠ {x} ∧
      Z ⊆ f.base ⁻¹' closure {f.base x} := by
  rw [Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber] at hx
  set y := f.base x with hy
  set F := f.fiber y with hF
  set x₀ : F := f.asFiber x with hx₀
  haveI : LocallyOfFiniteType (f.fiberToSpecResidueField y) :=
    MorphismProperty.pullback_snd (P := @LocallyOfFiniteType) _ _ inferInstance
  haveI : IsLocallyNoetherian F := LocallyOfFiniteType.isLocallyNoetherian (f.fiberToSpecResidueField y)

  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (X := F) (x := x₀) (U := ⊤) trivial
  haveI : IsAffine U := hU
  haveI : IsNoetherian (U : Scheme.{u}) := { }
  set u₀ : (U : Scheme.{u}) := ⟨x₀, hxU⟩ with hu₀
  have hu₀open : ¬ IsOpen ({u₀} : Set (U : Scheme.{u})) := by
    intro ho
    apply hx
    have := (U.isOpen.isOpenMap_subtype_val) _ ho
    have heq : Subtype.val '' ({u₀} : Set (U : Scheme.{u})) = ({x₀} : Set F) := by
      apply Set.Subset.antisymm
      · rintro _ ⟨w, hw, rfl⟩
        have hw' : w = u₀ := Set.eq_of_mem_singleton hw
        rw [hw']
        exact Set.mem_singleton _
      · intro z hz
        have hz' : z = x₀ := Set.eq_of_mem_singleton hz
        exact ⟨u₀, Set.mem_singleton _, by rw [hz']⟩
    exact heq ▸ this
  obtain ⟨W, hWc, hWi, hu₀W, hWne⟩ := exists_isClosed_isIrreducible_ne_singleton u₀ hu₀open

  set g : (U : Scheme.{u}) ⟶ X := U.ι ≫ f.fiberι y with hg
  have hginj : Function.Injective g.base := by
    intro a b hab
    have h1 : (f.fiberι y).base (U.ι.base a) = (f.fiberι y).base (U.ι.base b) := hab
    rw [← Scheme.Hom.fiberHomeo_apply, ← Scheme.Hom.fiberHomeo_apply] at h1
    have h2 := (f.fiberHomeo y).injective (Subtype.ext h1)
    exact U.ι.injective h2
  have hgx : g.base u₀ = x := by
    show (f.fiberι y).base (U.ι.base u₀) = x
    have : U.ι.base u₀ = x₀ := rfl
    rw [this]
    exact Scheme.Hom.fiberι_asFiber f x
  have hgf : ∀ a, f.base (g.base a) = y := by
    intro a
    have : g.base a ∈ Set.range (f.fiberι y).base := ⟨U.ι.base a, rfl⟩
    rw [Scheme.Hom.range_fiberι] at this
    exact this
  refine ⟨closure (g.base '' W), isClosed_closure, (hWi.image g.base g.continuous.continuousOn).closure,
    subset_closure ⟨u₀, hu₀W, hgx⟩, ?_, ?_⟩
  · intro hZ
    obtain ⟨w, hwW, hwne⟩ : ∃ w ∈ W, w ≠ u₀ := by
      by_contra hall
      push Not at hall
      apply hWne
      exact Set.Subset.antisymm (fun w hw => hall w hw) (Set.singleton_subset_iff.mpr hu₀W)
    have hmem : g.base w ∈ closure (g.base '' W) := subset_closure ⟨w, hwW, rfl⟩
    rw [hZ, Set.mem_singleton_iff, ← hgx] at hmem
    exact hwne (hginj hmem)
  · refine closure_minimal ?_ ((isClosed_closure).preimage f.continuous)
    rintro _ ⟨a, -, rfl⟩
    change f.base (g.base a) ∈ closure {f.base x}
    rw [hgf]
    exact subset_closure rfl
end S_AlgebraicGeometry_Scheme_Hom_exists_isClosed_irreducible_subset_fiber_of_not_quasiFiniteAt_monoidalV2
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry

open scoped CategoryTheory.MonObj

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.Scheme.Hom.exists_isClosed_irreducible_subset_fiber_of_not_quasiFiniteAt_monoidalV2
    {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f] (x : X) (hx : ¬ f.QuasiFiniteAt x) :
    ∃ Z : Set X, IsClosed Z ∧ IsIrreducible Z ∧ x ∈ Z ∧ Z ≠ {x} ∧
      Z ⊆ f.base ⁻¹' closure {f.base x} := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Hom_exists_isClosed_irreducible_subset_fiber_of_not_quasiFiniteAt_monoidalV2.solution
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry

open scoped CategoryTheory.MonObj

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.Scheme.subset_basicOpen_or_disjoint_of_isProper_of_isIrreducible_monoidalV2
    (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of k)) [IsProper t]
    (Z : Set X) (hZ : IsClosed Z) (hZ' : IsIrreducible Z) (U : X.Opens) (hZU : Z ⊆ U) (g : Γ(X, U)) :
    Z ⊆ X.basicOpen g ∨ Disjoint Z (X.basicOpen g) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_subset_basicOpen_or_disjoint_of_isProper_of_isIrreducible_monoidalV2.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_subset_support_zeroSchemeIdeal_or_disjoint_monoidalV2

namespace AlgebraicGeometry p2m_export "AlgebraicGeometry" "Scheme.basicOpen_res Scheme.Modules.Hom.app_smul Surjective IsProper Proj.opensRange_awayι Scheme.Hom Scheme.Modules.Hom.comp_app Scheme.Modules.Hom Spec Scheme Proj.awayι Scheme.Modules.Hom.id_app Proj Scheme.mem_zeroLocus_iff Proj.basicOpen Scheme.Modules Scheme.Opens Scheme.Hom.mem_opensRange Scheme.Opens.ι_image_top Scheme.IdealSheafData.mem_support_iff_of_mem Scheme.Modules.map_smul Scheme.IdealSheafData Scheme.Modules.IsInvertible ProjSpace.X_mem_one ProjSpace.affineOpenCover Scheme.Modules.zeroSchemeIdeal Scheme.Modules.IsInvertible.exists_restrict_iso Scheme.subset_basicOpen_or_disjoint_of_isProper_of_isIrreducible_monoidalV2 Scheme.Modules.IsInvertible.isFrameOn_app_of_disjoint_support_zeroSchemeIdeal_monoidalV2 Scheme.Modules.IsInvertible.coeffIdeal_le_and_ideal_zeroSchemeIdeal_eq_monoidalV2" namespace Scheme p2m_export "AlgebraicGeometry.Scheme" "basicOpen_res Modules.Hom.app_smul basicOpen_of_isUnit Hom.id_app Hom Γ Modules.Hom.comp_app Modules.Hom topIso Modules.Hom.id_app affineOpenCover mem_zeroLocus_iff Hom.comp_app basicOpen Modules Opens Hom.mem_opensRange Opens.ι_image_top IdealSheafData.mem_support_iff_of_mem Modules.map_smul basicOpen_le restrict IdealSheafData Modules.IsInvertible Modules.zeroSchemeIdeal Modules.IsInvertible.exists_restrict_iso subset_basicOpen_or_disjoint_of_isProper_of_isIrreducible_monoidalV2 Modules.IsInvertible.isFrameOn_app_of_disjoint_support_zeroSchemeIdeal_monoidalV2 Modules.IsInvertible.coeffIdeal_le_and_ideal_zeroSchemeIdeal_eq_monoidalV2" end AlgebraicGeometry.Scheme
p2m_open_scoped "AlgebraicGeometry AlgebraicGeometry.Scheme" in
alias AlgebraicGeometry.Scheme.subset_basicOpen_or_disjoint_of_isProper_of_isIrreducible := AlgebraicGeometry.Scheme.subset_basicOpen_or_disjoint_of_isProper_of_isIrreducible_monoidalV2
namespace AlgebraicGeometry p2m_export "AlgebraicGeometry" "Scheme.basicOpen_res Scheme.Modules.Hom.app_smul Surjective IsProper Proj.opensRange_awayι Scheme.Hom Scheme.Modules.Hom.comp_app Scheme.Modules.Hom Spec Scheme Proj.awayι Scheme.Modules.Hom.id_app Proj Scheme.mem_zeroLocus_iff Proj.basicOpen Scheme.Modules Scheme.Opens Scheme.Hom.mem_opensRange Scheme.Opens.ι_image_top Scheme.IdealSheafData.mem_support_iff_of_mem Scheme.Modules.map_smul Scheme.IdealSheafData Scheme.Modules.IsInvertible ProjSpace.X_mem_one ProjSpace.affineOpenCover Scheme.Modules.zeroSchemeIdeal Scheme.Modules.IsInvertible.exists_restrict_iso Scheme.subset_basicOpen_or_disjoint_of_isProper_of_isIrreducible_monoidalV2 Scheme.Modules.IsInvertible.isFrameOn_app_of_disjoint_support_zeroSchemeIdeal_monoidalV2 Scheme.Modules.IsInvertible.coeffIdeal_le_and_ideal_zeroSchemeIdeal_eq_monoidalV2" namespace Scheme p2m_export "AlgebraicGeometry.Scheme" "basicOpen_res Modules.Hom.app_smul basicOpen_of_isUnit Hom.id_app Hom Γ Modules.Hom.comp_app Modules.Hom topIso Modules.Hom.id_app affineOpenCover mem_zeroLocus_iff Hom.comp_app basicOpen Modules Opens Hom.mem_opensRange Opens.ι_image_top IdealSheafData.mem_support_iff_of_mem Modules.map_smul basicOpen_le restrict IdealSheafData Modules.IsInvertible Modules.zeroSchemeIdeal Modules.IsInvertible.exists_restrict_iso subset_basicOpen_or_disjoint_of_isProper_of_isIrreducible_monoidalV2 Modules.IsInvertible.isFrameOn_app_of_disjoint_support_zeroSchemeIdeal_monoidalV2 Modules.IsInvertible.coeffIdeal_le_and_ideal_zeroSchemeIdeal_eq_monoidalV2" namespace Modules p2m_export "AlgebraicGeometry.Scheme.Modules" "Hom.app_smul presheaf Hom.comp_app Hom Hom.id_app restrict map_smul IsInvertible IsFrameOn ProjPresentation toUnitSection ofUnitSection ofUnitSection_toUnitSection ofUnitSection_injective ofUnitSection_map ofUnitSection_smul restrictSection coeff zeroSchemeIdeal IsInvertible.exists_restrict_iso IsInvertible.isFrameOn_app_of_disjoint_support_zeroSchemeIdeal_monoidalV2 IsInvertible.coeffIdeal_le_and_ideal_zeroSchemeIdeal_eq_monoidalV2" namespace IsInvertible p2m_export "AlgebraicGeometry.Scheme.Modules.IsInvertible" "exists_restrict_iso isFrameOn_app_of_disjoint_support_zeroSchemeIdeal_monoidalV2 coeffIdeal_le_and_ideal_zeroSchemeIdeal_eq_monoidalV2" end AlgebraicGeometry.Scheme.Modules.IsInvertible
p2m_open_scoped "AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules.IsInvertible" in
alias AlgebraicGeometry.Scheme.Modules.IsInvertible.isFrameOn_app_of_disjoint_support_zeroSchemeIdeal := AlgebraicGeometry.Scheme.Modules.IsInvertible.isFrameOn_app_of_disjoint_support_zeroSchemeIdeal_monoidalV2
p2m_open_scoped "AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules.IsInvertible" in
alias AlgebraicGeometry.Scheme.Modules.IsInvertible.coeffIdeal_le_and_ideal_zeroSchemeIdeal_eq := AlgebraicGeometry.Scheme.Modules.IsInvertible.coeffIdeal_le_and_ideal_zeroSchemeIdeal_eq_monoidalV2

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_subset_support_zeroSchemeIdeal_or_disjoint_monoidalV2.AlgebraicGeometry"

open scoped CategoryTheory.MonObj

attribute [local instance] MvPolynomial.gradedAlgebra

namespace ZeroSchemeSupportDichotomy

p2m_open "AlgebraicGeometry.Scheme.Modules FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_subset_support_zeroSchemeIdeal_or_disjoint_monoidalV2.AlgebraicGeometry.Scheme.Modules"

variable {X : Scheme.{u}} {M : X.Modules}

theorem map_app_one (s : 𝟙_ X.Modules ⟶ M) {U W : X.Opens} (i : W ⟶ U) :
    M.presheaf.map i.op (s.app U (toUnitSection U 1)) = s.app W (toUnitSection W 1) := by
  have nat := (s.mapPresheaf).naturality i.op
  have h1 := congrFun (congrArg (fun f => (ConcreteCategory.hom f : Γ(𝟙_ X.Modules, U) → Γ(M, W))) nat)
    (toUnitSection U 1)
  have hu : (𝟙_ X.Modules).presheaf.map i.op (toUnitSection U 1) = toUnitSection W 1 := by
    apply ofUnitSection_injective
    rw [ofUnitSection_map, ofUnitSection_toUnitSection, ofUnitSection_toUnitSection, map_one]
  change (s.mapPresheaf.app _) ((𝟙_ X.Modules).presheaf.map i.op (toUnitSection U 1)) =
    M.presheaf.map i.op ((s.mapPresheaf.app _) (toUnitSection U 1)) at h1
  rw [hu] at h1
  exact h1.symm

theorem isFrameOn_smul_of_isUnit {U : X.Opens} {σ : Γ(M, U)} {V : X.Opens} (h : IsFrameOn σ V)
    (W : X.Opens) (hWU : W ≤ U) (hWV : W ≤ V) (g : Γ(X, W)) (hg : IsUnit g) :
    IsFrameOn (g • M.presheaf.map (homOfLE hWU).op σ : Γ(M, W)) W := by
  intro W' hW'W _
  have e : M.presheaf.map (homOfLE hW'W).op (g • M.presheaf.map (homOfLE hWU).op σ) =
      X.presheaf.map (homOfLE hW'W).op g • M.presheaf.map (homOfLE (hW'W.trans hWU)).op σ := by
    rw [Scheme.Modules.map_smul]
    congr 1
    change (M.presheaf.map (homOfLE hWU).op ≫ M.presheaf.map (homOfLE hW'W).op) σ = _
    rw [← M.presheaf.map_comp]; rfl
  simp only [e]
  set g' := X.presheaf.map (homOfLE hW'W).op g with hg'
  have hg'u : IsUnit g' := hg.map _
  have hb := h (hW'W.trans hWU) (hW'W.trans hWV)
  have : (fun f : Γ(X, W') => f • (g' • M.presheaf.map (homOfLE (hW'W.trans hWU)).op σ)) =
      (fun f : Γ(X, W') => f • M.presheaf.map (homOfLE (hW'W.trans hWU)).op σ) ∘ (fun f => f * g') := by
    funext f
    simp only [Function.comp_apply, mul_smul]
  rw [this]
  exact hb.comp ⟨fun a b hab => hg'u.mul_left_injective hab,
    fun c => ⟨c * ↑hg'u.unit⁻¹, by
      show c * ↑hg'u.unit⁻¹ * g' = c
      rw [mul_assoc, IsUnit.val_inv_mul, mul_one]⟩⟩

end ZeroSchemeSupportDichotomy

open ZeroSchemeSupportDichotomy _root_.AlgebraicGeometry.Scheme.Modules _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_subset_support_zeroSchemeIdeal_or_disjoint_monoidalV2.AlgebraicGeometry.Scheme.Modules in

theorem solution
    (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of k)) [IsProper t]
    (M : X.Modules) (hM : Scheme.Modules.IsInvertible M) {N : ℕ} (𝔓 : M.ProjPresentation t N)
    (Z : Set X) (hZ : IsClosed Z) (hZ' : IsIrreducible Z)
    (y : Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k)) (hy : IsClosed ({y} : Set _))
    (hZy : Z ⊆ 𝔓.toProj.base ⁻¹' {y}) (s : 𝟙_ X.Modules ⟶ M) :
    Z ⊆ (Scheme.Modules.zeroSchemeIdeal s).support ∨ Disjoint Z (Scheme.Modules.zeroSchemeIdeal s).support := by

  obtain ⟨i, hyi⟩ : ∃ i : Fin (N + 1), y ∈ Proj.basicOpen
      (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k) (MvPolynomial.X i) := by
    let j : Fin (N + 1) := (ProjSpace.affineOpenCover k N).openCover.idx y
    have hc : y ∈ Set.range ((ProjSpace.affineOpenCover k N).openCover.f j).base :=
      (ProjSpace.affineOpenCover k N).openCover.covers y
    refine ⟨j, ?_⟩
    have h2 : y ∈ (Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k)
        (MvPolynomial.X j) (ProjSpace.X_mem_one k N j) one_pos).opensRange :=
      Scheme.Hom.mem_opensRange.mpr hc
    rwa [Proj.opensRange_awayι] at h2
  set U : X.Opens := 𝔓.toProj ⁻¹ᵁ Proj.basicOpen
      (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k) (MvPolynomial.X i) with hU
  have hZU : Z ⊆ (U : Set X) := fun z hz => by
    show 𝔓.toProj.base z ∈ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k) (MvPolynomial.X i)
    have : 𝔓.toProj.base z = y := hZy hz
    rw [this]; exact hyi

  have hσ : IsFrameOn (𝔓.σ i) U := fun W hWU hWV => 𝔓.frame i W hWV
  set s₁ : Γ(M, ⊤) := s.app ⊤ (toUnitSection ⊤ 1) with hs₁
  obtain ⟨g, hg⟩ := (hσ (le_top : U ≤ ⊤) le_rfl).2 (M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s₁)

  have keyA : ∀ x : X, x ∈ U → x ∉ (zeroSchemeIdeal s).support → x ∈ X.basicOpen g := by
    intro x hxU hxs
    let V : X.Opens := ⟨((zeroSchemeIdeal s).support : Set X)ᶜ, (zeroSchemeIdeal s).support.isClosed.isOpen_compl⟩
    have hV : Disjoint (V : Set X) (zeroSchemeIdeal s).support := disjoint_compl_left
    have hs1 : IsFrameOn s₁ V :=
      Scheme.Modules.IsInvertible.isFrameOn_app_of_disjoint_support_zeroSchemeIdeal hM s V hV
    let W : X.Opens := V ⊓ U
    have hxW : x ∈ W := ⟨hxs, hxU⟩
    have hgW : X.presheaf.map (homOfLE (inf_le_right : W ≤ U)).op g •
        M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (𝔓.σ i) =
        M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op s₁ := by
      have := congrArg (M.presheaf.map (homOfLE (inf_le_right : W ≤ U)).op) hg
      rw [Scheme.Modules.map_smul] at this
      convert this using 2
      · change _ = (M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ≫ M.presheaf.map (homOfLE _).op) _
        rw [← M.presheaf.map_comp]; rfl
      · change _ = (M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ≫ M.presheaf.map (homOfLE _).op) _
        rw [← M.presheaf.map_comp]; rfl
    obtain ⟨h, hh⟩ := (hs1 (le_top : W ≤ ⊤) inf_le_left).2
      (M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (𝔓.σ i))
    have hunit : h * X.presheaf.map (homOfLE (inf_le_right : W ≤ U)).op g = 1 := by
      apply (hσ (le_top : W ≤ ⊤) inf_le_right).1
      change (h * _) • _ = (1 : Γ(X, W)) • _
      rw [mul_smul, hgW]
      exact hh.trans (one_smul _ _).symm
    have hu : IsUnit (X.presheaf.map (homOfLE (inf_le_right : W ≤ U)).op g) :=
      isUnit_iff_exists_inv'.mpr ⟨h, hunit⟩
    have := X.basicOpen_of_isUnit hu
    rw [Scheme.basicOpen_res] at this
    have hx' : x ∈ W ⊓ X.basicOpen g := by rw [this]; exact hxW
    exact hx'.2

  have keyB : ∀ x : X, x ∈ X.basicOpen g → x ∉ (zeroSchemeIdeal s).support := by
    intro x hxB hxs
    set B : X.Opens := X.basicOpen g with hB
    have hBU : B ≤ U := X.basicOpen_le g
    have hsB : IsFrameOn (M.presheaf.map (homOfLE (le_top : B ≤ ⊤)).op s₁) B := by
      have hfr := isFrameOn_smul_of_isUnit hσ B (le_top : B ≤ ⊤) hBU (X.presheaf.map (homOfLE hBU).op g)
        (X.toRingedSpace.isUnit_res_basicOpen g)
      have e : X.presheaf.map (homOfLE hBU).op g • M.presheaf.map (homOfLE (le_top : B ≤ ⊤)).op (𝔓.σ i) =
          M.presheaf.map (homOfLE (le_top : B ≤ ⊤)).op s₁ := by
        have := congrArg (M.presheaf.map (homOfLE hBU).op) hg
        rw [Scheme.Modules.map_smul] at this
        convert this using 2
        · change _ = (M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ≫ M.presheaf.map (homOfLE _).op) _
          rw [← M.presheaf.map_comp]; rfl
        · change _ = (M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ≫ M.presheaf.map (homOfLE _).op) _
          rw [← M.presheaf.map_comp]; rfl
      rw [e] at hfr
      exact hfr
    have hs1B : IsFrameOn s₁ B := by
      intro W hWU hWB
      have := hsB hWB hWB
      have e : M.presheaf.map (homOfLE hWB).op (M.presheaf.map (homOfLE (le_top : B ≤ ⊤)).op s₁) =
          M.presheaf.map (homOfLE hWU).op s₁ := by
        change (M.presheaf.map _ ≫ M.presheaf.map _) _ = _
        rw [← M.presheaf.map_comp]; rfl
      rw [e] at this
      exact this
    obtain ⟨Ua, hxUa, hUaB, ⟨τ⟩⟩ := Scheme.Modules.IsInvertible.exists_restrict_iso hM (V := B) hxB
    have hfc := (Scheme.Modules.IsInvertible.coeffIdeal_le_and_ideal_zeroSchemeIdeal_eq hM s).2 Ua τ
    have hcu : IsUnit (coeff s Ua.1 τ.hom) := by
      have hle : Ua.1.ι ''ᵁ ⊤ ≤ B := by rw [Scheme.Opens.ι_image_top]; exact hUaB
      have hsurj := (hs1B (le_top : Ua.1.ι ''ᵁ ⊤ ≤ ⊤) hle).2
      have hr : restrictSection s Ua.1 = M.presheaf.map (homOfLE (le_top : Ua.1.ι ''ᵁ ⊤ ≤ ⊤)).op s₁ := by
        rw [hs₁, map_app_one]; rfl
      have hτs : Function.Surjective
          (τ.hom.app ⊤ : Γ(M.restrict Ua.1.ι, ⊤) → Γ(𝟙_ (Ua.1 : Scheme.{u}).Modules, ⊤)) := by
        intro m; refine ⟨τ.inv.app ⊤ m, ?_⟩
        change (τ.inv.app ⊤ ≫ τ.hom.app ⊤) m = m
        rw [← Scheme.Modules.Hom.comp_app, τ.inv_hom_id, Scheme.Modules.Hom.id_app]; rfl
      obtain ⟨m, hm⟩ := hτs (toUnitSection ⊤ 1)
      obtain ⟨f, hf⟩ := hsurj m
      have hf0 : f • (M.presheaf.map (homOfLE (le_top : Ua.1.ι ''ᵁ ⊤ ≤ ⊤)).op s₁) = m := hf
      set f' : Γ((Ua.1 : Scheme.{u}), ⊤) := (Ua.1.ι.appIso ⊤).hom f with hf'def
      have hlin : τ.hom.app ⊤ (f' • restrictSection s Ua.1) = f' • τ.hom.app ⊤ (restrictSection s Ua.1) :=
        Scheme.Modules.Hom.app_smul τ.hom f' _

      have hsm : f' • restrictSection s Ua.1 =
          f • @id (Γ(M, Ua.1.ι ''ᵁ ⊤)) (restrictSection s Ua.1) := by
        have e1 : f' • restrictSection s Ua.1 =
            ((Ua.1.ι.appIso ⊤).inv f') • @id (Γ(M, Ua.1.ι ''ᵁ ⊤)) (restrictSection s Ua.1) :=
          rfl
        rw [e1, hf'def, CategoryTheory.Iso.hom_inv_id_apply]
      have hf' : f' • restrictSection s Ua.1 = m := by
        rw [hsm, hr]
        exact hf0
      have h1 : f' * ofUnitSection ⊤ (τ.hom.app ⊤ (restrictSection s Ua.1)) = 1 := by
        have h2 : τ.hom.app ⊤ m = toUnitSection ⊤ 1 := hm
        rw [← hf', hlin] at h2
        have h3 := congrArg (ofUnitSection ⊤) h2
        rw [ofUnitSection_smul, ofUnitSection_toUnitSection] at h3
        exact h3
      have hc : IsUnit (ofUnitSection ⊤ (τ.hom.app ⊤ (restrictSection s Ua.1))) :=
        isUnit_iff_exists_inv'.mpr ⟨_, h1⟩
      change IsUnit (Ua.1.topIso.hom (ofUnitSection ⊤ (τ.hom.app ⊤ (restrictSection s Ua.1))))
      exact hc.map _
    have hideal : (zeroSchemeIdeal s).ideal Ua = ⊤ := by
      rw [hfc.1, Ideal.span_singleton_eq_top]; exact hcu
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := Ua) hxUa, Scheme.mem_zeroLocus_iff] at hxs
    have := hxs 1 (by rw [hideal]; trivial)
    rw [X.basicOpen_of_isUnit isUnit_one] at this
    exact this hxUa

  rcases AlgebraicGeometry.Scheme.subset_basicOpen_or_disjoint_of_isProper_of_isIrreducible
      k t Z hZ hZ' U hZU g with h | h
  · right
    rw [Set.disjoint_left]
    intro z hz hzs
    exact keyB z (h hz) hzs
  · left
    intro z hz
    by_contra hzs
    exact Set.disjoint_left.mp h hz (keyA z (hZU hz) hzs)
end S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_subset_support_zeroSchemeIdeal_or_disjoint_monoidalV2
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry

open scoped CategoryTheory.MonObj

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.Scheme.Modules.ProjPresentation.subset_support_zeroSchemeIdeal_or_disjoint_monoidalV2
    (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of k)) [IsProper t]
    (M : X.Modules) (hM : Scheme.Modules.IsInvertible M) {N : ℕ} (𝔓 : M.ProjPresentation t N)
    (Z : Set X) (hZ : IsClosed Z) (hZ' : IsIrreducible Z)
    (y : Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k)) (hy : IsClosed ({y} : Set _))
    (hZy : Z ⊆ 𝔓.toProj.base ⁻¹' {y}) (s : 𝟙_ X.Modules ⟶ M) :
    Z ⊆ (Scheme.Modules.zeroSchemeIdeal s).support ∨ Disjoint Z (Scheme.Modules.zeroSchemeIdeal s).support := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_subset_support_zeroSchemeIdeal_or_disjoint_monoidalV2.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_forall_mem_iff_of_subset_union_preimage_or_disjoint_monoidalV2

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_forall_mem_iff_of_subset_union_preimage_or_disjoint_monoidalV2.AlgebraicGeometry"

open scoped CategoryTheory.MonObj

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Surjective LocallyOfFiniteType Spec IsIntegral Scheme LocallyOfFiniteType.jacobsonSpace exists_over_hom_base_closedPoint_eq_of_isClosed_singleton"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "forget mk"
namespace TranslateCore
p2m_open "AlgebraicGeometry.Scheme AlgebraicGeometry"

variable {k : Type u} [Field k] {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of k))
  [GrpObj (Over.mk t)]

noncomputable def T (a : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t) : Over.mk t ⟶ Over.mk t :=
  𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ a)

noncomputable def S (c : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t) : Over.mk t ⟶ Over.mk t :=
  (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ c) * (𝟙 (Over.mk t))⁻¹

noncomputable def P (y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t) : X :=
  y.left.base (IsLocalRing.closedPoint k)

variable {t}

lemma toUnit_pt_comp (a : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t) :
    CartesianMonoidalCategory.toUnit (Over.mk (𝟙 (Spec (CommRingCat.of k)))) ≫ a = a := by
  rw [show CartesianMonoidalCategory.toUnit (Over.mk (𝟙 (Spec (CommRingCat.of k)))) = 𝟙 _ from
    Subsingleton.elim _ _]
  exact Category.id_comp a

lemma pt_comp_T (y a : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t) : y ≫ T t a = y * a := by
  unfold T
  rw [MonObj.comp_mul, Category.comp_id, ← Category.assoc, SemiCartesianMonoidalCategory.comp_toUnit,
    toUnit_pt_comp]

lemma pt_comp_S (y c : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t) : y ≫ S t c = c * y⁻¹ := by
  unfold S
  rw [MonObj.comp_mul, ← Category.assoc, SemiCartesianMonoidalCategory.comp_toUnit, toUnit_pt_comp,
    GrpObj.comp_inv, Category.comp_id]

lemma T_comp_T (a b : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t) : T t a ≫ T t b = T t (a * b) := by
  unfold T
  rw [MonObj.comp_mul, Category.comp_id, ← Category.assoc, SemiCartesianMonoidalCategory.comp_toUnit,
    show CartesianMonoidalCategory.toUnit (Over.mk t) ≫ (a * b) =
      (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ a) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ b) from
      MonObj.comp_mul _ _ _, mul_assoc]

lemma T_one : T t (1 : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t) = 𝟙 (Over.mk t) := by
  unfold T
  rw [show CartesianMonoidalCategory.toUnit (Over.mk t) ≫ (1 : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t) =
      (1 : Over.mk t ⟶ Over.mk t) from MonObj.comp_one _, mul_one]

lemma S_comp_S [IsCommMonObj (Over.mk t)] (c : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t) :
    S t c ≫ S t c = 𝟙 (Over.mk t) := by
  have h1 : S t c ≫ S t c = (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ c) * (S t c)⁻¹ := by
    conv_lhs => rw [show S t c ≫ S t c = S t c ≫ ((CartesianMonoidalCategory.toUnit (Over.mk t) ≫ c) *
      (𝟙 (Over.mk t))⁻¹) from rfl]
    rw [MonObj.comp_mul, ← Category.assoc, SemiCartesianMonoidalCategory.comp_toUnit, GrpObj.comp_inv,
      Category.comp_id]
  rw [h1]
  unfold S
  rw [mul_inv_rev, inv_inv, mul_comm (𝟙 (Over.mk t)) _, ← mul_assoc, mul_inv_cancel, one_mul]

scoped instance isIso_T (a : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t) : IsIso (T t a) :=
  ⟨⟨T t a⁻¹, by rw [T_comp_T, mul_inv_cancel, T_one], by rw [T_comp_T, inv_mul_cancel, T_one]⟩⟩

scoped instance isIso_S [IsCommMonObj (Over.mk t)] (c : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t) :
    IsIso (S t c) :=
  ⟨⟨S t c, S_comp_S c, S_comp_S c⟩⟩

lemma P_comp (y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t) (φ : Over.mk t ⟶ Over.mk t) :
    P t (y ≫ φ) = φ.left.base (P t y) := rfl

lemma T_base_P (y a : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t) :
    (T t a).left.base (P t y) = P t (y * a) := by
  rw [← P_comp, pt_comp_T]

lemma S_base_P (y c : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t) :
    (S t c).left.base (P t y) = P t (c * y⁻¹) := by
  rw [← P_comp, pt_comp_S]

lemma surjective_left_base (φ : Over.mk t ⟶ Over.mk t) [IsIso φ] : Function.Surjective φ.left.base := by
  haveI : IsIso φ.left := (inferInstance : IsIso ((Over.forget _).map φ))
  exact (ConcreteCategory.bijective_of_isIso φ.left.base).2

lemma compl_preimage (φ : Over.mk t ⟶ Over.mk t) [IsIso φ] {D : Set X} (hD : IsClosed D) (hD' : D ≠ Set.univ) :
    IsOpen (φ.left.base ⁻¹' D)ᶜ ∧ ((φ.left.base ⁻¹' D)ᶜ).Nonempty := by
  refine ⟨(hD.preimage φ.left.continuous).isOpen_compl, ?_⟩
  obtain ⟨x₀, hx₀⟩ := (Set.ne_univ_iff_exists_notMem D).mp hD'
  obtain ⟨x, rfl⟩ := surjective_left_base φ x₀
  exact ⟨x, hx₀⟩

section main

variable [IsAlgClosed k] [LocallyOfFiniteType t] [IsIntegral X] [IsCommMonObj (Over.mk t)]

lemma exists_P_mem {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ b : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t, P t b ∈ U := by
  haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace t
  have hdense : Dense (closedPoints X) := by
    rw [dense_iff_closure_eq]
    simpa using JacobsonSpace.closure_inter_closedPoints (X := X) (Z := Set.univ) isClosed_univ
  obtain ⟨x, hxU, hxcl⟩ := hdense.inter_open_nonempty U hU hne
  obtain ⟨b, hb⟩ := exists_over_hom_base_closedPoint_eq_of_isClosed_singleton k t x hxcl
  refine ⟨b, ?_⟩
  show b.left.base (IsLocalRing.closedPoint k) ∈ U
  rw [hb]
  exact hxU

lemma key {D : Set X} (hD : IsClosed D) (hD' : D ≠ Set.univ) {Z : Set X} (hZ' : IsIrreducible Z)
    (h : ∀ a b : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t,
      Z ⊆ ((T t a).left.base ⁻¹' D ∪ (T t b).left.base ⁻¹' D ∪ (T t (a * b)⁻¹).left.base ⁻¹' D) ∨
      Disjoint Z ((T t a).left.base ⁻¹' D ∪ (T t b).left.base ⁻¹' D ∪ (T t (a * b)⁻¹).left.base ⁻¹' D))
    (z z' d : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t) (hz : P t z ∈ Z) (hz' : P t z' ∈ Z)
    (hd : P t d ∈ D) : P t (d * (z⁻¹ * z')) ∈ D := by
  have hirr : IrreducibleSpace X := inferInstance
  have hpre : PreirreducibleSpace X := inferInstance

  let a : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t := z⁻¹ * d
  have hza : z * a = d := mul_inv_cancel_left z d
  let c : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t := z' * a⁻¹

  obtain ⟨hU₁, hne₁⟩ := compl_preimage (T t z') hD hD'
  obtain ⟨hU₂, hne₂⟩ := compl_preimage (S t c) hD hD'
  obtain ⟨b, hb⟩ := exists_P_mem (t := t) (hU₁.inter hU₂)
    (@nonempty_preirreducible_inter _ _ _ _ hpre hU₁ hU₂ hne₁ hne₂)
  have hb₁ : (T t z').left.base (P t b) ∉ D := hb.1
  have hb₂ : (S t c).left.base (P t b) ∉ D := hb.2
  rw [T_base_P] at hb₁
  rw [S_base_P] at hb₂

  have hzmem : P t z ∈ (T t a).left.base ⁻¹' D ∪ (T t b).left.base ⁻¹' D ∪ (T t (a * b)⁻¹).left.base ⁻¹' D := by
    left; left
    show (T t a).left.base (P t z) ∈ D
    rw [T_base_P, hza]
    exact hd
  have hsub := (h a b).resolve_right fun hdis => Set.disjoint_left.mp hdis hz hzmem
  rcases hsub hz' with (h1 | h2) | h3
  ·
    have e : z' * a = d * (z⁻¹ * z') := by
      simp only [a]
      rw [mul_left_comm, mul_comm z' d, mul_left_comm]
    have h1' : (T t a).left.base (P t z') ∈ D := h1
    rw [T_base_P, e] at h1'
    exact h1'
  · exfalso
    have h2' : (T t b).left.base (P t z') ∈ D := h2
    rw [T_base_P, mul_comm] at h2'
    exact hb₁ h2'
  · exfalso
    have h3' : (T t (a * b)⁻¹).left.base (P t z') ∈ D := h3
    rw [T_base_P] at h3'
    have e : z' * (a * b)⁻¹ = c * b⁻¹ := by
      simp only [c]
      rw [mul_inv_rev, mul_comm b⁻¹ a⁻¹, mul_assoc]
    rw [e] at h3'
    exact hb₂ h3'

theorem main (D : Set X) (hD : IsClosed D) (hD' : D ≠ Set.univ) (Z : Set X) (hZ : IsClosed Z)
    (hZ' : IsIrreducible Z)
    (h : ∀ a b : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t,
      Z ⊆ ((T t a).left.base ⁻¹' D ∪ (T t b).left.base ⁻¹' D ∪ (T t (a * b)⁻¹).left.base ⁻¹' D) ∨
      Disjoint Z ((T t a).left.base ⁻¹' D ∪ (T t b).left.base ⁻¹' D ∪ (T t (a * b)⁻¹).left.base ⁻¹' D))
    (z z' : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t) (hz : P t z ∈ Z) (hz' : P t z' ∈ Z)
    (d : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t) :
    P t d ∈ D ↔ P t (d * (z⁻¹ * z')) ∈ D := by
  refine ⟨key hD hD' hZ' h z z' d hz hz', fun hd => ?_⟩
  have := key hD hD' hZ' h z' z (d * (z⁻¹ * z')) hz' hz hd
  have e : d * (z⁻¹ * z') * (z'⁻¹ * z) = d := by group
  rwa [e] at this

end main

end AlgebraicGeometry.Scheme.TranslateCore
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_forall_mem_iff_of_subset_union_preimage_or_disjoint_monoidalV2.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_forall_mem_iff_of_subset_union_preimage_or_disjoint_monoidalV2.AlgebraicGeometry.Scheme FermatProofs.S_AlgebraicGeometry_Scheme_forall_mem_iff_of_subset_union_preimage_or_disjoint_monoidalV2.AlgebraicGeometry.Scheme.TranslateCore"
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_forall_mem_iff_of_subset_union_preimage_or_disjoint_monoidalV2.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_forall_mem_iff_of_subset_union_preimage_or_disjoint_monoidalV2.AlgebraicGeometry.Scheme"
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_forall_mem_iff_of_subset_union_preimage_or_disjoint_monoidalV2.AlgebraicGeometry"

theorem solution
    (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType t] [IsIntegral X] [GrpObj (Over.mk t)] [IsCommMonObj (Over.mk t)]
    (D : Set X) (hD : IsClosed D) (hD' : D ≠ Set.univ) (Z : Set X) (hZ : IsClosed Z) (hZ' : IsIrreducible Z)
    (h : ∀ a b : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t,
      Z ⊆ ((𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ a)).left.base ⁻¹' D ∪
            (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ b)).left.base ⁻¹' D ∪
            (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ (a * b)⁻¹)).left.base ⁻¹' D) ∨
      Disjoint Z ((𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ a)).left.base ⁻¹' D ∪
            (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ b)).left.base ⁻¹' D ∪
            (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ (a * b)⁻¹)).left.base ⁻¹' D))
    (z z' : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t)
    (hz : z.left.base (IsLocalRing.closedPoint k) ∈ Z) (hz' : z'.left.base (IsLocalRing.closedPoint k) ∈ Z)
    (d : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t) :
    d.left.base (IsLocalRing.closedPoint k) ∈ D ↔ (d * (z⁻¹ * z')).left.base (IsLocalRing.closedPoint k) ∈ D :=
  AlgebraicGeometry.Scheme.TranslateCore.main D hD hD' Z hZ hZ' h z z' hz hz' d
end S_AlgebraicGeometry_Scheme_forall_mem_iff_of_subset_union_preimage_or_disjoint_monoidalV2
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry

open scoped CategoryTheory.MonObj

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.Scheme.forall_mem_iff_of_subset_union_preimage_or_disjoint_monoidalV2
    (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType t] [IsIntegral X] [GrpObj (Over.mk t)] [IsCommMonObj (Over.mk t)]
    (D : Set X) (hD : IsClosed D) (hD' : D ≠ Set.univ) (Z : Set X) (hZ : IsClosed Z) (hZ' : IsIrreducible Z)
    (h : ∀ a b : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t,
      Z ⊆ ((𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ a)).left.base ⁻¹' D ∪
            (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ b)).left.base ⁻¹' D ∪
            (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ (a * b)⁻¹)).left.base ⁻¹' D) ∨
      Disjoint Z ((𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ a)).left.base ⁻¹' D ∪
            (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ b)).left.base ⁻¹' D ∪
            (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ (a * b)⁻¹)).left.base ⁻¹' D))
    (z z' : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t)
    (hz : z.left.base (IsLocalRing.closedPoint k) ∈ Z) (hz' : z'.left.base (IsLocalRing.closedPoint k) ∈ Z)
    (d : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t) :
    d.left.base (IsLocalRing.closedPoint k) ∈ D ↔ (d * (z⁻¹ * z')).left.base (IsLocalRing.closedPoint k) ∈ D := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_forall_mem_iff_of_subset_union_preimage_or_disjoint_monoidalV2.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_isFinite_toProj_of_finite_setOf_forall_pullbackSection_eq_zero_iff_monoidalV2
attribute [-instance] PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback
attribute [-simp] PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add

namespace AlgebraicGeometry p2m_export "AlgebraicGeometry" "IsProper Scheme.Modules.pullback Scheme.Hom LocallyQuasiFinite IsFinite QuasiCompact LocallyOfFiniteType Spec IsIntegral Scheme QuasiCompact.compactSpace_of_compactSpace LocallyOfFiniteType.jacobsonSpace IsProper.of_comp Scheme.Modules Scheme.Hom.mem_quasiFiniteLocus Scheme.Hom.quasiFiniteLocus_eq_top_iff IsFinite.of_isProper_of_locallyQuasiFinite Scheme.Modules.IsInvertible Scheme.Modules.ProjPresentation ProjSpace.π Scheme.Modules.zeroSchemeIdeal Scheme.Modules.pullbackSection Scheme.Modules.IsInvertible.tensorPow_monoidalV2 Scheme.Hom.exists_isClosed_irreducible_subset_fiber_of_not_quasiFiniteAt_monoidalV2 Scheme.Modules.ProjPresentation.subset_support_zeroSchemeIdeal_or_disjoint_monoidalV2 Scheme.forall_mem_iff_of_subset_union_preimage_or_disjoint_monoidalV2 Scheme.Modules.IsInvertible.pullbackSection_eq_zero_iff_mem_support_monoidalV2 exists_over_hom_base_closedPoint_eq_of_isClosed_singleton Scheme.Modules.exists_hom_tensorPow_three_support_zeroSchemeIdeal_eq_monoidalV2" namespace Scheme p2m_export "AlgebraicGeometry.Scheme" "Modules.pullback Hom mk Modules Opens Hom.mem_quasiFiniteLocus Hom.quasiFiniteLocus_eq_top_iff Modules.IsInvertible Modules.ProjPresentation Modules.zeroSchemeIdeal Modules.pullbackSection Modules.IsInvertible.tensorPow_monoidalV2 Hom.exists_isClosed_irreducible_subset_fiber_of_not_quasiFiniteAt_monoidalV2 Modules.ProjPresentation.subset_support_zeroSchemeIdeal_or_disjoint_monoidalV2 forall_mem_iff_of_subset_union_preimage_or_disjoint_monoidalV2 Modules.IsInvertible.pullbackSection_eq_zero_iff_mem_support_monoidalV2 Modules.exists_hom_tensorPow_three_support_zeroSchemeIdeal_eq_monoidalV2" namespace Modules p2m_export "AlgebraicGeometry.Scheme.Modules" "pullback Hom IsInvertible tensorPow ProjPresentation zeroSchemeIdeal pullbackSection IsInvertible.tensorPow_monoidalV2 ProjPresentation.subset_support_zeroSchemeIdeal_or_disjoint_monoidalV2 IsInvertible.pullbackSection_eq_zero_iff_mem_support_monoidalV2 exists_hom_tensorPow_three_support_zeroSchemeIdeal_eq_monoidalV2" namespace IsInvertible p2m_export "AlgebraicGeometry.Scheme.Modules.IsInvertible" "pullback mk tensorPow_monoidalV2 pullbackSection_eq_zero_iff_mem_support_monoidalV2" end AlgebraicGeometry.Scheme.Modules.IsInvertible
namespace AlgebraicGeometry.Scheme.Modules.IsInvertible
p2m_open_scoped "AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules.IsInvertible" in
private alias _root_.AlgebraicGeometry.Scheme.Modules.IsInvertible.tensorPow := AlgebraicGeometry.Scheme.Modules.IsInvertible.tensorPow_monoidalV2
end AlgebraicGeometry.Scheme.Modules.IsInvertible
p2m_export "" "AlgebraicGeometry.Scheme.Modules.IsInvertible.tensorPow"
namespace AlgebraicGeometry p2m_export "AlgebraicGeometry" "IsProper Scheme.Modules.pullback Scheme.Hom LocallyQuasiFinite IsFinite QuasiCompact LocallyOfFiniteType Spec IsIntegral Scheme QuasiCompact.compactSpace_of_compactSpace LocallyOfFiniteType.jacobsonSpace IsProper.of_comp Scheme.Modules Scheme.Hom.mem_quasiFiniteLocus Scheme.Hom.quasiFiniteLocus_eq_top_iff IsFinite.of_isProper_of_locallyQuasiFinite Scheme.Modules.IsInvertible Scheme.Modules.ProjPresentation ProjSpace.π Scheme.Modules.zeroSchemeIdeal Scheme.Modules.pullbackSection Scheme.Modules.IsInvertible.tensorPow_monoidalV2 Scheme.Hom.exists_isClosed_irreducible_subset_fiber_of_not_quasiFiniteAt_monoidalV2 Scheme.Modules.ProjPresentation.subset_support_zeroSchemeIdeal_or_disjoint_monoidalV2 Scheme.forall_mem_iff_of_subset_union_preimage_or_disjoint_monoidalV2 Scheme.Modules.IsInvertible.pullbackSection_eq_zero_iff_mem_support_monoidalV2 exists_over_hom_base_closedPoint_eq_of_isClosed_singleton Scheme.Modules.exists_hom_tensorPow_three_support_zeroSchemeIdeal_eq_monoidalV2" namespace Scheme p2m_export "AlgebraicGeometry.Scheme" "Modules.pullback Hom mk Modules Opens Hom.mem_quasiFiniteLocus Hom.quasiFiniteLocus_eq_top_iff Modules.IsInvertible Modules.ProjPresentation Modules.zeroSchemeIdeal Modules.pullbackSection Modules.IsInvertible.tensorPow_monoidalV2 Hom.exists_isClosed_irreducible_subset_fiber_of_not_quasiFiniteAt_monoidalV2 Modules.ProjPresentation.subset_support_zeroSchemeIdeal_or_disjoint_monoidalV2 forall_mem_iff_of_subset_union_preimage_or_disjoint_monoidalV2 Modules.IsInvertible.pullbackSection_eq_zero_iff_mem_support_monoidalV2 Modules.exists_hom_tensorPow_three_support_zeroSchemeIdeal_eq_monoidalV2" namespace Hom p2m_export "AlgebraicGeometry.Scheme.Hom" "image QuasiFiniteAt mk isClosedMap mem_quasiFiniteLocus quasiFiniteLocus_eq_top_iff quasiFiniteLocus exists_isClosed_irreducible_subset_fiber_of_not_quasiFiniteAt_monoidalV2" end AlgebraicGeometry.Scheme.Hom
p2m_open_scoped "AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Hom" in
alias AlgebraicGeometry.Scheme.Hom.exists_isClosed_irreducible_subset_fiber_of_not_quasiFiniteAt := AlgebraicGeometry.Scheme.Hom.exists_isClosed_irreducible_subset_fiber_of_not_quasiFiniteAt_monoidalV2
namespace AlgebraicGeometry p2m_export "AlgebraicGeometry" "IsProper Scheme.Modules.pullback Scheme.Hom LocallyQuasiFinite IsFinite QuasiCompact LocallyOfFiniteType Spec IsIntegral Scheme QuasiCompact.compactSpace_of_compactSpace LocallyOfFiniteType.jacobsonSpace IsProper.of_comp Scheme.Modules Scheme.Hom.mem_quasiFiniteLocus Scheme.Hom.quasiFiniteLocus_eq_top_iff IsFinite.of_isProper_of_locallyQuasiFinite Scheme.Modules.IsInvertible Scheme.Modules.ProjPresentation ProjSpace.π Scheme.Modules.zeroSchemeIdeal Scheme.Modules.pullbackSection Scheme.Modules.IsInvertible.tensorPow_monoidalV2 Scheme.Hom.exists_isClosed_irreducible_subset_fiber_of_not_quasiFiniteAt_monoidalV2 Scheme.Modules.ProjPresentation.subset_support_zeroSchemeIdeal_or_disjoint_monoidalV2 Scheme.forall_mem_iff_of_subset_union_preimage_or_disjoint_monoidalV2 Scheme.Modules.IsInvertible.pullbackSection_eq_zero_iff_mem_support_monoidalV2 exists_over_hom_base_closedPoint_eq_of_isClosed_singleton Scheme.Modules.exists_hom_tensorPow_three_support_zeroSchemeIdeal_eq_monoidalV2" namespace Scheme p2m_export "AlgebraicGeometry.Scheme" "Modules.pullback Hom mk Modules Opens Hom.mem_quasiFiniteLocus Hom.quasiFiniteLocus_eq_top_iff Modules.IsInvertible Modules.ProjPresentation Modules.zeroSchemeIdeal Modules.pullbackSection Modules.IsInvertible.tensorPow_monoidalV2 Hom.exists_isClosed_irreducible_subset_fiber_of_not_quasiFiniteAt_monoidalV2 Modules.ProjPresentation.subset_support_zeroSchemeIdeal_or_disjoint_monoidalV2 forall_mem_iff_of_subset_union_preimage_or_disjoint_monoidalV2 Modules.IsInvertible.pullbackSection_eq_zero_iff_mem_support_monoidalV2 Modules.exists_hom_tensorPow_three_support_zeroSchemeIdeal_eq_monoidalV2" namespace Modules p2m_export "AlgebraicGeometry.Scheme.Modules" "pullback Hom IsInvertible tensorPow ProjPresentation zeroSchemeIdeal pullbackSection IsInvertible.tensorPow_monoidalV2 ProjPresentation.subset_support_zeroSchemeIdeal_or_disjoint_monoidalV2 IsInvertible.pullbackSection_eq_zero_iff_mem_support_monoidalV2 exists_hom_tensorPow_three_support_zeroSchemeIdeal_eq_monoidalV2" namespace ProjPresentation p2m_export "AlgebraicGeometry.Scheme.Modules.ProjPresentation" "toProj toProj_π mk subset_support_zeroSchemeIdeal_or_disjoint_monoidalV2" end AlgebraicGeometry.Scheme.Modules.ProjPresentation
p2m_open_scoped "AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules.ProjPresentation" in
alias AlgebraicGeometry.Scheme.Modules.ProjPresentation.subset_support_zeroSchemeIdeal_or_disjoint := AlgebraicGeometry.Scheme.Modules.ProjPresentation.subset_support_zeroSchemeIdeal_or_disjoint_monoidalV2
namespace AlgebraicGeometry p2m_export "AlgebraicGeometry" "IsProper Scheme.Modules.pullback Scheme.Hom LocallyQuasiFinite IsFinite QuasiCompact LocallyOfFiniteType Spec IsIntegral Scheme QuasiCompact.compactSpace_of_compactSpace LocallyOfFiniteType.jacobsonSpace IsProper.of_comp Scheme.Modules Scheme.Hom.mem_quasiFiniteLocus Scheme.Hom.quasiFiniteLocus_eq_top_iff IsFinite.of_isProper_of_locallyQuasiFinite Scheme.Modules.IsInvertible Scheme.Modules.ProjPresentation ProjSpace.π Scheme.Modules.zeroSchemeIdeal Scheme.Modules.pullbackSection Scheme.Modules.IsInvertible.tensorPow_monoidalV2 Scheme.Hom.exists_isClosed_irreducible_subset_fiber_of_not_quasiFiniteAt_monoidalV2 Scheme.Modules.ProjPresentation.subset_support_zeroSchemeIdeal_or_disjoint_monoidalV2 Scheme.forall_mem_iff_of_subset_union_preimage_or_disjoint_monoidalV2 Scheme.Modules.IsInvertible.pullbackSection_eq_zero_iff_mem_support_monoidalV2 exists_over_hom_base_closedPoint_eq_of_isClosed_singleton Scheme.Modules.exists_hom_tensorPow_three_support_zeroSchemeIdeal_eq_monoidalV2" namespace Scheme p2m_export "AlgebraicGeometry.Scheme" "Modules.pullback Hom mk Modules Opens Hom.mem_quasiFiniteLocus Hom.quasiFiniteLocus_eq_top_iff Modules.IsInvertible Modules.ProjPresentation Modules.zeroSchemeIdeal Modules.pullbackSection Modules.IsInvertible.tensorPow_monoidalV2 Hom.exists_isClosed_irreducible_subset_fiber_of_not_quasiFiniteAt_monoidalV2 Modules.ProjPresentation.subset_support_zeroSchemeIdeal_or_disjoint_monoidalV2 forall_mem_iff_of_subset_union_preimage_or_disjoint_monoidalV2 Modules.IsInvertible.pullbackSection_eq_zero_iff_mem_support_monoidalV2 Modules.exists_hom_tensorPow_three_support_zeroSchemeIdeal_eq_monoidalV2" end AlgebraicGeometry.Scheme
p2m_open_scoped "AlgebraicGeometry AlgebraicGeometry.Scheme" in
alias AlgebraicGeometry.Scheme.forall_mem_iff_of_subset_union_preimage_or_disjoint := AlgebraicGeometry.Scheme.forall_mem_iff_of_subset_union_preimage_or_disjoint_monoidalV2
namespace AlgebraicGeometry.Scheme.Modules.IsInvertible
p2m_open_scoped "AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules.IsInvertible" in
private alias _root_.AlgebraicGeometry.Scheme.Modules.IsInvertible.pullbackSection_eq_zero_iff_mem_support := AlgebraicGeometry.Scheme.Modules.IsInvertible.pullbackSection_eq_zero_iff_mem_support_monoidalV2
end AlgebraicGeometry.Scheme.Modules.IsInvertible
p2m_export "" "AlgebraicGeometry.Scheme.Modules.IsInvertible.pullbackSection_eq_zero_iff_mem_support"
namespace AlgebraicGeometry p2m_export "AlgebraicGeometry" "IsProper Scheme.Modules.pullback Scheme.Hom LocallyQuasiFinite IsFinite QuasiCompact LocallyOfFiniteType Spec IsIntegral Scheme QuasiCompact.compactSpace_of_compactSpace LocallyOfFiniteType.jacobsonSpace IsProper.of_comp Scheme.Modules Scheme.Hom.mem_quasiFiniteLocus Scheme.Hom.quasiFiniteLocus_eq_top_iff IsFinite.of_isProper_of_locallyQuasiFinite Scheme.Modules.IsInvertible Scheme.Modules.ProjPresentation ProjSpace.π Scheme.Modules.zeroSchemeIdeal Scheme.Modules.pullbackSection Scheme.Modules.IsInvertible.tensorPow_monoidalV2 Scheme.Hom.exists_isClosed_irreducible_subset_fiber_of_not_quasiFiniteAt_monoidalV2 Scheme.Modules.ProjPresentation.subset_support_zeroSchemeIdeal_or_disjoint_monoidalV2 Scheme.forall_mem_iff_of_subset_union_preimage_or_disjoint_monoidalV2 Scheme.Modules.IsInvertible.pullbackSection_eq_zero_iff_mem_support_monoidalV2 exists_over_hom_base_closedPoint_eq_of_isClosed_singleton Scheme.Modules.exists_hom_tensorPow_three_support_zeroSchemeIdeal_eq_monoidalV2" namespace Scheme p2m_export "AlgebraicGeometry.Scheme" "Modules.pullback Hom mk Modules Opens Hom.mem_quasiFiniteLocus Hom.quasiFiniteLocus_eq_top_iff Modules.IsInvertible Modules.ProjPresentation Modules.zeroSchemeIdeal Modules.pullbackSection Modules.IsInvertible.tensorPow_monoidalV2 Hom.exists_isClosed_irreducible_subset_fiber_of_not_quasiFiniteAt_monoidalV2 Modules.ProjPresentation.subset_support_zeroSchemeIdeal_or_disjoint_monoidalV2 forall_mem_iff_of_subset_union_preimage_or_disjoint_monoidalV2 Modules.IsInvertible.pullbackSection_eq_zero_iff_mem_support_monoidalV2 Modules.exists_hom_tensorPow_three_support_zeroSchemeIdeal_eq_monoidalV2" namespace Modules p2m_export "AlgebraicGeometry.Scheme.Modules" "pullback Hom IsInvertible tensorPow ProjPresentation zeroSchemeIdeal pullbackSection IsInvertible.tensorPow_monoidalV2 ProjPresentation.subset_support_zeroSchemeIdeal_or_disjoint_monoidalV2 IsInvertible.pullbackSection_eq_zero_iff_mem_support_monoidalV2 exists_hom_tensorPow_three_support_zeroSchemeIdeal_eq_monoidalV2" end AlgebraicGeometry.Scheme.Modules
p2m_open_scoped "AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules" in
alias AlgebraicGeometry.Scheme.Modules.exists_hom_tensorPow_three_support_zeroSchemeIdeal_eq := AlgebraicGeometry.Scheme.Modules.exists_hom_tensorPow_three_support_zeroSchemeIdeal_eq_monoidalV2

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_isFinite_toProj_of_finite_setOf_forall_pullbackSection_eq_zero_iff_monoidalV2.AlgebraicGeometry"

open scoped CategoryTheory.MonObj

attribute [local instance] MvPolynomial.gradedAlgebra

namespace FiniteStabiliserSketch

p2m_open "AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_isFinite_toProj_of_finite_setOf_forall_pullbackSection_eq_zero_iff_monoidalV2.AlgebraicGeometry AlgebraicGeometry.Scheme FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_isFinite_toProj_of_finite_setOf_forall_pullbackSection_eq_zero_iff_monoidalV2.AlgebraicGeometry.Scheme"

variable {k : Type u} [Field k] {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of k))

abbrev Pt := Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t

noncomputable abbrev T [GrpObj (Over.mk t)] (a : Pt t) : X ⟶ X :=
  (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ a)).left

noncomputable abbrev pt (z : Pt t) : X := z.left.base (IsLocalRing.closedPoint k)

theorem eq_singleton_of_finite_inter_closedPoints {Y : Type*} [TopologicalSpace Y] [JacobsonSpace Y]
    {Z : Set Y} (hZc : IsClosed Z) (hZi : IsIrreducible Z) (hfin : (Z ∩ closedPoints Y).Finite)
    {x : Y} (hxZ : x ∈ Z) (hxc : IsClosed ({x} : Set Y)) : Z = {x} := by
  have hdisc : IsDiscrete (Z ∩ closedPoints Y) :=
    hfin.isDiscrete_of_subset_closedPoints Set.inter_subset_right
  have hirr : IsIrreducible (Z ∩ closedPoints Y) := by
    rwa [← isIrreducible_iff_closure,
      JacobsonSpace.closure_inter_closedPoints_eq_closure hZc.isLocallyClosed, isIrreducible_iff_closure]
  have hsubs : (Z ∩ closedPoints Y).Subsingleton := hdisc.subsingleton_of_isPreirreducible hirr.isPreirreducible
  have h1 : Z ∩ closedPoints Y = {x} := hsubs.eq_singleton_of_mem ⟨hxZ, hxc⟩
  calc Z = closure Z := hZc.closure_eq.symm
    _ = closure (Z ∩ closedPoints Y) :=
        (JacobsonSpace.closure_inter_closedPoints_eq_closure hZc.isLocallyClosed).symm
    _ = {x} := by rw [h1, hxc.closure_eq]

end FiniteStabiliserSketch

open FiniteStabiliserSketch in
theorem solution
    (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of k))
    [IsProper t] [IsIntegral X] [GrpObj (Over.mk t)] [IsCommMonObj (Over.mk t)]
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L)
    (hsq : ∀ x y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t,
      Nonempty (
        (Scheme.Modules.pullback (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ x)).left).obj L ⊗
        (Scheme.Modules.pullback (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ y)).left).obj L ≅
        (Scheme.Modules.pullback (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ (x * y))).left).obj L ⊗
        L))
    (θ : 𝟙_ X.Modules ⟶ L)
    (hK : Set.Finite {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t |
        ∀ z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t,
          Scheme.Modules.pullbackSection z.left θ = 0 ↔ Scheme.Modules.pullbackSection (z * x).left θ = 0})
    {N : ℕ} (𝔓 : (L.tensorPow 3).ProjPresentation t N) :
    IsFinite 𝔓.toProj := by

  haveI : IsProper (𝔓.toProj ≫ ProjSpace.π k N) := by rw [𝔓.toProj_π]; infer_instance
  haveI : IsProper 𝔓.toProj := IsProper.of_comp 𝔓.toProj (ProjSpace.π k N)

  haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace t

  by_contra hfin
  have hnlqf : ¬ LocallyQuasiFinite 𝔓.toProj := fun h => hfin (IsFinite.of_isProper_of_locallyQuasiFinite _)

  obtain ⟨x, hxc, hx⟩ : ∃ x : X, IsClosed ({x} : Set X) ∧ ¬ 𝔓.toProj.QuasiFiniteAt x := by
    have hne : ((𝔓.toProj.quasiFiniteLocus : Set X)ᶜ).Nonempty := by
      rw [Set.nonempty_compl]
      intro htop
      apply hnlqf
      rw [← Scheme.Hom.quasiFiniteLocus_eq_top_iff]
      exact TopologicalSpace.Opens.ext (htop.trans TopologicalSpace.Opens.coe_top.symm)
    haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace t
    obtain ⟨x, hx, hxc⟩ := IsClosed.exists_closed_singleton (𝔓.toProj.quasiFiniteLocus.isOpen.isClosed_compl) hne
    exact ⟨x, hxc, fun h => hx (Scheme.Hom.mem_quasiFiniteLocus.mpr h)⟩

  obtain ⟨Z, hZc, hZi, hxZ, hZne, hZfib⟩ :=
    Scheme.Hom.exists_isClosed_irreducible_subset_fiber_of_not_quasiFiniteAt 𝔓.toProj x hx
  have hyc : IsClosed ({𝔓.toProj.base x} : Set _) := by
    have := (𝔓.toProj.isClosedMap) _ hxc
    rwa [Set.image_singleton] at this
  have hZy : Z ⊆ 𝔓.toProj.base ⁻¹' {𝔓.toProj.base x} := by rwa [hyc.closure_eq] at hZfib

  obtain ⟨z, hz⟩ := AlgebraicGeometry.exists_over_hom_base_closedPoint_eq_of_isClosed_singleton k t x hxc

  set D : Set X := ((Scheme.Modules.zeroSchemeIdeal θ).support : Set X) with hD
  have hDc : IsClosed D := (Scheme.Modules.zeroSchemeIdeal θ).support.isClosed

  have hdich : ∀ a b : Pt t,
      Z ⊆ ((T t a).base ⁻¹' D ∪ (T t b).base ⁻¹' D ∪ (T t (a * b)⁻¹).base ⁻¹' D) ∨
        Disjoint Z ((T t a).base ⁻¹' D ∪ (T t b).base ⁻¹' D ∪ (T t (a * b)⁻¹).base ⁻¹' D) := by
    intro a b
    obtain ⟨s, hs⟩ := Scheme.Modules.exists_hom_tensorPow_three_support_zeroSchemeIdeal_eq k t L hL hsq θ a b
    have h3 := Scheme.Modules.ProjPresentation.subset_support_zeroSchemeIdeal_or_disjoint k t (L.tensorPow 3)
      (hL.tensorPow 3) 𝔓 Z hZc hZi (𝔓.toProj.base x) hyc hZy s
    rw [hs] at h3
    exact h3

  have hvan : ∀ w : Pt t, Scheme.Modules.pullbackSection w.left θ = 0 ↔ pt t w ∈ D := fun w =>
    hL.pullbackSection_eq_zero_iff_mem_support θ w.left

  have hstab : ∀ z' : Pt t, pt t z' ∈ Z → ∀ w : Pt t, pt t w ∈ D ↔ pt t (w * (z⁻¹ * z')) ∈ D := by
    intro z' hz' w
    by_cases hDu : D = Set.univ
    · simp [hDu]
    exact Scheme.forall_mem_iff_of_subset_union_preimage_or_disjoint k t D hDc hDu Z hZc hZi hdich z z'
      (hz ▸ hxZ) hz' w

  have hsub : Z ∩ closedPoints X ⊆
      (fun κ : Pt t => pt t (z * κ)) ''
        {x : Pt t | ∀ w : Pt t,
          Scheme.Modules.pullbackSection w.left θ = 0 ↔ Scheme.Modules.pullbackSection (w * x).left θ = 0} := by
    rintro x' ⟨hx'Z, hx'c⟩
    obtain ⟨z', hz'⟩ :=
      AlgebraicGeometry.exists_over_hom_base_closedPoint_eq_of_isClosed_singleton k t x' hx'c
    have hz'Z : pt t z' ∈ Z := by rw [show pt t z' = x' from hz']; exact hx'Z
    refine ⟨z⁻¹ * z', fun w => (hvan w).trans ((hstab z' hz'Z w).trans (hvan _).symm), ?_⟩
    show pt t (z * (z⁻¹ * z')) = x'
    rw [mul_inv_cancel_left]
    exact hz'
  have hZfin : (Z ∩ closedPoints X).Finite := (hK.image _).subset hsub

  exact hZne (eq_singleton_of_finite_inter_closedPoints hZc hZi hZfin hxZ hxc)
end S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_isFinite_toProj_of_finite_setOf_forall_pullbackSection_eq_zero_iff_monoidalV2
end FermatProofs
end
section
attribute [-instance] PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback
attribute [-simp] PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry

open scoped CategoryTheory.MonObj

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.Scheme.Modules.ProjPresentation.isFinite_toProj_of_finite_setOf_forall_pullbackSection_eq_zero_iff_monoidalV2
    (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of k))
    [IsProper t] [IsIntegral X] [GrpObj (Over.mk t)] [IsCommMonObj (Over.mk t)]
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L)
    (hsq : ∀ x y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t,
      Nonempty (
        (Scheme.Modules.pullback (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ x)).left).obj L ⊗
        (Scheme.Modules.pullback (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ y)).left).obj L ≅
        (Scheme.Modules.pullback (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ (x * y))).left).obj L ⊗
        L))
    (θ : 𝟙_ X.Modules ⟶ L)
    (hK : Set.Finite {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t |
        ∀ z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t,
          Scheme.Modules.pullbackSection z.left θ = 0 ↔ Scheme.Modules.pullbackSection (z * x).left θ = 0})
    {N : ℕ} (𝔓 : (L.tensorPow 3).ProjPresentation t N) :
    IsFinite 𝔓.toProj := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_isFinite_toProj_of_finite_setOf_forall_pullbackSection_eq_zero_iff_monoidalV2.solution
end
