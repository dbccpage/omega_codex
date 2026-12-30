import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheafOfModules.MonoidalLocalization
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.ProjPresentation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.SectionsTensorBasic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.Basic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.TensorSectionsMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveEmbeddings.MorphismFromSections
section
namespace FermatProofs.S_AlgebraicGeometry_exists_eq_sum_mul_appLE_of_isSeparated_of_isAffineOpen

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct

namespace SeparatedAffineIntersection

theorem opHom_eq {X : Scheme.{u}} {A B : X.Opens} (i j : op A ⟶ op B) : i = j :=
  Quiver.Hom.unop_inj (Subsingleton.elim _ _)

theorem topIso_hom_homOfLE_appTop {X : Scheme.{u}} {U W : X.Opens} (e : W ≤ U) (a : Γ(X, U)) :
    W.topIso.hom ((X.homOfLE e).appTop (U.topIso.inv a)) = X.presheaf.map (homOfLE e).op a := by
  rw [Scheme.homOfLE_appTop]
  simp only [Scheme.Opens.topIso_hom, Scheme.Opens.topIso_inv]
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply]
  change (X.presheaf.map _ ≫ X.presheaf.map _ ≫ X.presheaf.map _) a = _
  rw [← X.presheaf.map_comp, ← X.presheaf.map_comp]
  exact congrArg (fun i => X.presheaf.map i a) (opHom_eq _ _)

theorem topIso_hom_resLE_appTop {X Y : Scheme.{u}} (g : X ⟶ Y) (V : Y.Opens) (W : X.Opens) (e : W ≤ g ⁻¹ᵁ V)
    (b : Γ(Y, V)) :
    W.topIso.hom ((g.resLE V W e).appTop (V.topIso.inv b)) = (g.appLE V W e).hom b := by
  rw [Scheme.Hom.appTop, Scheme.Hom.resLE_app_top]
  simp only [CommRingCat.comp_apply]
  rw [← CommRingCat.comp_apply V.topIso.inv, Iso.inv_hom_id, CommRingCat.id_apply,
    ← CommRingCat.comp_apply W.topIso.inv, Iso.inv_hom_id, CommRingCat.id_apply]

theorem exists_eq_specMap {A R : CommRingCat.{u}} (g : Spec A ⟶ Spec R) :
    ∃ θ : R ⟶ A, Spec.map θ = g := by
  refine ⟨(Scheme.ΓSpecIso R).inv ≫ g.appTop ≫ (Scheme.ΓSpecIso A).hom, ?_⟩
  have h := Scheme.toSpecΓ_naturality g
  rw [← SpecMap_ΓSpecIso_hom, ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp] at h
  rw [Spec.map_comp, ← h, Category.assoc, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id,
    Category.comp_id]

theorem main {R₀ : CommRingCat.{u}} {X Y : Scheme.{u}} (q : Y ⟶ Spec R₀) [IsSeparated q]
    (g : X ⟶ Y) (U : X.Opens) (hU : IsAffineOpen U) (V : Y.Opens) (hV : IsAffineOpen V)
    (c : Γ(X, U ⊓ g ⁻¹ᵁ V)) :
    ∃ (n : ℕ) (a : Fin n → Γ(X, U)) (b : Fin n → Γ(Y, V)),
      c = ∑ k, (X.presheaf.map (homOfLE (inf_le_left : U ⊓ g ⁻¹ᵁ V ≤ U)).op).hom (a k) *
            (g.appLE V (U ⊓ g ⁻¹ᵁ V) inf_le_right).hom (b k) := by
  classical
  set A : CommRingCat.{u} := Γ(X, U) with hA
  set B : CommRingCat.{u} := Γ(Y, V) with hB

  obtain ⟨θU, hθU⟩ := exists_eq_specMap ((hU.fromSpec ≫ g) ≫ q)
  obtain ⟨θV, hθV⟩ := exists_eq_specMap (hV.fromSpec ≫ q)
  letI algA : Algebra R₀ A := θU.hom.toAlgebra
  letI algB : Algebra R₀ B := θV.hom.toAlgebra
  have eU : (hU.fromSpec ≫ g) ≫ q = Spec.map (CommRingCat.ofHom (algebraMap R₀ A)) := by
    rw [← hθU]; rfl
  have eV : hV.fromSpec ≫ q = Spec.map (CommRingCat.ofHom (algebraMap R₀ B)) := by
    rw [← hθV]; rfl

  have hP0 : IsPullback (X.homOfLE (inf_le_left : U ⊓ g ⁻¹ᵁ V ≤ U)) (g.resLE V (U ⊓ g ⁻¹ᵁ V) inf_le_right)
      (U.ι ≫ g) V.ι := by
    have s := isPullback_opens_inf U (g ⁻¹ᵁ V)
    have t := (isPullback_morphismRestrict g V).flip
    exact s.paste_vert t
  have hP : IsPullback (X.homOfLE (inf_le_left : U ⊓ g ⁻¹ᵁ V ≤ U) ≫ hU.isoSpec.hom)
      (g.resLE V (U ⊓ g ⁻¹ᵁ V) inf_le_right ≫ hV.isoSpec.hom) (hU.fromSpec ≫ g) hV.fromSpec :=
    hP0.of_iso (Iso.refl _) hU.isoSpec hV.isoSpec (Iso.refl _)
      (by simp) (by simp) (by simp [IsAffineOpen.isoSpec_hom]) (by simp [IsAffineOpen.isoSpec_hom])

  set ψ := pullback.mapDesc (hU.fromSpec ≫ g) hV.fromSpec q with hψ
  haveI : IsClosedImmersion ψ := inferInstance
  set F : ↑(U ⊓ g ⁻¹ᵁ V) ⟶ Spec (.of (A ⊗[R₀] B)) :=
    hP.isoPullback.hom ≫ ψ ≫ (pullback.congrHom eU eV).hom ≫ (pullbackSpecIso R₀ A B).hom with hF
  haveI hFci : IsClosedImmersion F := inferInstance
  obtain ⟨-, hsurj⟩ := IsClosedImmersion.isAffine_surjective_of_isAffine F

  have hF1 : F ≫ Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) =
      X.homOfLE inf_le_left ≫ hU.isoSpec.hom := by
    rw [hF, hψ]
    simp only [Category.assoc, pullbackSpecIso_hom_fst, pullback.congrHom_hom,
      pullback.lift_fst, pullback.lift_fst_assoc, Category.comp_id, IsPullback.isoPullback_hom_fst]
  have hF2 : F ≫ Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := R₀) (A := A) (B := B) : B →+* A ⊗[R₀] B)) =
      g.resLE V (U ⊓ g ⁻¹ᵁ V) inf_le_right ≫ hV.isoSpec.hom := by
    rw [hF, hψ]
    simp only [Category.assoc, pullbackSpecIso_hom_snd, pullback.congrHom_hom,
      pullback.lift_snd, pullback.lift_snd_assoc, Category.comp_id, IsPullback.isoPullback_hom_snd]

  set Φ : A ⊗[R₀] B →+* Γ(X, U ⊓ g ⁻¹ᵁ V) :=
    ((Scheme.ΓSpecIso (.of (A ⊗[R₀] B))).inv ≫ F.appTop ≫ (U ⊓ g ⁻¹ᵁ V).topIso.hom).hom with hΦ
  have hΦU : ∀ a : A, Φ (a ⊗ₜ[R₀] (1 : B)) = X.presheaf.map (homOfLE inf_le_left).op a := by
    intro a
    have h1 : (Scheme.ΓSpecIso (.of (A ⊗[R₀] B))).inv (a ⊗ₜ[R₀] (1 : B)) =
        (Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom)).appTop
          ((Scheme.ΓSpecIso A).inv a) := by
      rw [← CommRingCat.comp_apply (Scheme.ΓSpecIso A).inv, ← Scheme.ΓSpecIso_inv_naturality,
        CommRingCat.comp_apply]
      rfl
    have h2 : F.appTop ((Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom)).appTop
          ((Scheme.ΓSpecIso A).inv a)) = (X.homOfLE inf_le_left).appTop (hU.isoSpec.hom.appTop ((Scheme.ΓSpecIso A).inv a)) := by
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hF1, Scheme.Hom.comp_appTop,
        CommRingCat.comp_apply]
    have h3 : hU.isoSpec.hom.appTop ((Scheme.ΓSpecIso A).inv a) = U.topIso.inv a := by
      rw [IsAffineOpen.isoSpec_hom_appTop, CommRingCat.comp_apply, ← CommRingCat.comp_apply (Scheme.ΓSpecIso A).inv,
        Iso.inv_hom_id, CommRingCat.id_apply]
    simp only [hΦ, CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
    rw [h1, h2, h3]
    exact topIso_hom_homOfLE_appTop _ a
  have hΦV : ∀ b : B, Φ ((1 : A) ⊗ₜ[R₀] b) = (g.appLE V (U ⊓ g ⁻¹ᵁ V) inf_le_right).hom b := by
    intro b
    have h1 : (Scheme.ΓSpecIso (.of (A ⊗[R₀] B))).inv ((1 : A) ⊗ₜ[R₀] b) =
        (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := R₀) (A := A) (B := B) : B →+* A ⊗[R₀] B))).appTop
          ((Scheme.ΓSpecIso B).inv b) := by
      rw [← CommRingCat.comp_apply (Scheme.ΓSpecIso B).inv, ← Scheme.ΓSpecIso_inv_naturality,
        CommRingCat.comp_apply]
      rfl
    have h2 : F.appTop ((Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := R₀) (A := A) (B := B) : B →+* A ⊗[R₀] B))).appTop
          ((Scheme.ΓSpecIso B).inv b)) =
        (g.resLE V (U ⊓ g ⁻¹ᵁ V) inf_le_right).appTop (hV.isoSpec.hom.appTop ((Scheme.ΓSpecIso B).inv b)) := by
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hF2, Scheme.Hom.comp_appTop,
        CommRingCat.comp_apply]
    have h3 : hV.isoSpec.hom.appTop ((Scheme.ΓSpecIso B).inv b) = V.topIso.inv b := by
      rw [IsAffineOpen.isoSpec_hom_appTop, CommRingCat.comp_apply, ← CommRingCat.comp_apply (Scheme.ΓSpecIso B).inv,
        Iso.inv_hom_id, CommRingCat.id_apply]
    simp only [hΦ, CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
    rw [h1, h2, h3]
    exact topIso_hom_resLE_appTop g V _ _ b

  obtain ⟨s, hs⟩ := hsurj ((U ⊓ g ⁻¹ᵁ V).topIso.inv c)
  set t : A ⊗[R₀] B := (Scheme.ΓSpecIso (.of (A ⊗[R₀] B))).hom s with ht
  have hc : Φ t = c := by
    simp only [hΦ, ht, CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
    rw [← CommRingCat.comp_apply (Scheme.ΓSpecIso _).hom, Iso.hom_inv_id, CommRingCat.id_apply, hs,
      ← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply]
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset t
  refine ⟨S.card, fun i => (S.equivFin.symm i).1.1, fun i => (S.equivFin.symm i).1.2, ?_⟩
  rw [← hc, hS, map_sum]
  rw [← Finset.sum_coe_sort S]
  rw [← Fintype.sum_equiv S.equivFin.symm
    (fun i => (X.presheaf.map (homOfLE (inf_le_left : U ⊓ g ⁻¹ᵁ V ≤ U)).op).hom (S.equivFin.symm i).1.1 *
      (g.appLE V (U ⊓ g ⁻¹ᵁ V) inf_le_right).hom (S.equivFin.symm i).1.2)
    (fun p => Φ (p.1.1 ⊗ₜ[R₀] p.1.2)) ?_]
  intro i
  rw [← hΦU, ← hΦV, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

end SeparatedAffineIntersection

theorem solution
    {R : Type u} [CommRing R] {X Y : Scheme.{u}} (q : Y ⟶ Spec (CommRingCat.of R)) [IsSeparated q]
    (g : X ⟶ Y) (U : X.Opens) (hU : IsAffineOpen U) (V : Y.Opens) (hV : IsAffineOpen V)
    (t : Γ(X, U ⊓ g ⁻¹ᵁ V)) :
    ∃ (n : ℕ) (a : Fin n → Γ(X, U)) (b : Fin n → Γ(Y, V)),
      t = ∑ k, (X.presheaf.map (homOfLE (inf_le_left : U ⊓ g ⁻¹ᵁ V ≤ U)).op).hom (a k) *
            (g.appLE V (U ⊓ g ⁻¹ᵁ V) inf_le_right).hom (b k) :=
  SeparatedAffineIntersection.main q g U hU V hV t
end S_AlgebraicGeometry_exists_eq_sum_mul_appLE_of_isSeparated_of_isAffineOpen
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

theorem AlgebraicGeometry.exists_eq_sum_mul_appLE_of_isSeparated_of_isAffineOpen
    {R : Type u} [CommRing R] {X Y : Scheme.{u}} (q : Y ⟶ Spec (CommRingCat.of R)) [IsSeparated q]
    (g : X ⟶ Y) (U : X.Opens) (hU : IsAffineOpen U) (V : Y.Opens) (hV : IsAffineOpen V)
    (t : Γ(X, U ⊓ g ⁻¹ᵁ V)) :
    ∃ (n : ℕ) (a : Fin n → Γ(X, U)) (b : Fin n → Γ(Y, V)),
      t = ∑ k, (X.presheaf.map (homOfLE (inf_le_left : U ⊓ g ⁻¹ᵁ V ≤ U)).op).hom (a k) *
            (g.appLE V (U ⊓ g ⁻¹ᵁ V) inf_le_right).hom (b k) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_eq_sum_mul_appLE_of_isSeparated_of_isAffineOpen.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ClosedImmersionBySections_tensor_of_projPresentation_monoidalV2

namespace AlgebraicGeometry p2m_export "AlgebraicGeometry" "Scheme.Hom.map_appLE Scheme.Opens.topIso_inv Surjective IsAffineHom.of_comp HasAffineProperty HasAffineProperty.iff_of_iSup_eq_top IsProper Scheme.Hom Proj.basicOpenIsoSpec Proj.basicOpenIsoAway IsFinite Scheme.Hom.image_preimage_eq_opensRange_inf IsAffine Scheme.preimage_basicOpen Spec Scheme.Hom.id_appTop Spec.map Proj.basicOpenToSpec Scheme.ΓSpecIso_inv_naturality Scheme Proj.awayι Scheme.mem_basicOpen'' Scheme.Hom.appTop Scheme.Hom.comp_appLE Proj.mem_basicOpen Scheme.Hom.comp_appTop Proj IsClosedImmersion IsSeparated IsFinite.iff_isProper_and_isAffineHom isAffineOpen_top isAffineHom_diagonal_iff Proj.stalkIso' Proj.basicOpenIsoSpec_inv_ι IsProper.of_comp Proj.isAffineOpen_basicOpen Proj.basicOpen IsAffineOpen Scheme.Modules Scheme.Hom.preimage_iSup Scheme.Opens Scheme.Hom.appLE_map Scheme.Hom.app_eq_appLE Proj.iSup_basicOpen_eq_top Scheme.Opens.ι_image_top Scheme.Hom.comp_preimage IsAffineHom Scheme.Opens.ι_appTop Proj.awayToSection Proj.basicOpenToSpec_app_top Proj.basicOpenIsoSpec_hom Scheme.Modules.map_smul Scheme.Opens.opensRange_ι ProjectiveSpectrum.Proj.awayToSection_germ morphismRestrict_appLE Scheme.ΓSpecIso Scheme.Modules.ClosedImmersionBySections ProjSpace.π ProjSpace.irrelevant_le_span_X ProjSpace.X_mem_one ProjSpace.awayι_comp_π ProjSpace.ratio ProjSpace.ratio_self ProjSpace.adjoin_range_ratio Scheme.Modules.tensorSections Scheme.Modules.tensorSections_smul_left Scheme.Modules.tensorSections_smul_right Scheme.Modules.map_homOfLE_tensorSections Scheme.Modules.IsFrameOn Scheme.Modules.IsFrameOn.tensorSections_monoidalV2 Scheme.Modules.exists_projPresentation_of_iSup_eq_top exists_eq_sum_mul_appLE_of_isSeparated_of_isAffineOpen" namespace Scheme p2m_export "AlgebraicGeometry.Scheme" "Hom.map_appLE mem_basicOpen basicOpen_res Opens.topIso_inv basicOpen_of_isUnit Hom mk Γ Hom.image_preimage_eq_opensRange_inf topIso preimage_basicOpen Hom.id_appTop ΓSpecIso_inv_naturality mem_basicOpen'' Hom.appTop Hom.comp_appLE Hom.comp_appTop affineOpens basicOpen Modules Hom.preimage_iSup Opens Hom.appLE_map Hom.app_eq_appLE Opens.ι_image_top Hom.comp_preimage Opens.ι_appTop Modules.map_smul Opens.opensRange_ι ΓSpecIso Modules.ClosedImmersionBySections Modules.tensorSections Modules.tensorSections_smul_left Modules.tensorSections_smul_right Modules.map_homOfLE_tensorSections Modules.IsFrameOn Modules.IsFrameOn.tensorSections_monoidalV2 Modules.exists_projPresentation_of_iSup_eq_top" namespace Modules p2m_export "AlgebraicGeometry.Scheme.Modules" "pullback presheaf Hom map_smul ProjPresentation FiniteBySections ClosedImmersionBySections tensorSections tensorSections_smul_left tensorSections_smul_right map_homOfLE_tensorSections IsFrameOn IsFrameOn.tensorSections_monoidalV2 exists_projPresentation_of_iSup_eq_top" namespace IsFrameOn p2m_export "AlgebraicGeometry.Scheme.Modules.IsFrameOn" "mono map tensorSections_monoidalV2" end AlgebraicGeometry.Scheme.Modules.IsFrameOn
namespace AlgebraicGeometry.Scheme.Modules.IsFrameOn
p2m_open_scoped "AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules.IsFrameOn" in
private alias _root_.AlgebraicGeometry.Scheme.Modules.IsFrameOn.tensorSections := AlgebraicGeometry.Scheme.Modules.IsFrameOn.tensorSections_monoidalV2

end AlgebraicGeometry.Scheme.Modules.IsFrameOn
p2m_export "" "AlgebraicGeometry.Scheme.Modules.IsFrameOn.tensorSections"
set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ClosedImmersionBySections_tensor_of_projPresentation_monoidalV2.AlgebraicGeometry Opposite TopologicalSpace"

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

noncomputable section

namespace SegreClosedImmersion

section KeyAlg

open MvPolynomial HomogeneousLocalization

theorem map_appTop_π_eq_awayToSection_algebraMap (k : Type u) [CommRing k] (n : ℕ) (i : Fin (n + 1)) (r : k) :
    (Proj (homogeneousSubmodule (Fin (n + 1)) k)).presheaf.map
        (homOfLE (le_top : Proj.basicOpen (homogeneousSubmodule (Fin (n + 1)) k) (X i) ≤ ⊤)).op
        ((ProjSpace.π k n).appTop ((Scheme.ΓSpecIso (.of k)).inv r))
      = Proj.awayToSection (homogeneousSubmodule (Fin (n + 1)) k) (X i)
          (algebraMap k (Away (homogeneousSubmodule (Fin (n + 1)) k) (X i)) r) := by

  let 𝒜 := homogeneousSubmodule (Fin (n + 1)) k
  let P := Proj 𝒜
  let D : P.Opens := Proj.basicOpen 𝒜 (X i)
  let e := Proj.basicOpenIsoSpec 𝒜 (X i) (ProjSpace.X_mem_one k n i) one_pos
  let x : Γ(Spec (.of k), ⊤) := (Scheme.ΓSpecIso (.of k)).inv r
  let am := algebraMap k (Away 𝒜 (X i))

  have h1 : (Proj.awayι 𝒜 (X i) (ProjSpace.X_mem_one k n i) one_pos).appTop ((ProjSpace.π k n).appTop x)
      = (Scheme.ΓSpecIso (.of (Away 𝒜 (X i)))).inv (am r) := by
    have h := ProjSpace.awayι_comp_π k n i
    have h' : ((ProjSpace.π k n).appTop ≫ (Proj.awayι 𝒜 (X i) (ProjSpace.X_mem_one k n i) one_pos).appTop) x
        = (Spec.map (CommRingCat.ofHom am)).appTop x := by
      rw [← Scheme.Hom.comp_appTop, h]
    rw [CommRingCat.comp_apply] at h'
    rw [h']
    have nat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom am)
    have nat' : ((CommRingCat.ofHom am) ≫ (Scheme.ΓSpecIso (.of (Away 𝒜 (X i)))).inv) r
        = ((Scheme.ΓSpecIso (.of k)).inv ≫ (Spec.map (CommRingCat.ofHom am)).appTop) r := by rw [nat]
    rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at nat'
    exact nat'.symm

  have h2 : ∀ y : Γ(P, ⊤), (Proj.awayι 𝒜 (X i) (ProjSpace.X_mem_one k n i) one_pos).appTop y
      = e.inv.appTop (D.topIso.inv (P.presheaf.map (homOfLE (le_top : D ≤ ⊤)).op y)) := by
    intro y
    rw [← Proj.basicOpenIsoSpec_inv_ι, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, Scheme.Opens.ι_appTop,
      Scheme.Opens.topIso_inv]
    congr 1

  have h3 : ∀ z : Γ(Spec (.of (Away 𝒜 (X i))), ⊤),
      e.hom.appTop z = D.topIso.inv (Proj.awayToSection 𝒜 (X i) ((Scheme.ΓSpecIso (.of (Away 𝒜 (X i)))).hom z)) := by
    intro z
    have := Proj.basicOpenToSpec_app_top 𝒜 (X i)
    rw [Proj.basicOpenIsoSpec_hom]
    change (Proj.basicOpenToSpec 𝒜 (X i)).app ⊤ z = _
    rw [this]
    rfl

  have h4 : ∀ w : Γ(↑D, ⊤), e.hom.appTop (e.inv.appTop w) = w := by
    intro w
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop]
    rfl

  have key : D.topIso.inv ((Proj (homogeneousSubmodule (Fin (n + 1)) k)).presheaf.map
        (homOfLE (le_top : Proj.basicOpen (homogeneousSubmodule (Fin (n + 1)) k) (X i) ≤ ⊤)).op
        ((ProjSpace.π k n).appTop ((Scheme.ΓSpecIso (.of k)).inv r)))
      = D.topIso.inv (Proj.awayToSection 𝒜 (X i) (am r)) := by
    have hx := h2 ((ProjSpace.π k n).appTop x)
    rw [h1] at hx

    have := congrArg (fun w => e.hom.appTop w) hx
    simp only [h4] at this
    rw [← this, h3]
    congr 2
    exact CategoryTheory.Iso.inv_hom_id_apply (Scheme.ΓSpecIso (.of (Away 𝒜 (X i)))) (am r)
  have hinj : Function.Injective (fun w => D.topIso.inv w) := fun a b hab => by
    have := congrArg (fun w => D.topIso.hom w) hab
    simpa only [CategoryTheory.Iso.inv_hom_id_apply] using this
  exact hinj key

theorem appLE_congr_hom {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) (U : Y.Opens) (V : X.Opens)
    (le : V ≤ f ⁻¹ᵁ U) : f.appLE U V le = g.appLE U V (h ▸ le) := by
  subst h; rfl

end KeyAlg

section Frame

variable {X : Scheme.{u}} {M : X.Modules} {W : X.Opens}

theorem map_homOfLE_refl (s : Γ(M, W)) : M.presheaf.map (homOfLE (le_refl W)).op s = s := by
  have : (homOfLE (le_refl W)).op = 𝟙 (op W) := Subsingleton.elim _ _
  rw [this, CategoryTheory.Functor.map_id]
  rfl

theorem smul_left_injective_of_isFrameOn {s : Γ(M, W)} (hs : Scheme.Modules.IsFrameOn s W) :
    Function.Injective fun g : Γ(X, W) => g • s := by
  have h := (hs (le_refl W) (le_refl W)).1
  simpa only [map_homOfLE_refl] using h

theorem smul_left_surjective_of_isFrameOn {s : Γ(M, W)} (hs : Scheme.Modules.IsFrameOn s W) :
    Function.Surjective fun g : Γ(X, W) => g • s := by
  have h := (hs (le_refl W) (le_refl W)).2
  simpa only [map_homOfLE_refl] using h

theorem isUnit_of_smul_frame_eq_frame {s t : Γ(M, W)} (hs : Scheme.Modules.IsFrameOn s W)
    (ht : Scheme.Modules.IsFrameOn t W) {c : Γ(X, W)} (hc : c • s = t) : IsUnit c := by
  obtain ⟨d, hd⟩ := smul_left_surjective_of_isFrameOn ht s
  change d • t = s at hd
  have h1 : (d * c) • s = (1 : Γ(X, W)) • s := by rw [mul_smul, hc, hd, one_smul]
  have h2 : d * c = 1 := smul_left_injective_of_isFrameOn hs h1
  exact isUnit_iff_exists_inv'.mpr ⟨d, h2⟩

theorem isFrameOn_map {U V : X.Opens} {s : Γ(M, U)} (hs : Scheme.Modules.IsFrameOn s V)
    (hWU : W ≤ U) (hWV : W ≤ V) :
    Scheme.Modules.IsFrameOn (M.presheaf.map (homOfLE hWU).op s) W :=
  (hs.map (homOfLE hWU)).mono hWV

end Frame

section OnePresentation

variable {R : Type u} [CommRing R] {X : Scheme.{u}} {f : X ⟶ Spec (.of R)}
  {M : X.Modules} {N : ℕ} (𝔓 : M.ProjPresentation f N)

abbrev PP (R : Type u) [CommRing R] (N : ℕ) : Scheme.{u} :=
  Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)

abbrev DD (R : Type u) [CommRing R] (N : ℕ) (i : Fin (N + 1)) : (PP R N).Opens :=
  Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (MvPolynomial.X i)

abbrev chart (i : Fin (N + 1)) : X.Opens := 𝔓.toProj ⁻¹ᵁ DD R N i

theorem iSup_standardOpen_eq_top : ⨆ i, DD R N i = ⊤ :=
  Proj.iSup_basicOpen_eq_top _ (fun i => MvPolynomial.X i) (ProjSpace.irrelevant_le_span_X R N)

theorem iSup_chart : ⨆ i, chart 𝔓 i = ⊤ := by
  rw [← Scheme.Hom.preimage_iSup, iSup_standardOpen_eq_top]
  rfl

theorem exists_mem_chart (x : X) : ∃ i, x ∈ chart 𝔓 i := by
  have hx : x ∈ (⨆ i, chart 𝔓 i) := by rw [iSup_chart]; trivial
  exact Opens.mem_iSup.mp hx

theorem isFrameOn_σ (i : Fin (N + 1)) : Scheme.Modules.IsFrameOn (𝔓.σ i) (chart 𝔓 i) :=
  fun _ _ hWV => 𝔓.frame i _ hWV

noncomputable def rfun (i j : Fin (N + 1)) : Γ(X, chart 𝔓 i) :=
  𝔓.toProj.app (DD R N i) (Proj.awayToSection _ (MvPolynomial.X i) (ProjSpace.ratio R N i j))

theorem ratioFunction_smul (i j : Fin (N + 1)) :
    rfun 𝔓 i j • M.presheaf.map (homOfLE (le_top : chart 𝔓 i ≤ ⊤)).op (𝔓.σ i) =
      M.presheaf.map (homOfLE (le_top : chart 𝔓 i ≤ ⊤)).op (𝔓.σ j) :=
  𝔓.app_ratio_smul i j

end OnePresentation

section ProjRatio

variable (R : Type u) [CommRing R] (N : ℕ)

theorem mem_standardOpen_of_isUnit_germ (i j : Fin (N + 1)) (p : PP R N) (hp : p ∈ DD R N i)
    (hu : IsUnit ((PP R N).presheaf.germ (DD R N i) p hp
      (Proj.awayToSection _ (MvPolynomial.X i) (ProjSpace.ratio R N i j)))) :
    p ∈ DD R N j := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R
  have hle : Submonoid.powers (MvPolynomial.X i : MvPolynomial (Fin (N + 1)) R) ≤
      p.asHomogeneousIdeal.toIdeal.primeCompl := Submonoid.powers_le.mpr hp

  have hgerm := ProjectiveSpectrum.Proj.awayToSection_germ 𝒜 (MvPolynomial.X i) p hp
  have hcomp : (PP R N).presheaf.germ (DD R N i) p hp
      (Proj.awayToSection 𝒜 (MvPolynomial.X i) (ProjSpace.ratio R N i j)) =
      (Proj.stalkIso' 𝒜 p).toCommRingCatIso.inv
        (HomogeneousLocalization.mapId 𝒜 hle (ProjSpace.ratio R N i j)) := by
    have := congrArg (fun φ => (φ : _ → _) (ProjSpace.ratio R N i j)) (congrArg (fun φ => φ.hom) hgerm)
    first
      | simpa using this
      | (have h' := this; simp at h' ⊢; exact h')
      | (have h' := this; simp at h'; exact h')
      | exact this
  rw [hcomp] at hu

  have hu' : IsUnit (HomogeneousLocalization.mapId 𝒜 hle (ProjSpace.ratio R N i j)) :=
    (isUnit_map_iff (Proj.stalkIso' 𝒜 p).symm _).mp hu

  rw [← HomogeneousLocalization.isUnit_iff_isUnit_val] at hu'
  have hval : (HomogeneousLocalization.mapId 𝒜 hle (ProjSpace.ratio R N i j)).val =
      Localization.mk (MvPolynomial.X j : MvPolynomial (Fin (N + 1)) R)
        ⟨MvPolynomial.X i ^ 1, hle ⟨1, rfl⟩⟩ := by
    rw [ProjSpace.ratio, HomogeneousLocalization.Away.mk, HomogeneousLocalization.mapId,
      HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk]
    rfl
  rw [hval, Localization.mk_eq_mk', IsLocalization.AtPrime.isUnit_mk'_iff] at hu'

  rw [Proj.mem_basicOpen]
  intro hmem
  exact hu' hmem

end ProjRatio

section OnePresentation2

variable {R : Type u} [CommRing R] {X : Scheme.{u}} {f : X ⟶ Spec (.of R)}
  {M : X.Modules} {N : ℕ} (𝔓 : M.ProjPresentation f N)

theorem mem_chart_of_isUnit_ratioFunction {i j : Fin (N + 1)} {O : X.Opens} (hO : O ≤ chart 𝔓 i) {x : X}
    (hx : x ∈ O) (hu : IsUnit (X.presheaf.map (homOfLE hO).op (rfun 𝔓 i j))) : x ∈ chart 𝔓 j := by
  have h1 : X.basicOpen (X.presheaf.map (homOfLE hO).op (rfun 𝔓 i j)) = O := X.basicOpen_of_isUnit hu
  have h2 : X.basicOpen (X.presheaf.map (homOfLE hO).op (rfun 𝔓 i j)) = O ⊓ X.basicOpen (rfun 𝔓 i j) :=
    X.basicOpen_res _ _
  have hx' : x ∈ X.basicOpen (rfun 𝔓 i j) := by
    have : x ∈ O ⊓ X.basicOpen (rfun 𝔓 i j) := by rw [← h2, h1]; exact hx
    exact this.2
  rw [rfun, ← Scheme.preimage_basicOpen] at hx'
  change 𝔓.toProj.base x ∈ (PP R N).basicOpen _ at hx'
  obtain ⟨hp, hunit⟩ := (Scheme.mem_basicOpen'' _ _ _).mp hx'
  exact mem_standardOpen_of_isUnit_germ R N i j (𝔓.toProj.base x) hp hunit

end OnePresentation2

section Restrict

variable {X : Scheme.{u}} {M : X.Modules} {U V W : X.Opens}

theorem modMap_map (h₁ : V ≤ U) (h₂ : W ≤ V) (s : Γ(M, U)) :
    M.presheaf.map (homOfLE h₂).op (M.presheaf.map (homOfLE h₁).op s) =
      M.presheaf.map (homOfLE (h₂.trans h₁)).op s := by
  rw [← CategoryTheory.comp_apply, ← Functor.map_comp]
  rfl

theorem ringMap_map (h₁ : V ≤ U) (h₂ : W ≤ V) (g : Γ(X, U)) :
    X.presheaf.map (homOfLE h₂).op (X.presheaf.map (homOfLE h₁).op g) =
      X.presheaf.map (homOfLE (h₂.trans h₁)).op g := by
  rw [← CategoryTheory.comp_apply, ← Functor.map_comp]
  rfl

theorem restrict_smul_eq (h₁ : V ≤ U) (h₂ : W ≤ V) {g : Γ(X, V)} {s t : Γ(M, U)}
    (h : g • M.presheaf.map (homOfLE h₁).op s = M.presheaf.map (homOfLE h₁).op t) :
    X.presheaf.map (homOfLE h₂).op g • M.presheaf.map (homOfLE (h₂.trans h₁)).op s =
      M.presheaf.map (homOfLE (h₂.trans h₁)).op t := by
  have := congrArg (M.presheaf.map (homOfLE h₂).op) h
  rw [Scheme.Modules.map_smul, modMap_map, modMap_map] at this
  exact this

end Restrict

section Two

variable {R : Type u} [CommRing R] {X : Scheme.{u}} {f : X ⟶ Spec (.of R)}
  {L M : X.Modules} {N N' : ℕ} (𝔓 : L.ProjPresentation f N) (𝔔 : M.ProjPresentation f N')

abbrev KK (N N' : ℕ) : ℕ := N * N' + N + N'

theorem segreDim_succ (N N' : ℕ) : (N + 1) * (N' + 1) = KK N N' + 1 := by
  simp only [KK]; ring

def idx (N N' : ℕ) : Fin (KK N N' + 1) ≃ Fin (N + 1) × Fin (N' + 1) :=
  (finCongr (segreDim_succ N N').symm).trans finProdFinEquiv.symm

def ρ (k : Fin (KK N N' + 1)) : Γ(L ⊗ M, ⊤) :=
  Scheme.Modules.tensorSections (𝔓.σ (idx N N' k).1) (𝔔.σ (idx N N' k).2)

abbrev WW (k : Fin (KK N N' + 1)) : X.Opens := chart 𝔓 (idx N N' k).1 ⊓ chart 𝔔 (idx N N' k).2

theorem iSup_productChart_eq_top : ⨆ k, WW 𝔓 𝔔 k = ⊤ := by
  refine top_le_iff.mp fun x _ => Opens.mem_iSup.mpr ?_
  obtain ⟨i, hi⟩ := exists_mem_chart 𝔓 x
  obtain ⟨j, hj⟩ := exists_mem_chart 𝔔 x
  refine ⟨(idx N N').symm (i, j), ?_⟩
  change x ∈ chart 𝔓 (idx N N' ((idx N N').symm (i, j))).1 ⊓ chart 𝔔 (idx N N' ((idx N N').symm (i, j))).2
  rw [Equiv.apply_symm_apply]
  exact ⟨hi, hj⟩

theorem exists_mem_productChart (x : X) : ∃ k, x ∈ WW 𝔓 𝔔 k := by
  have hx : x ∈ (⨆ k, WW 𝔓 𝔔 k) := by rw [iSup_productChart_eq_top]; trivial
  exact Opens.mem_iSup.mp hx

theorem isFrameOn_ρ (k : Fin (KK N N' + 1)) : Scheme.Modules.IsFrameOn (ρ 𝔓 𝔔 k) (WW 𝔓 𝔔 k) :=
  Scheme.Modules.IsFrameOn.tensorSections ((isFrameOn_σ 𝔓 _).mono inf_le_left)
    ((isFrameOn_σ 𝔔 _).mono inf_le_right)

theorem exists_segre :
    ∃ 𝔖 : (L ⊗ M).ProjPresentation f (KK N N'), 𝔖.σ = ρ 𝔓 𝔔 ∧ ∀ k, WW 𝔓 𝔔 k ≤ chart 𝔖 k :=
  Scheme.Modules.exists_projPresentation_of_iSup_eq_top f (L ⊗ M) (KK N N') (ρ 𝔓 𝔔) (WW 𝔓 𝔔)
    (iSup_productChart_eq_top 𝔓 𝔔) (fun k _ hV => isFrameOn_ρ 𝔓 𝔔 k le_top hV)

theorem map_ρ (k : Fin (KK N N' + 1)) (O : X.Opens) :
    (L ⊗ M).presheaf.map (homOfLE (le_top : O ≤ ⊤)).op (ρ 𝔓 𝔔 k) =
      Scheme.Modules.tensorSections (L.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op (𝔓.σ (idx N N' k).1))
        (M.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op (𝔔.σ (idx N N' k).2)) :=
  Scheme.Modules.map_homOfLE_tensorSections _ _ _

variable {𝔓 𝔔}

theorem chart_segre_le (𝔖 : (L ⊗ M).ProjPresentation f (KK N N')) (hσ : 𝔖.σ = ρ 𝔓 𝔔)
    (hW : ∀ k, WW 𝔓 𝔔 k ≤ chart 𝔖 k) (k : Fin (KK N N' + 1)) : chart 𝔖 k ≤ WW 𝔓 𝔔 k := by
  intro x hx
  obtain ⟨k', hk'⟩ := exists_mem_productChart 𝔓 𝔔 x

  set i := (idx N N' k).1 with hi
  set j := (idx N N' k).2 with hj
  set i' := (idx N N' k').1 with hi'
  set j' := (idx N N' k').2 with hj'

  let O : X.Opens := chart 𝔖 k ⊓ WW 𝔓 𝔔 k'
  have hxO : x ∈ O := ⟨hx, hk'⟩
  have hO_k : O ≤ chart 𝔖 k := inf_le_left
  have hO_k' : O ≤ chart 𝔖 k' := inf_le_right.trans (hW k')
  have hO_i' : O ≤ chart 𝔓 i' := inf_le_right.trans inf_le_left
  have hO_j' : O ≤ chart 𝔔 j' := inf_le_right.trans inf_le_right

  have fk : Scheme.Modules.IsFrameOn ((L ⊗ M).presheaf.map (homOfLE (le_top : O ≤ ⊤)).op (ρ 𝔓 𝔔 k)) O := by
    have h := isFrameOn_σ 𝔖 k
    rw [hσ] at h
    exact isFrameOn_map h le_top hO_k
  have fk' : Scheme.Modules.IsFrameOn ((L ⊗ M).presheaf.map (homOfLE (le_top : O ≤ ⊤)).op (ρ 𝔓 𝔔 k')) O := by
    have h := isFrameOn_σ 𝔖 k'
    rw [hσ] at h
    exact isFrameOn_map h le_top hO_k'

  have hc : X.presheaf.map (homOfLE hO_k').op (rfun 𝔖 k' k) •
      (L ⊗ M).presheaf.map (homOfLE (le_top : O ≤ ⊤)).op (ρ 𝔓 𝔔 k') =
      (L ⊗ M).presheaf.map (homOfLE (le_top : O ≤ ⊤)).op (ρ 𝔓 𝔔 k) := by
    have h := ratioFunction_smul 𝔖 k' k
    rw [hσ] at h
    exact restrict_smul_eq le_top hO_k' h
  have hunit : IsUnit (X.presheaf.map (homOfLE hO_k').op (rfun 𝔖 k' k)) :=
    isUnit_of_smul_frame_eq_frame fk' fk hc

  have ha : X.presheaf.map (homOfLE hO_i').op (rfun 𝔓 i' i) •
      L.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op (𝔓.σ i') =
      L.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op (𝔓.σ i) :=
    restrict_smul_eq le_top hO_i' (ratioFunction_smul 𝔓 i' i)
  have hb : X.presheaf.map (homOfLE hO_j').op (rfun 𝔔 j' j) •
      M.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op (𝔔.σ j') =
      M.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op (𝔔.σ j) :=
    restrict_smul_eq le_top hO_j' (ratioFunction_smul 𝔔 j' j)
  have hab : (X.presheaf.map (homOfLE hO_i').op (rfun 𝔓 i' i) * X.presheaf.map (homOfLE hO_j').op (rfun 𝔔 j' j)) •
      (L ⊗ M).presheaf.map (homOfLE (le_top : O ≤ ⊤)).op (ρ 𝔓 𝔔 k') =
      (L ⊗ M).presheaf.map (homOfLE (le_top : O ≤ ⊤)).op (ρ 𝔓 𝔔 k) := by
    rw [map_ρ, map_ρ, ← hi, ← hj, ← hi', ← hj', ← ha, ← hb, Scheme.Modules.tensorSections_smul_left,
      Scheme.Modules.tensorSections_smul_right, ← mul_smul, mul_comm]

  have hcab : X.presheaf.map (homOfLE hO_k').op (rfun 𝔖 k' k) =
      X.presheaf.map (homOfLE hO_i').op (rfun 𝔓 i' i) * X.presheaf.map (homOfLE hO_j').op (rfun 𝔔 j' j) :=
    smul_left_injective_of_isFrameOn fk' (hc.trans hab.symm)
  rw [hcab] at hunit
  exact ⟨mem_chart_of_isUnit_ratioFunction 𝔓 hO_i' hxO (isUnit_of_mul_isUnit_left hunit),
    mem_chart_of_isUnit_ratioFunction 𝔔 hO_j' hxO (isUnit_of_mul_isUnit_right hunit)⟩

variable (𝔓 𝔔)

theorem isSeparated_of_isFinite (hφ : IsFinite 𝔓.toProj) : IsSeparated f := by
  rw [← 𝔓.toProj_π]
  infer_instance

theorem isProper_of_isFinite (hφ : IsFinite 𝔓.toProj) : IsProper f := by
  rw [← 𝔓.toProj_π]
  infer_instance

theorem isAffineOpen_inf (hφ : IsFinite 𝔓.toProj) {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    IsAffineOpen (U ⊓ V) := by
  haveI := isSeparated_of_isFinite 𝔓 hφ
  have hd : IsAffineHom (pullback.diagonal f) := inferInstance
  exact isAffineHom_diagonal_iff.mp hd ⊤ (isAffineOpen_top _) U le_top V le_top hU hV

theorem isAffineOpen_standardOpen (R : Type u) [CommRing R] (N : ℕ) (i : Fin (N + 1)) : IsAffineOpen (DD R N i) :=
  Proj.isAffineOpen_basicOpen _ (MvPolynomial.X i) (ProjSpace.X_mem_one R N i) one_pos

theorem isAffineOpen_chart (hφ : IsFinite 𝔓.toProj) (i : Fin (N + 1)) : IsAffineOpen (chart 𝔓 i) :=
  (isAffineOpen_standardOpen R N i).preimage 𝔓.toProj

theorem isAffineOpen_chart_inf_chart (hφ : IsFinite 𝔓.toProj) (i : Fin (N + 1)) (j : Fin (N' + 1)) :
    IsAffineOpen (chart 𝔓 i ⊓ chart 𝔔 j) := by
  have hU : IsAffineOpen (chart 𝔓 i) := isAffineOpen_chart 𝔓 hφ i
  haveI : IsAffine (chart 𝔓 i) := hU
  haveI : IsAffineHom (((chart 𝔓 i).ι ≫ 𝔔.toProj) ≫ ProjSpace.π R N') := inferInstance
  haveI : IsAffineHom ((chart 𝔓 i).ι ≫ 𝔔.toProj) := IsAffineHom.of_comp _ (ProjSpace.π R N')
  have h1 : IsAffineOpen (((chart 𝔓 i).ι ≫ 𝔔.toProj) ⁻¹ᵁ DD R N' j) := (isAffineOpen_standardOpen R N' j).preimage _
  have h2 : IsAffineOpen ((chart 𝔓 i).ι ''ᵁ (((chart 𝔓 i).ι ≫ 𝔔.toProj) ⁻¹ᵁ DD R N' j)) :=
    h1.image_of_isOpenImmersion (chart 𝔓 i).ι
  have heq : (chart 𝔓 i).ι ''ᵁ (((chart 𝔓 i).ι ≫ 𝔔.toProj) ⁻¹ᵁ DD R N' j) = chart 𝔓 i ⊓ chart 𝔔 j := by
    rw [Scheme.Hom.comp_preimage, Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  rwa [heq] at h2

theorem finiteBySections_tensor (𝔔 : M.ProjPresentation f N') (hφ : IsFinite 𝔓.toProj) :
    (L ⊗ M).FiniteBySections f := by
  obtain ⟨𝔖, hσ, hW⟩ := exists_segre 𝔓 𝔔
  refine ⟨_, 𝔖, ?_⟩
  rw [IsFinite.iff_isProper_and_isAffineHom]
  constructor
  · haveI : IsProper (𝔖.toProj ≫ ProjSpace.π R (KK N N')) := by
      rw [𝔖.toProj_π]
      exact isProper_of_isFinite 𝔓 hφ
    exact IsProper.of_comp 𝔖.toProj (ProjSpace.π R (KK N N'))
  · rw [HasAffineProperty.iff_of_iSup_eq_top (P := @IsAffineHom)
      (fun k => (⟨DD R (KK N N') k, isAffineOpen_standardOpen R (KK N N') k⟩ : (PP R (KK N N')).affineOpens))
      (iSup_standardOpen_eq_top (R := R) (N := KK N N'))]
    intro k
    change IsAffineOpen (chart 𝔖 k)
    have heq : chart 𝔖 k = WW 𝔓 𝔔 k := le_antisymm (chart_segre_le 𝔖 hσ hW k) (hW k)
    rw [heq]
    exact isAffineOpen_chart_inf_chart 𝔓 𝔔 hφ _ _

theorem ratioFunction_segre_eq (𝔖 : (L ⊗ M).ProjPresentation f (KK N N')) (hσ : 𝔖.σ = ρ 𝔓 𝔔)
    (hW : ∀ k, WW 𝔓 𝔔 k ≤ chart 𝔖 k) (k : Fin (KK N N' + 1)) (i' : Fin (N + 1)) (j' : Fin (N' + 1)) :
    rfun 𝔖 k ((idx N N').symm (i', j')) =
      X.presheaf.map (homOfLE ((chart_segre_le 𝔖 hσ hW k).trans inf_le_left)).op (rfun 𝔓 (idx N N' k).1 i') *
      X.presheaf.map (homOfLE ((chart_segre_le 𝔖 hσ hW k).trans inf_le_right)).op (rfun 𝔔 (idx N N' k).2 j') := by
  set i := (idx N N' k).1 with hi
  set j := (idx N N' k).2 with hj
  set k' := (idx N N').symm (i', j') with hk'
  have hi' : i' = (idx N N' k').1 := by rw [hk', Equiv.apply_symm_apply]
  have hj' : j' = (idx N N' k').2 := by rw [hk', Equiv.apply_symm_apply]
  let O : X.Opens := chart 𝔖 k
  have hO_i : O ≤ chart 𝔓 i := (chart_segre_le 𝔖 hσ hW k).trans inf_le_left
  have hO_j : O ≤ chart 𝔔 j := (chart_segre_le 𝔖 hσ hW k).trans inf_le_right
  have fk : Scheme.Modules.IsFrameOn ((L ⊗ M).presheaf.map (homOfLE (le_top : O ≤ ⊤)).op (ρ 𝔓 𝔔 k)) O := by
    have h := isFrameOn_σ 𝔖 k
    rw [hσ] at h
    exact isFrameOn_map h le_top le_rfl
  have hc : rfun 𝔖 k k' • (L ⊗ M).presheaf.map (homOfLE (le_top : O ≤ ⊤)).op (ρ 𝔓 𝔔 k) =
      (L ⊗ M).presheaf.map (homOfLE (le_top : O ≤ ⊤)).op (ρ 𝔓 𝔔 k') := by
    have h := ratioFunction_smul 𝔖 k k'
    rw [hσ] at h
    exact h
  have ha : X.presheaf.map (homOfLE hO_i).op (rfun 𝔓 i i') •
      L.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op (𝔓.σ i) =
      L.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op (𝔓.σ i') :=
    restrict_smul_eq le_top hO_i (ratioFunction_smul 𝔓 i i')
  have hb : X.presheaf.map (homOfLE hO_j).op (rfun 𝔔 j j') •
      M.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op (𝔔.σ j) =
      M.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op (𝔔.σ j') :=
    restrict_smul_eq le_top hO_j (ratioFunction_smul 𝔔 j j')
  have hab : (X.presheaf.map (homOfLE hO_i).op (rfun 𝔓 i i') * X.presheaf.map (homOfLE hO_j).op (rfun 𝔔 j j')) •
      (L ⊗ M).presheaf.map (homOfLE (le_top : O ≤ ⊤)).op (ρ 𝔓 𝔔 k) =
      (L ⊗ M).presheaf.map (homOfLE (le_top : O ≤ ⊤)).op (ρ 𝔓 𝔔 k') := by
    rw [map_ρ, map_ρ, ← hi, ← hj, ← hi', ← hj', ← ha, ← hb, Scheme.Modules.tensorSections_smul_left,
      Scheme.Modules.tensorSections_smul_right, ← mul_smul, mul_comm]
  exact smul_left_injective_of_isFrameOn fk (hc.trans hab.symm)

theorem appLE_awayToSection_algebraMap {M₀ : X.Modules} {n : ℕ} (𝔗 : M₀.ProjPresentation f n) (i : Fin (n + 1))
    (W : X.Opens) (hW : W ≤ chart 𝔗 i) (r : R) :
    (𝔗.toProj.appLE (DD R n i) W hW).hom
        (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X i)
          (algebraMap R _ r)) =
      (f.appLE ⊤ W le_top).hom ((Scheme.ΓSpecIso (.of R)).inv r) := by
  rw [← map_appTop_π_eq_awayToSection_algebraMap R n i r, ← CommRingCat.comp_apply, Scheme.Hom.map_appLE,
    appLE_congr_hom 𝔗.toProj_π.symm ⊤ W le_top, Scheme.Hom.comp_appLE]
  rfl

theorem awayToSection_surjective (R : Type u) [CommRing R] (n : ℕ) (i : Fin (n + 1)) :
    Function.Surjective (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X i)).hom := by
  let e := Proj.basicOpenIsoAway (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X i)
    (ProjSpace.X_mem_one R n i) one_pos
  intro s
  refine ⟨e.inv.hom s, ?_⟩
  change (e.inv ≫ e.hom).hom s = s
  rw [e.inv_hom_id]
  rfl

theorem ratioFun_self {M₀ : X.Modules} {n : ℕ} (𝔗 : M₀.ProjPresentation f n) (i : Fin (n + 1)) : rfun 𝔗 i i = 1 := by
  rw [rfun, ProjSpace.ratio_self, map_one, map_one]

theorem ratioFun_fst_eq_segre (𝔖 : (L ⊗ M).ProjPresentation f (KK N N')) (hσ : 𝔖.σ = ρ 𝔓 𝔔)
    (hW : ∀ k, WW 𝔓 𝔔 k ≤ chart 𝔖 k) (k : Fin (KK N N' + 1)) (i' : Fin (N + 1)) :
    X.presheaf.map (homOfLE ((chart_segre_le 𝔖 hσ hW k).trans inf_le_left)).op (rfun 𝔓 (idx N N' k).1 i') =
      rfun 𝔖 k ((idx N N').symm (i', (idx N N' k).2)) := by
  rw [ratioFunction_segre_eq 𝔓 𝔔 𝔖 hσ hW k i' (idx N N' k).2, ratioFun_self, map_one, mul_one]

theorem ratioFun_snd_eq_segre (𝔖 : (L ⊗ M).ProjPresentation f (KK N N')) (hσ : 𝔖.σ = ρ 𝔓 𝔔)
    (hW : ∀ k, WW 𝔓 𝔔 k ≤ chart 𝔖 k) (k : Fin (KK N N' + 1)) (j' : Fin (N' + 1)) :
    X.presheaf.map (homOfLE ((chart_segre_le 𝔖 hσ hW k).trans inf_le_right)).op (rfun 𝔔 (idx N N' k).2 j') =
      rfun 𝔖 k ((idx N N').symm ((idx N N' k).1, j')) := by
  rw [ratioFunction_segre_eq 𝔓 𝔔 𝔖 hσ hW k (idx N N' k).1 j', ratioFun_self, map_one, one_mul]

theorem appLE_segre_surjective (𝔔 : M.ProjPresentation f N') (hφ : IsClosedImmersion 𝔓.toProj)
    (𝔖 : (L ⊗ M).ProjPresentation f (KK N N')) (hσ : 𝔖.σ = ρ 𝔓 𝔔)
    (hW : ∀ k, WW 𝔓 𝔔 k ≤ chart 𝔖 k) (k : Fin (KK N N' + 1)) :
    Function.Surjective (𝔖.toProj.appLE (DD R (KK N N') k) (chart 𝔖 k) le_rfl).hom := by
  classical
  set i := (idx N N' k).1 with hi
  set j := (idx N N' k).2 with hj
  let W : X.Opens := chart 𝔖 k
  have hWi : W ≤ chart 𝔓 i := (chart_segre_le 𝔖 hσ hW k).trans inf_le_left
  have hWj : W ≤ chart 𝔔 j := (chart_segre_le 𝔖 hσ hW k).trans inf_le_right
  let S : Subring Γ(X, W) := RingHom.range (𝔖.toProj.appLE (DD R (KK N N') k) W le_rfl).hom

  have hS : ∀ k', rfun 𝔖 k k' ∈ S := fun k' => ⟨_, by rw [rfun, Scheme.Hom.app_eq_appLE]⟩

  have hSa : ∀ i', X.presheaf.map (homOfLE hWi).op (rfun 𝔓 i i') ∈ S := by
    intro i'
    rw [show X.presheaf.map (homOfLE hWi).op (rfun 𝔓 i i') = _ from ratioFun_fst_eq_segre 𝔓 𝔔 𝔖 hσ hW k i']
    exact hS _
  have hSb : ∀ j', X.presheaf.map (homOfLE hWj).op (rfun 𝔔 j j') ∈ S := by
    intro j'
    rw [show X.presheaf.map (homOfLE hWj).op (rfun 𝔔 j j') = _ from ratioFun_snd_eq_segre 𝔓 𝔔 𝔖 hσ hW k j']
    exact hS _

  have hSr : ∀ r : R, (f.appLE ⊤ W le_top).hom ((Scheme.ΓSpecIso (.of R)).inv r) ∈ S := fun r =>
    ⟨_, appLE_awayToSection_algebraMap 𝔖 k W le_rfl r⟩

  have hA : ∀ c, (𝔓.toProj.appLE (DD R N i) W hWi).hom c ∈ S := by
    intro c
    obtain ⟨x, rfl⟩ := awayToSection_surjective R N i c
    have hx : x ∈ Algebra.adjoin R (Set.range (ProjSpace.ratio R N i)) := by
      rw [ProjSpace.adjoin_range_ratio]; trivial
    refine Algebra.adjoin_induction (p := fun x _ => (𝔓.toProj.appLE (DD R N i) W hWi).hom
      ((Proj.awayToSection _ (MvPolynomial.X i)).hom x) ∈ S) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i', rfl⟩
      have : (𝔓.toProj.appLE (DD R N i) W hWi).hom ((Proj.awayToSection _ (MvPolynomial.X i)).hom (ProjSpace.ratio R N i i')) =
          X.presheaf.map (homOfLE hWi).op (rfun 𝔓 i i') := by
        rw [rfun]; rfl
      rw [this]; exact hSa i'
    · intro r; rw [appLE_awayToSection_algebraMap 𝔓 i W hWi r]; exact hSr r
    · intro x y _ _ hx hy; rw [map_add, map_add]; exact S.add_mem hx hy
    · intro x y _ _ hx hy; rw [map_mul, map_mul]; exact S.mul_mem hx hy
  have hB : ∀ b, (𝔔.toProj.appLE (DD R N' j) W hWj).hom b ∈ S := by
    intro b
    obtain ⟨y, rfl⟩ := awayToSection_surjective R N' j b
    have hy : y ∈ Algebra.adjoin R (Set.range (ProjSpace.ratio R N' j)) := by
      rw [ProjSpace.adjoin_range_ratio]; trivial
    refine Algebra.adjoin_induction (p := fun y _ => (𝔔.toProj.appLE (DD R N' j) W hWj).hom
      ((Proj.awayToSection _ (MvPolynomial.X j)).hom y) ∈ S) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨j', rfl⟩
      have : (𝔔.toProj.appLE (DD R N' j) W hWj).hom ((Proj.awayToSection _ (MvPolynomial.X j)).hom (ProjSpace.ratio R N' j j')) =
          X.presheaf.map (homOfLE hWj).op (rfun 𝔔 j j') := by
        rw [rfun]; rfl
      rw [this]; exact hSb j'
    · intro r; rw [appLE_awayToSection_algebraMap 𝔔 j W hWj r]; exact hSr r
    · intro x y _ _ hx hy; rw [map_add, map_add]; exact S.add_mem hx hy
    · intro x y _ _ hx hy; rw [map_mul, map_mul]; exact S.mul_mem hx hy

  haveI : IsSeparated (ProjSpace.π R N') := inferInstance
  intro t

  have hWW : W ≤ WW 𝔓 𝔔 k := chart_segre_le 𝔖 hσ hW k
  obtain ⟨n, a, b, hab⟩ := AlgebraicGeometry.exists_eq_sum_mul_appLE_of_isSeparated_of_isAffineOpen (ProjSpace.π R N') 𝔔.toProj
    (chart 𝔓 i) (isAffineOpen_chart 𝔓 inferInstance i) (DD R N' j) (isAffineOpen_standardOpen R N' j)
    (X.presheaf.map (homOfLE (hW k)).op t)
  have ht : t = X.presheaf.map (homOfLE hWW).op (X.presheaf.map (homOfLE (hW k)).op t) := by
    rw [ringMap_map]
    have : (homOfLE (hWW.trans (hW k))).op = 𝟙 (op W) := Subsingleton.elim _ _
    rw [this, X.presheaf.map_id]; rfl
  show t ∈ S
  rw [ht, hab, map_sum]
  refine S.sum_mem fun m _ => ?_
  rw [map_mul, ringMap_map, ← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
  refine S.mul_mem ?_ (hB (b m))
  obtain ⟨c, hc⟩ := 𝔓.toProj.app_surjective (DD R N i) (isAffineOpen_standardOpen R N i) (a m)
  rw [← hc]
  exact hA c

theorem closedImmersionBySections_tensor (𝔔 : M.ProjPresentation f N') (hφ : IsClosedImmersion 𝔓.toProj) :
    (L ⊗ M).ClosedImmersionBySections f := by
  obtain ⟨𝔖, hσ, hW⟩ := exists_segre 𝔓 𝔔
  refine ⟨_, 𝔖, ?_⟩
  have hφf : IsFinite 𝔓.toProj := inferInstance
  rw [HasAffineProperty.iff_of_iSup_eq_top (P := @IsClosedImmersion)
    (fun k => (⟨DD R (KK N N') k, isAffineOpen_standardOpen R (KK N N') k⟩ : (PP R (KK N N')).affineOpens))
    (iSup_standardOpen_eq_top (R := R) (N := KK N N'))]
  intro k
  have heq : chart 𝔖 k = WW 𝔓 𝔔 k := le_antisymm (chart_segre_le 𝔖 hσ hW k) (hW k)
  refine ⟨?_, ?_⟩
  · change IsAffineOpen (chart 𝔖 k)
    rw [heq]
    exact isAffineOpen_chart_inf_chart 𝔓 𝔔 hφf _ _
  · have hs := appLE_segre_surjective 𝔓 𝔔 hφ 𝔖 hσ hW k
    have key : ∀ (U' : (PP R (KK N N')).Opens) (W' : X.Opens) (e : W' ≤ 𝔖.toProj ⁻¹ᵁ U'),
        U' = DD R (KK N N') k → W' = chart 𝔖 k → Function.Surjective (𝔖.toProj.appLE U' W' e).hom := by
      rintro _ _ _ rfl rfl; exact hs
    change Function.Surjective ((𝔖.toProj ∣_ DD R (KK N N') k).appTop).hom
    rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE, morphismRestrict_appLE]
    exact key _ _ _ (Scheme.Opens.ι_image_top _) (Scheme.Opens.ι_image_top _)

end Two

end SegreClosedImmersion

end

theorem solution
    {R : Type u} [CommRing R] {X : Scheme.{u}} {f : X ⟶ Spec (.of R)}
    {L M : X.Modules} (hL : L.ClosedImmersionBySections f) {N' : ℕ} (𝔓 : M.ProjPresentation f N') :
    (L ⊗ M).ClosedImmersionBySections f := by
  obtain ⟨N, 𝔔, hφ⟩ := hL
  exact SegreClosedImmersion.closedImmersionBySections_tensor 𝔔 𝔓 hφ
end S_AlgebraicGeometry_Scheme_Modules_ClosedImmersionBySections_tensor_of_projPresentation_monoidalV2
end FermatProofs
end
section
attribute [-simp] AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

theorem AlgebraicGeometry.Scheme.Modules.ClosedImmersionBySections.tensor_of_projPresentation_monoidalV2
    {R : Type u} [CommRing R] {X : Scheme.{u}} {f : X ⟶ Spec (.of R)}
    {L M : X.Modules} (hL : L.ClosedImmersionBySections f) {N' : ℕ} (𝔓 : M.ProjPresentation f N') :
    (L ⊗ M).ClosedImmersionBySections f := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ClosedImmersionBySections_tensor_of_projPresentation_monoidalV2.solution
end
