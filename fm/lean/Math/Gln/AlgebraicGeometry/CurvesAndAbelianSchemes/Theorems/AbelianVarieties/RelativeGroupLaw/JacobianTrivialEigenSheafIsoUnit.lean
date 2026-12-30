import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativePicardZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.RelativeGroupLaw
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawKernel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawTranslation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.MultiplicationEigensections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.Constructions
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.OfModules
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheafOfModules.MonoidalLocalization
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.TensorPower
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.SectionsTensorBasic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.Functor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.AffineCriterion
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.IsoOfFramesMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_nonempty_iso_tensorUnit_of_hom_eigenSubdatum_one_of_bijective_smul_eigenOne

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian"

universe u

namespace TrivialEigenSheaf

p2m_open "AlgebraicGeometry.OModulePresheaf Opposite"

variable {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
  (L : RelativeGroupLaw R f) (n : ℕ)
  (hG : ∀ x ∈ L.torsionSubset (𝟙 (Spec (CommRingCat.of R))) n, L.translate x ≫ L.schemeNsmul n = L.schemeNsmul n)
  (N : A.Modules)
  (ψ : OModulePresheaf.Hom (L.eigenSubpresheaf n hG 1) (OModulePresheaf.ofModules f N))

noncomputable def sec (U : A.Opens) : Γ(N, U) := ψ.app U (L.eigenOne n hG U)

theorem eigenOne_res {U V : A.Opens} (h : V ≤ U) :
    (L.eigenSubpresheaf n hG 1).res h (L.eigenOne n hG U) = L.eigenOne n hG V :=
  Subtype.ext (map_one (A.presheaf.map
    (homOfLE ((TopologicalSpace.Opens.map (L.schemeNsmul n).base).monotone h)).op).hom)

theorem map_sec {U V : A.Opens} (h : V ≤ U) :
    N.presheaf.map (homOfLE h).op (sec L n hG N ψ U) = sec L n hG N ψ V := by
  have hnat := ψ.naturality_apply h (L.eigenOne n hG U)
  rw [eigenOne_res] at hnat
  exact hnat.symm

theorem isFrameOn_sec
    (φ : OModulePresheaf.Hom (OModulePresheaf.ofModules f N) (L.eigenSubpresheaf n hG 1))
    (h : ∀ (U : A.Opens) (s : (L.eigenSubpresheaf n hG 1).obj U), φ.app U (ψ.app U s) = s)
    (h' : ∀ (U : A.Opens) (s : (OModulePresheaf.ofModules f N).obj U), ψ.app U (φ.app U s) = s)
    (hone : ∀ U : A.affineOpens, Function.Bijective (fun a : Γ(A, U.1) => a • L.eigenOne n hG U.1)) :
    Scheme.Modules.IsFrameOn (sec L n hG N ψ ⊤) ⊤ := by
  apply AlgebraicGeometry.Scheme.Modules.isFrameOn_of_forall_affineOpens_bijective_smul
  intro W hW
  have e : N.presheaf.map (homOfLE hW).op (sec L n hG N ψ ⊤) = sec L n hG N ψ W.1 := map_sec L n hG N ψ hW
  simp only [e]
  have hψ : Function.Bijective (ψ.app W.1) :=
    Function.bijective_iff_has_inverse.2 ⟨φ.app W.1, fun s => h W.1 s, fun s => h' W.1 s⟩
  have hcomp : (fun a : Γ(A, W.1) => a • sec L n hG N ψ W.1) =
      (ψ.app W.1) ∘ (fun a : Γ(A, W.1) => a • L.eigenOne n hG W.1) := by
    funext a
    exact (ψ.app_smul W.1 a (L.eigenOne n hG W.1)).symm
  rw [hcomp]
  exact hψ.comp (hone W)

noncomputable def secFamily : N.sections :=
  PresheafOfModules.sectionsMk (fun U => sec L n hG N ψ U.unop) fun {U V} i => by
    have : i = (homOfLE (i.unop.le)).op := rfl
    rw [this]
    exact map_sec L n hG N ψ i.unop.le

noncomputable def mu : 𝟙_ (A.Modules) ⟶ N := N.unitHomEquiv.symm (secFamily L n hG N ψ)

theorem mu_app_unitSection :
    (mu L n hG N ψ).app ⊤ (Scheme.Modules.unitSection ⊤) = sec L n hG N ψ ⊤ := by
  have h1 := SheafOfModules.unitHomEquiv_apply_coe N (mu L n hG N ψ) (op ⊤)
  rw [mu, Equiv.apply_symm_apply] at h1

  exact h1.symm

end TrivialEigenSheaf

theorem solution
    {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f) (n : ℕ)
    (hG : ∀ x ∈ L.torsionSubset (𝟙 (Spec (CommRingCat.of R))) n, L.translate x ≫ L.schemeNsmul n = L.schemeNsmul n)
    (N : A.Modules)
    (φ : OModulePresheaf.Hom (OModulePresheaf.ofModules f N) (L.eigenSubpresheaf n hG 1))
    (ψ : OModulePresheaf.Hom (L.eigenSubpresheaf n hG 1) (OModulePresheaf.ofModules f N))
    (h : ∀ (U : A.Opens) (s : (L.eigenSubpresheaf n hG 1).obj U), φ.app U (ψ.app U s) = s)
    (h' : ∀ (U : A.Opens) (s : (OModulePresheaf.ofModules f N).obj U), ψ.app U (φ.app U s) = s)
    (hone : ∀ U : A.affineOpens, Function.Bijective (fun a : Γ(A, U.1) => a • L.eigenOne n hG U.1)) :
    Nonempty (N ≅ 𝟙_ (A.Modules)) := by
  haveI : IsIso (TrivialEigenSheaf.mu L n hG N ψ) :=
    AlgebraicGeometry.Scheme.Modules.isIso_of_isFrameOn_of_iSup_eq_top_monoidalV2 (TrivialEigenSheaf.mu L n hG N ψ)
      (fun _ : PUnit.{u + 1} => (⊤ : A.Opens)) iSup_const
      (fun _ => Scheme.Modules.unitSection ⊤) (fun _ => TrivialEigenSheaf.sec L n hG N ψ ⊤)
      (fun _ => Scheme.Modules.isFrameOn_unitSection ⊤) (fun _ => TrivialEigenSheaf.isFrameOn_sec L n hG N ψ φ h h' hone)
      (fun _ => TrivialEigenSheaf.mu_app_unitSection L n hG N ψ)
  exact ⟨(asIso (TrivialEigenSheaf.mu L n hG N ψ)).symm⟩
end S_GoodReductionJacobian_RelativeGroupLaw_nonempty_iso_tensorUnit_of_hom_eigenSubdatum_one_of_bijective_smul_eigenOne
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.RelativeGroupLaw.nonempty_iso_tensorUnit_of_hom_eigenSubpresheaf_one_of_bijective_smul_eigenOne
    {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f) (n : ℕ)
    (hG : ∀ x ∈ L.torsionSubset (𝟙 (Spec (CommRingCat.of R))) n, L.translate x ≫ L.schemeNsmul n = L.schemeNsmul n)
    (N : A.Modules)
    (φ : OModulePresheaf.Hom (OModulePresheaf.ofModules f N) (L.eigenSubpresheaf n hG 1))
    (ψ : OModulePresheaf.Hom (L.eigenSubpresheaf n hG 1) (OModulePresheaf.ofModules f N))
    (h : ∀ (U : A.Opens) (s : (L.eigenSubpresheaf n hG 1).obj U), φ.app U (ψ.app U s) = s)
    (h' : ∀ (U : A.Opens) (s : (OModulePresheaf.ofModules f N).obj U), ψ.app U (φ.app U s) = s)
    (hone : ∀ U : A.affineOpens, Function.Bijective (fun a : Γ(A, U.1) => a • L.eigenOne n hG U.1)) :
    Nonempty (N ≅ 𝟙_ (A.Modules)) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_nonempty_iso_tensorUnit_of_hom_eigenSubdatum_one_of_bijective_smul_eigenOne.solution
end
