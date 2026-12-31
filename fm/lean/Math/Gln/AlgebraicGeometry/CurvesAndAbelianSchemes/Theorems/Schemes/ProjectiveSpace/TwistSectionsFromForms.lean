import Mathlib
import Gln.ForMathlib.Compatibility.Statements
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.Basic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.StandardCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.TwistingSheaf
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.CechTwist
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.CechGradedModule
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpaceCech.DifferentialSquareZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpaceCech.SectionMapInjective
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpaceCech.SerreVanishing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpaceCech.PresentationKernelFinite
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.FormsToTwistSections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.TwistModuleFinitelyGenerated
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpaceCech.CohomologyOfSaturatedMap
section
namespace FermatProofs.S_AlgebraicGeometry_ProjSpace_exists_twistObj_top_forall_res_eq_of_mem_H0_twist

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

namespace TwistSectionGluing

variable {A : Type u} [CommRing A] {n : ℕ} {Z : Scheme.{u}}
  (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)) [IsAffineHom ι]

def single (a : Fin (n + 1)) : (ProjSpace.stdCoverPullback ι).Idx 0 :=
  ⟨fun _ => ⟨a⟩, fun x y h => absurd h (by omega)⟩

theorem eq_single (s : (ProjSpace.stdCoverPullback ι).Idx 0) : s = single ι (s.1 0).down := by
  apply Subtype.ext
  funext k
  have hk : k = 0 := Fin.ext (by omega)
  subst hk
  rfl

theorem inter_single (a : Fin (n + 1)) :
    (ProjSpace.stdCoverPullback ι).inter (single ι a) = ProjSpace.pullbackChart ι a := by
  apply le_antisymm
  · refine (Scheme.OrderedAffineCover.inter_le _ _ 0).trans ?_
    rw [ProjSpace.stdCoverPullback_U, ProjSpace.stdCover_U, ProjSpace.pullbackChart_eq]
    exact le_rfl
  · refine le_iInf fun t => ?_
    rw [ProjSpace.stdCoverPullback_U, ProjSpace.stdCover_U, ProjSpace.pullbackChart_eq]
    exact le_rfl

def pair (a b : Fin (n + 1)) (hab : a < b) : (ProjSpace.stdCoverPullback ι).Idx 1 :=
  ⟨fun j => if j = 0 then ⟨a⟩ else ⟨b⟩, by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    have hi : i = 0 := Fin.ext (by omega)
    subst hi
    show (⟨a⟩ : ULift (Fin (n + 1))) < ⟨b⟩
    exact hab⟩

theorem face_pair_zero (a b : Fin (n + 1)) (hab : a < b) :
    (ProjSpace.stdCoverPullback ι).face (pair ι a b hab) 0 = single ι b := by
  apply Subtype.ext; funext k
  have hk : k = 0 := Fin.ext (by omega)
  subst hk; rfl

theorem face_pair_one (a b : Fin (n + 1)) (hab : a < b) :
    (ProjSpace.stdCoverPullback ι).face (pair ι a b hab) 1 = single ι a := by
  apply Subtype.ext; funext k
  have hk : k = 0 := Fin.ext (by omega)
  subst hk; rfl

theorem inter_single_inf_le_inter_pair (a b : Fin (n + 1)) (hab : a < b) :
    (ProjSpace.stdCoverPullback ι).inter (single ι a) ⊓ (ProjSpace.stdCoverPullback ι).inter (single ι b)
      ≤ (ProjSpace.stdCoverPullback ι).inter (pair ι a b hab) := by
  refine le_iInf fun t => ?_
  show _ ≤ (ProjSpace.stdCoverPullback ι).U (if t = 0 then ⟨a⟩ else ⟨b⟩)
  split_ifs
  · exact inf_le_left.trans ((Scheme.OrderedAffineCover.inter_le _ (single ι a) 0).trans le_rfl)
  · exact inf_le_right.trans ((Scheme.OrderedAffineCover.inter_le _ (single ι b) 0).trans le_rfl)

end TwistSectionGluing

open TwistSectionGluing in
set_option maxHeartbeats 3200000 in
theorem solution
    {A : Type u} [CommRing A] {n : ℕ} {Z : Scheme.{u}}
    (φ : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)) [IsAffineHom φ] (m : ℕ)
    (c : (ProjSpace.twist (φ ≫ ProjSpace.π A n) φ m).cochain (ProjSpace.stdCoverPullback φ) 0)
    (hc : c ∈ (ProjSpace.twist (φ ≫ ProjSpace.π A n) φ m).H0 (ProjSpace.stdCoverPullback φ)) :
    ∃ g : ProjSpace.twistObj (φ ≫ ProjSpace.π A n) φ m ⊤,
      ∀ s : (ProjSpace.stdCoverPullback φ).Idx 0,
        (ProjSpace.twist (φ ≫ ProjSpace.π A n) φ m).res (le_top : (ProjSpace.stdCoverPullback φ).inter s ≤ ⊤) g = c s := by
  classical

  have hC : ∀ (i : Fin (n + 1)) (s₁ s₂ : (ProjSpace.stdCoverPullback φ).Idx 0), s₁ = s₂ → ∀ (W : Z.Opens)
      (h₁ : W ≤ (ProjSpace.stdCoverPullback φ).inter s₁ ⊓ ProjSpace.pullbackChart φ i) (h₂ : W ≤ (ProjSpace.stdCoverPullback φ).inter s₂ ⊓ ProjSpace.pullbackChart φ i),
      ProjSpace.restrictFun h₁ ((c s₁).val i) = ProjSpace.restrictFun h₂ ((c s₂).val i) := by
    rintro i s₁ s₂ rfl W h₁ h₂; rfl

  have hcyc : ∀ (t : (ProjSpace.stdCoverPullback φ).Idx 1) (i : Fin (n + 1)) (W : Z.Opens) (hW : W ≤ (ProjSpace.stdCoverPullback φ).inter t ⊓ ProjSpace.pullbackChart φ i),
      ProjSpace.restrictFun (hW.trans (inf_le_inf_right _ ((ProjSpace.stdCoverPullback φ).inter_le_inter_face t 0))) ((c ((ProjSpace.stdCoverPullback φ).face t 0)).val i)
        = ProjSpace.restrictFun (hW.trans (inf_le_inf_right _ ((ProjSpace.stdCoverPullback φ).inter_le_inter_face t 1))) ((c ((ProjSpace.stdCoverPullback φ).face t 1)).val i) := by
    intro t i W hW
    have h0 : (ProjSpace.twist (φ ≫ ProjSpace.π A n) φ m).d (ProjSpace.stdCoverPullback φ) 0 c t = 0 := by
      rw [LinearMap.mem_ker.mp hc]; rfl
    rw [OModulePresheaf.d_apply, Fin.sum_univ_two] at h0
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, add_neg_eq_zero] at h0

    have h1 := congrArg (fun g : ProjSpace.twistObj (φ ≫ ProjSpace.π A n) φ m ((ProjSpace.stdCoverPullback φ).inter t) => g.val i) h0
    simp only [ProjSpace.twist_res_val] at h1
    have h2 := congrArg (ProjSpace.restrictFun hW) h1
    rw [ProjSpace.restrictFun_restrictFun, ProjSpace.restrictFun_restrictFun] at h2
    exact h2

  have hcov : ∀ (V : Z.Opens) (i : Fin (n + 1)), V ⊓ ProjSpace.pullbackChart φ i ≤ ⨆ s : (ProjSpace.stdCoverPullback φ).Idx 0, ((ProjSpace.stdCoverPullback φ).inter s ⊓ ProjSpace.pullbackChart φ i) := by
    intro V i x hx
    have hx' : x ∈ (⊤ : Z.Opens) := trivial
    rw [← (ProjSpace.stdCoverPullback φ).iSup_eq_top, TopologicalSpace.Opens.mem_iSup] at hx'
    obtain ⟨a, ha⟩ := hx'
    rw [TopologicalSpace.Opens.mem_iSup]
    refine ⟨single φ a.down, ?_⟩
    refine ⟨?_, hx.2⟩
    rw [inter_single, ProjSpace.pullbackChart_eq]
    rw [ProjSpace.stdCoverPullback_U, ProjSpace.stdCover_U] at ha
    exact ha

  have hcompat : ∀ (i : Fin (n + 1)) (s s' : (ProjSpace.stdCoverPullback φ).Idx 0) (W : Z.Opens)
      (h : W ≤ (ProjSpace.stdCoverPullback φ).inter s ⊓ ProjSpace.pullbackChart φ i) (h' : W ≤ (ProjSpace.stdCoverPullback φ).inter s' ⊓ ProjSpace.pullbackChart φ i),
      ProjSpace.restrictFun h ((c s).val i) = ProjSpace.restrictFun h' ((c s').val i) := by
    intro i s s' W h h'
    have hs := eq_single φ s
    have hs' := eq_single φ s'
    rcases lt_trichotomy (s.1 0).down (s'.1 0).down with hlt | heq | hgt
    ·
      let t := pair φ _ _ hlt
      have hWt : W ≤ (ProjSpace.stdCoverPullback φ).inter t ⊓ ProjSpace.pullbackChart φ i := by
        refine le_inf ?_ (h.trans inf_le_right)
        refine (le_inf (h.trans inf_le_left) (h'.trans inf_le_left)).trans ?_
        rw [hs, hs']
        exact inter_single_inf_le_inter_pair φ _ _ hlt
      have e0 : (ProjSpace.stdCoverPullback φ).face t 0 = s' := (face_pair_zero φ _ _ hlt).trans hs'.symm
      have e1 : (ProjSpace.stdCoverPullback φ).face t 1 = s := (face_pair_one φ _ _ hlt).trans hs.symm
      rw [hC i s _ e1.symm W h (hWt.trans (inf_le_inf_right _ ((ProjSpace.stdCoverPullback φ).inter_le_inter_face t 1))),
        hC i s' _ e0.symm W h' (hWt.trans (inf_le_inf_right _ ((ProjSpace.stdCoverPullback φ).inter_le_inter_face t 0)))]
      exact (hcyc t i W hWt).symm
    ·
      have : s = s' := by rw [hs, hs', heq]
      exact hC i s s' this W h h'
    · let t := pair φ _ _ hgt
      have hWt : W ≤ (ProjSpace.stdCoverPullback φ).inter t ⊓ ProjSpace.pullbackChart φ i := by
        refine le_inf ?_ (h.trans inf_le_right)
        refine (le_inf (h'.trans inf_le_left) (h.trans inf_le_left)).trans ?_
        rw [hs, hs']
        exact inter_single_inf_le_inter_pair φ _ _ hgt
      have e0 : (ProjSpace.stdCoverPullback φ).face t 0 = s := (face_pair_zero φ _ _ hgt).trans hs.symm
      have e1 : (ProjSpace.stdCoverPullback φ).face t 1 = s' := (face_pair_one φ _ _ hgt).trans hs'.symm
      rw [hC i s _ e0.symm W h (hWt.trans (inf_le_inf_right _ ((ProjSpace.stdCoverPullback φ).inter_le_inter_face t 0))),
        hC i s' _ e1.symm W h' (hWt.trans (inf_le_inf_right _ ((ProjSpace.stdCoverPullback φ).inter_le_inter_face t 1)))]
      exact hcyc t i W hWt

  have hglue : ∀ i : Fin (n + 1), ∃ gi : Γ(Z, (⊤ : Z.Opens) ⊓ ProjSpace.pullbackChart φ i),
      ∀ s : (ProjSpace.stdCoverPullback φ).Idx 0, ProjSpace.restrictFun (inf_le_inf_right (ProjSpace.pullbackChart φ i) le_top :
        (ProjSpace.stdCoverPullback φ).inter s ⊓ ProjSpace.pullbackChart φ i ≤ (⊤ : Z.Opens) ⊓ ProjSpace.pullbackChart φ i) gi = (c s).val i := by
    intro i
    have := Z.sheaf.existsUnique_gluing' (fun s : (ProjSpace.stdCoverPullback φ).Idx 0 => (ProjSpace.stdCoverPullback φ).inter s ⊓ ProjSpace.pullbackChart φ i)
      ((⊤ : Z.Opens) ⊓ ProjSpace.pullbackChart φ i) (fun s => homOfLE (inf_le_inf_right (ProjSpace.pullbackChart φ i) le_top)) (hcov ⊤ i)
      (fun s => (c s).val i) (fun s s' => hcompat i s s' _ inf_le_left inf_le_right)
    obtain ⟨gi, hgi, -⟩ := this
    exact ⟨gi, hgi⟩
  choose gf hgf using hglue

  have hTC : ProjSpace.TwistCompatible φ m ⊤ gf := by
    intro i j
    apply Z.sheaf.eq_of_locally_eq' (fun s : (ProjSpace.stdCoverPullback φ).Idx 0 => ((ProjSpace.stdCoverPullback φ).inter s ⊓ ProjSpace.pullbackChart φ i) ⊓ ProjSpace.pullbackChart φ j)
      (((⊤ : Z.Opens) ⊓ ProjSpace.pullbackChart φ i) ⊓ ProjSpace.pullbackChart φ j)
      (fun s => homOfLE (inf_le_inf_right _ (inf_le_inf_right _ le_top)))
    ·
      intro x hx
      have := hcov ⊤ i ⟨hx.1.1, hx.1.2⟩
      rw [TopologicalSpace.Opens.mem_iSup] at this ⊢
      obtain ⟨s, hs⟩ := this
      exact ⟨s, hs, hx.2⟩
    · intro s
      show ProjSpace.restrictFun _ (ProjSpace.restrictFun _ (gf i)) =
        ProjSpace.restrictFun _ (ProjSpace.restrictFun _ (ProjSpace.frameUnit φ i j) ^ m * ProjSpace.restrictFun _ (gf j))
      rw [map_mul, map_pow, ProjSpace.restrictFun_restrictFun, ProjSpace.restrictFun_restrictFun,
        ProjSpace.restrictFun_restrictFun]
      have hi : ProjSpace.restrictFun ((inf_le_left.trans (inf_le_inf_right (ProjSpace.pullbackChart φ i) le_top)) :
          ((ProjSpace.stdCoverPullback φ).inter s ⊓ ProjSpace.pullbackChart φ i) ⊓ ProjSpace.pullbackChart φ j ≤ (⊤ : Z.Opens) ⊓ ProjSpace.pullbackChart φ i) (gf i)
          = ProjSpace.restrictFun inf_le_left ((c s).val i) := by
        rw [← hgf i s, ProjSpace.restrictFun_restrictFun]
      have hj : ProjSpace.restrictFun ((le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans
            (inf_le_inf_right (ProjSpace.pullbackChart φ j) le_top) :
          ((ProjSpace.stdCoverPullback φ).inter s ⊓ ProjSpace.pullbackChart φ i) ⊓ ProjSpace.pullbackChart φ j ≤ (⊤ : Z.Opens) ⊓ ProjSpace.pullbackChart φ j) (gf j)
          = ProjSpace.restrictFun (le_inf (inf_le_left.trans inf_le_left) inf_le_right) ((c s).val j) := by
        rw [← hgf j s, ProjSpace.restrictFun_restrictFun]
      rw [hi, hj]
      exact (c s).compat i j
  refine ⟨⟨gf, hTC⟩, fun s => ?_⟩
  apply ProjSpace.twistObj.ext
  funext i
  rw [ProjSpace.twist_res_val]
  exact hgf i s
end S_AlgebraicGeometry_ProjSpace_exists_twistObj_top_forall_res_eq_of_mem_H0_twist
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.ProjSpace.exists_twistObj_top_forall_res_eq_of_mem_H0_twist
    {A : Type u} [CommRing A] {n : ℕ} {Z : Scheme.{u}}
    (φ : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)) [IsAffineHom φ] (m : ℕ)
    (c : (ProjSpace.twist (φ ≫ ProjSpace.π A n) φ m).cochain (ProjSpace.stdCoverPullback φ) 0)
    (hc : c ∈ (ProjSpace.twist (φ ≫ ProjSpace.π A n) φ m).H0 (ProjSpace.stdCoverPullback φ)) :
    ∃ g : ProjSpace.twistObj (φ ≫ ProjSpace.π A n) φ m ⊤,
      ∀ s : (ProjSpace.stdCoverPullback φ).Idx 0,
        (ProjSpace.twist (φ ≫ ProjSpace.π A n) φ m).res (le_top : (ProjSpace.stdCoverPullback φ).inter s ≤ ⊤) g = c s := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_ProjSpace_exists_twistObj_top_forall_res_eq_of_mem_H0_twist.solution
end
section

namespace FermatProofs.S_ProjSpaceCech_GradedModule_Presentation_forall_H_zero_shift_eq_sec_mk_of_subsingleton_H_one

set_option autoImplicit false

universe u

namespace SESBody

open ProjSpaceCech ProjSpaceCech.GradedModule

variable {R : Type u} [CommRing R] {n : ℕ}

theorem secMap_mk {D₁ D₂ : GradedModule R n} (φ : GradedModule.Hom D₁ D₂) (I : Finset (Fin (n + 1))) (x : GradedModule.Frac D₁ I) :
    GradedModule.Hom.secMap φ I (GradedModule.sec.mk D₁ I x) =
      GradedModule.sec.mk D₂ I ⟨x.denExp, x.hden, φ.toLinearMap x.num, φ.mem_grade _ _ x.hnum⟩ := rfl

theorem cochainMap_apply {D₁ D₂ : GradedModule R n} (φ : GradedModule.Hom D₁ D₂) (i : ℕ) (f : GradedModule.cochain D₁ i) (s : Idx n i) :
    GradedModule.Hom.cochainMap φ i f s = GradedModule.Hom.secMap φ (Idx.img n s) (f s) := rfl

variable {D : GradedModule R n} (σ : GradedModule.Presentation D) (d : ℤ)

theorem secMap_shift_surjective (I : Finset (Fin (n + 1)))
    (x : GradedModule.sec (GradedModule.shift D d) I) :
    ∃ y : GradedModule.sec (GradedModule.shift σ.F d) I, GradedModule.Hom.secMap (σ.hom.shift d) I y = x := by
  induction x using Quotient.inductionOn with
  | h x =>
    obtain ⟨a, ha, m, hm⟩ := x
    obtain ⟨m', hm', rfl⟩ := σ.surj _ m hm
    exact ⟨GradedModule.sec.mk _ I ⟨a, ha, m', hm'⟩, rfl⟩

theorem exists_secMap_kerIncl_eq_of_secMap_eq_zero (I : Finset (Fin (n + 1)))
    (y : GradedModule.sec (GradedModule.shift σ.F d) I) (hy : GradedModule.Hom.secMap (σ.hom.shift d) I y = 0) :
    ∃ z : GradedModule.sec (GradedModule.shift σ.ker d) I, GradedModule.Hom.secMap (σ.kerIncl.shift d) I z = y := by
  induction y using Quotient.inductionOn with
  | h y =>
    obtain ⟨a, ha, m, hm⟩ := y

    have hy2 : GradedModule.sec.mk (GradedModule.shift D d) I ⟨a, ha, σ.hom.toLinearMap m, (σ.hom.shift d).mem_grade _ _ hm⟩ =
        GradedModule.sec.mk (GradedModule.shift D d) I ⟨0, fun _ _ => rfl, 0, by simp⟩ := hy
    obtain ⟨c, hc, hrel⟩ := (GradedModule.sec_mk_eq (GradedModule.shift D d) I).1 hy2
    have hzero : σ.hom.toLinearMap (GradedModule.monMul σ.F (c + 0) m) = 0 := by
      rw [GradedModule.Hom.map_monMul]
      have : GradedModule.monMul (GradedModule.shift D d) (c + 0) (σ.hom.toLinearMap m) =
          GradedModule.monMul (GradedModule.shift D d) (c + a) 0 := hrel
      rw [map_zero] at this
      exact this

    have hgr : GradedModule.monMul σ.F (c + 0) m ∈ σ.F.grade ((∑ j, ((a + (c + 0)) j : ℤ)) + d) := by
      have h1 := GradedModule.monMul_mem_grade σ.F (c + 0) _ m hm
      have : (∑ j, (a j : ℤ)) + d + ∑ j, ((c + 0) j : ℤ) = (∑ j, ((a + (c + 0)) j : ℤ)) + d := by
        simp only [Pi.add_apply, Pi.zero_apply, add_zero, Nat.cast_add, Finset.sum_add_distrib]; ring
      rw [← this]; exact h1
    refine ⟨GradedModule.sec.mk _ I ⟨a + (c + 0), GradedModule.Frac.supp_add I ha (GradedModule.Frac.supp_add I hc (fun _ _ => rfl)),
      GradedModule.monMul σ.F (c + 0) m, ⟨hgr, hzero⟩⟩, ?_⟩
    rw [secMap_mk]
    refine (GradedModule.sec_mk_eq _ I).2 ⟨0, fun _ _ => rfl, ?_⟩
    show GradedModule.monMul σ.F (0 + a) (GradedModule.monMul σ.F (c + 0) m) = GradedModule.monMul σ.F (0 + (a + (c + 0))) m
    rw [← GradedModule.monMul_add_apply]
    exact GradedModule.monMul_congr σ.F (fun j => by simp only [Pi.add_apply, Pi.zero_apply]; omega) m

theorem secMap_secMap_kerIncl (I : Finset (Fin (n + 1))) (z : GradedModule.sec (GradedModule.shift σ.ker d) I) :
    GradedModule.Hom.secMap (σ.hom.shift d) I (GradedModule.Hom.secMap (σ.kerIncl.shift d) I z) = 0 := by
  induction z using Quotient.inductionOn with
  | h z =>
    obtain ⟨a, ha, k, hk⟩ := z
    show GradedModule.Hom.secMap (σ.hom.shift d) I (GradedModule.Hom.secMap (σ.kerIncl.shift d) I (GradedModule.sec.mk _ I ⟨a, ha, k, hk⟩)) = 0
    rw [secMap_mk, secMap_mk]
    refine (GradedModule.sec_mk_eq _ I).2 ⟨0, fun _ _ => rfl, ?_⟩
    have h0 : σ.hom.toLinearMap k = 0 := hk.2
    show GradedModule.monMul (GradedModule.shift D d) (0 + 0) (σ.hom.toLinearMap (σ.kerIncl.toLinearMap k)) =
      GradedModule.monMul (GradedModule.shift D d) (0 + a) 0
    have h0' : σ.hom.toLinearMap (σ.kerIncl.toLinearMap k) = 0 := h0
    rw [h0']
    exact (LinearMap.map_zero _).trans (LinearMap.map_zero _).symm

end SESBody

open SESBody ProjSpaceCech ProjSpaceCech.GradedModule in
theorem solution
    {R : Type u} [CommRing R] {n : ℕ} {D : ProjSpaceCech.GradedModule R n}
    (σ : ProjSpaceCech.GradedModule.Presentation D) (d : ℤ)
    (hK : Subsingleton (ProjSpaceCech.GradedModule.H (ProjSpaceCech.GradedModule.shift σ.ker d) 1))
    (hF : ∀ c : ProjSpaceCech.GradedModule.H (ProjSpaceCech.GradedModule.shift σ.F d) 0,
      ∃ f : σ.F.M, f ∈ σ.F.grade d ∧
        ∃ hf : f ∈ (ProjSpaceCech.GradedModule.shift σ.F d).grade (∑ j : Fin (n + 1), (((0 : Fin (n + 1) → ℕ) j : ℕ) : ℤ)),
          ∀ s : ProjSpaceCech.Idx n 0,
            (show ↥(LinearMap.ker (ProjSpaceCech.GradedModule.d (ProjSpaceCech.GradedModule.shift σ.F d) 0)) from c).1 s =
              ProjSpaceCech.GradedModule.sec.mk (ProjSpaceCech.GradedModule.shift σ.F d) (ProjSpaceCech.Idx.img n s)
                ⟨0, fun _ _ => rfl, f, hf⟩) :
    ∀ c : ProjSpaceCech.GradedModule.H (ProjSpaceCech.GradedModule.shift D d) 0,
      ∃ m : D.M, m ∈ D.grade d ∧
        ∃ hm : m ∈ (ProjSpaceCech.GradedModule.shift D d).grade (∑ j : Fin (n + 1), (((0 : Fin (n + 1) → ℕ) j : ℕ) : ℤ)),
          ∀ s : ProjSpaceCech.Idx n 0,
            (show ↥(LinearMap.ker (ProjSpaceCech.GradedModule.d (ProjSpaceCech.GradedModule.shift D d) 0)) from c).1 s =
              ProjSpaceCech.GradedModule.sec.mk (ProjSpaceCech.GradedModule.shift D d) (ProjSpaceCech.Idx.img n s)
                ⟨0, fun _ _ => rfl, m, hm⟩ := by
  classical
  intro c
  have hc0 : GradedModule.d (GradedModule.shift D d) 0 (show ↥(LinearMap.ker (GradedModule.d (GradedModule.shift D d) 0)) from c).1 = 0 := (show ↥(LinearMap.ker (GradedModule.d (GradedModule.shift D d) 0)) from c).2

  choose fl hfl using fun s : Idx n 0 => secMap_shift_surjective σ d (Idx.img n s) ((show ↥(LinearMap.ker (GradedModule.d (GradedModule.shift D d) 0)) from c).1 s)
  let f : GradedModule.cochain (GradedModule.shift σ.F d) 0 := fl
  have hf : GradedModule.Hom.cochainMap (σ.hom.shift d) 0 f = (show ↥(LinearMap.ker (GradedModule.d (GradedModule.shift D d) 0)) from c).1 := funext fun s => hfl s

  have hgπ : GradedModule.Hom.cochainMap (σ.hom.shift d) 1 (GradedModule.d (GradedModule.shift σ.F d) 0 f) = 0 := by
    rw [← LinearMap.comp_apply, ← GradedModule.Hom.cochainMap_comm, LinearMap.comp_apply, hf, hc0]
  choose hl hhl using fun t : Idx n 1 =>
    exists_secMap_kerIncl_eq_of_secMap_eq_zero σ d (Idx.img n t) (GradedModule.d (GradedModule.shift σ.F d) 0 f t) (congrFun hgπ t)
  let h : GradedModule.cochain (GradedModule.shift σ.ker d) 1 := hl
  have hh : GradedModule.Hom.cochainMap (σ.kerIncl.shift d) 1 h = GradedModule.d (GradedModule.shift σ.F d) 0 f := funext fun t => hhl t

  have hinjι : Function.Injective (σ.kerIncl.shift d).toLinearMap := fun x y hxy => hxy
  have hker : GradedModule.d (GradedModule.shift σ.ker d) 1 h = 0 := by
    have hinj2 : Function.Injective (GradedModule.Hom.cochainMap (σ.kerIncl.shift d) 2) := by
      intro x y hxy
      funext s
      exact GradedModule.Hom.secMap_injective (σ.kerIncl.shift d) hinjι (Idx.img n s) (congrFun hxy s)
    apply hinj2
    rw [map_zero, ← LinearMap.comp_apply, ← GradedModule.Hom.cochainMap_comm, LinearMap.comp_apply, hh,
      ← LinearMap.comp_apply, GradedModule.d_sq, LinearMap.zero_apply]

  have htop : (LinearMap.range (GradedModule.d (GradedModule.shift σ.ker d) 0)).comap (LinearMap.ker (GradedModule.d (GradedModule.shift σ.ker d) 1)).subtype = ⊤ :=
    Submodule.Quotient.subsingleton_iff.1 hK
  have hrange : h ∈ LinearMap.range (GradedModule.d (GradedModule.shift σ.ker d) 0) := by
    have : (⟨h, LinearMap.mem_ker.2 hker⟩ : ↥(LinearMap.ker (GradedModule.d (GradedModule.shift σ.ker d) 1))) ∈
        (LinearMap.range (GradedModule.d (GradedModule.shift σ.ker d) 0)).comap (LinearMap.ker (GradedModule.d (GradedModule.shift σ.ker d) 1)).subtype := by
      rw [htop]; exact Submodule.mem_top
    exact this
  obtain ⟨h₀, hh₀⟩ := hrange

  have hf'0 : GradedModule.d (GradedModule.shift σ.F d) 0 (f - GradedModule.Hom.cochainMap (σ.kerIncl.shift d) 0 h₀) = 0 := by
    rw [map_sub, ← LinearMap.comp_apply (f := GradedModule.d (GradedModule.shift σ.F d) 0), GradedModule.Hom.cochainMap_comm,
      LinearMap.comp_apply, hh₀, hh, sub_self]
  obtain ⟨f₀, hf₀d, hf₀, hf'eq⟩ := hF ⟨f - GradedModule.Hom.cochainMap (σ.kerIncl.shift d) 0 h₀, LinearMap.mem_ker.2 hf'0⟩

  refine ⟨σ.hom.toLinearMap f₀, σ.hom.mem_grade d f₀ hf₀d, (σ.hom.shift d).mem_grade _ _ hf₀, fun s => ?_⟩
  have hfs : f s = (f - GradedModule.Hom.cochainMap (σ.kerIncl.shift d) 0 h₀) s +
      GradedModule.Hom.cochainMap (σ.kerIncl.shift d) 0 h₀ s := by
    rw [Pi.sub_apply, sub_add_cancel]
  have hf'eqs : (f - GradedModule.Hom.cochainMap (σ.kerIncl.shift d) 0 h₀) s =
      GradedModule.sec.mk (GradedModule.shift σ.F d) (Idx.img n s) ⟨0, fun _ _ => rfl, f₀, hf₀⟩ := hf'eq s
  rw [← hf, cochainMap_apply, hfs, map_add, cochainMap_apply, secMap_secMap_kerIncl σ d, add_zero, hf'eqs, secMap_mk]
  rfl
end S_ProjSpaceCech_GradedModule_Presentation_forall_H_zero_shift_eq_sec_mk_of_subsingleton_H_one
end FermatProofs
end
section

set_option autoImplicit false

universe u

theorem ProjSpaceCech.GradedModule.Presentation.forall_H_zero_shift_eq_sec_mk_of_subsingleton_H_one
    {R : Type u} [CommRing R] {n : ℕ} {D : ProjSpaceCech.GradedModule R n}
    (σ : ProjSpaceCech.GradedModule.Presentation D) (d : ℤ)
    (hK : Subsingleton (ProjSpaceCech.GradedModule.H (ProjSpaceCech.GradedModule.shift σ.ker d) 1))
    (hF : ∀ c : ProjSpaceCech.GradedModule.H (ProjSpaceCech.GradedModule.shift σ.F d) 0,
      ∃ f : σ.F.M, f ∈ σ.F.grade d ∧
        ∃ hf : f ∈ (ProjSpaceCech.GradedModule.shift σ.F d).grade (∑ j : Fin (n + 1), (((0 : Fin (n + 1) → ℕ) j : ℕ) : ℤ)),
          ∀ s : ProjSpaceCech.Idx n 0,
            (show ↥(LinearMap.ker (ProjSpaceCech.GradedModule.d (ProjSpaceCech.GradedModule.shift σ.F d) 0)) from c).1 s =
              ProjSpaceCech.GradedModule.sec.mk (ProjSpaceCech.GradedModule.shift σ.F d) (ProjSpaceCech.Idx.img n s)
                ⟨0, fun _ _ => rfl, f, hf⟩) :
    ∀ c : ProjSpaceCech.GradedModule.H (ProjSpaceCech.GradedModule.shift D d) 0,
      ∃ m : D.M, m ∈ D.grade d ∧
        ∃ hm : m ∈ (ProjSpaceCech.GradedModule.shift D d).grade (∑ j : Fin (n + 1), (((0 : Fin (n + 1) → ℕ) j : ℕ) : ℤ)),
          ∀ s : ProjSpaceCech.Idx n 0,
            (show ↥(LinearMap.ker (ProjSpaceCech.GradedModule.d (ProjSpaceCech.GradedModule.shift D d) 0)) from c).1 s =
              ProjSpaceCech.GradedModule.sec.mk (ProjSpaceCech.GradedModule.shift D d) (ProjSpaceCech.Idx.img n s)
                ⟨0, fun _ _ => rfl, m, hm⟩ := by p2m_exact_reverting @_root_.FermatProofs.S_ProjSpaceCech_GradedModule_Presentation_forall_H_zero_shift_eq_sec_mk_of_subsingleton_H_one.solution
end
section
namespace FermatProofs.S_ProjSpaceCech_GradedModule_exists_forall_H_zero_pi_FD_shift_eq_sec_mk

set_option autoImplicit false

universe u

noncomputable section

namespace H0FreeBody

open ProjSpaceCech ProjSpaceCech.GradedModule MvPolynomial

variable {R : Type u} [CommRing R] {n : ℕ}

def toF (v : Fin (n + 1) → ℕ) : Fin (n + 1) →₀ ℕ := ∑ j, Finsupp.single j (v j)

@[scoped simp] theorem toF_apply (v : Fin (n + 1) → ℕ) (i : Fin (n + 1)) : toF v i = v i := by
  simp [toF, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem toF_add (v w : Fin (n + 1) → ℕ) : toF (v + w) = toF v + toF w := by
  ext i; simp [Pi.add_apply]

theorem toF_zero : toF (0 : Fin (n + 1) → ℕ) = 0 := by ext i; simp

theorem prod_X_pow_eq (v : Fin (n + 1) → ℕ) :
    (∏ j, (X j : MvPolynomial (Fin (n + 1)) R) ^ v j) = monomial (toF v) 1 := by
  rw [toF, monomial_sum_one]
  exact Finset.prod_congr rfl (fun j _ => X_pow_eq_monomial)

theorem pi_monMul_apply {ι : Type} [Fintype ι] (Dk : ι → GradedModule R n) (v : Fin (n + 1) → ℕ)
    (m : (GradedModule.pi Dk).M) (k : ι) :
    GradedModule.monMul (GradedModule.pi Dk) v m k = GradedModule.monMul (Dk k) v (m k) := by
  unfold GradedModule.monMul
  suffices h : ∀ (s : Finset (Fin (n + 1))) (hc : _) (hc' : _),
      (s.noncommProd (fun j => (GradedModule.pi Dk).xMul j ^ v j) hc) m k =
        (s.noncommProd (fun j => (Dk k).xMul j ^ v j) hc') (m k) from h Finset.univ _ _
  have hpow : ∀ (j : Fin (n + 1)) (a : ℕ) (q : (GradedModule.pi Dk).M),
      (((GradedModule.pi Dk).xMul j ^ a) q) k = ((Dk k).xMul j ^ a) (q k) := by
    intro j a q
    induction a generalizing q with
    | zero => rfl
    | succ a ih => rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]; rfl
  intro s
  induction s using Finset.induction with
  | empty => intro _ _; simp
  | insert j s hj ih =>
    intro hc hc'
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hj, Finset.noncommProd_insert_of_notMem _ _ _ _ hj,
      Module.End.mul_apply, Module.End.mul_apply, hpow,
      ih (hc.mono (by simp [Finset.subset_insert])) (hc'.mono (by simp [Finset.subset_insert]))]

theorem shift_monMul (D : GradedModule R n) (d₀ : ℤ) (v : Fin (n + 1) → ℕ) (m : D.M) :
    GradedModule.monMul (GradedModule.shift D d₀) v m = GradedModule.monMul D v m := rfl

variable {ι : Type} [Fintype ι] (e : ι → ℤ) (d : ℤ)

abbrev Fsh : GradedModule R n :=
  GradedModule.shift (GradedModule.pi fun k => GradedModule.FD R n (e k)) d

theorem monMul_Fsh_apply (v : Fin (n + 1) → ℕ) (p : (Fsh (R := R) (n := n) e d).M) (k : ι) :
    GradedModule.monMul (Fsh e d) v p k = monomial (toF v) 1 * (show MvPolynomial (Fin (n + 1)) R from p k) := by
  show GradedModule.monMul (GradedModule.pi fun k => GradedModule.FD R n (e k)) v p k = _
  rw [pi_monMul_apply]
  show GradedModule.monMul (GradedModule.free R n) v (p k) = _
  rw [free_monMul_apply, prod_X_pow_eq]
  rfl

theorem monMul_Fsh_injective (v : Fin (n + 1) → ℕ) : Function.Injective (GradedModule.monMul (Fsh (R := R) (n := n) e d) v) := by
  intro p q h
  funext k
  have := congrFun h k
  change GradedModule.monMul (GradedModule.pi fun k => GradedModule.FD R n (e k)) v p k =
    GradedModule.monMul (GradedModule.pi fun k => GradedModule.FD R n (e k)) v q k at this
  rw [pi_monMul_apply, pi_monMul_apply] at this
  exact free_monMul_injective v this

theorem coeff_monomial_one_mul (u m : Fin (n + 1) →₀ ℕ) (q : MvPolynomial (Fin (n + 1)) R) :
    coeff m (monomial u 1 * q) = if u ≤ m then coeff (m - u) q else 0 := by
  rw [CompatibilityTheory.MvPolynomial.coeff_monomial_mul']; simp

theorem le_add_of_monomial_mul_eq {u u' : Fin (n + 1) →₀ ℕ} {q q' : MvPolynomial (Fin (n + 1)) R}
    (h : monomial u 1 * q = monomial u' 1 * q') {m : Fin (n + 1) →₀ ℕ} (hm : m ∈ q.support) : u' ≤ u + m := by
  have h1 : coeff (u + m) (monomial u 1 * q) = coeff m q := by
    rw [coeff_monomial_one_mul, if_pos le_self_add, add_tsub_cancel_left]
  have h2 := congrArg (coeff (u + m)) h
  rw [h1, coeff_monomial_one_mul] at h2
  by_contra hle
  rw [if_neg hle] at h2
  exact (mem_support_iff.1 hm) h2

def divM (q : MvPolynomial (Fin (n + 1)) R) (u : Fin (n + 1) →₀ ℕ) : MvPolynomial (Fin (n + 1)) R :=
  ∑ m ∈ q.support, monomial (m - u) (coeff m q)

theorem monomial_mul_divMonomial_of_le {q : MvPolynomial (Fin (n + 1)) R} {u : Fin (n + 1) →₀ ℕ}
    (h : ∀ m ∈ q.support, u ≤ m) : monomial u 1 * divM q u = q := by
  rw [divM, Finset.mul_sum]
  conv_rhs => rw [as_sum q]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [monomial_mul, one_mul, add_tsub_cancel_of_le (h m hm)]

theorem isHomogeneous_divMonomial_of_le {q : MvPolynomial (Fin (n + 1)) R} {u : Fin (n + 1) →₀ ℕ} {N : ℕ}
    (hq : q.IsHomogeneous N) (h : ∀ m ∈ q.support, u ≤ m) : (divM q u).IsHomogeneous (N - u.degree) := by
  rw [divM]
  refine IsHomogeneous.sum _ _ _ fun m hm => isHomogeneous_monomial _ ?_
  have hmN : m.degree = N := by
    have := hq (mem_support_iff.1 hm)
    simp [Finsupp.weight_apply, Finsupp.degree_apply] at this
    exact this
  have : (m - u) + u = m := tsub_add_cancel_of_le (h m hm)
  have hdeg := congrArg Finsupp.degree this
  rw [map_add] at hdeg
  omega

theorem sec_mk_num_congr (D : GradedModule R n) (I : Finset (Fin (n + 1))) (a : Fin (n + 1) → ℕ) (ha : ∀ j ∉ I, a j = 0)
    {m m' : D.M} (hmm : m = m') (hm : m ∈ D.grade (∑ j, (a j : ℤ))) (hm' : m' ∈ D.grade (∑ j, (a j : ℤ))) :
    GradedModule.sec.mk D I ⟨a, ha, m, hm⟩ = GradedModule.sec.mk D I ⟨a, ha, m', hm'⟩ := by
  subst hmm; rfl

theorem mem_img_zero_iff (s : Idx n 0) (j : Fin (n + 1)) : j ∈ Idx.img n s ↔ j = s.1 0 := by
  simp only [Idx.img, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, rfl⟩; rw [Fin.fin_one_eq_zero a]
  · rintro rfl; exact ⟨0, rfl⟩

theorem Idx_zero_ext {s s' : Idx n 0} (h : s.1 0 = s'.1 0) : s = s' :=
  Subtype.ext (funext fun a => by rw [Fin.fin_one_eq_zero a]; exact h)

def pairIdx (i j : Fin (n + 1)) (hij : i < j) : Idx n 1 :=
  ⟨![i, j], fun a b hab => by
    fin_cases a <;> fin_cases b <;> simp_all⟩

theorem face_pairIdx_zero (i j : Fin (n + 1)) (hij : i < j) : (Idx.face n (pairIdx i j hij) 0).1 0 = j := by
  simp [Idx.face, pairIdx, Fin.succAbove_zero]

theorem face_pairIdx_one (i j : Fin (n + 1)) (hij : i < j) : (Idx.face n (pairIdx i j hij) 1).1 0 = i := by
  simp [Idx.face, pairIdx]

end H0FreeBody
p2m_reactivate "FermatProofs.S_ProjSpaceCech_GradedModule_exists_forall_H_zero_pi_FD_shift_eq_sec_mk.H0FreeBody"

end
p2m_reactivate "FermatProofs.S_ProjSpaceCech_GradedModule_exists_forall_H_zero_pi_FD_shift_eq_sec_mk.H0FreeBody"

open H0FreeBody ProjSpaceCech ProjSpaceCech.GradedModule MvPolynomial in
theorem solution
    (R : Type u) [CommRing R] (n : ℕ) {ι : Type} [Fintype ι] (e : ι → ℤ) :
    ∃ d₁ : ℤ, ∀ d : ℤ, d₁ ≤ d →
      ∀ c : ProjSpaceCech.GradedModule.H
          (ProjSpaceCech.GradedModule.shift (ProjSpaceCech.GradedModule.pi fun k => ProjSpaceCech.GradedModule.FD R n (e k)) d) 0,
        ∃ f : (ProjSpaceCech.GradedModule.pi fun k => ProjSpaceCech.GradedModule.FD R n (e k)).M,
          f ∈ (ProjSpaceCech.GradedModule.pi fun k => ProjSpaceCech.GradedModule.FD R n (e k)).grade d ∧
          ∃ hf : f ∈ (ProjSpaceCech.GradedModule.shift (ProjSpaceCech.GradedModule.pi fun k => ProjSpaceCech.GradedModule.FD R n (e k)) d).grade
              (∑ j : Fin (n + 1), (((0 : Fin (n + 1) → ℕ) j : ℕ) : ℤ)),
            ∀ s : ProjSpaceCech.Idx n 0,
              (show ↥(LinearMap.ker (ProjSpaceCech.GradedModule.d
                  (ProjSpaceCech.GradedModule.shift (ProjSpaceCech.GradedModule.pi fun k => ProjSpaceCech.GradedModule.FD R n (e k)) d) 0))
                from c).1 s =
                ProjSpaceCech.GradedModule.sec.mk
                  (ProjSpaceCech.GradedModule.shift (ProjSpaceCech.GradedModule.pi fun k => ProjSpaceCech.GradedModule.FD R n (e k)) d)
                  (ProjSpaceCech.Idx.img n s) ⟨0, fun _ _ => rfl, f, hf⟩ := by
  classical
  refine ⟨∑ k, ((e k).natAbs : ℤ), fun d hd c => ?_⟩
  have hde : ∀ k, 0 ≤ d + e k := fun k => by
    have h1 : ((e k).natAbs : ℤ) ≤ ∑ k, ((e k).natAbs : ℤ) :=
      Finset.single_le_sum (f := fun k => ((e k).natAbs : ℤ)) (fun _ _ => by positivity) (Finset.mem_univ k)
    have h2 : -(e k) ≤ ((-(e k)).natAbs : ℤ) := Int.le_natAbs
    rw [Int.natAbs_neg] at h2
    omega

  let x : ∀ s : Idx n 0, GradedModule.Frac (H0FreeBody.Fsh (R := R) (n := n) e d) (Idx.img n s) := fun s => Quotient.out ((show ↥(LinearMap.ker (ProjSpaceCech.GradedModule.d (H0FreeBody.Fsh (R := R) (n := n) e d) 0)) from c).1 s)
  have hx : ∀ s, (show ↥(LinearMap.ker (ProjSpaceCech.GradedModule.d (H0FreeBody.Fsh (R := R) (n := n) e d) 0)) from c).1 s = GradedModule.sec.mk (H0FreeBody.Fsh (R := R) (n := n) e d) (Idx.img n s) (x s) := fun s => (Quotient.out_eq _).symm
  have hsupp : ∀ (s : Idx n 0) (j : Fin (n + 1)), j ≠ s.1 0 → (x s).denExp j = 0 :=
    fun s j hj => (x s).hden j (by rw [mem_img_zero_iff]; exact hj)
  have htoF : ∀ s : Idx n 0, toF (x s).denExp = Finsupp.single (s.1 0) ((x s).denExp (s.1 0)) := fun s => by
    ext j
    rw [toF_apply, Finsupp.single_apply]
    by_cases h : s.1 0 = j
    · subst h; simp
    · rw [if_neg h, hsupp s j (Ne.symm h)]

  have hnum : ∀ (s : Idx n 0) (k : ι), 0 ≤ (∑ j, ((x s).denExp j : ℤ)) + d + e k ∧
      ((x s).num k).IsHomogeneous ((∑ j, ((x s).denExp j : ℤ)) + d + e k).toNat := by
    intro s k
    have hnn : 0 ≤ (∑ j, ((x s).denExp j : ℤ)) + d + e k := by
      have : 0 ≤ ∑ j, ((x s).denExp j : ℤ) := Finset.sum_nonneg fun _ _ => by positivity
      have := hde k; omega
    have h := (x s).hnum k (Set.mem_univ k)
    change (x s).num k ∈ GradedModule.freeGrade R n ((∑ j, ((x s).denExp j : ℤ)) + d + e k) at h
    rw [GradedModule.freeGrade_of_nonneg R n hnn] at h
    exact ⟨hnn, (mem_homogeneousSubmodule _ _).1 h⟩

  have hrel_of_lt : ∀ (s s' : Idx n 0) (hlt : s.1 0 < s'.1 0), ∃ cc : Fin (n + 1) → ℕ,
      GradedModule.monMul (H0FreeBody.Fsh (R := R) (n := n) e d) (cc + (x s).denExp) (x s').num =
        GradedModule.monMul (H0FreeBody.Fsh (R := R) (n := n) e d) (cc + (x s').denExp) (x s).num := by
    intro s s' hlt
    let t : Idx n 1 := pairIdx (s.1 0) (s'.1 0) hlt
    have hs' : Idx.face n t 0 = s' := Idx_zero_ext (face_pairIdx_zero _ _ hlt)
    have hs : Idx.face n t 1 = s := Idx_zero_ext (face_pairIdx_one _ _ hlt)
    have h0 := congrFun (show GradedModule.d (H0FreeBody.Fsh (R := R) (n := n) e d) 0 (show ↥(LinearMap.ker (ProjSpaceCech.GradedModule.d (H0FreeBody.Fsh (R := R) (n := n) e d) 0)) from c).1 = 0 from (show ↥(LinearMap.ker (ProjSpaceCech.GradedModule.d (H0FreeBody.Fsh (R := R) (n := n) e d) 0)) from c).2) t
    rw [GradedModule.d_apply, Fin.sum_univ_two] at h0
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, Pi.zero_apply] at h0
    rw [add_neg_eq_zero, hx, hx, GradedModule.faceRes, GradedModule.faceRes, GradedModule.secIncl_mk,
      GradedModule.secIncl_mk] at h0
    obtain ⟨cc, -, hrel⟩ := (GradedModule.sec_mk_eq _ _).1 h0
    dsimp only at hrel
    rw [hs, hs'] at hrel
    exact ⟨cc, hrel⟩

  have hdiv : ∀ (s : Idx n 0) (k : ι), ∀ m ∈ ((x s).num k).support, toF (x s).denExp ≤ m := by
    intro s k m hm
    rw [htoF, Finsupp.single_le_iff]
    by_cases hex : ∃ j : Fin (n + 1), j ≠ s.1 0
    · obtain ⟨j, hj⟩ := hex
      let sj : Idx n 0 := ⟨fun _ => j, fun a b hab => absurd hab (by rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]; exact lt_irrefl _)⟩
      have hsj : sj.1 0 = j := rfl
      have hz : (x sj).denExp (s.1 0) = 0 := hsupp sj (s.1 0) (by rw [hsj]; exact hj.symm)
      have key : ∀ cc : Fin (n + 1) → ℕ,
          GradedModule.monMul (H0FreeBody.Fsh (R := R) (n := n) e d) (cc + (x sj).denExp) (x s).num =
            GradedModule.monMul (H0FreeBody.Fsh (R := R) (n := n) e d) (cc + (x s).denExp) (x sj).num →
          (x s).denExp (s.1 0) ≤ m (s.1 0) := by
        intro cc hcc
        have hk := congrFun hcc k
        rw [monMul_Fsh_apply, monMul_Fsh_apply] at hk
        have hle := le_add_of_monomial_mul_eq hk hm (s.1 0)
        simp only [Finsupp.add_apply, toF_apply, Pi.add_apply, hz] at hle
        omega
      rcases lt_or_gt_of_ne hj with hlt | hgt
      ·
        obtain ⟨cc, hcc⟩ := hrel_of_lt sj s (by rw [hsj]; exact hlt)
        exact key cc hcc
      · obtain ⟨cc, hcc⟩ := hrel_of_lt s sj (by rw [hsj]; exact hgt)
        exact key cc hcc.symm
    ·
      push Not at hex
      obtain ⟨hnn, hhom⟩ := hnum s k
      have hdeg : m.degree = ((∑ j, ((x s).denExp j : ℤ)) + d + e k).toNat := by
        have := hhom (mem_support_iff.1 hm)
        simp [Finsupp.weight_apply, Finsupp.degree_apply] at this
        exact this
      have huniv : (Finset.univ : Finset (Fin (n + 1))) = {s.1 0} :=
        Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ _, fun j _ => hex j⟩
      have hdm : m.degree = m (s.1 0) := by
        rw [Finsupp.degree_apply]
        rw [Finset.sum_subset (m.support.subset_univ.trans huniv.le) (fun j _ hj => Finsupp.notMem_support_iff.1 hj)]
        exact Finset.sum_singleton _ _
      have hsum : (∑ j, ((x s).denExp j : ℤ)) = (x s).denExp (s.1 0) := by
        rw [huniv, Finset.sum_singleton]
      have := Int.toNat_of_nonneg hnn
      rw [hsum] at this hdeg
      have hde' := hde k
      omega

  let fd : ∀ s : Idx n 0, (H0FreeBody.Fsh (R := R) (n := n) e d).M := fun s k => divM ((x s).num k) (toF (x s).denExp)
  have hP : ∀ s, (x s).num = GradedModule.monMul (H0FreeBody.Fsh (R := R) (n := n) e d) (x s).denExp (fd s) := fun s => funext fun k => by
    rw [monMul_Fsh_apply]; exact (monomial_mul_divMonomial_of_le (hdiv s k)).symm
  have hdeg_toF : ∀ s : Idx n 0, (toF (x s).denExp).degree = ∑ j, (x s).denExp j := fun s => by
    rw [toF, map_sum]; exact Finset.sum_congr rfl fun j _ => Finsupp.degree_single _ _
  have hfd_hom : ∀ (s : Idx n 0) (k : ι), (fd s k).IsHomogeneous (d + e k).toNat := fun s k => by
    obtain ⟨hnn, hhom⟩ := hnum s k
    have h := isHomogeneous_divMonomial_of_le hhom (hdiv s k)
    rw [hdeg_toF] at h
    have hde' := hde k
    have : ((∑ j, ((x s).denExp j : ℤ)) + d + e k).toNat - ∑ j, (x s).denExp j = (d + e k).toNat := by
      have h1 := Int.toNat_of_nonneg hnn
      have h2 := Int.toNat_of_nonneg hde'
      have h3 : ((∑ j, (x s).denExp j : ℕ) : ℤ) = ∑ j, ((x s).denExp j : ℤ) := by push_cast; rfl
      omega
    rw [this] at h
    exact h
  have hfd_mem : ∀ s : Idx n 0, fd s ∈ (H0FreeBody.Fsh (R := R) (n := n) e d).grade (∑ j : Fin (n + 1), (((0 : Fin (n + 1) → ℕ) j : ℕ) : ℤ)) :=
    fun s k _ => by
      show fd s k ∈ GradedModule.freeGrade R n ((∑ j : Fin (n + 1), (((0 : Fin (n + 1) → ℕ) j : ℕ) : ℤ)) + d + e k)
      simp only [Pi.zero_apply, Nat.cast_zero, Finset.sum_const_zero, zero_add]
      rw [GradedModule.freeGrade_of_nonneg R n (hde k)]
      exact (mem_homogeneousSubmodule _ _).2 (hfd_hom s k)
  have hfd_mem' : ∀ s : Idx n 0, fd s ∈ (GradedModule.pi fun k => GradedModule.FD R n (e k)).grade d :=
    fun s k _ => by
      show fd s k ∈ GradedModule.freeGrade R n (d + e k)
      rw [GradedModule.freeGrade_of_nonneg R n (hde k)]
      exact (mem_homogeneousSubmodule _ _).2 (hfd_hom s k)
  have hcs : ∀ s : Idx n 0, (show ↥(LinearMap.ker (ProjSpaceCech.GradedModule.d (H0FreeBody.Fsh (R := R) (n := n) e d) 0)) from c).1 s = GradedModule.sec.mk (H0FreeBody.Fsh (R := R) (n := n) e d) (Idx.img n s) ⟨0, fun _ _ => rfl, fd s, hfd_mem s⟩ := by
    intro s
    rw [hx s]
    refine (GradedModule.sec_mk_eq _ _).2 ⟨0, fun _ _ => rfl, ?_⟩
    show GradedModule.monMul (H0FreeBody.Fsh (R := R) (n := n) e d) (0 + 0) (x s).num = GradedModule.monMul (H0FreeBody.Fsh (R := R) (n := n) e d) (0 + (x s).denExp) (fd s)
    rw [hP s, ← GradedModule.monMul_add_apply]
    exact GradedModule.monMul_congr _ (fun j => by simp) _

  have hind : ∀ s s' : Idx n 0, fd s = fd s' := by
    have aux : ∀ (s s' : Idx n 0), s.1 0 < s'.1 0 → fd s = fd s' := by
      intro s s' hlt
      obtain ⟨cc, hcc⟩ := hrel_of_lt s s' hlt
      rw [hP s, hP s', ← GradedModule.monMul_add_apply, ← GradedModule.monMul_add_apply] at hcc
      rw [GradedModule.monMul_congr _ (show ∀ j, (cc + (x s).denExp + (x s').denExp) j = (cc + (x s').denExp + (x s).denExp) j
        from fun j => by simp only [Pi.add_apply]; ring)] at hcc
      exact (monMul_Fsh_injective e d _ hcc).symm
    intro s s'
    rcases lt_trichotomy (s.1 0) (s'.1 0) with h | h | h
    · exact aux s s' h
    · rw [Idx_zero_ext h]
    · exact (aux s' s h).symm

  let s₀ : Idx n 0 := ⟨fun _ => 0, fun a b hab => absurd hab (by rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]; exact lt_irrefl _)⟩
  refine ⟨fd s₀, hfd_mem' s₀, hfd_mem s₀, fun s => ?_⟩
  rw [hcs s]
  exact sec_mk_num_congr _ _ _ _ (hind s s₀) _ _
end S_ProjSpaceCech_GradedModule_exists_forall_H_zero_pi_FD_shift_eq_sec_mk
end FermatProofs
end
section

set_option autoImplicit false

universe u

theorem ProjSpaceCech.GradedModule.exists_forall_H_zero_pi_FD_shift_eq_sec_mk
    (R : Type u) [CommRing R] (n : ℕ) {ι : Type} [Fintype ι] (e : ι → ℤ) :
    ∃ d₁ : ℤ, ∀ d : ℤ, d₁ ≤ d →
      ∀ c : ProjSpaceCech.GradedModule.H
          (ProjSpaceCech.GradedModule.shift (ProjSpaceCech.GradedModule.pi fun k => ProjSpaceCech.GradedModule.FD R n (e k)) d) 0,
        ∃ f : (ProjSpaceCech.GradedModule.pi fun k => ProjSpaceCech.GradedModule.FD R n (e k)).M,
          f ∈ (ProjSpaceCech.GradedModule.pi fun k => ProjSpaceCech.GradedModule.FD R n (e k)).grade d ∧
          ∃ hf : f ∈ (ProjSpaceCech.GradedModule.shift (ProjSpaceCech.GradedModule.pi fun k => ProjSpaceCech.GradedModule.FD R n (e k)) d).grade
              (∑ j : Fin (n + 1), (((0 : Fin (n + 1) → ℕ) j : ℕ) : ℤ)),
            ∀ s : ProjSpaceCech.Idx n 0,
              (show ↥(LinearMap.ker (ProjSpaceCech.GradedModule.d
                  (ProjSpaceCech.GradedModule.shift (ProjSpaceCech.GradedModule.pi fun k => ProjSpaceCech.GradedModule.FD R n (e k)) d) 0))
                from c).1 s =
                ProjSpaceCech.GradedModule.sec.mk
                  (ProjSpaceCech.GradedModule.shift (ProjSpaceCech.GradedModule.pi fun k => ProjSpaceCech.GradedModule.FD R n (e k)) d)
                  (ProjSpaceCech.Idx.img n s) ⟨0, fun _ _ => rfl, f, hf⟩ := by p2m_exact_reverting @_root_.FermatProofs.S_ProjSpaceCech_GradedModule_exists_forall_H_zero_pi_FD_shift_eq_sec_mk.solution
end
section

namespace FermatProofs.S_ProjSpaceCech_GradedModule_exists_forall_H_zero_shift_eq_sec_mk_of_isFG

set_option autoImplicit false

universe u

theorem solution
    {R : Type u} [CommRing R] [IsNoetherianRing R] {n : ℕ}
    (D : ProjSpaceCech.GradedModule R n) (hD : ProjSpaceCech.GradedModule.IsFinitelyGeneratedGradedModule D) :
    ∃ d₀ : ℤ, ∀ d : ℤ, d₀ ≤ d →
      ∀ c : ProjSpaceCech.GradedModule.H (ProjSpaceCech.GradedModule.shift D d) 0,
        ∃ m : D.M, m ∈ D.grade d ∧
          ∃ hm : m ∈ (ProjSpaceCech.GradedModule.shift D d).grade (∑ j : Fin (n + 1), (((0 : Fin (n + 1) → ℕ) j : ℕ) : ℤ)),
            ∀ s : ProjSpaceCech.Idx n 0,
              (show ↥(LinearMap.ker (ProjSpaceCech.GradedModule.d (ProjSpaceCech.GradedModule.shift D d) 0)) from c).1 s =
                ProjSpaceCech.GradedModule.sec.mk (ProjSpaceCech.GradedModule.shift D d) (ProjSpaceCech.Idx.img n s)
                  ⟨0, fun _ _ => rfl, m, hm⟩ := by
  obtain ⟨σ⟩ := hD
  obtain ⟨dK, hdK⟩ := ProjSpaceCech.GradedModule.subsingleton_cohomology_shift_of_isFG σ.ker
    (ProjSpaceCech.GradedModule.Presentation.ker_isFG σ)
  obtain ⟨d₁, hd₁⟩ := ProjSpaceCech.GradedModule.exists_forall_H_zero_pi_FD_shift_eq_sec_mk R n σ.d₀
  refine ⟨max dK d₁, fun d hd c => ?_⟩
  exact ProjSpaceCech.GradedModule.Presentation.forall_H_zero_shift_eq_sec_mk_of_subsingleton_H_one σ d
    (hdK d ((le_max_left _ _).trans hd) 1 le_rfl) (hd₁ d ((le_max_right _ _).trans hd)) c
end S_ProjSpaceCech_GradedModule_exists_forall_H_zero_shift_eq_sec_mk_of_isFG
end FermatProofs
end
section

set_option autoImplicit false

universe u

theorem ProjSpaceCech.GradedModule.exists_forall_H_zero_shift_eq_sec_mk_of_isFG
    {R : Type u} [CommRing R] [IsNoetherianRing R] {n : ℕ}
    (D : ProjSpaceCech.GradedModule R n) (hD : ProjSpaceCech.GradedModule.IsFinitelyGeneratedGradedModule D) :
    ∃ d₀ : ℤ, ∀ d : ℤ, d₀ ≤ d →
      ∀ c : ProjSpaceCech.GradedModule.H (ProjSpaceCech.GradedModule.shift D d) 0,
        ∃ m : D.M, m ∈ D.grade d ∧
          ∃ hm : m ∈ (ProjSpaceCech.GradedModule.shift D d).grade (∑ j : Fin (n + 1), (((0 : Fin (n + 1) → ℕ) j : ℕ) : ℤ)),
            ∀ s : ProjSpaceCech.Idx n 0,
              (show ↥(LinearMap.ker (ProjSpaceCech.GradedModule.d (ProjSpaceCech.GradedModule.shift D d) 0)) from c).1 s =
                ProjSpaceCech.GradedModule.sec.mk (ProjSpaceCech.GradedModule.shift D d) (ProjSpaceCech.Idx.img n s)
                  ⟨0, fun _ _ => rfl, m, hm⟩ := by p2m_exact_reverting @_root_.FermatProofs.S_ProjSpaceCech_GradedModule_exists_forall_H_zero_shift_eq_sec_mk_of_isFG.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_ProjSpace_exists_isHomogeneous_forall_xMul_pow_apply_eq_of_isClosedImmersion

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

open HomogeneousLocalization

namespace SatUnitBody

section Frac

variable {k : Type u} [CommRing k] {n : ℕ}

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k

noncomputable def frac (d : ℕ) (p : ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k d)) (i : Fin (n + 1)) : Away 𝒜 (X i) :=
  HomogeneousLocalization.mk
    { deg := d
      num := ⟨p.1, p.2⟩
      den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩
      den_mem := ⟨d, rfl⟩ }

theorem val_frac (d : ℕ) (p : ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k d)) (i : Fin (n + 1)) :
    (frac d p i).val = Localization.mk p.1 (⟨MvPolynomial.X i ^ d, ⟨d, rfl⟩⟩ : Submonoid.powers (MvPolynomial.X i)) := rfl

theorem frac_add (d : ℕ) (p q : ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k d)) (i : Fin (n + 1)) :
    frac d (p + q) i = frac d p i + frac d q i := by
  apply HomogeneousLocalization.val_injective
  rw [val_add, val_frac, val_frac, val_frac, Localization.add_mk_self]
  rfl

theorem frac_smul (d : ℕ) (c : k) (p : ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k d)) (i : Fin (n + 1)) :
    frac d (c • p) i = algebraMap k (Away 𝒜 (X i)) c * frac d p i := by
  apply HomogeneousLocalization.val_injective
  rw [val_mul, val_frac, val_frac, ProjSpace.val_algebraMap, ← Localization.mk_one_eq_algebraMap,
    Localization.mk_mul, one_mul]
  congr 1
  rw [Submodule.coe_smul, MvPolynomial.smul_eq_C_mul]

theorem awayMap_frac_eq (d : ℕ) (p : ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k d)) (i j : Fin (n + 1)) :
    awayMap 𝒜 (ProjSpace.X_mem_one k n j) rfl (frac d p i)
      = awayMap 𝒜 (ProjSpace.X_mem_one k n j) rfl (ProjSpace.ratio k n i j) ^ d
          * awayMap 𝒜 (ProjSpace.X_mem_one k n i)
              (mul_comm (X i) (X j) : (X i * X j : MvPolynomial (Fin (n + 1)) k) = X j * X i) (frac d p j) := by
  apply HomogeneousLocalization.val_injective
  rw [val_mul, val_pow]
  rw [frac, val_awayMap_mk, frac, val_awayMap_mk,
    ProjSpace.val_awayMap_ratio k n i j j (ProjSpace.X_mem_one k n j) rfl _ (X j) (by rw [ProjSpace.ratio, Away.val_mk]),
    Localization.mk_pow, Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, SubmonoidClass.coe_pow]
  ring

end Frac

section Comp

variable {k : Type u} [CommRing k] {n : ℕ} {Z : Scheme.{u}}
  (φ : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k))

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k

noncomputable def pullAway (i : Fin (n + 1)) (a : Away 𝒜 (X i)) : Γ(Z, ProjSpace.pullbackChart φ i) :=
  (φ.app (Proj.basicOpen 𝒜 (X i))).hom ((Proj.awayToSection 𝒜 (X i)).hom a)

theorem pullAway_eq (i : Fin (n + 1)) (a : Away 𝒜 (X i)) :
    pullAway φ i a = (φ.app (Proj.basicOpen 𝒜 (X i))) (Proj.awayToSection 𝒜 (X i) a) := rfl

theorem pullAway_add (i : Fin (n + 1)) (a b : Away 𝒜 (X i)) :
    pullAway φ i (a + b) = pullAway φ i a + pullAway φ i b :=
  map_add ((φ.app (Proj.basicOpen 𝒜 (X i))).hom.comp (Proj.awayToSection 𝒜 (X i)).hom) a b

theorem pullAway_mul (i : Fin (n + 1)) (a b : Away 𝒜 (X i)) :
    pullAway φ i (a * b) = pullAway φ i a * pullAway φ i b :=
  map_mul ((φ.app (Proj.basicOpen 𝒜 (X i))).hom.comp (Proj.awayToSection 𝒜 (X i)).hom) a b

theorem pullAway_zero (i : Fin (n + 1)) : pullAway φ i 0 = 0 :=
  map_zero ((φ.app (Proj.basicOpen 𝒜 (X i))).hom.comp (Proj.awayToSection 𝒜 (X i)).hom)

theorem restrictFun_pullAway_left (i j : Fin (n + 1)) (a : Away 𝒜 (X i)) :
    ProjSpace.restrictFun (ProjSpace.pullbackOverlap_le_left φ i j) (pullAway φ i a)
      = (φ.app (Proj.basicOpen 𝒜 (X i * X j))).hom
          ((Proj.awayToSection 𝒜 (X i * X j)).hom (awayMap 𝒜 (ProjSpace.X_mem_one k n j) rfl a)) := by
  have h1 := congrArg (fun (ψ : CommRingCat.of (Away 𝒜 (X i)) ⟶ _) => ψ.hom a)
    (Proj.awayMap_awayToSection 𝒜 (ProjSpace.X_mem_one k n j)
      (rfl : (X i * X j : MvPolynomial (Fin (n + 1)) k) = X i * X j))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h1
  rw [h1]
  have h2 := congrArg (fun ψ => ψ.hom ((Proj.awayToSection 𝒜 (X i)).hom a))
    (φ.naturality (homOfLE (show Proj.basicOpen 𝒜 (X i * X j) ≤ Proj.basicOpen 𝒜 (X i) from by
      rw [Proj.basicOpen_mul]; exact inf_le_left)).op)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
  rw [h2]
  rfl

theorem restrictFun_pullAway_right (i j : Fin (n + 1)) (a : Away 𝒜 (X j)) :
    ProjSpace.restrictFun (ProjSpace.pullbackOverlap_le_right φ i j) (pullAway φ j a)
      = (φ.app (Proj.basicOpen 𝒜 (X i * X j))).hom
          ((Proj.awayToSection 𝒜 (X i * X j)).hom (awayMap 𝒜 (ProjSpace.X_mem_one k n i)
            (mul_comm (X i) (X j) : (X i * X j : MvPolynomial (Fin (n + 1)) k) = X j * X i) a)) := by
  have h1 := congrArg (fun (ψ : CommRingCat.of (Away 𝒜 (X j)) ⟶ _) => ψ.hom a)
    (Proj.awayMap_awayToSection 𝒜 (ProjSpace.X_mem_one k n i)
      (mul_comm (X i) (X j) : (X i * X j : MvPolynomial (Fin (n + 1)) k) = X j * X i))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h1
  rw [h1]
  have h2 := congrArg (fun ψ => ψ.hom ((Proj.awayToSection 𝒜 (X j)).hom a))
    (φ.naturality (homOfLE (show Proj.basicOpen 𝒜 (X i * X j) ≤ Proj.basicOpen 𝒜 (X j) from by
      rw [Proj.basicOpen_mul]; exact inf_le_right)).op)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
  rw [h2]
  rfl

theorem restrictFun_pullAway_frac (d : ℕ) (p : ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k d)) (i j : Fin (n + 1)) :
    ProjSpace.restrictFun (ProjSpace.pullbackOverlap_le_left φ i j) (pullAway φ i (frac d p i))
      = ProjSpace.restrictFun (ProjSpace.pullbackOverlap_le_left φ i j) (ProjSpace.frameUnit φ i j) ^ d
          * ProjSpace.restrictFun (ProjSpace.pullbackOverlap_le_right φ i j) (pullAway φ j (frac d p j)) := by
  rw [restrictFun_pullAway_left, restrictFun_pullAway_right, ProjSpace.restrictFun_frameUnit_left]
  let f := (φ.app (Proj.basicOpen 𝒜 (X i * X j))).hom.comp (Proj.awayToSection 𝒜 (X i * X j)).hom
  have hf : ∀ a, f a = (φ.app (Proj.basicOpen 𝒜 (X i * X j))).hom ((Proj.awayToSection 𝒜 (X i * X j)).hom a) :=
    fun _ => rfl
  rw [← hf, ← hf, ← hf, awayMap_frac_eq, map_mul, map_pow]
  rfl

end Comp

section Main

variable {A : Type u} [CommRing A] {n : ℕ} {Z : Scheme.{u}}
  (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A))

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A

theorem frameUnit_eq_pullAway (i j : Fin (n + 1)) :
    ProjSpace.frameUnit ι i j = pullAway ι i (ProjSpace.ratio A n i j) := rfl

theorem xMul_pow_apply (j : Fin (n + 1)) (k : ℕ) (f : ProjSpace.twistFam (ι ≫ ProjSpace.π A n) ι) (d : ℤ) (i : Fin (n + 1)) :
    (((ProjSpace.twistGradedModule ι (ι ≫ ProjSpace.π A n)).xMul j ^ k) f) d i =
      ProjSpace.restrictFun (inf_le_right : (⊤ : Z.Opens) ⊓ ProjSpace.pullbackChart ι i ≤ ProjSpace.pullbackChart ι i)
        (ProjSpace.frameUnit ι i j) ^ k * f (d - k) i := by
  induction k generalizing d with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    change ProjSpace.restrictFun (inf_le_right : (⊤ : Z.Opens) ⊓ ProjSpace.pullbackChart ι i ≤ ProjSpace.pullbackChart ι i)
        (ProjSpace.frameUnit ι i j) *
      (((ProjSpace.twistGradedModule ι (ι ≫ ProjSpace.π A n)).xMul j ^ k) f) (d - 1) i = _
    rw [ih, ← mul_assoc, ← pow_succ']
    congr 2
    push_cast
    ring

theorem exists_eq_pullAway_mk [IsClosedImmersion ι] (j : Fin (n + 1)) (z : Γ(Z, ProjSpace.pullbackChart ι j)) :
    ∃ (a : ℕ) (G : MvPolynomial (Fin (n + 1)) A) (hG : G ∈ 𝒜 a),
      z = pullAway ι j (Away.mk 𝒜 (ProjSpace.X_mem_one A n j) a G (by simpa using hG)) := by
  have hsurjι : Function.Surjective (ι.app (Proj.basicOpen 𝒜 (X j))) :=
    ι.app_surjective _ (Proj.isAffineOpen_basicOpen 𝒜 (X j) (ProjSpace.X_mem_one A n j) one_pos)
  have hsurjA : Function.Surjective (Proj.awayToSection 𝒜 (X j)).hom := by
    let e := Proj.basicOpenIsoAway 𝒜 (X j) (ProjSpace.X_mem_one A n j) one_pos
    intro s
    refine ⟨e.inv.hom s, ?_⟩
    change (e.inv ≫ e.hom).hom s = s
    rw [e.inv_hom_id]
    rfl
  obtain ⟨s, rfl⟩ := hsurjι z
  obtain ⟨q, rfl⟩ := hsurjA s
  obtain ⟨a, G, hG', rfl⟩ := HomogeneousLocalization.Away.mk_surjective 𝒜 (ProjSpace.X_mem_one A n j) q
  exact ⟨a, G, by simpa using hG', rfl⟩

theorem basicOpen_frameUnit_le (i j : Fin (n + 1)) :
    Z.basicOpen (ProjSpace.frameUnit ι i j) ≤ ProjSpace.pullbackChart ι j := by

  have hXi := ProjSpace.X_mem_one A n i
  have hXj := ProjSpace.X_mem_one A n j
  let D : (Proj 𝒜).Opens := Proj.basicOpen 𝒜 (X i)
  let s : Γ(Proj 𝒜, D) := (Proj.awayToSection 𝒜 (X i)).hom (ProjSpace.ratio A n i j)
  have h1 : Z.basicOpen (ProjSpace.frameUnit ι i j) = ι ⁻¹ᵁ (Proj 𝒜).basicOpen s :=
    (Scheme.preimage_basicOpen ι s).symm
  rw [h1]
  suffices hP : (Proj 𝒜).basicOpen s ≤ Proj.basicOpen 𝒜 (X j) from fun x hx => hP hx

  let e := Proj.basicOpenIsoSpec 𝒜 (X i) hXi one_pos
  have ht : ProjSpace.ratio A n i j = Away.isLocalizationElem hXi hXj := by
    apply HomogeneousLocalization.val_injective
    simp [ProjSpace.ratio, Away.isLocalizationElem, HomogeneousLocalization.Away.val_mk, pow_one]

  have ha : Proj.awayι 𝒜 (X i) hXi one_pos ⁻¹ᵁ Proj.basicOpen 𝒜 (X j) =
      PrimeSpectrum.basicOpen (Away.isLocalizationElem hXi hXj) :=
    Proj.awayι_preimage_basicOpen 𝒜 hXi one_pos hXj one_pos
  have hb : D.ι ⁻¹ᵁ Proj.basicOpen 𝒜 (X j) = e.hom ⁻¹ᵁ PrimeSpectrum.basicOpen (Away.isLocalizationElem hXi hXj) := by
    rw [← ha, ← Proj.basicOpenIsoSpec_inv_ι, Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, e.hom_inv_id]
    rfl

  have hc : D.ι ⁻¹ᵁ (Proj 𝒜).basicOpen s = e.hom ⁻¹ᵁ PrimeSpectrum.basicOpen (ProjSpace.ratio A n i j) := by
    rw [← Scheme.Opens.toSpecΓ_preimage_basicOpen]
    change D.toSpecΓ ⁻¹ᵁ PrimeSpectrum.basicOpen s =
      (Proj.basicOpenIsoSpec 𝒜 (X i) hXi one_pos).hom ⁻¹ᵁ PrimeSpectrum.basicOpen (ProjSpace.ratio A n i j)
    rw [Proj.basicOpenIsoSpec_hom, Proj.basicOpenToSpec, Scheme.Hom.comp_preimage]
    congr 1
  intro y hy
  have hyD : y ∈ D := (Proj 𝒜).basicOpen_le s hy
  have : (⟨y, hyD⟩ : D.toScheme) ∈ D.ι ⁻¹ᵁ (Proj 𝒜).basicOpen s := by
    show D.ι.base ⟨y, hyD⟩ ∈ (Proj 𝒜).basicOpen s
    simpa using hy
  rw [hc, ht, ← hb] at this
  simp at this ⊢
  exact this

theorem exists_pow_mul_eq_zero [IsClosedImmersion ι] (i j : Fin (n + 1)) (δ : Γ(Z, ProjSpace.pullbackChart ι i))
    (hδ : ProjSpace.restrictFun (ProjSpace.pullbackOverlap_le_left ι i j) δ = 0) :
    ∃ N : ℕ, ProjSpace.frameUnit ι i j ^ N * δ = 0 := by
  have hU : IsAffineOpen (ProjSpace.pullbackChart ι i) := ProjSpace.isAffineOpen_pullbackChart ι i
  set u := ProjSpace.frameUnit ι i j with hu
  haveI := hU.isLocalization_basicOpen u
  have hle : Z.basicOpen u ≤ ProjSpace.pullbackOverlap ι i j := by
    rw [ProjSpace.pullbackOverlap_eq_inf]
    exact le_inf (Z.basicOpen_le u) (basicOpen_frameUnit_le ι i j)
  have h0 : algebraMap Γ(Z, ProjSpace.pullbackChart ι i) Γ(Z, Z.basicOpen u) δ = 0 := by
    have : algebraMap Γ(Z, ProjSpace.pullbackChart ι i) Γ(Z, Z.basicOpen u) δ =
        ProjSpace.restrictFun hle (ProjSpace.restrictFun (ProjSpace.pullbackOverlap_le_left ι i j) δ) := by
      rw [ProjSpace.restrictFun_restrictFun]; rfl
    rw [this, hδ, map_zero]
  obtain ⟨⟨_, N, rfl⟩, hN⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers u) _ δ).mp h0
  exact ⟨N, hN⟩

theorem pullAway_pow (i : Fin (n + 1)) (a : Away 𝒜 (X i)) (N : ℕ) :
    pullAway ι i (a ^ N) = pullAway ι i a ^ N :=
  map_pow ((ι.app (Proj.basicOpen 𝒜 (X i))).hom.comp (Proj.awayToSection 𝒜 (X i)).hom) a N

theorem frac_congr {d₁ d₂ : ℕ} (h : d₁ = d₂) (p : ↥(𝒜 d₁)) (i : Fin (n + 1)) :
    frac d₁ p i = frac d₂ ⟨p.1, h ▸ p.2⟩ i := by
  subst h; rfl

theorem frameUnit_pow_mul_pullAway_frac (i j : Fin (n + 1)) (N d : ℕ) (p : ↥(𝒜 d)) :
    ProjSpace.frameUnit ι i j ^ N * pullAway ι i (frac d p i) =
      pullAway ι i (frac (d + N) ⟨X j ^ N * p.1, by
        have h := SetLike.mul_mem_graded (SetLike.pow_mem_graded N (ProjSpace.X_mem_one A n j)) p.2
        rwa [smul_eq_mul, mul_one, Nat.add_comm N d] at h⟩ i) := by
  rw [frameUnit_eq_pullAway, ← pullAway_pow, ← pullAway_mul]
  congr 1
  apply HomogeneousLocalization.val_injective
  rw [val_mul, val_pow, ProjSpace.ratio, HomogeneousLocalization.Away.val_mk, val_frac, val_frac,
    Localization.mk_pow, Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, SubmonoidClass.coe_pow]
  ring

end Main

end SatUnitBody

open SatUnitBody in
theorem solution
    {A : Type u} [CommRing A] {n : ℕ} {Z : Scheme.{u}}
    (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)) [IsClosedImmersion ι]
    (e : ℕ) (m : ProjSpace.twistFam (ι ≫ ProjSpace.π A n) ι)
    (hm : m ∈ (ProjSpace.twistGradedModule ι (ι ≫ ProjSpace.π A n)).grade (e : ℤ)) (j : Fin (n + 1)) :
    ∃ (k : ℕ) (F : MvPolynomial (Fin (n + 1)) A) (hF : F.IsHomogeneous (e + k)),
      ∀ i : Fin (n + 1),
        (((ProjSpace.twistGradedModule ι (ι ≫ ProjSpace.π A n)).xMul j ^ k) m) ((e + k : ℕ) : ℤ) i =
          ProjSpace.restrictFun
            (inf_le_right : (⊤ : Z.Opens) ⊓ ProjSpace.pullbackChart ι i ≤ ProjSpace.pullbackChart ι i)
            ((ι.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (MvPolynomial.X i)))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (MvPolynomial.X i)
                (HomogeneousLocalization.mk
                  { deg := e + k
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule (e + k) F).mpr hF⟩
                    den := ⟨MvPolynomial.X i ^ (e + k), (MvPolynomial.mem_homogeneousSubmodule (e + k) _).mpr
                      (MvPolynomial.isHomogeneous_X_pow i (e + k))⟩
                    den_mem := ⟨e + k, rfl⟩ }))) := by
  classical
  have hXi : ∀ i : Fin (n + 1), (X i : MvPolynomial (Fin (n + 1)) A) ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A 1 :=
    fun i => ProjSpace.X_mem_one A n i
  have hWU : ∀ i : Fin (n + 1), ((⊤ : Z.Opens) ⊓ ProjSpace.pullbackChart ι i) ≤ ProjSpace.pullbackChart ι i :=
    fun i => inf_le_right
  have hUW : ∀ i : Fin (n + 1), ProjSpace.pullbackChart ι i ≤ (⊤ : Z.Opens) ⊓ ProjSpace.pullbackChart ι i :=
    fun i => le_inf le_top le_rfl
  have hVW : ∀ i : Fin (n + 1), ProjSpace.pullbackOverlap ι i j ≤ (⊤ : Z.Opens) ⊓ ProjSpace.pullbackChart ι i :=
    fun i => (ProjSpace.pullbackOverlap_le_left ι i j).trans (hUW i)
  have hVWj : ∀ i : Fin (n + 1), ProjSpace.pullbackOverlap ι i j ≤ (⊤ : Z.Opens) ⊓ ProjSpace.pullbackChart ι j :=
    fun i => (ProjSpace.pullbackOverlap_le_right ι i j).trans (hUW j)
  have rt : ∀ (i : Fin (n + 1)) (x : Γ(Z, (⊤ : Z.Opens) ⊓ ProjSpace.pullbackChart ι i)),
      ProjSpace.restrictFun (hWU i) (ProjSpace.restrictFun (hUW i) x) = x := fun i x => by
    rw [ProjSpace.restrictFun_restrictFun]; exact ProjSpace.restrictFun_refl x
  have rt' : ∀ (i : Fin (n + 1)) (y : Γ(Z, ProjSpace.pullbackChart ι i)),
      ProjSpace.restrictFun (hUW i) (ProjSpace.restrictFun (hWU i) y) = y := fun i y => by
    rw [ProjSpace.restrictFun_restrictFun]; exact ProjSpace.restrictFun_refl y

  have hcomp : ProjSpace.TwistCompatible ι e ⊤ (m (e : ℤ)) := by
    have h := hm.2.2 (by exact_mod_cast Nat.zero_le e)
    simpa only [Int.toNat_natCast] using h

  obtain ⟨a, G, hG, hmj⟩ := exists_eq_pullAway_mk ι j (ProjSpace.restrictFun (hUW j) (m (e : ℤ) j))
  have hGa : G ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A (a • 1) := by simpa using hG

  let p₀ : ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A (e + a)) := ⟨X j ^ e * G, by
    have h := SetLike.mul_mem_graded (SetLike.pow_mem_graded e (hXi j)) hG
    rwa [smul_eq_mul, mul_one] at h⟩
  let f : ∀ i : Fin (n + 1), Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X i * X j) →+*
      Γ(Z, ProjSpace.pullbackOverlap ι i j) := fun i =>
    (ι.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X i * X j))).hom.comp
      (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X i * X j)).hom
  have hf : ∀ (i : Fin (n + 1)) x, f i x =
      (ι.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X i * X j))).hom
        ((Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X i * X j)).hom x) := fun _ _ => rfl
  have claim2 : ∀ i : Fin (n + 1),
      ProjSpace.restrictFun (ProjSpace.pullbackOverlap_le_left ι i j)
        (ProjSpace.frameUnit ι i j ^ a * ProjSpace.restrictFun (hUW i) (m (e : ℤ) i)) =
      ProjSpace.restrictFun (ProjSpace.pullbackOverlap_le_left ι i j) (pullAway ι i (frac (e + a) p₀ i)) := by
    intro i
    have hc := congrArg (ProjSpace.restrictFun (le_inf (hVW i) (ProjSpace.pullbackOverlap_le_right ι i j) :
      ProjSpace.pullbackOverlap ι i j ≤ ((⊤ : Z.Opens) ⊓ ProjSpace.pullbackChart ι i) ⊓ ProjSpace.pullbackChart ι j))
      (hcomp i j)
    simp only [map_mul, map_pow, ProjSpace.restrictFun_restrictFun] at hc
    have hmjV : ProjSpace.restrictFun (hVWj i) (m (e : ℤ) j) =
        ProjSpace.restrictFun (ProjSpace.pullbackOverlap_le_right ι i j)
          (pullAway ι j (Away.mk _ (hXi j) a G hGa)) := by
      rw [← hmj, ProjSpace.restrictFun_restrictFun]
    rw [map_mul, map_pow, ProjSpace.restrictFun_restrictFun,
      ProjSpace.restrictFun_irrel ((ProjSpace.pullbackOverlap_le_left ι i j).trans (hUW i)) (hVW i),
      ProjSpace.restrictFun_irrel _ (hVW i) (m (e : ℤ) i)] at *
    rw [hc, ProjSpace.restrictFun_irrel _ (hVWj i) (m (e : ℤ) j), hmjV, restrictFun_pullAway_right,
      ProjSpace.restrictFun_frameUnit_left, restrictFun_pullAway_left, ← hf, ← hf, ← hf, ← map_pow (f i), ← map_pow (f i),
      ← map_mul (f i), ← map_mul (f i)]
    congr 1
    apply HomogeneousLocalization.val_injective
    rw [val_mul, val_mul, val_pow, val_pow, frac, val_awayMap_mk, HomogeneousLocalization.Away.mk, val_awayMap_mk,
      ProjSpace.val_awayMap_ratio A n i j j (hXi j) rfl _ (X j) (by rw [ProjSpace.ratio, HomogeneousLocalization.Away.val_mk]),
      Localization.mk_pow, Localization.mk_pow, Localization.mk_mul, Localization.mk_mul, Localization.mk_eq_mk_iff,
      Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, SubmonoidClass.coe_pow]
    ring

  have hkill : ∀ i : Fin (n + 1), ∃ N : ℕ, ProjSpace.frameUnit ι i j ^ N *
      (ProjSpace.frameUnit ι i j ^ a * ProjSpace.restrictFun (hUW i) (m (e : ℤ) i) - pullAway ι i (frac (e + a) p₀ i)) = 0 := by
    intro i
    apply exists_pow_mul_eq_zero ι i j
    rw [map_sub, claim2 i, sub_self]
  choose Nf hNf using hkill
  let N : ℕ := ∑ i, Nf i
  have hNle : ∀ i, Nf i ≤ N := fun i => Finset.single_le_sum (fun i _ => Nat.zero_le (Nf i)) (Finset.mem_univ i)

  have hFhom : (X j ^ N * (X j ^ e * G) : MvPolynomial (Fin (n + 1)) A).IsHomogeneous (e + (a + N)) := by
    have h := (MvPolynomial.isHomogeneous_X_pow j N).mul ((MvPolynomial.isHomogeneous_X_pow j e).mul
      ((MvPolynomial.mem_homogeneousSubmodule a G).mp hG))
    convert h using 1; omega
  refine ⟨a + N, X j ^ N * (X j ^ e * G), hFhom, fun i => ?_⟩

  have hinj : Function.Injective (ProjSpace.restrictFun (hUW i)) := fun x y hxy => by
    rw [← rt i x, ← rt i y, hxy]
  apply hinj
  rw [xMul_pow_apply, map_mul, map_pow, rt', rt']
  have hidx : ((e + (a + N) : ℕ) : ℤ) - ((a + N : ℕ) : ℤ) = (e : ℤ) := by push_cast; ring
  rw [hidx]
  change ProjSpace.frameUnit ι i j ^ (a + N) * ProjSpace.restrictFun (hUW i) (m (e : ℤ) i) =
    pullAway ι i (frac (e + (a + N)) ⟨X j ^ N * (X j ^ e * G),
      (MvPolynomial.mem_homogeneousSubmodule (e + (a + N)) _).mpr hFhom⟩ i)
  have hsplit : ProjSpace.frameUnit ι i j ^ (a + N) * ProjSpace.restrictFun (hUW i) (m (e : ℤ) i) =
      ProjSpace.frameUnit ι i j ^ N * pullAway ι i (frac (e + a) p₀ i) +
      ProjSpace.frameUnit ι i j ^ (N - Nf i) * (ProjSpace.frameUnit ι i j ^ Nf i *
        (ProjSpace.frameUnit ι i j ^ a * ProjSpace.restrictFun (hUW i) (m (e : ℤ) i) - pullAway ι i (frac (e + a) p₀ i))) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (hNle i)]
    ring
  rw [hsplit, hNf i, mul_zero, add_zero, frameUnit_pow_mul_pullAway_frac,
    frac_congr (show e + a + N = e + (a + N) by omega)]
end S_AlgebraicGeometry_ProjSpace_exists_isHomogeneous_forall_xMul_pow_apply_eq_of_isClosedImmersion
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.ProjSpace.exists_isHomogeneous_forall_xMul_pow_apply_eq_of_isClosedImmersion
    {A : Type u} [CommRing A] {n : ℕ} {Z : Scheme.{u}}
    (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)) [IsClosedImmersion ι]
    (e : ℕ) (m : ProjSpace.twistFam (ι ≫ ProjSpace.π A n) ι)
    (hm : m ∈ (ProjSpace.twistGradedModule ι (ι ≫ ProjSpace.π A n)).grade (e : ℤ)) (j : Fin (n + 1)) :
    ∃ (k : ℕ) (F : MvPolynomial (Fin (n + 1)) A) (hF : F.IsHomogeneous (e + k)),
      ∀ i : Fin (n + 1),
        (((ProjSpace.twistGradedModule ι (ι ≫ ProjSpace.π A n)).xMul j ^ k) m) ((e + k : ℕ) : ℤ) i =
          ProjSpace.restrictFun
            (inf_le_right : (⊤ : Z.Opens) ⊓ ProjSpace.pullbackChart ι i ≤ ProjSpace.pullbackChart ι i)
            ((ι.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (MvPolynomial.X i)))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (MvPolynomial.X i)
                (HomogeneousLocalization.mk
                  { deg := e + k
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule (e + k) F).mpr hF⟩
                    den := ⟨MvPolynomial.X i ^ (e + k), (MvPolynomial.mem_homogeneousSubmodule (e + k) _).mpr
                      (MvPolynomial.isHomogeneous_X_pow i (e + k))⟩
                    den_mem := ⟨e + k, rfl⟩ }))) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_ProjSpace_exists_isHomogeneous_forall_xMul_pow_apply_eq_of_isClosedImmersion.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_ProjSpace_exists_forall_mem_grade_exists_isHomogeneous_forall_apply_eq_of_isClosedImmersion

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

open HomogeneousLocalization

noncomputable section

namespace PolySurjBody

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

section Frac

variable {k : Type u} [CommRing k] {n : ℕ}

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k

noncomputable def frac (d : ℕ) (p : ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k d)) (i : Fin (n + 1)) : Away 𝒜 (X i) :=
  HomogeneousLocalization.mk
    { deg := d
      num := ⟨p.1, p.2⟩
      den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩
      den_mem := ⟨d, rfl⟩ }

theorem val_frac (d : ℕ) (p : ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k d)) (i : Fin (n + 1)) :
    (frac d p i).val = Localization.mk p.1 (⟨MvPolynomial.X i ^ d, ⟨d, rfl⟩⟩ : Submonoid.powers (MvPolynomial.X i)) := rfl

theorem frac_add (d : ℕ) (p q : ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k d)) (i : Fin (n + 1)) :
    frac d (p + q) i = frac d p i + frac d q i := by
  apply HomogeneousLocalization.val_injective
  rw [val_add, val_frac, val_frac, val_frac, Localization.add_mk_self]
  rfl

theorem frac_smul (d : ℕ) (c : k) (p : ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k d)) (i : Fin (n + 1)) :
    frac d (c • p) i = algebraMap k (Away 𝒜 (X i)) c * frac d p i := by
  apply HomogeneousLocalization.val_injective
  rw [val_mul, val_frac, val_frac, ProjSpace.val_algebraMap, ← Localization.mk_one_eq_algebraMap,
    Localization.mk_mul, one_mul]
  congr 1
  rw [Submodule.coe_smul, MvPolynomial.smul_eq_C_mul]

theorem awayMap_frac_eq (d : ℕ) (p : ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k d)) (i j : Fin (n + 1)) :
    awayMap 𝒜 (ProjSpace.X_mem_one k n j) rfl (frac d p i)
      = awayMap 𝒜 (ProjSpace.X_mem_one k n j) rfl (ProjSpace.ratio k n i j) ^ d
          * awayMap 𝒜 (ProjSpace.X_mem_one k n i)
              (mul_comm (X i) (X j) : (X i * X j : MvPolynomial (Fin (n + 1)) k) = X j * X i) (frac d p j) := by
  apply HomogeneousLocalization.val_injective
  rw [val_mul, val_pow]
  rw [frac, val_awayMap_mk, frac, val_awayMap_mk,
    ProjSpace.val_awayMap_ratio k n i j j (ProjSpace.X_mem_one k n j) rfl _ (X j) (by rw [ProjSpace.ratio, Away.val_mk]),
    Localization.mk_pow, Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, SubmonoidClass.coe_pow]
  ring

end Frac

section Comp

variable {k : Type u} [CommRing k] {n : ℕ} {Z : Scheme.{u}}
  (φ : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k))

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k

noncomputable def pullAway (i : Fin (n + 1)) (a : Away 𝒜 (X i)) : Γ(Z, ProjSpace.pullbackChart φ i) :=
  (φ.app (Proj.basicOpen 𝒜 (X i))).hom ((Proj.awayToSection 𝒜 (X i)).hom a)

theorem pullAway_eq (i : Fin (n + 1)) (a : Away 𝒜 (X i)) :
    pullAway φ i a = (φ.app (Proj.basicOpen 𝒜 (X i))) (Proj.awayToSection 𝒜 (X i) a) := rfl

theorem pullAway_add (i : Fin (n + 1)) (a b : Away 𝒜 (X i)) :
    pullAway φ i (a + b) = pullAway φ i a + pullAway φ i b :=
  map_add ((φ.app (Proj.basicOpen 𝒜 (X i))).hom.comp (Proj.awayToSection 𝒜 (X i)).hom) a b

theorem pullAway_mul (i : Fin (n + 1)) (a b : Away 𝒜 (X i)) :
    pullAway φ i (a * b) = pullAway φ i a * pullAway φ i b :=
  map_mul ((φ.app (Proj.basicOpen 𝒜 (X i))).hom.comp (Proj.awayToSection 𝒜 (X i)).hom) a b

theorem pullAway_zero (i : Fin (n + 1)) : pullAway φ i 0 = 0 :=
  map_zero ((φ.app (Proj.basicOpen 𝒜 (X i))).hom.comp (Proj.awayToSection 𝒜 (X i)).hom)

theorem restrictFun_pullAway_left (i j : Fin (n + 1)) (a : Away 𝒜 (X i)) :
    ProjSpace.restrictFun (ProjSpace.pullbackOverlap_le_left φ i j) (pullAway φ i a)
      = (φ.app (Proj.basicOpen 𝒜 (X i * X j))).hom
          ((Proj.awayToSection 𝒜 (X i * X j)).hom (awayMap 𝒜 (ProjSpace.X_mem_one k n j) rfl a)) := by
  have h1 := congrArg (fun (ψ : CommRingCat.of (Away 𝒜 (X i)) ⟶ _) => ψ.hom a)
    (Proj.awayMap_awayToSection 𝒜 (ProjSpace.X_mem_one k n j)
      (rfl : (X i * X j : MvPolynomial (Fin (n + 1)) k) = X i * X j))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h1
  rw [h1]
  have h2 := congrArg (fun ψ => ψ.hom ((Proj.awayToSection 𝒜 (X i)).hom a))
    (φ.naturality (homOfLE (show Proj.basicOpen 𝒜 (X i * X j) ≤ Proj.basicOpen 𝒜 (X i) from by
      rw [Proj.basicOpen_mul]; exact inf_le_left)).op)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
  rw [h2]
  rfl

theorem restrictFun_pullAway_right (i j : Fin (n + 1)) (a : Away 𝒜 (X j)) :
    ProjSpace.restrictFun (ProjSpace.pullbackOverlap_le_right φ i j) (pullAway φ j a)
      = (φ.app (Proj.basicOpen 𝒜 (X i * X j))).hom
          ((Proj.awayToSection 𝒜 (X i * X j)).hom (awayMap 𝒜 (ProjSpace.X_mem_one k n i)
            (mul_comm (X i) (X j) : (X i * X j : MvPolynomial (Fin (n + 1)) k) = X j * X i) a)) := by
  have h1 := congrArg (fun (ψ : CommRingCat.of (Away 𝒜 (X j)) ⟶ _) => ψ.hom a)
    (Proj.awayMap_awayToSection 𝒜 (ProjSpace.X_mem_one k n i)
      (mul_comm (X i) (X j) : (X i * X j : MvPolynomial (Fin (n + 1)) k) = X j * X i))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h1
  rw [h1]
  have h2 := congrArg (fun ψ => ψ.hom ((Proj.awayToSection 𝒜 (X j)).hom a))
    (φ.naturality (homOfLE (show Proj.basicOpen 𝒜 (X i * X j) ≤ Proj.basicOpen 𝒜 (X j) from by
      rw [Proj.basicOpen_mul]; exact inf_le_right)).op)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
  rw [h2]
  rfl

theorem restrictFun_pullAway_frac (d : ℕ) (p : ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k d)) (i j : Fin (n + 1)) :
    ProjSpace.restrictFun (ProjSpace.pullbackOverlap_le_left φ i j) (pullAway φ i (frac d p i))
      = ProjSpace.restrictFun (ProjSpace.pullbackOverlap_le_left φ i j) (ProjSpace.frameUnit φ i j) ^ d
          * ProjSpace.restrictFun (ProjSpace.pullbackOverlap_le_right φ i j) (pullAway φ j (frac d p j)) := by
  rw [restrictFun_pullAway_left, restrictFun_pullAway_right, ProjSpace.restrictFun_frameUnit_left]
  let f := (φ.app (Proj.basicOpen 𝒜 (X i * X j))).hom.comp (Proj.awayToSection 𝒜 (X i * X j)).hom
  have hf : ∀ a, f a = (φ.app (Proj.basicOpen 𝒜 (X i * X j))).hom ((Proj.awayToSection 𝒜 (X i * X j)).hom a) :=
    fun _ => rfl
  rw [← hf, ← hf, ← hf, awayMap_frac_eq, map_mul, map_pow]
  rfl

theorem pullAway_algebraMap (i : Fin (n + 1)) (c : k) {W : Z.Opens} (hW : W ≤ ProjSpace.pullbackChart φ i) :
    ProjSpace.restrictFun hW (pullAway φ i (algebraMap k (Away 𝒜 (X i)) c))
      = (Scheme.TwoAffineOpenCover.algebraOfHom (φ ≫ ProjSpace.π k n) W).algebraMap c := by
  rw [Scheme.TwoAffineOpenCover.algebraMap_algebraOfHom, Scheme.Hom.comp_appLE, CommRingCat.comp_apply]
  change _ = (φ.appLE ⊤ W _) ((ProjSpace.π k n).appTop ((Scheme.ΓSpecIso (.of k)).inv c))
  rw [pullAway, ← map_appTop_π_eq_awayToSection_algebraMap k n i c]

  have : φ.appLE ⊤ W (hW.trans (by simp)) =
      (Proj 𝒜).presheaf.map (homOfLE (le_top : Proj.basicOpen 𝒜 (X i) ≤ ⊤)).op ≫
        φ.appLE (Proj.basicOpen 𝒜 (X i)) W hW := by
    rw [Scheme.Hom.map_appLE]
  rw [this, CommRingCat.comp_apply]
  rfl

end Comp

section Main

variable {A : Type u} [CommRing A] {n : ℕ} {Z : Scheme.{u}}
  (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A))

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A

theorem frameUnit_eq_pullAway (i j : Fin (n + 1)) :
    ProjSpace.frameUnit ι i j = pullAway ι i (ProjSpace.ratio A n i j) := rfl

theorem xMul_pow_apply (j : Fin (n + 1)) (k : ℕ) (f : ProjSpace.twistFam (ι ≫ ProjSpace.π A n) ι) (d : ℤ) (i : Fin (n + 1)) :
    (((ProjSpace.twistGradedModule ι (ι ≫ ProjSpace.π A n)).xMul j ^ k) f) d i =
      ProjSpace.restrictFun (inf_le_right : (⊤ : Z.Opens) ⊓ ProjSpace.pullbackChart ι i ≤ ProjSpace.pullbackChart ι i)
        (ProjSpace.frameUnit ι i j) ^ k * f (d - k) i := by
  induction k generalizing d with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    change ProjSpace.restrictFun (inf_le_right : (⊤ : Z.Opens) ⊓ ProjSpace.pullbackChart ι i ≤ ProjSpace.pullbackChart ι i)
        (ProjSpace.frameUnit ι i j) *
      (((ProjSpace.twistGradedModule ι (ι ≫ ProjSpace.π A n)).xMul j ^ k) f) (d - 1) i = _
    rw [ih, ← mul_assoc, ← pow_succ']
    congr 2
    push_cast
    ring

theorem exists_eq_pullAway_mk [IsClosedImmersion ι] (j : Fin (n + 1)) (z : Γ(Z, ProjSpace.pullbackChart ι j)) :
    ∃ (a : ℕ) (G : MvPolynomial (Fin (n + 1)) A) (hG : G ∈ 𝒜 a),
      z = pullAway ι j (Away.mk 𝒜 (ProjSpace.X_mem_one A n j) a G (by simpa using hG)) := by
  have hsurjι : Function.Surjective (ι.app (Proj.basicOpen 𝒜 (X j))) :=
    ι.app_surjective _ (Proj.isAffineOpen_basicOpen 𝒜 (X j) (ProjSpace.X_mem_one A n j) one_pos)
  have hsurjA : Function.Surjective (Proj.awayToSection 𝒜 (X j)).hom := by
    let e := Proj.basicOpenIsoAway 𝒜 (X j) (ProjSpace.X_mem_one A n j) one_pos
    intro s
    refine ⟨e.inv.hom s, ?_⟩
    change (e.inv ≫ e.hom).hom s = s
    rw [e.inv_hom_id]
    rfl
  obtain ⟨s, rfl⟩ := hsurjι z
  obtain ⟨q, rfl⟩ := hsurjA s
  obtain ⟨a, G, hG', rfl⟩ := HomogeneousLocalization.Away.mk_surjective 𝒜 (ProjSpace.X_mem_one A n j) q
  exact ⟨a, G, by simpa using hG', rfl⟩

theorem basicOpen_frameUnit_le (i j : Fin (n + 1)) :
    Z.basicOpen (ProjSpace.frameUnit ι i j) ≤ ProjSpace.pullbackChart ι j := by

  have hXi := ProjSpace.X_mem_one A n i
  have hXj := ProjSpace.X_mem_one A n j
  let D : (Proj 𝒜).Opens := Proj.basicOpen 𝒜 (X i)
  let s : Γ(Proj 𝒜, D) := (Proj.awayToSection 𝒜 (X i)).hom (ProjSpace.ratio A n i j)
  have h1 : Z.basicOpen (ProjSpace.frameUnit ι i j) = ι ⁻¹ᵁ (Proj 𝒜).basicOpen s :=
    (Scheme.preimage_basicOpen ι s).symm
  rw [h1]
  suffices hP : (Proj 𝒜).basicOpen s ≤ Proj.basicOpen 𝒜 (X j) from fun x hx => hP hx

  let e := Proj.basicOpenIsoSpec 𝒜 (X i) hXi one_pos
  have ht : ProjSpace.ratio A n i j = Away.isLocalizationElem hXi hXj := by
    apply HomogeneousLocalization.val_injective
    simp [ProjSpace.ratio, Away.isLocalizationElem, HomogeneousLocalization.Away.val_mk, pow_one]

  have ha : Proj.awayι 𝒜 (X i) hXi one_pos ⁻¹ᵁ Proj.basicOpen 𝒜 (X j) =
      PrimeSpectrum.basicOpen (Away.isLocalizationElem hXi hXj) :=
    Proj.awayι_preimage_basicOpen 𝒜 hXi one_pos hXj one_pos
  have hb : D.ι ⁻¹ᵁ Proj.basicOpen 𝒜 (X j) = e.hom ⁻¹ᵁ PrimeSpectrum.basicOpen (Away.isLocalizationElem hXi hXj) := by
    rw [← ha, ← Proj.basicOpenIsoSpec_inv_ι, Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, e.hom_inv_id]
    rfl

  have hc : D.ι ⁻¹ᵁ (Proj 𝒜).basicOpen s = e.hom ⁻¹ᵁ PrimeSpectrum.basicOpen (ProjSpace.ratio A n i j) := by
    rw [← Scheme.Opens.toSpecΓ_preimage_basicOpen]
    change D.toSpecΓ ⁻¹ᵁ PrimeSpectrum.basicOpen s =
      (Proj.basicOpenIsoSpec 𝒜 (X i) hXi one_pos).hom ⁻¹ᵁ PrimeSpectrum.basicOpen (ProjSpace.ratio A n i j)
    rw [Proj.basicOpenIsoSpec_hom, Proj.basicOpenToSpec, Scheme.Hom.comp_preimage]
    congr 1
  intro y hy
  have hyD : y ∈ D := (Proj 𝒜).basicOpen_le s hy
  have : (⟨y, hyD⟩ : D.toScheme) ∈ D.ι ⁻¹ᵁ (Proj 𝒜).basicOpen s := by
    show D.ι.base ⟨y, hyD⟩ ∈ (Proj 𝒜).basicOpen s
    simpa using hy
  rw [hc, ht, ← hb] at this
  simp at this ⊢
  exact this

theorem exists_pow_mul_eq_zero [IsClosedImmersion ι] (i j : Fin (n + 1)) (δ : Γ(Z, ProjSpace.pullbackChart ι i))
    (hδ : ProjSpace.restrictFun (ProjSpace.pullbackOverlap_le_left ι i j) δ = 0) :
    ∃ N : ℕ, ProjSpace.frameUnit ι i j ^ N * δ = 0 := by
  have hU : IsAffineOpen (ProjSpace.pullbackChart ι i) := ProjSpace.isAffineOpen_pullbackChart ι i
  set u := ProjSpace.frameUnit ι i j with hu
  haveI := hU.isLocalization_basicOpen u
  have hle : Z.basicOpen u ≤ ProjSpace.pullbackOverlap ι i j := by
    rw [ProjSpace.pullbackOverlap_eq_inf]
    exact le_inf (Z.basicOpen_le u) (basicOpen_frameUnit_le ι i j)
  have h0 : algebraMap Γ(Z, ProjSpace.pullbackChart ι i) Γ(Z, Z.basicOpen u) δ = 0 := by
    have : algebraMap Γ(Z, ProjSpace.pullbackChart ι i) Γ(Z, Z.basicOpen u) δ =
        ProjSpace.restrictFun hle (ProjSpace.restrictFun (ProjSpace.pullbackOverlap_le_left ι i j) δ) := by
      rw [ProjSpace.restrictFun_restrictFun]; rfl
    rw [this, hδ, map_zero]
  obtain ⟨⟨_, N, rfl⟩, hN⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers u) _ δ).mp h0
  exact ⟨N, hN⟩

theorem pullAway_pow (i : Fin (n + 1)) (a : Away 𝒜 (X i)) (N : ℕ) :
    pullAway ι i (a ^ N) = pullAway ι i a ^ N :=
  map_pow ((ι.app (Proj.basicOpen 𝒜 (X i))).hom.comp (Proj.awayToSection 𝒜 (X i)).hom) a N

theorem frac_congr {d₁ d₂ : ℕ} (h : d₁ = d₂) (p : ↥(𝒜 d₁)) (i : Fin (n + 1)) :
    frac d₁ p i = frac d₂ ⟨p.1, h ▸ p.2⟩ i := by
  subst h; rfl

theorem frameUnit_pow_mul_pullAway_frac (i j : Fin (n + 1)) (N d : ℕ) (p : ↥(𝒜 d)) :
    ProjSpace.frameUnit ι i j ^ N * pullAway ι i (frac d p i) =
      pullAway ι i (frac (d + N) ⟨X j ^ N * p.1, by
        have h := SetLike.mul_mem_graded (SetLike.pow_mem_graded N (ProjSpace.X_mem_one A n j)) p.2
        rwa [smul_eq_mul, mul_one, Nat.add_comm N d] at h⟩ i) := by
  rw [frameUnit_eq_pullAway, ← pullAway_pow, ← pullAway_mul]
  congr 1
  apply HomogeneousLocalization.val_injective
  rw [val_mul, val_pow, ProjSpace.ratio, HomogeneousLocalization.Away.val_mk, val_frac, val_frac,
    Localization.mk_pow, Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, SubmonoidClass.coe_pow]
  ring

end Main

section Units

variable {A : Type u} [CommRing A] {n : ℕ} {Z : Scheme.{u}}
  (φ : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A))

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A
local notation "MM" => ProjSpace.twistGradedModule φ (φ ≫ ProjSpace.π A n)

def unitFam (d : ℕ) (p : ↥(𝒜 d)) : ProjSpace.twistFam (φ ≫ ProjSpace.π A n) φ :=
  ProjSpace.objToTwistFam φ (φ ≫ ProjSpace.π A n) d ((AlgebraicGeometry.ProjSpace.exists_linearMap_homogeneousSubmodule_twistObj_top_val_eq φ d).choose p)

theorem unitFam_mem (d : ℕ) (p : ↥(𝒜 d)) : unitFam φ d p ∈ (MM).grade (d : ℤ) :=
  ProjSpace.objToTwistFam_mem φ (φ ≫ ProjSpace.π A n) d _

theorem unitFam_apply_self (d : ℕ) (p : ↥(𝒜 d)) (i : Fin (n + 1)) :
    unitFam φ d p (d : ℤ) i = ProjSpace.restrictFun (inf_le_right : (⊤ : Z.Opens) ⊓ ProjSpace.pullbackChart φ i ≤ ProjSpace.pullbackChart φ i)
      (pullAway φ i (frac d p i)) := by
  have h := (AlgebraicGeometry.ProjSpace.exists_linearMap_homogeneousSubmodule_twistObj_top_val_eq φ d).choose_spec.1 p.1 ((MvPolynomial.mem_homogeneousSubmodule d p.1).mp p.2) i
  simp only [unitFam, ProjSpace.objToTwistFam, if_pos]
  exact h

theorem unitFam_apply_ne (d : ℕ) (p : ↥(𝒜 d)) (d' : ℤ) (hd : d' ≠ d) (i : Fin (n + 1)) :
    unitFam φ d p d' i = 0 := by
  simp only [unitFam, ProjSpace.objToTwistFam, if_neg hd]
  rfl

theorem unitFam_add (d : ℕ) (p q : ↥(𝒜 d)) : unitFam φ d (p + q) = unitFam φ d p + unitFam φ d q := by
  funext d' i
  by_cases hd : d' = d
  · subst hd
    change _ = unitFam φ d p (d : ℤ) i + unitFam φ d q (d : ℤ) i
    rw [unitFam_apply_self, unitFam_apply_self, unitFam_apply_self, frac_add, pullAway_add, map_add]
  · change _ = unitFam φ d p d' i + unitFam φ d q d' i
    rw [unitFam_apply_ne φ d _ d' hd, unitFam_apply_ne φ d _ d' hd, unitFam_apply_ne φ d _ d' hd, add_zero]

theorem unitFam_smul (d : ℕ) (c : A) (p : ↥(𝒜 d)) : unitFam φ d (c • p) = c • unitFam φ d p := by
  funext d' i
  by_cases hd : d' = d
  · subst hd
    rw [ProjSpace.twistFam.smul_apply, unitFam_apply_self, unitFam_apply_self, frac_smul, pullAway_mul, map_mul,
      pullAway_algebraMap]
  · rw [ProjSpace.twistFam.smul_apply, unitFam_apply_ne φ d _ d' hd, unitFam_apply_ne φ d _ d' hd, mul_zero]

theorem xMul_unitFam (j : Fin (n + 1)) (d : ℕ) (p : ↥(𝒜 d)) :
    (MM).xMul j (unitFam φ d p) = unitFam φ (d + 1) ⟨X j * p.1, by
      have h := SetLike.mul_mem_graded (ProjSpace.X_mem_one A n j) p.2
      rwa [Nat.add_comm 1 d] at h⟩ := by
  funext d' i
  change ProjSpace.restrictFun (inf_le_right : (⊤ : Z.Opens) ⊓ ProjSpace.pullbackChart φ i ≤ ProjSpace.pullbackChart φ i)
      (ProjSpace.frameUnit φ i j) * unitFam φ d p (d' - 1) i = _
  by_cases hd : d' = (d + 1 : ℕ)
  · subst hd
    have h1 : ((d + 1 : ℕ) : ℤ) - 1 = (d : ℤ) := by push_cast; ring
    rw [h1, unitFam_apply_self, unitFam_apply_self, ← map_mul, ← pow_one (ProjSpace.frameUnit φ i j),
      frameUnit_pow_mul_pullAway_frac]
    congr 3
    apply Subtype.ext
    simp only [pow_one]
  · rw [unitFam_apply_ne φ (d + 1) _ d' hd, unitFam_apply_ne φ d _ (d' - 1) (by intro h; apply hd; omega), mul_zero]

end Units

section UnitsMon

variable {A : Type u} [CommRing A] {n : ℕ} {Z : Scheme.{u}}
  (φ : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A))

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A
local notation "MM" => ProjSpace.twistGradedModule φ (φ ≫ ProjSpace.π A n)

theorem prod_X_pow_mul_mem (a : Fin (n + 1) → ℕ) (d : ℕ) (p : ↥(𝒜 d)) :
    (∏ j, X j ^ a j) * p.1 ∈ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (d + ∑ j, a j) := by
  rw [MvPolynomial.mem_homogeneousSubmodule]
  have h := (ProjSpaceCech.GradedModule.isHomogeneous_prod_X_pow (R := A) a).mul ((MvPolynomial.mem_homogeneousSubmodule d p.1).mp p.2)
  rwa [Nat.add_comm (∑ j, a j) d] at h

theorem unitFam_congr {d₁ d₂ : ℕ} (h : d₁ = d₂) (p : ↥(𝒜 d₁)) (q : ↥(𝒜 d₂)) (hpq : p.1 = q.1) :
    unitFam φ d₁ p = unitFam φ d₂ q := by
  subst h
  obtain rfl : p = q := Subtype.ext hpq
  rfl

theorem monMul_unitFam (a : Fin (n + 1) → ℕ) (d : ℕ) (p : ↥(𝒜 d)) :
    ProjSpaceCech.GradedModule.monMul (MM) a (unitFam φ d p) =
      unitFam φ (d + ∑ j, a j) ⟨(∏ j, X j ^ a j) * p.1, prod_X_pow_mul_mem a d p⟩ := by

  suffices H : ∀ (N : ℕ) (a : Fin (n + 1) → ℕ), ∑ j, a j = N → ∀ (d : ℕ) (p : ↥(𝒜 d)),
      ProjSpaceCech.GradedModule.monMul (MM) a (unitFam φ d p) =
        unitFam φ (d + ∑ j, a j) ⟨(∏ j, X j ^ a j) * p.1, prod_X_pow_mul_mem a d p⟩ from H _ a rfl d p
  intro N
  induction N with
  | zero =>
    intro a ha d p
    have ha0 : a = 0 := by
      funext j
      have := Finset.sum_eq_zero_iff.mp ha j (Finset.mem_univ j)
      simpa using this
    subst ha0
    rw [ProjSpaceCech.GradedModule.monMul_zero, LinearMap.id_apply]
    exact unitFam_congr φ (by simp) _ _ (by simp)
  | succ N ih =>
    intro a ha d p

    obtain ⟨j, hj⟩ : ∃ j, 0 < a j := by
      by_contra h
      push Not at h
      have : ∑ j, a j = 0 := Finset.sum_eq_zero fun j _ => Nat.le_zero.mp (h j)
      omega
    set a' : Fin (n + 1) → ℕ := a - Pi.single j 1 with ha'
    have haa : a = a' + Pi.single j 1 := by
      funext l
      by_cases hl : l = j
      · subst hl; simp [ha', Pi.sub_apply, Pi.single_eq_same]; omega
      · simp [ha', Pi.sub_apply, Pi.single_eq_of_ne hl]
    have hsum : ∑ l, a' l = N := by
      have h1 : ∑ l, a l = ∑ l, a' l + ∑ l, (Pi.single j 1 : Fin (n + 1) → ℕ) l := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun l _ => by rw [haa]; rfl
      rw [Finset.sum_pi_single' j 1, if_pos (Finset.mem_univ j)] at h1
      omega
    rw [haa, ProjSpaceCech.GradedModule.monMul_add_apply, ProjSpaceCech.GradedModule.monMul_single, pow_one,
      xMul_unitFam, ih a' hsum]
    refine unitFam_congr φ (by rw [← haa, ha, hsum]; omega) _ _ ?_
    simp only
    have hprod : (∏ l, (X l : MvPolynomial (Fin (n + 1)) A) ^ (a' + Pi.single j 1 : Fin (n + 1) → ℕ) l) =
        (∏ l, X l ^ a' l) * X j := by
      rw [show (∏ l, (X l : MvPolynomial (Fin (n + 1)) A) ^ (a' + Pi.single j 1 : Fin (n + 1) → ℕ) l) =
          ∏ l, (X l ^ a' l * X l ^ (Pi.single j 1 : Fin (n + 1) → ℕ) l) from
          Finset.prod_congr rfl fun l _ => by rw [Pi.add_apply, pow_add],
        Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_eq_single j (fun l _ hl => by rw [Pi.single_eq_of_ne hl, pow_zero])
        (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same, pow_one]
    rw [hprod]
    ring

def singleHom {ι' : Type} [Fintype ι'] [DecidableEq ι'] (D : ι' → ProjSpaceCech.GradedModule A n) (k : ι') :
    ProjSpaceCech.GradedModule.Hom (D k) (ProjSpaceCech.GradedModule.pi D) where
  toLinearMap := LinearMap.single A (fun k => (D k).M) k
  mem_grade d m hm := by
    intro k' _
    show (Pi.single k m : ∀ k, (D k).M) k' ∈ (D k').grade d
    by_cases hk : k = k'
    · subst hk
      rw [Pi.single_eq_same]; exact hm
    · rw [Pi.single_eq_of_ne (Ne.symm hk)]; exact zero_mem _
  xMul_comm j := by
    apply LinearMap.ext
    intro m
    funext k'
    show (Pi.single k ((D k).xMul j m) : ∀ k, (D k).M) k' = (D k').xMul j ((Pi.single k m : ∀ k, (D k).M) k')
    by_cases hk : k = k'
    · subst hk; rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne (Ne.symm hk), Pi.single_eq_of_ne (Ne.symm hk), map_zero]

theorem absorb (K : ℕ) {D' : ProjSpaceCech.GradedModule A n} (σ : ProjSpaceCech.GradedModule.Presentation D')
    [DecidableEq σ.J] (ψ : ProjSpaceCech.GradedModule.Hom D' (MM)) (e : σ.J → ℕ) (he : ∀ k, (e k : ℤ) = (K : ℤ) - σ.d₀ k)
    (hK : ∀ (k : σ.J) (j : Fin (n + 1)), ∃ (F : MvPolynomial (Fin (n + 1)) A) (hF : F ∈ 𝒜 (e k)),
      ((MM).xMul j ^ K) (ψ.toLinearMap (σ.hom.toLinearMap (Pi.single k (1 : MvPolynomial (Fin (n + 1)) A)))) =
        unitFam φ (e k) ⟨F, hF⟩) :
    ∃ d₁ : ℤ, ∀ d : ℕ, d₁ ≤ (d : ℤ) → ∀ m' ∈ D'.grade (d : ℤ),
      ∃ (G : MvPolynomial (Fin (n + 1)) A) (hG : G ∈ 𝒜 d), ψ.toLinearMap m' = unitFam φ d ⟨G, hG⟩ := by
  classical
  choose Fk hFk hk using hK

  let U : ∀ d : ℕ, ↥(𝒜 d) →ₗ[A] ProjSpace.twistFam (φ ≫ ProjSpace.π A n) φ := fun d =>
    { toFun := unitFam φ d, map_add' := unitFam_add φ d, map_smul' := unitFam_smul φ d }
  have hU : ∀ (d : ℕ) p, U d p = unitFam φ d p := fun _ _ => rfl
  refine ⟨(n + 1 : ℤ) * K + ∑ k, |σ.d₀ k|, ?_⟩
  intro d hd m' hm'

  suffices hsuff : ψ.toLinearMap m' ∈ LinearMap.range (U d) by
    obtain ⟨G, hG⟩ := hsuff
    exact ⟨G.1, G.2, hG.symm⟩
  obtain ⟨f, hf, rfl⟩ := σ.surj (d : ℤ) m' hm'

  have hfsum : f = ∑ k, (singleHom (fun k => ProjSpaceCech.GradedModule.FD A n (σ.d₀ k)) k).toLinearMap (f k) := by
    funext k'
    show f k' = (∑ k, (Pi.single k (f k) : ∀ k, (ProjSpaceCech.GradedModule.FD A n (σ.d₀ k)).M)) k'
    rw [Finset.sum_apply, Finset.sum_eq_single k' (fun k _ hk => Pi.single_eq_of_ne (Ne.symm hk) _)
      (fun h => (h (Finset.mem_univ _)).elim), Pi.single_eq_same]
  rw [hfsum, map_sum, map_sum]
  refine Submodule.sum_mem _ fun k _ => ?_

  have hfk : f k ∈ ProjSpaceCech.GradedModule.freeGrade A n ((d : ℤ) + σ.d₀ k) := hf k (Set.mem_univ k)
  by_cases hneg : (d : ℤ) + σ.d₀ k < 0
  · have : f k = 0 := by
      simp only [ProjSpaceCech.GradedModule.freeGrade, not_le.mpr hneg, if_false] at hfk
      exact hfk
    rw [this, map_zero, map_zero, map_zero]
    exact zero_mem _
  push_neg at hneg
  rw [ProjSpaceCech.GradedModule.freeGrade_of_nonneg A n hneg] at hfk
  replace hfk : (f k : MvPolynomial (Fin (n + 1)) A).IsHomogeneous (((d : ℤ) + σ.d₀ k).toNat) :=
    (MvPolynomial.mem_homogeneousSubmodule _ _).mp hfk

  rw [MvPolynomial.as_sum (f k)]
  have hms : (singleHom (fun k => ProjSpaceCech.GradedModule.FD A n (σ.d₀ k)) k).toLinearMap
      (∑ v ∈ (f k).support, MvPolynomial.monomial v (MvPolynomial.coeff v (f k)))
      = ∑ v ∈ (f k).support, (singleHom (fun k => ProjSpaceCech.GradedModule.FD A n (σ.d₀ k)) k).toLinearMap
          (MvPolynomial.monomial v (MvPolynomial.coeff v (f k))) := map_sum _ _ _
  erw [hms]
  rw [map_sum, map_sum]
  refine Submodule.sum_mem _ fun α hα => ?_
  have hdegα : ∑ j, α j = ((d : ℤ) + σ.d₀ k).toNat := by
    have hw := hfk (MvPolynomial.mem_support_iff.mp hα)
    have hdw : Finsupp.degree α = Finsupp.weight (1 : Fin (n + 1) → ℕ) α := by
      rw [Finsupp.degree_eq_weight_one]; rfl
    rw [← Finsupp.degree_eq_sum, hdw]
    exact hw

  have norms_le_uniformBound : (n + 1) * K ≤ ∑ j, α j := by
    have h1 : ((n + 1 : ℤ) * K) ≤ (d : ℤ) + σ.d₀ k := by
      have hle : |σ.d₀ k| ≤ ∑ k, |σ.d₀ k| :=
        Finset.single_le_sum (f := fun k => |σ.d₀ k|) (fun k _ => abs_nonneg _) (Finset.mem_univ k)
      have := neg_abs_le (σ.d₀ k)
      omega
    have h2 : (((d : ℤ) + σ.d₀ k).toNat : ℤ) = (d : ℤ) + σ.d₀ k := Int.toNat_of_nonneg hneg
    have h3 : ((n + 1 : ℤ) * K) ≤ ((∑ j, α j : ℕ) : ℤ) := by rw [hdegα, h2]; exact h1
    exact_mod_cast h3
  obtain ⟨j, hj⟩ : ∃ j, K ≤ α j := by
    by_contra hcon
    push_neg at hcon
    have : ∑ j, α j < ∑ j : Fin (n + 1), K := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _ => hcon j)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    omega

  have hmon : MvPolynomial.monomial α (MvPolynomial.coeff α (f k))
      = MvPolynomial.coeff α (f k) • ProjSpaceCech.GradedModule.monMul (ProjSpaceCech.GradedModule.FD A n (σ.d₀ k))
          (fun j => α j) (1 : MvPolynomial (Fin (n + 1)) A) := by
    show _ = _ • ProjSpaceCech.GradedModule.monMul (ProjSpaceCech.GradedModule.free A n) (fun j => α j) (1 : MvPolynomial (Fin (n + 1)) A)
    rw [ProjSpaceCech.GradedModule.free_monMul_apply]
    erw [mul_one]
    rw [MvPolynomial.monomial_eq, Finsupp.prod_pow]
    exact (MvPolynomial.smul_eq_C_mul _ _).symm
  rw [hmon, map_smul, map_smul, map_smul]
  refine Submodule.smul_mem _ _ ?_
  erw [ProjSpaceCech.GradedModule.Hom.map_monMul, ProjSpaceCech.GradedModule.Hom.map_monMul,
    ProjSpaceCech.GradedModule.Hom.map_monMul]

  have hsplit : (fun i => α i) = (fun i => α i - (Pi.single j K : Fin (n + 1) → ℕ) i) + (Pi.single j K : Fin (n + 1) → ℕ) := by
    funext i
    by_cases hi : i = j
    · subst hi; simp only [Pi.add_apply, Pi.single_eq_same]; omega
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hi]; omega
  rw [hsplit, ProjSpaceCech.GradedModule.monMul_add_apply, ProjSpaceCech.GradedModule.monMul_single]
  show ProjSpaceCech.GradedModule.monMul (MM) (fun i => α i - (Pi.single j K : Fin (n + 1) → ℕ) i)
      (((MM).xMul j ^ K) (ψ.toLinearMap (σ.hom.toLinearMap (Pi.single k (1 : MvPolynomial (Fin (n + 1)) A))))) ∈
      LinearMap.range (U d)
  rw [hk k j, monMul_unitFam]

  have hsumsub : ∑ i, (α i - (Pi.single j K : Fin (n + 1) → ℕ) i) = (∑ i, α i) - K := by
    have h1 : ∑ i, (α i - (Pi.single j K : Fin (n + 1) → ℕ) i) + ∑ i, (Pi.single j K : Fin (n + 1) → ℕ) i = ∑ i, α i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i = j
      · subst hi; simp only [Pi.single_eq_same]; omega
      · simp only [Pi.single_eq_of_ne hi]; omega
    have h2 : ∑ i, (Pi.single j K : Fin (n + 1) → ℕ) i = K := by
      rw [Finset.sum_eq_single j (fun i _ hi => Pi.single_eq_of_ne hi _) (fun h => (h (Finset.mem_univ _)).elim),
        Pi.single_eq_same]
    omega
  have hdeg : e k + ∑ i, (α i - (Pi.single j K : Fin (n + 1) → ℕ) i) = d := by
    have h2 : (((d : ℤ) + σ.d₀ k).toNat : ℤ) = (d : ℤ) + σ.d₀ k := Int.toNat_of_nonneg hneg
    have hek := he k
    have hKle : K ≤ ((d : ℤ) + σ.d₀ k).toNat := by
      rw [← hdegα]; exact hj.trans (Finset.single_le_sum (fun i _ => Nat.zero_le (α i)) (Finset.mem_univ j))
    rw [hsumsub, hdegα]
    zify [hKle]
    rw [h2] at *
    omega
  refine ⟨⟨(∏ i, X i ^ (α i - (Pi.single j K : Fin (n + 1) → ℕ) i)) * Fk k j, hdeg ▸ prod_X_pow_mul_mem _ (e k) ⟨Fk k j, hFk k j⟩⟩, ?_⟩
  rw [hU]
  exact unitFam_congr φ hdeg.symm _ _ rfl

end UnitsMon

section Glob

variable {A : Type u} [CommRing A] {n : ℕ}

def vtx (i : Fin (n + 1)) : ProjSpaceCech.Idx n 0 :=
  ⟨fun _ => i, fun a b hab => absurd (Fin.lt_def.mp hab) (by have := a.2; have := b.2; omega)⟩

theorem image_vertex_eq_singleton (i : Fin (n + 1)) : ProjSpaceCech.Idx.img n (vtx i) = {i} := by
  ext j
  simp [ProjSpaceCech.Idx.img, vtx, eq_comm]

variable (D : ProjSpaceCech.GradedModule A n)

def globSec (I : Finset (Fin (n + 1))) (x : D.M)
    (hx : x ∈ D.grade (∑ j : Fin (n + 1), (((0 : Fin (n + 1) → ℕ) j : ℕ) : ℤ))) :
    ProjSpaceCech.GradedModule.sec D I :=
  ProjSpaceCech.GradedModule.sec.mk D I ⟨0, fun _ _ => rfl, x, hx⟩

theorem secIncl_globSec {I J : Finset (Fin (n + 1))} (hIJ : I ⊆ J) (x : D.M)
    (hx : x ∈ D.grade (∑ j : Fin (n + 1), (((0 : Fin (n + 1) → ℕ) j : ℕ) : ℤ))) :
    ProjSpaceCech.GradedModule.secIncl D hIJ (globSec D I x hx) = globSec D J x hx := rfl

def globCocycle (x : D.M) (hx : x ∈ D.grade (∑ j : Fin (n + 1), (((0 : Fin (n + 1) → ℕ) j : ℕ) : ℤ))) :
    ProjSpaceCech.GradedModule.H D 0 :=
  show ↥(LinearMap.ker (ProjSpaceCech.GradedModule.d D 0)) from
  ⟨fun s => globSec D (ProjSpaceCech.Idx.img n s) x hx, by
    rw [LinearMap.mem_ker]
    funext s
    rw [ProjSpaceCech.GradedModule.d_apply, Fin.sum_univ_two]
    change (-1 : A) ^ ((0 : Fin 2) : ℕ) • ProjSpaceCech.GradedModule.secIncl D _ (globSec D _ x hx) +
      (-1 : A) ^ ((1 : Fin 2) : ℕ) • ProjSpaceCech.GradedModule.secIncl D _ (globSec D _ x hx) = 0
    rw [secIncl_globSec, secIncl_globSec]
    simp⟩

theorem globCocycle_val (x : D.M) (hx : x ∈ D.grade (∑ j : Fin (n + 1), (((0 : Fin (n + 1) → ℕ) j : ℕ) : ℤ)))
    (s : ProjSpaceCech.Idx n 0) :
    (show ↥(LinearMap.ker (ProjSpaceCech.GradedModule.d D 0)) from globCocycle D x hx).1 s =
      globSec D (ProjSpaceCech.Idx.img n s) x hx := rfl

end Glob

section Extract

variable {A : Type u} [CommRing A] {n : ℕ} {Z : Scheme.{u}}
  (φ : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A))

local notation "MM" => ProjSpace.twistGradedModule φ (φ ≫ ProjSpace.π A n)

theorem apply_eq_of_globSec_eq (d : ℕ) (x y : ProjSpace.twistFam (φ ≫ ProjSpace.π A n) φ)
    (hx : x ∈ ((MM).shift (d : ℤ)).grade (∑ j : Fin (n + 1), (((0 : Fin (n + 1) → ℕ) j : ℕ) : ℤ)))
    (hy : y ∈ ((MM).shift (d : ℤ)).grade (∑ j : Fin (n + 1), (((0 : Fin (n + 1) → ℕ) j : ℕ) : ℤ)))
    (i : Fin (n + 1))
    (h : globSec ((MM).shift (d : ℤ)) {i} x hx = globSec ((MM).shift (d : ℤ)) {i} y hy) :
    x (d : ℤ) i = y (d : ℤ) i := by
  obtain ⟨c, hc, heq⟩ := (ProjSpaceCech.GradedModule.sec_mk_eq _ _).mp h
  have hcs : c = Pi.single i (c i) := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · rw [Pi.single_eq_of_ne hj]
      exact hc j (by simpa using hj)
  change ProjSpaceCech.GradedModule.monMul (MM) (c + 0) x = ProjSpaceCech.GradedModule.monMul (MM) (c + 0) y at heq
  rw [add_zero, hcs, ProjSpaceCech.GradedModule.monMul_single] at heq
  have h2 := congrArg (fun f : ProjSpace.twistFam (φ ≫ ProjSpace.π A n) φ => f ((d : ℤ) + (c i : ℕ)) i) heq
  rw [xMul_pow_apply, xMul_pow_apply, ProjSpace.frameUnit_self, map_one, one_pow, one_mul, one_mul,
    add_sub_cancel_right] at h2
  exact h2

end Extract

section HomLemmas

variable {A : Type u} [CommRing A] {n : ℕ} {D₁ D₂ : ProjSpaceCech.GradedModule A n}

theorem secMap_mk (h : ProjSpaceCech.GradedModule.Hom D₁ D₂) (I : Finset (Fin (n + 1)))
    (x : ProjSpaceCech.GradedModule.Frac D₁ I) :
    ProjSpaceCech.GradedModule.Hom.secMap h I (ProjSpaceCech.GradedModule.sec.mk D₁ I x) =
      ProjSpaceCech.GradedModule.sec.mk D₂ I ⟨x.denExp, x.hden, h.toLinearMap x.num, h.mem_grade _ _ x.hnum⟩ := rfl

theorem HMap_zero_val (h : ProjSpaceCech.GradedModule.Hom D₁ D₂) (c : ProjSpaceCech.GradedModule.H D₁ 0)
    (s : ProjSpaceCech.Idx n 0) :
    (show ↥(LinearMap.ker (ProjSpaceCech.GradedModule.d D₂ 0)) from ProjSpaceCech.GradedModule.Hom.HMap h 0 c).1 s =
      ProjSpaceCech.GradedModule.Hom.secMap h (ProjSpaceCech.Idx.img n s)
        ((show ↥(LinearMap.ker (ProjSpaceCech.GradedModule.d D₁ 0)) from c).1 s) := rfl

theorem sat_shift {M' M : ProjSpaceCech.GradedModule A n} (ψ : ProjSpaceCech.GradedModule.Hom M' M)
    (hsat : ∀ (j : Fin (n + 1)) (e : ℤ), ∀ x ∈ M.grade e,
      ∃ k : ℕ, ∃ x' ∈ M'.grade (e + k), ψ.toLinearMap x' = (M.xMul j ^ k) x) (m : ℤ) :
    ∀ (j : Fin (n + 1)) (e : ℤ), ∀ x ∈ (M.shift m).grade e,
      ∃ k : ℕ, ∃ x' ∈ (M'.shift m).grade (e + k),
        (ψ.shift m).toLinearMap x' = ((M.shift m).xMul j ^ k) x := by
  intro j e x hx
  obtain ⟨k, x', hx', heq⟩ := hsat j (e + m) x hx
  refine ⟨k, x', ?_, heq⟩
  show x' ∈ M'.grade (e + k + m)
  rw [add_right_comm]; exact hx'

end HomLemmas

section PowUnit

variable {A : Type u} [CommRing A] {n : ℕ} {Z : Scheme.{u}}
  (φ : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A))

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A
local notation "MM" => ProjSpace.twistGradedModule φ (φ ≫ ProjSpace.π A n)

theorem X_pow_mul_mem (j : Fin (n + 1)) (t d : ℕ) (p : ↥(𝒜 d)) : X j ^ t * p.1 ∈ 𝒜 (d + t) := by
  have h := SetLike.mul_mem_graded (SetLike.pow_mem_graded t (ProjSpace.X_mem_one A n j)) p.2
  rwa [smul_eq_mul, mul_one, Nat.add_comm t d] at h

theorem xMul_pow_unitFam (j : Fin (n + 1)) (t d : ℕ) (p : ↥(𝒜 d)) :
    ((MM).xMul j ^ t) (unitFam φ d p) = unitFam φ (d + t) ⟨X j ^ t * p.1, X_pow_mul_mem j t d p⟩ := by
  induction t with
  | zero =>
    rw [pow_zero, Module.End.one_apply]
    exact unitFam_congr φ (by omega) _ _ (by simp)
  | succ t ih =>
    rw [pow_succ', Module.End.mul_apply, ih, xMul_unitFam]
    exact unitFam_congr φ (by omega) _ _ (by simp only; ring)

end PowUnit

section Extract2

variable {A : Type u} [CommRing A] {n : ℕ} {Z : Scheme.{u}}
  (φ : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A))

local notation "MM" => ProjSpace.twistGradedModule φ (φ ≫ ProjSpace.π A n)

theorem apply_eq_of_globSec_vertex_eq (d : ℕ) (x y : ProjSpace.twistFam (φ ≫ ProjSpace.π A n) φ)
    (hx : x ∈ ((MM).shift (d : ℤ)).grade (∑ j : Fin (n + 1), (((0 : Fin (n + 1) → ℕ) j : ℕ) : ℤ)))
    (hy : y ∈ ((MM).shift (d : ℤ)).grade (∑ j : Fin (n + 1), (((0 : Fin (n + 1) → ℕ) j : ℕ) : ℤ)))
    (i : Fin (n + 1))
    (h : globSec ((MM).shift (d : ℤ)) (ProjSpaceCech.Idx.img n (vtx i)) x hx =
      globSec ((MM).shift (d : ℤ)) (ProjSpaceCech.Idx.img n (vtx i)) y hy) :
    x (d : ℤ) i = y (d : ℤ) i := by
  rw [image_vertex_eq_singleton] at h
  exact apply_eq_of_globSec_eq φ d x y hx hy i h

end Extract2

end PolySurjBody

end

open PolySurjBody in
theorem solution
    {A : Type u} [CommRing A] [IsNoetherianRing A] {n : ℕ} {Z : Scheme.{u}}
    (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)) [IsClosedImmersion ι] :
    ∃ d₂ : ℕ, ∀ d : ℕ, d₂ ≤ d →
      ∀ x : ProjSpace.twistFam (ι ≫ ProjSpace.π A n) ι,
        x ∈ (ProjSpace.twistGradedModule ι (ι ≫ ProjSpace.π A n)).grade (d : ℤ) →
        ∃ (F : MvPolynomial (Fin (n + 1)) A) (hF : F.IsHomogeneous d),
          ∀ i : Fin (n + 1),
            x (d : ℤ) i =
              ProjSpace.restrictFun
                (inf_le_right : (⊤ : Z.Opens) ⊓ ProjSpace.pullbackChart ι i ≤ ProjSpace.pullbackChart ι i)
                ((ι.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (MvPolynomial.X i)))
                  (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (MvPolynomial.X i)
                    (HomogeneousLocalization.mk
                      { deg := d
                        num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                        den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                          (MvPolynomial.isHomogeneous_X_pow i d)⟩
                        den_mem := ⟨d, rfl⟩ }))) := by
  classical

  obtain ⟨D', ψ, ⟨σ⟩, hinj, hsat⟩ :=
    AlgebraicGeometry.ProjSpace.exists_isFG_hom_injective_saturated_twistGradedModule ι (ι ≫ ProjSpace.π A n) rfl

  obtain ⟨dS, hdS⟩ := ProjSpaceCech.GradedModule.exists_forall_H_zero_shift_eq_sec_mk_of_isFG D' ⟨σ⟩

  have hgen : ∀ (k : σ.J) (j : Fin (n + 1)), ∃ (K : ℕ) (F : MvPolynomial (Fin (n + 1)) A)
      (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A ((-(σ.d₀ k)).toNat + K)),
      0 ≤ -(σ.d₀ k) →
      ((ProjSpace.twistGradedModule ι (ι ≫ ProjSpace.π A n)).xMul j ^ K)
        (ψ.toLinearMap (σ.hom.toLinearMap (Pi.single k (1 : MvPolynomial (Fin (n + 1)) A)))) =
          unitFam ι ((-(σ.d₀ k)).toNat + K) ⟨F, hF⟩ := by
    intro k j
    by_cases hneg : 0 ≤ -(σ.d₀ k)
    · set y := ψ.toLinearMap (σ.hom.toLinearMap (Pi.single k (1 : MvPolynomial (Fin (n + 1)) A))) with hy
      have hgk : (Pi.single k (1 : MvPolynomial (Fin (n + 1)) A)) ∈ σ.F.grade (-(σ.d₀ k)) := by
        intro k' _
        by_cases hk : k' = k
        · subst hk
          rw [Pi.single_eq_same]
          show (1 : MvPolynomial (Fin (n + 1)) A) ∈ ProjSpaceCech.GradedModule.freeGrade A n (-(σ.d₀ k') + σ.d₀ k')
          rw [neg_add_cancel, ProjSpaceCech.GradedModule.freeGrade_of_nonneg A n le_rfl, Int.toNat_zero,
            MvPolynomial.mem_homogeneousSubmodule]
          exact MvPolynomial.isHomogeneous_one (Fin (n + 1)) A
        · rw [Pi.single_eq_of_ne hk]
          exact Submodule.zero_mem _
      have hymem : y ∈ (ProjSpace.twistGradedModule ι (ι ≫ ProjSpace.π A n)).grade (-(σ.d₀ k)) :=
        ψ.mem_grade _ _ (σ.hom.mem_grade _ _ hgk)
      obtain ⟨K, F, hF, hKF⟩ :=
        AlgebraicGeometry.ProjSpace.exists_isHomogeneous_forall_xMul_pow_apply_eq_of_isClosedImmersion ι (-(σ.d₀ k)).toNat y
          (by rwa [Int.toNat_of_nonneg hneg]) j
      refine ⟨K, F, (MvPolynomial.mem_homogeneousSubmodule _ F).mpr hF, fun _ => ?_⟩
      funext d' i
      by_cases hd' : d' = (((-(σ.d₀ k)).toNat + K : ℕ) : ℤ)
      · subst hd'
        rw [hKF i, unitFam_apply_self]
        rfl
      · rw [unitFam_apply_ne ι _ _ d' hd']
        have hz : ((ProjSpace.twistGradedModule ι (ι ≫ ProjSpace.π A n)).xMul j ^ K) y ∈
            (ProjSpace.twistGradedModule ι (ι ≫ ProjSpace.π A n)).grade (-(σ.d₀ k) + K) :=
          ProjSpaceCech.GradedModule.xMul_pow_mem_grade _ j K _ y hymem
        have hz1 := hz.1 d' (by
          intro h; apply hd'; rw [h]; push_cast; rw [Int.toNat_of_nonneg hneg])
        exact congrFun hz1 i
    · exact ⟨0, 0, Submodule.zero_mem _, fun h => absurd h hneg⟩
  choose Kf Ff hFf hKf using hgen

  let K : ℕ := ∑ k, ∑ j, Kf k j + ∑ k, (σ.d₀ k).toNat
  have hKle : ∀ k j, Kf k j ≤ K := fun k j =>
    ((Finset.single_le_sum (fun j _ => Nat.zero_le (Kf k j)) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun j _ => Nat.zero_le (Kf k j)) (Finset.mem_univ k))).trans
      (Nat.le_add_right _ _)
  have hKd : ∀ k, σ.d₀ k ≤ (K : ℤ) := fun k => by
    have h1 : (σ.d₀ k).toNat ≤ K :=
      (Finset.single_le_sum (fun k _ => Nat.zero_le ((σ.d₀ k).toNat)) (Finset.mem_univ k)).trans (Nat.le_add_left _ _)
    have h2 : σ.d₀ k ≤ ((σ.d₀ k).toNat : ℤ) := Int.self_le_toNat _
    omega
  let e : σ.J → ℕ := fun k => ((K : ℤ) - σ.d₀ k).toNat
  have he : ∀ k, (e k : ℤ) = (K : ℤ) - σ.d₀ k := fun k => Int.toNat_of_nonneg (by have := hKd k; omega)
  have hK : ∀ (k : σ.J) (j : Fin (n + 1)), ∃ (F : MvPolynomial (Fin (n + 1)) A)
      (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A (e k)),
      ((ProjSpace.twistGradedModule ι (ι ≫ ProjSpace.π A n)).xMul j ^ K)
        (ψ.toLinearMap (σ.hom.toLinearMap (Pi.single k (1 : MvPolynomial (Fin (n + 1)) A)))) = unitFam ι (e k) ⟨F, hF⟩ := by
    intro k j
    by_cases hneg : 0 ≤ -(σ.d₀ k)
    · obtain ⟨t, ht⟩ : ∃ t : ℕ, K = Kf k j + t := ⟨K - Kf k j, by have := hKle k j; omega⟩
      have hdeg : (-(σ.d₀ k)).toNat + Kf k j + t = e k := by
        have h1 := he k
        have h2 : (((-(σ.d₀ k)).toNat : ℕ) : ℤ) = -(σ.d₀ k) := Int.toNat_of_nonneg hneg
        omega
      refine ⟨X j ^ t * Ff k j, hdeg ▸ X_pow_mul_mem j t _ ⟨Ff k j, hFf k j⟩, ?_⟩
      rw [ht, add_comm (Kf k j) t, pow_add, Module.End.mul_apply, hKf k j hneg, xMul_pow_unitFam]
      exact unitFam_congr ι hdeg _ _ rfl
    ·
      set y := ψ.toLinearMap (σ.hom.toLinearMap (Pi.single k (1 : MvPolynomial (Fin (n + 1)) A))) with hy
      have hgk : (Pi.single k (1 : MvPolynomial (Fin (n + 1)) A)) ∈ σ.F.grade (-(σ.d₀ k)) := by
        intro k' _
        by_cases hk : k' = k
        · subst hk
          rw [Pi.single_eq_same]
          show (1 : MvPolynomial (Fin (n + 1)) A) ∈ ProjSpaceCech.GradedModule.freeGrade A n (-(σ.d₀ k') + σ.d₀ k')
          rw [neg_add_cancel, ProjSpaceCech.GradedModule.freeGrade_of_nonneg A n le_rfl, Int.toNat_zero,
            MvPolynomial.mem_homogeneousSubmodule]
          exact MvPolynomial.isHomogeneous_one (Fin (n + 1)) A
        · rw [Pi.single_eq_of_ne hk]
          exact Submodule.zero_mem _
      have hymem : y ∈ (ProjSpace.twistGradedModule ι (ι ≫ ProjSpace.π A n)).grade (-(σ.d₀ k)) :=
        ψ.mem_grade _ _ (σ.hom.mem_grade _ _ hgk)
      have hy0 : y = 0 := by
        have h1 := hymem.1
        have h2 := hymem.2.1 (by omega)
        funext d' i
        by_cases hd' : d' = -(σ.d₀ k)
        · subst hd'; exact congrFun h2 i
        · exact congrFun (h1 d' hd') i
      refine ⟨0, Submodule.zero_mem _, ?_⟩
      rw [hy0, map_zero]
      have h0 := unitFam_smul ι (e k) (0 : A) ⟨0, Submodule.zero_mem _⟩
      rw [zero_smul, zero_smul] at h0
      have e0 : (⟨0, Submodule.zero_mem _⟩ : ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A (e k))) = 0 := rfl
      rw [e0]
      exact h0.symm
  obtain ⟨d₁, hd₁⟩ := absorb ι K σ ψ e he hK
  refine ⟨(max dS d₁).toNat, fun d hd x hx => ?_⟩
  have hdS' : dS ≤ (d : ℤ) := by have := le_max_left dS d₁; omega
  have hd₁' : d₁ ≤ (d : ℤ) := by have := le_max_right dS d₁; omega

  have hx0 : x ∈ ((ProjSpace.twistGradedModule ι (ι ≫ ProjSpace.π A n)).shift (d : ℤ)).grade
      (∑ j : Fin (n + 1), (((0 : Fin (n + 1) → ℕ) j : ℕ) : ℤ)) := by
    show x ∈ (ProjSpace.twistGradedModule ι (ι ≫ ProjSpace.π A n)).grade (_ + d)
    simpa using hx
  have hbij := ProjSpaceCech.GradedModule.Hom.cohomologyMap_bijective_of_saturated (ψ.shift (d : ℤ)) hinj (sat_shift ψ hsat d) 0
  obtain ⟨c', hc'⟩ := hbij.2 (globCocycle _ x hx0)
  obtain ⟨m', hm'd, hm', hcs⟩ := hdS (d : ℤ) hdS' c'
  have hy0 : ψ.toLinearMap m' ∈ ((ProjSpace.twistGradedModule ι (ι ≫ ProjSpace.π A n)).shift (d : ℤ)).grade
      (∑ j : Fin (n + 1), (((0 : Fin (n + 1) → ℕ) j : ℕ) : ℤ)) := (ψ.shift (d : ℤ)).mem_grade _ _ hm'
  obtain ⟨G, hG, hψ⟩ := hd₁ d hd₁' m' hm'd
  refine ⟨G, (MvPolynomial.mem_homogeneousSubmodule d G).mp hG, fun i => ?_⟩
  have key : x (d : ℤ) i = (ψ.toLinearMap m') (d : ℤ) i := by
    apply apply_eq_of_globSec_vertex_eq ι d x (ψ.toLinearMap m') hx0 hy0 i
    have h1 : ProjSpaceCech.GradedModule.Hom.secMap (ψ.shift (d : ℤ)) (ProjSpaceCech.Idx.img n (vtx i))
        ((show ↥(LinearMap.ker (ProjSpaceCech.GradedModule.d (D'.shift (d : ℤ)) 0)) from c').1 (vtx i)) =
        globSec ((ProjSpace.twistGradedModule ι (ι ≫ ProjSpace.π A n)).shift (d : ℤ)) (ProjSpaceCech.Idx.img n (vtx i)) x hx0 :=
      congrArg (fun c : ProjSpaceCech.GradedModule.H _ 0 =>
        (show ↥(LinearMap.ker (ProjSpaceCech.GradedModule.d
          ((ProjSpace.twistGradedModule ι (ι ≫ ProjSpace.π A n)).shift (d : ℤ)) 0)) from c).1 (vtx i)) hc'
    rw [hcs (vtx i), secMap_mk] at h1
    exact h1.symm
  rw [key, hψ, unitFam_apply_self]
  rfl
end S_AlgebraicGeometry_ProjSpace_exists_forall_mem_grade_exists_isHomogeneous_forall_apply_eq_of_isClosedImmersion
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.ProjSpace.exists_forall_mem_grade_exists_isHomogeneous_forall_apply_eq_of_isClosedImmersion
    {A : Type u} [CommRing A] [IsNoetherianRing A] {n : ℕ} {Z : Scheme.{u}}
    (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)) [IsClosedImmersion ι] :
    ∃ d₂ : ℕ, ∀ d : ℕ, d₂ ≤ d →
      ∀ x : ProjSpace.twistFam (ι ≫ ProjSpace.π A n) ι,
        x ∈ (ProjSpace.twistGradedModule ι (ι ≫ ProjSpace.π A n)).grade (d : ℤ) →
        ∃ (F : MvPolynomial (Fin (n + 1)) A) (hF : F.IsHomogeneous d),
          ∀ i : Fin (n + 1),
            x (d : ℤ) i =
              ProjSpace.restrictFun
                (inf_le_right : (⊤ : Z.Opens) ⊓ ProjSpace.pullbackChart ι i ≤ ProjSpace.pullbackChart ι i)
                ((ι.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (MvPolynomial.X i)))
                  (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (MvPolynomial.X i)
                    (HomogeneousLocalization.mk
                      { deg := d
                        num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                        den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                          (MvPolynomial.isHomogeneous_X_pow i d)⟩
                        den_mem := ⟨d, rfl⟩ }))) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_ProjSpace_exists_forall_mem_grade_exists_isHomogeneous_forall_apply_eq_of_isClosedImmersion.solution
end
section

namespace FermatProofs.S_AlgebraicGeometry_ProjSpace_exists_forall_H0_twist_exists_isHomogeneous_forall_val_eq_of_isClosedImmersion

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

theorem solution
    {A : Type u} [CommRing A] [IsNoetherianRing A] {n : ℕ} {Z : Scheme.{u}}
    (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)) [IsClosedImmersion ι] :
    ∃ d₂ : ℕ, ∀ d : ℕ, d₂ ≤ d →
      ∀ c ∈ (ProjSpace.twist (ι ≫ ProjSpace.π A n) ι d).H0 (ProjSpace.stdCoverPullback ι),
        ∃ (F : MvPolynomial (Fin (n + 1)) A) (hF : F.IsHomogeneous d),
          ∀ (s : (ProjSpace.stdCoverPullback ι).Idx 0) (j : Fin (n + 1)),
            (c s).val j =
              ProjSpace.restrictFun
                (inf_le_right : (ProjSpace.stdCoverPullback ι).inter s ⊓ ProjSpace.pullbackChart ι j ≤ ProjSpace.pullbackChart ι j)
                ((ι.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (MvPolynomial.X j)))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (MvPolynomial.X j)
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨MvPolynomial.X j ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                      (MvPolynomial.isHomogeneous_X_pow j d)⟩
                    den_mem := ⟨d, rfl⟩ }))) := by
  obtain ⟨d₂, hd₂⟩ := AlgebraicGeometry.ProjSpace.exists_forall_mem_grade_exists_isHomogeneous_forall_apply_eq_of_isClosedImmersion ι
  refine ⟨d₂, fun d hd c hc => ?_⟩
  obtain ⟨g, hg⟩ := AlgebraicGeometry.ProjSpace.exists_twistObj_top_forall_res_eq_of_mem_H0_twist ι d c hc
  obtain ⟨F, hF, hxF⟩ := hd₂ d hd (ProjSpace.objToTwistFam ι (ι ≫ ProjSpace.π A n) d g)
    (ProjSpace.objToTwistFam_mem ι (ι ≫ ProjSpace.π A n) d g)
  refine ⟨F, hF, fun s j => ?_⟩
  have hj := hxF j
  simp only [ProjSpace.objToTwistFam, if_pos] at hj
  rw [← hg s]
  change ProjSpace.restrictFun _ (g.val j) = _
  rw [hj, ProjSpace.restrictFun_restrictFun]
end S_AlgebraicGeometry_ProjSpace_exists_forall_H0_twist_exists_isHomogeneous_forall_val_eq_of_isClosedImmersion
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.ProjSpace.exists_forall_H0_twist_exists_isHomogeneous_forall_val_eq_of_isClosedImmersion
    {A : Type u} [CommRing A] [IsNoetherianRing A] {n : ℕ} {Z : Scheme.{u}}
    (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)) [IsClosedImmersion ι] :
    ∃ d₂ : ℕ, ∀ d : ℕ, d₂ ≤ d →
      ∀ c ∈ (ProjSpace.twist (ι ≫ ProjSpace.π A n) ι d).H0 (ProjSpace.stdCoverPullback ι),
        ∃ (F : MvPolynomial (Fin (n + 1)) A) (hF : F.IsHomogeneous d),
          ∀ (s : (ProjSpace.stdCoverPullback ι).Idx 0) (j : Fin (n + 1)),
            (c s).val j =
              ProjSpace.restrictFun
                (inf_le_right : (ProjSpace.stdCoverPullback ι).inter s ⊓ ProjSpace.pullbackChart ι j ≤ ProjSpace.pullbackChart ι j)
                ((ι.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (MvPolynomial.X j)))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (MvPolynomial.X j)
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨MvPolynomial.X j ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                      (MvPolynomial.isHomogeneous_X_pow j d)⟩
                    den_mem := ⟨d, rfl⟩ }))) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_ProjSpace_exists_forall_H0_twist_exists_isHomogeneous_forall_val_eq_of_isClosedImmersion.solution
end
