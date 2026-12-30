import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.Tensor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.TwistingSheaf
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.StandardCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveTwists.TwistedSpanningSections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.TwistTrivialOnChart
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.Hom
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.FramesGradedModule
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpaceCech.SerreVanishingSaturated
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveTwists.VanishingFromGradedModule
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.TensorMap
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.TwistCoherentFlat
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.QuasicoherentPresheaves.ExactSequenceTensorFlat
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.ConnectingHom
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.QuasicoherentPresheaves.Kernel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.Basic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.FormalFunctions.CoherentSurjectionOntoAdicSystem
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.FormalFunctions.ExactnessOfAdicSystems
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.FormalFunctions.UniqueLiftOfHomomorphism
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_forall_exists_H0_tensor_twist_span_eq_top

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TensorProduct

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace SerreGenerationH0

open AlgebraicGeometry.ProjSpace AlgebraicGeometry.OModulePresheaf

variable {A : Type u} [CommRing A] {r : ℕ} {P : Scheme.{u}}
  (ι : P ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A))
  (q : P ⟶ Spec (CommRingCat.of A)) (d : ℕ)

def frameSec (i : Fin (r + 1)) (W : P.Opens) (hW : W ≤ pullbackChart ι i) : twistObj q ι d W :=
  (Classical.choose (exists_linearEquiv_twistObj_of_le_pullbackChart q ι d hW)).symm 1

theorem frameSec_val (i : Fin (r + 1)) (W : P.Opens) (hW : W ≤ pullbackChart ι i) (k : Fin (r + 1)) :
    (frameSec ι q d i W hW).val k = restrictFun (inf_le_right : W ⊓ pullbackChart ι k ≤ _) (frameUnit ι k i) ^ d := by
  rw [frameSec, (Classical.choose_spec (exists_linearEquiv_twistObj_of_le_pullbackChart q ι d hW)).2 1 k, map_one,
    mul_one]

theorem exists_eq_smul_frameSec (i : Fin (r + 1)) (W : P.Opens) (hW : W ≤ pullbackChart ι i) (g : twistObj q ι d W) :
    ∃ c : Γ(P, W), g = c • frameSec ι q d i W hW := by
  set e := Classical.choose (exists_linearEquiv_twistObj_of_le_pullbackChart q ι d hW)
  refine ⟨e g, ?_⟩
  rw [frameSec, ← LinearEquiv.map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]

theorem res_frameSec (i : Fin (r + 1)) {W W' : P.Opens} (h : W ≤ W') (hW' : W' ≤ pullbackChart ι i) :
    (twist q ι d).res h (frameSec ι q d i W' hW') = frameSec ι q d i W (h.trans hW') := by
  refine twistObj.ext (funext fun k => ?_)
  rw [twist_res_val, frameSec_val, frameSec_val, map_pow, restrictFun_restrictFun]

theorem frameSec_eq_smul (i j : Fin (r + 1)) (W : P.Opens) (hWi : W ≤ pullbackChart ι i) (hWj : W ≤ pullbackChart ι j) :
    frameSec ι q d j W hWj = restrictFun hWi (frameUnit ι i j) ^ d • frameSec ι q d i W hWi := by
  refine twistObj.ext (funext fun k => ?_)
  rw [twistObj.smul_val, frameSec_val, frameSec_val, map_pow, restrictFun_restrictFun, ← mul_pow]
  congr 1

  have hle : W ⊓ pullbackChart ι k ≤ pullbackOverlap ι k i := by
    rw [pullbackOverlap_eq_inf]; exact le_inf inf_le_right (inf_le_left.trans hWi)
  have key := congrArg (restrictFun hle) (frameUnit_cocycle ι k i j)
  rw [map_mul, restrictFun_restrictFun, restrictFun_restrictFun, restrictFun_restrictFun] at key
  rw [mul_comm]
  exact key.symm

variable (F : OModulePresheaf q)

def Compat (t : ∀ i : Fin (r + 1), F.obj (pullbackChart ι i)) : Prop :=
  ∀ i j : Fin (r + 1),
    F.res (pullbackOverlap_le_left ι i j) (t i) =
      restrictFun (pullbackOverlap_le_left ι i j) (frameUnit ι i j) ^ d • F.res (pullbackOverlap_le_right ι i j) (t j)

def secOn (t : ∀ i : Fin (r + 1), F.obj (pullbackChart ι i)) (i : Fin (r + 1)) (W : P.Opens)
    (hW : W ≤ pullbackChart ι i) : (F.tensor (twist q ι d)).obj W :=
  show F.obj W ⊗[Γ(P, W)] twistObj q ι d W from F.res hW (t i) ⊗ₜ frameSec ι q d i W hW

theorem res_secOn (t : ∀ i : Fin (r + 1), F.obj (pullbackChart ι i)) (i : Fin (r + 1)) {W W' : P.Opens} (h : W ≤ W')
    (hW' : W' ≤ pullbackChart ι i) :
    (F.tensor (twist q ι d)).res h (secOn ι q d F t i W' hW') = secOn ι q d F t i W (h.trans hW') := by
  show (F.tensor (twist q ι d)).res h (show (F.tensor (twist q ι d)).obj W' from _ ⊗ₜ _) = _
  rw [tensor_res_tmul, F.res_res]
  show (show (F.tensor (twist q ι d)).obj W from _ ⊗ₜ[Γ(P, W)] (twist q ι d).res h (frameSec ι q d i W' hW')) = _
  rw [res_frameSec]
  rfl

variable {ι q d F}

theorem secOn_eq (t : ∀ i : Fin (r + 1), F.obj (pullbackChart ι i)) (ht : Compat ι q d F t) (i j : Fin (r + 1))
    (W : P.Opens) (hWi : W ≤ pullbackChart ι i) (hWj : W ≤ pullbackChart ι j) :
    secOn ι q d F t i W hWi = secOn ι q d F t j W hWj := by
  have hWO : W ≤ pullbackOverlap ι i j := by rw [pullbackOverlap_eq_inf]; exact le_inf hWi hWj
  have hti : F.res hWi (t i) = restrictFun hWi (frameUnit ι i j) ^ d • F.res hWj (t j) := by
    have h1 : F.res hWi (t i) = F.res hWO (F.res (pullbackOverlap_le_left ι i j) (t i)) := by rw [F.res_res]
    rw [h1, ht i j, F.res_smul, F.res_res, map_pow]
    show restrictFun hWO (restrictFun _ (frameUnit ι i j)) ^ d • _ = _
    rw [restrictFun_restrictFun]
  simp only [secOn]
  rw [hti, frameSec_eq_smul ι q d i j W hWi hWj, smul_tmul]

variable (ι) [IsClosedImmersion ι]

def ch (s : (stdCoverPullback ι).Idx 0) : Fin (r + 1) := (s.1 0).down

theorem inter_le_chart (s : (stdCoverPullback ι).Idx 0) : (stdCoverPullback ι).inter s ≤ pullbackChart ι (ch ι s) :=
  (stdCoverPullback ι).inter_le s 0

theorem chart_le_inter (s : (stdCoverPullback ι).Idx 0) : pullbackChart ι (ch ι s) ≤ (stdCoverPullback ι).inter s :=
  le_iInf fun j => by
    obtain rfl : j = 0 := Fin.eq_zero j
    exact le_rfl

theorem inter_le_chart' {n : ℕ} (s : (stdCoverPullback ι).Idx n) (k : Fin (n + 1)) :
    (stdCoverPullback ι).inter s ≤ pullbackChart ι (s.1 k).down :=
  (stdCoverPullback ι).inter_le s k

variable {ι}
variable (q d F)

def cochainOf (t : ∀ i : Fin (r + 1), F.obj (pullbackChart ι i)) : (F.tensor (twist q ι d)).cochain (stdCoverPullback ι) 0 :=
  fun s => secOn ι q d F t (ch ι s) _ (inter_le_chart ι s)

theorem cochainOf_apply (t : ∀ i : Fin (r + 1), F.obj (pullbackChart ι i)) (s : (stdCoverPullback ι).Idx 0) :
    cochainOf q d F t s = secOn ι q d F t (ch ι s) _ (inter_le_chart ι s) := rfl

theorem d_cochainOf (t : ∀ i : Fin (r + 1), F.obj (pullbackChart ι i)) (ht : Compat ι q d F t) :
    (F.tensor (twist q ι d)).d (stdCoverPullback ι) 0 (cochainOf q d F t) = 0 := by
  funext s
  rw [OModulePresheaf.d_apply, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, cochainOf_apply]
  rw [res_secOn, res_secOn,
    secOn_eq t ht (ch ι ((stdCoverPullback ι).face s 0)) (ch ι ((stdCoverPullback ι).face s 1)) _ _ _]
  exact add_neg_cancel _

def cocycleOf (t : ∀ i : Fin (r + 1), F.obj (pullbackChart ι i)) (ht : Compat ι q d F t) :
    ↥((F.tensor (twist q ι d)).H0 (stdCoverPullback ι)) :=
  ⟨cochainOf q d F t, LinearMap.mem_ker.mpr (d_cochainOf q d F t ht)⟩

variable {q d F}

theorem res_res_eq_self {W W' : P.Opens} (h : W ≤ W') (h' : W' ≤ W) (x : F.obj W) : F.res h (F.res h' x) = x := by
  rw [F.res_res]; exact F.res_refl_apply W x

theorem span_eq_top {m : ℕ} (t : Fin m → ∀ i : Fin (r + 1), F.obj (pullbackChart ι i))
    (hgen : ∀ i : Fin (r + 1), Submodule.span Γ(P, pullbackChart ι i) (Set.range fun l : Fin m => t l i) = ⊤)
    (s : (stdCoverPullback ι).Idx 0) :
    Submodule.span Γ(P, (stdCoverPullback ι).inter s)
        (Set.range fun l : Fin m => cochainOf q d F (t l) s) = ⊤ := by
  have hW : (stdCoverPullback ι).inter s ≤ pullbackChart ι (ch ι s) := inter_le_chart ι s
  have hW' : pullbackChart ι (ch ι s) ≤ (stdCoverPullback ι).inter s := chart_le_inter ι s
  set Sp := Submodule.span (P.presheaf.obj (Opposite.op ((stdCoverPullback ι).inter s)))
    (Set.range fun l : Fin m => cochainOf q d F (t l) s) with hSp

  have key : ∀ y : F.obj (pullbackChart ι (ch ι s)),
      (show (F.tensor (twist q ι d)).obj ((stdCoverPullback ι).inter s) from
        F.res hW y ⊗ₜ[P.presheaf.obj (Opposite.op ((stdCoverPullback ι).inter s))] frameSec ι q d (ch ι s) _ hW) ∈ Sp := by
    intro y
    have hy : y ∈ Submodule.span Γ(P, pullbackChart ι (ch ι s)) (Set.range fun l : Fin m => t l (ch ι s)) := by
      rw [hgen]; trivial
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      exact Submodule.subset_span ⟨l, rfl⟩
    | zero => rw [map_zero, zero_tmul]; exact Sp.zero_mem
    | add x y _ _ hx hy => rw [map_add, add_tmul]; exact Sp.add_mem hx hy
    | smul c x _ hx =>
      rw [F.res_smul, ← smul_tmul']
      exact Sp.smul_mem _ hx
  rw [eq_top_iff]
  rintro z -
  change F.obj ((stdCoverPullback ι).inter s) ⊗[P.presheaf.obj (Opposite.op ((stdCoverPullback ι).inter s))]
    twistObj q ι d ((stdCoverPullback ι).inter s) at z
  induction z using TensorProduct.induction_on with
  | zero => exact Sp.zero_mem
  | add x y hx hy => exact Sp.add_mem hx hy
  | tmul y g =>
    obtain ⟨c, rfl⟩ := exists_eq_smul_frameSec ι q d (ch ι s) _ hW g
    rw [tmul_smul]
    refine Sp.smul_mem c ?_
    rw [← res_res_eq_self hW hW' y]
    exact key _

variable (ι q F)

theorem main {q' : P ⟶ Spec (CommRingCat.of A)} (_hιq : ι ≫ ProjSpace.π A r = q') (F' : OModulePresheaf q')
    (hc : F'.IsCoherent) (hq : F'.IsQuasicoherent) :
    ∃ d₁ : ℕ, ∀ d : ℕ, d₁ ≤ d →
      ∃ (m : ℕ) (σ : Fin m → ↥((F'.tensor (ProjSpace.twist q' ι d)).H0 (ProjSpace.stdCoverPullback ι))),
        ∀ s : (ProjSpace.stdCoverPullback ι).Idx 0,
          Submodule.span Γ(P, (ProjSpace.stdCoverPullback ι).inter s)
              (Set.range fun l : Fin m =>
                (σ l : (F'.tensor (ProjSpace.twist q' ι d)).cochain (ProjSpace.stdCoverPullback ι) 0) s) = ⊤ := by
  obtain ⟨d₀, hS⟩ := exists_forall_exists_res_eq_frameUnit_pow_smul_res_and_span_eq_top ι F' hc hq
  refine ⟨d₀, fun d hd => ?_⟩
  obtain ⟨m, t, ht, hgen⟩ := hS d hd
  exact ⟨m, fun l => cocycleOf q' d F' (t l) (ht l), fun s => span_eq_top (fun l => t l) hgen s⟩

end SerreGenerationH0

end

open AlgebraicGeometry in
theorem solution
    {A : Type u} [CommRing A]
    {r : ℕ} {P : Scheme.{u}} (ι : P ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A))
    [IsClosedImmersion ι] {q : P ⟶ Spec (CommRingCat.of A)} (hιq : ι ≫ ProjSpace.π A r = q)
    (F : OModulePresheaf q) (hc : F.IsCoherent) (hq : F.IsQuasicoherent) :
    ∃ d₁ : ℕ, ∀ d : ℕ, d₁ ≤ d →
      ∃ (m : ℕ) (σ : Fin m → ↥((F.tensor (ProjSpace.twist q ι d)).H0 (ProjSpace.stdCoverPullback ι))),
        ∀ s : (ProjSpace.stdCoverPullback ι).Idx 0,
          Submodule.span Γ(P, (ProjSpace.stdCoverPullback ι).inter s)
              (Set.range fun l : Fin m =>
                (σ l : (F.tensor (ProjSpace.twist q ι d)).cochain (ProjSpace.stdCoverPullback ι) 0) s) = ⊤ :=
  SerreGenerationH0.main ι hιq F hc hq
end S_AlgebraicGeometry_OModulePresheaf_exists_forall_exists_H0_tensor_twist_span_eq_top
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.OModulePresheaf.exists_forall_exists_H0_tensor_twist_span_eq_top
    {A : Type u} [CommRing A]
    {r : ℕ} {P : Scheme.{u}} (ι : P ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A))
    [IsClosedImmersion ι] {q : P ⟶ Spec (CommRingCat.of A)} (hιq : ι ≫ ProjSpace.π A r = q)
    (F : OModulePresheaf q) (hc : F.IsCoherent) (hq : F.IsQuasicoherent) :
    ∃ d₁ : ℕ, ∀ d : ℕ, d₁ ≤ d →
      ∃ (m : ℕ) (σ : Fin m → ↥((F.tensor (ProjSpace.twist q ι d)).H0 (ProjSpace.stdCoverPullback ι))),
        ∀ s : (ProjSpace.stdCoverPullback ι).Idx 0,
          Submodule.span Γ(P, (ProjSpace.stdCoverPullback ι).inter s)
              (Set.range fun l : Fin m =>
                (σ l : (F.tensor (ProjSpace.twist q ι d)).cochain (ProjSpace.stdCoverPullback ι) 0) s) = ⊤ := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_forall_exists_H0_tensor_twist_span_eq_top.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_affHom_apply_eq_smul_comm_iSup_range_eq_top_of_forall_ker_eq_pow_smul_top

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry

universe u

namespace AssociatedGradedStructure

p2m_open "AlgebraicGeometry.OModulePresheaf"

section Generic

variable {A : Type*} [CommRing A]

theorem pow_smul_top_eq_bot {M M' : Type*} [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M']
    (J : Ideal A) (f : M →ₗ[A] M') (hf : Function.Surjective f)
    (hk : LinearMap.ker f = J • (⊤ : Submodule A M)) : J • (⊤ : Submodule A M') = ⊥ := by
  have hmap : (J • (⊤ : Submodule A M)).map f = J • (⊤ : Submodule A M') := by
    rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr hf]
  rw [← hmap, ← hk]
  exact le_bot_iff.mp (Submodule.map_le_iff_le_comap.mpr (by rw [Submodule.comap_bot]))

theorem map_mem_smul_top {M M' : Type*} [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M']
    (J : Ideal A) (f : M →ₗ[A] M') {x : M} (hx : x ∈ J • (⊤ : Submodule A M)) :
    f x ∈ J • (⊤ : Submodule A M') := by
  have h := Submodule.mem_map_of_mem (f := f) hx
  rw [Submodule.map_smul''] at h
  exact Submodule.smul_mono le_rfl le_top h

theorem smul_mem_pow_succ_smul_top {M : Type*} [AddCommGroup M] [Module A M] (J : Ideal A) (n : ℕ)
    {a : A} (ha : a ∈ J) {x : M} (hx : x ∈ J ^ n • (⊤ : Submodule A M)) :
    a • x ∈ J ^ (n + 1) • (⊤ : Submodule A M) := by
  rw [pow_succ', Submodule.mul_smul]
  exact Submodule.smul_mem_smul ha hx

end Generic

structure Sys (A : Type u) [CommRing A] {V : Scheme.{u}} (π : V ⟶ Spec (.of A)) where

  I : Ideal A

  s : ℕ

  g : Fin s → A
  hg : Ideal.span (Set.range g) = I

  F : ℕ → OModulePresheaf π

  φ : ∀ k, AffHom (F (k + 1)) (F k)
  hφs : ∀ (k : ℕ) (U : V.affineOpens), Function.Surjective ((φ k).app U)
  hφk : ∀ (k : ℕ) (U : V.affineOpens),
    LinearMap.ker ((φ k).app U) = I ^ (k + 1) • (⊤ : Submodule A ((F (k + 1)).obj U.1))

  K : ℕ → OModulePresheaf π

  j : ∀ k, AffHom (K k) (F (k + 1))
  hji : ∀ (k : ℕ) (U : V.affineOpens), Function.Injective ((j k).app U)
  hjr : ∀ (k : ℕ) (U : V.affineOpens), LinearMap.range ((j k).app U) = LinearMap.ker ((φ k).app U)

variable {A : Type u} [CommRing A] {V : Scheme.{u}} {π : V ⟶ Spec (.of A)} (S : Sys A π)

namespace Sys

theorem pow_smul_top (n : ℕ) (U : V.affineOpens) :
    S.I ^ (n + 1) • (⊤ : Submodule A ((S.F n).obj U.1)) = ⊥ :=
  pow_smul_top_eq_bot _ ((S.φ n).app U) (S.hφs n U) (S.hφk n U)

theorem smul_eq_zero_of_mem {n : ℕ} {U : V.affineOpens} {a : A} (ha : a ∈ S.I) {x : (S.F n).obj U.1}
    (hx : x ∈ S.I ^ n • (⊤ : Submodule A ((S.F n).obj U.1))) : a • x = 0 := by
  have h := smul_mem_pow_succ_smul_top S.I n ha hx
  rw [S.pow_smul_top n U, Submodule.mem_bot] at h
  exact h

theorem g_mem (m : Fin S.s) : S.g m ∈ S.I := by
  rw [← S.hg]; exact Ideal.subset_span ⟨m, rfl⟩

theorem j_mem_pow (k : ℕ) (U : V.affineOpens) (x : (S.K k).obj U.1) :
    (S.j k).app U x ∈ S.I ^ (k + 1) • (⊤ : Submodule A ((S.F (k + 1)).obj U.1)) := by
  rw [← S.hφk k U, ← S.hjr k U]; exact LinearMap.mem_range_self _ x

theorem sections_smul_comm (G : OModulePresheaf π) (U : V.Opens) (a : A) (f : Γ(V, U)) (x : G.obj U) :
    f • (a • x) = a • (f • x) := by
  letI := Scheme.TwoAffineOpenCover.algebraOfHom π U
  haveI : IsScalarTower A Γ(V, U) (G.obj U) := G.isScalarTower U
  exact smul_algebra_smul_comm a f x

theorem smul_lift_mem_range (m : Fin S.s) (k : ℕ) (U : V.affineOpens) (x : (S.K k).obj U.1)
    {y : (S.F (k + 1 + 1)).obj U.1} (hy : (S.φ (k + 1)).app U y = (S.j k).app U x) :
    S.g m • y ∈ LinearMap.range ((S.j (k + 1)).app U) := by
  rw [S.hjr (k + 1) U, LinearMap.mem_ker, LinearMap.map_smul, hy]
  exact S.smul_eq_zero_of_mem (S.g_mem m) (S.j_mem_pow k U x)

theorem smul_lift_eq (m : Fin S.s) (k : ℕ) (U : V.affineOpens) (x : (S.K k).obj U.1)
    {y y' : (S.F (k + 1 + 1)).obj U.1} (hy : (S.φ (k + 1)).app U y = (S.j k).app U x)
    (hy' : (S.φ (k + 1)).app U y' = (S.j k).app U x) : S.g m • y = S.g m • y' := by
  rw [← sub_eq_zero, ← smul_sub]
  refine S.smul_eq_zero_of_mem (S.g_mem m) ?_
  rw [← S.hφk (k + 1) U, LinearMap.mem_ker, map_sub, hy, hy', sub_self]

theorem exists_lift (k : ℕ) (U : V.affineOpens) (x : (S.K k).obj U.1) :
    ∃ y : (S.F (k + 1 + 1)).obj U.1, (S.φ (k + 1)).app U y = (S.j k).app U x :=
  S.hφs (k + 1) U _

noncomputable def thetaFun (m : Fin S.s) (k : ℕ) (U : V.affineOpens) (x : (S.K k).obj U.1) : (S.K (k + 1)).obj U.1 :=
  Classical.choose (LinearMap.mem_range.mp
    (S.smul_lift_mem_range m k U x (Classical.choose_spec (S.exists_lift k U x))))

theorem j_thetaFun (m : Fin S.s) (k : ℕ) (U : V.affineOpens) (x : (S.K k).obj U.1)
    {y : (S.F (k + 1 + 1)).obj U.1} (hy : (S.φ (k + 1)).app U y = (S.j k).app U x) :
    (S.j (k + 1)).app U (S.thetaFun m k U x) = S.g m • y := by
  rw [thetaFun, Classical.choose_spec (LinearMap.mem_range.mp
    (S.smul_lift_mem_range m k U x (Classical.choose_spec (S.exists_lift k U x))))]
  exact S.smul_lift_eq m k U x (Classical.choose_spec (S.exists_lift k U x)) hy

theorem thetaFun_add (m : Fin S.s) (k : ℕ) (U : V.affineOpens) (x x' : (S.K k).obj U.1) :
    S.thetaFun m k U (x + x') = S.thetaFun m k U x + S.thetaFun m k U x' := by
  obtain ⟨y, hy⟩ := S.exists_lift k U x
  obtain ⟨y', hy'⟩ := S.exists_lift k U x'
  apply S.hji (k + 1) U
  rw [map_add, S.j_thetaFun m k U x hy, S.j_thetaFun m k U x' hy',
    S.j_thetaFun m k U (x + x') (y := y + y') (by rw [map_add, map_add, hy, hy']), smul_add]

theorem thetaFun_smul (m : Fin S.s) (k : ℕ) (U : V.affineOpens) (a : A) (x : (S.K k).obj U.1) :
    S.thetaFun m k U (a • x) = a • S.thetaFun m k U x := by
  obtain ⟨y, hy⟩ := S.exists_lift k U x
  apply S.hji (k + 1) U
  rw [LinearMap.map_smul, S.j_thetaFun m k U x hy,
    S.j_thetaFun m k U (a • x) (y := a • y) (by rw [LinearMap.map_smul, LinearMap.map_smul, hy]), smul_comm]

theorem thetaFun_sectionSmul (m : Fin S.s) (k : ℕ) (U : V.affineOpens) (f : Γ(V, U.1)) (x : (S.K k).obj U.1) :
    S.thetaFun m k U (f • x) = f • S.thetaFun m k U x := by
  obtain ⟨y, hy⟩ := S.exists_lift k U x
  apply S.hji (k + 1) U
  rw [(S.j (k + 1)).app_smul, S.j_thetaFun m k U x hy,
    S.j_thetaFun m k U (f • x) (y := f • y) (by rw [(S.φ (k + 1)).app_smul, (S.j k).app_smul, hy]),
    sections_smul_comm]

theorem thetaFun_res (m : Fin S.s) (k : ℕ) {U U' : V.affineOpens} (h : U.1 ≤ U'.1) (x : (S.K k).obj U'.1) :
    S.thetaFun m k U ((S.K k).res h x) = (S.K (k + 1)).res h (S.thetaFun m k U' x) := by
  obtain ⟨y, hy⟩ := S.exists_lift k U' x
  apply S.hji (k + 1) U
  rw [(S.j (k + 1)).naturality_apply h, S.j_thetaFun m k U' x hy, LinearMap.map_smul,
    S.j_thetaFun m k U ((S.K k).res h x) (y := (S.F (k + 1 + 1)).res h y)
      (by rw [(S.φ (k + 1)).naturality_apply h, hy, (S.j k).naturality_apply h])]

noncomputable def theta (m : Fin S.s) (k : ℕ) : AffHom (S.K k) (S.K (k + 1)) where
  app U :=
    { toFun := S.thetaFun m k U
      map_add' := S.thetaFun_add m k U
      map_smul' := S.thetaFun_smul m k U }
  app_smul U f x := S.thetaFun_sectionSmul m k U f x
  naturality h := LinearMap.ext fun x => S.thetaFun_res m k h x

theorem theta_app (m : Fin S.s) (k : ℕ) (U : V.affineOpens) (x : (S.K k).obj U.1) :
    (S.theta m k).app U x = S.thetaFun m k U x := rfl

theorem j_theta (m : Fin S.s) (k : ℕ) (U : V.affineOpens) (x : (S.K k).obj U.1)
    {y : (S.F (k + 1 + 1)).obj U.1} (hy : (S.φ (k + 1)).app U y = (S.j k).app U x) :
    (S.j (k + 1)).app U ((S.theta m k).app U x) = S.g m • y :=
  S.j_thetaFun m k U x hy

theorem theta_comm (m m' : Fin S.s) (k : ℕ) (U : V.affineOpens) (x : (S.K k).obj U.1) :
    (S.theta m (k + 1)).app U ((S.theta m' k).app U x) = (S.theta m' (k + 1)).app U ((S.theta m k).app U x) := by
  obtain ⟨y, hy⟩ := S.exists_lift k U x
  obtain ⟨w, hw⟩ := S.hφs (k + 1 + 1) U y

  have h1 : (S.φ (k + 1 + 1)).app U (S.g m' • w) = (S.j (k + 1)).app U ((S.theta m' k).app U x) := by
    rw [LinearMap.map_smul, hw, S.j_theta m' k U x hy]
  have h2 : (S.φ (k + 1 + 1)).app U (S.g m • w) = (S.j (k + 1)).app U ((S.theta m k).app U x) := by
    rw [LinearMap.map_smul, hw, S.j_theta m k U x hy]
  apply S.hji (k + 1 + 1) U
  rw [S.j_theta m (k + 1) U _ h1, S.j_theta m' (k + 1) U _ h2, smul_comm]

theorem smul_mem_map_range (m : Fin S.s) (k : ℕ) (U : V.affineOpens) {n : (S.F (k + 1 + 1)).obj U.1}
    (hn : n ∈ S.I ^ (k + 1) • (⊤ : Submodule A ((S.F (k + 1 + 1)).obj U.1))) :
    S.g m • n ∈ (LinearMap.range ((S.theta m k).app U)).map ((S.j (k + 1)).app U) := by

  have h1 : (S.φ (k + 1)).app U n ∈ LinearMap.range ((S.j k).app U) := by
    rw [S.hjr k U, S.hφk k U]
    exact map_mem_smul_top _ ((S.φ (k + 1)).app U) hn
  obtain ⟨x, hx⟩ := LinearMap.mem_range.mp h1
  exact ⟨(S.theta m k).app U x, LinearMap.mem_range_self _ x, S.j_theta m k U x hx.symm⟩

theorem pow_smul_top_le_map_iSup (k : ℕ) (U : V.affineOpens) :
    S.I ^ (k + 1 + 1) • (⊤ : Submodule A ((S.F (k + 1 + 1)).obj U.1)) ≤
      (⨆ m : Fin S.s, LinearMap.range ((S.theta m k).app U)).map ((S.j (k + 1)).app U) := by
  rw [pow_succ', Submodule.mul_smul, Submodule.smul_le]
  intro a ha n hn
  rw [← S.hg] at ha
  induction ha using Submodule.span_induction generalizing n with
  | mem b hb =>
    obtain ⟨m, rfl⟩ := hb
    exact Submodule.map_mono (le_iSup (fun m' : Fin S.s => LinearMap.range ((S.theta m' k).app U)) m)
      (S.smul_mem_map_range m k U hn)
  | zero => rw [zero_smul]; exact Submodule.zero_mem _
  | add b b' _ _ hb hb' => rw [add_smul]; exact Submodule.add_mem _ (hb n hn) (hb' n hn)
  | smul c b _ hb => rw [smul_eq_mul, mul_smul]; exact Submodule.smul_mem _ c (hb n hn)

theorem iSup_range_theta (k : ℕ) (U : V.affineOpens) :
    (⨆ m : Fin S.s, LinearMap.range ((S.theta m k).app U)) = ⊤ := by
  refine eq_top_iff.mpr fun z _ => ?_
  have hz : (S.j (k + 1)).app U z ∈
      (⨆ m : Fin S.s, LinearMap.range ((S.theta m k).app U)).map ((S.j (k + 1)).app U) :=
    S.pow_smul_top_le_map_iSup k U (S.j_mem_pow (k + 1) U z)
  obtain ⟨z', hz', hzz'⟩ := hz
  rwa [← S.hji (k + 1) U hzz']

end Sys

end AssociatedGradedStructure

open _root_.AlgebraicGeometry.OModulePresheaf in
theorem solution
    {A : Type u} [CommRing A] (I : Ideal A) {s : ℕ} (g : Fin s → A) (hg : Ideal.span (Set.range g) = I)
    {V : Scheme.{u}} {π : V ⟶ Spec (CommRingCat.of A)}
    (F : ℕ → OModulePresheaf π) (φ : ∀ k, OModulePresheaf.AffHom (F (k + 1)) (F k))
    (hφs : ∀ (k : ℕ) (U : V.affineOpens), Function.Surjective ((φ k).app U))
    (hφk : ∀ (k : ℕ) (U : V.affineOpens),
      LinearMap.ker ((φ k).app U) = I ^ (k + 1) • (⊤ : Submodule A ((F (k + 1)).obj U.1)))
    (K : ℕ → OModulePresheaf π) (j : ∀ k, OModulePresheaf.AffHom (K k) (F (k + 1)))
    (hji : ∀ (k : ℕ) (U : V.affineOpens), Function.Injective ((j k).app U))
    (hjr : ∀ (k : ℕ) (U : V.affineOpens), LinearMap.range ((j k).app U) = LinearMap.ker ((φ k).app U)) :
    ∃ θ : Fin s → ∀ k : ℕ, OModulePresheaf.AffHom (K k) (K (k + 1)),
      (∀ (m : Fin s) (k : ℕ) (U : V.affineOpens) (x : (K k).obj U.1) (y : (F (k + 1 + 1)).obj U.1),
          (φ (k + 1)).app U y = (j k).app U x → (j (k + 1)).app U ((θ m k).app U x) = g m • y) ∧
      (∀ (m m' : Fin s) (k : ℕ) (U : V.affineOpens) (x : (K k).obj U.1),
          (θ m (k + 1)).app U ((θ m' k).app U x) = (θ m' (k + 1)).app U ((θ m k).app U x)) ∧
      (∀ (k : ℕ) (U : V.affineOpens), (⨆ m : Fin s, LinearMap.range ((θ m k).app U)) = ⊤) := by
  let S : AssociatedGradedStructure.Sys A π :=
    { I := I, s := s, g := g, hg := hg, F := F, φ := φ, hφs := hφs, hφk := hφk, K := K, j := j, hji := hji, hjr := hjr }
  exact ⟨fun m k => S.theta m k, fun m k U x y hy => S.j_theta m k U x hy, fun m m' k U x => S.theta_comm m m' k U x,
    fun k U => S.iSup_range_theta k U⟩
end S_AlgebraicGeometry_OModulePresheaf_exists_affHom_apply_eq_smul_comm_iSup_range_eq_top_of_forall_ker_eq_pow_smul_top
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry

universe u

theorem AlgebraicGeometry.OModulePresheaf.exists_affHom_apply_eq_smul_comm_iSup_range_eq_top_of_forall_ker_eq_pow_smul_top
    {A : Type u} [CommRing A] (I : Ideal A) {s : ℕ} (g : Fin s → A) (hg : Ideal.span (Set.range g) = I)
    {V : Scheme.{u}} {π : V ⟶ Spec (CommRingCat.of A)}
    (F : ℕ → OModulePresheaf π) (φ : ∀ k, OModulePresheaf.AffHom (F (k + 1)) (F k))
    (hφs : ∀ (k : ℕ) (U : V.affineOpens), Function.Surjective ((φ k).app U))
    (hφk : ∀ (k : ℕ) (U : V.affineOpens),
      LinearMap.ker ((φ k).app U) = I ^ (k + 1) • (⊤ : Submodule A ((F (k + 1)).obj U.1)))
    (K : ℕ → OModulePresheaf π) (j : ∀ k, OModulePresheaf.AffHom (K k) (F (k + 1)))
    (hji : ∀ (k : ℕ) (U : V.affineOpens), Function.Injective ((j k).app U))
    (hjr : ∀ (k : ℕ) (U : V.affineOpens), LinearMap.range ((j k).app U) = LinearMap.ker ((φ k).app U)) :
    ∃ θ : Fin s → ∀ k : ℕ, OModulePresheaf.AffHom (K k) (K (k + 1)),
      (∀ (m : Fin s) (k : ℕ) (U : V.affineOpens) (x : (K k).obj U.1) (y : (F (k + 1 + 1)).obj U.1),
          (φ (k + 1)).app U y = (j k).app U x → (j (k + 1)).app U ((θ m k).app U x) = g m • y) ∧
      (∀ (m m' : Fin s) (k : ℕ) (U : V.affineOpens) (x : (K k).obj U.1),
          (θ m (k + 1)).app U ((θ m' k).app U x) = (θ m' (k + 1)).app U ((θ m k).app U x)) ∧
      (∀ (k : ℕ) (U : V.affineOpens), (⨆ m : Fin s, LinearMap.range ((θ m k).app U)) = ⊤) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_affHom_apply_eq_smul_comm_iSup_range_eq_top_of_forall_ker_eq_pow_smul_top.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_isFG_hom_injective_saturated_familyFramesGradedModule

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

local infixr:73 " ⨳ " => HSMul.hSMul

namespace FamilyFiniteGeneration

open AlgebraicGeometry.ProjSpace AlgebraicGeometry.OModulePresheaf HomogeneousLocalization ProjSpaceCech

section Constants

variable {A : Type u} [CommRing A] {r : ℕ} {P : Scheme.{u}}
  (ι : P ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A))

local notation "𝒜r" => MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A

theorem algebraMap_eq_app_awayToSection (l : Fin (r + 1)) (a : A) :
    (Scheme.TwoAffineOpenCover.algebraOfHom (ι ≫ ProjSpace.π A r) (pullbackChart ι l)).algebraMap a
      = (ι.app (Proj.basicOpen 𝒜r (MvPolynomial.X l))).hom
          ((Proj.awayToSection 𝒜r (MvPolynomial.X l)).hom (algebraMap A (Away 𝒜r (MvPolynomial.X l)) a)) := by
  rw [Scheme.TwoAffineOpenCover.algebraMap_algebraOfHom]

  have hIι : (Proj.basicOpen 𝒜r (MvPolynomial.X l)).ι ≫ ProjSpace.π A r
      = Proj.basicOpenToSpec 𝒜r (MvPolynomial.X l)
        ≫ Spec.map (CommRingCat.ofHom (algebraMap A (Away 𝒜r (MvPolynomial.X l)))) := by
    rw [← awayι_comp_π A r l, ← Proj.basicOpenIsoSpec_inv_ι 𝒜r _ (X_mem_one A r l) one_pos,
      ← Category.assoc (Proj.basicOpenToSpec 𝒜r _), ← Proj.basicOpenIsoSpec_hom 𝒜r _ (X_mem_one A r l) one_pos,
      Iso.hom_inv_id_assoc]
  have hres := (Scheme.ΓSpecIso (.of A)).inv ≫= congrArg Scheme.Hom.appTop hIι
    =≫ (Proj.basicOpen 𝒜r (MvPolynomial.X l : MvPolynomial (Fin (r + 1)) A)).topIso.hom
  simp only [Scheme.Hom.comp_appTop, Category.assoc] at hres
  rw [← Scheme.ΓSpecIso_inv_naturality_assoc,
    show (Proj.basicOpenToSpec 𝒜r (MvPolynomial.X l : MvPolynomial (Fin (r + 1)) A)).appTop
      = (Proj.basicOpenToSpec 𝒜r _).app ⊤ from rfl,
    Proj.basicOpenToSpec_app_top, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id, Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom] at hres
  have hres' := congrArg (fun φ => CommRingCat.Hom.hom φ a) hres
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at hres'

  have hιnat := congrArg (fun φ => CommRingCat.Hom.hom φ
      ((ProjSpace.π A r).appTop.hom ((Scheme.ΓSpecIso (.of A)).inv.hom a)))
    (ι.naturality (homOfLE (le_top : Proj.basicOpen 𝒜r (MvPolynomial.X l : MvPolynomial (Fin (r + 1)) A) ≤ ⊤)).op)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hιnat
  rw [Scheme.Hom.appLE, Scheme.Hom.comp_app]
  change (P.presheaf.map (homOfLE _).op).hom ((ι.app ⊤).hom ((ProjSpace.π A r).appTop.hom ((Scheme.ΓSpecIso (.of A)).inv.hom a)))
    = _
  have H : ((Proj 𝒜r).presheaf.map (homOfLE (le_top : Proj.basicOpen 𝒜r (MvPolynomial.X l : MvPolynomial (Fin (r + 1)) A) ≤ ⊤)).op).hom
      ((ProjSpace.π A r).appTop.hom ((Scheme.ΓSpecIso (.of A)).inv.hom a))
      = (Proj.awayToSection 𝒜r (MvPolynomial.X l)).hom (algebraMap A (Away 𝒜r (MvPolynomial.X l)) a) := by
    refine Eq.trans ?_ hres'
    rw [← CommRingCat.comp_apply]
    exact congrArg (fun φ => CommRingCat.Hom.hom φ _)
      ((congrArg ((Proj 𝒜r).presheaf.map) (Subsingleton.elim _ _)).trans (Functor.map_comp (Proj 𝒜r).presheaf _ _))
  rw [← H, hιnat]
  exact congrArg (fun α => (P.presheaf.map α).hom _) (Subsingleton.elim _ _)

def awayMkHom (l : Fin (r + 1)) (n : ℕ) : (𝒜r (n ⨳ 1)) →+ Away 𝒜r (MvPolynomial.X l : MvPolynomial (Fin (r + 1)) A) where
  toFun x := Away.mk 𝒜r (X_mem_one A r l) n x.1 x.2
  map_zero' := by
    apply HomogeneousLocalization.val_injective
    rw [Away.val_mk, HomogeneousLocalization.val_zero, ZeroMemClass.coe_zero, Localization.mk_zero]
  map_add' x y := by
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_add, Away.val_mk, Away.val_mk, Away.val_mk, Localization.add_mk_self]
    rfl

theorem exists_eq_sum [IsClosedImmersion ι] (l : Fin (r + 1)) (g : Γ(P, pullbackChart ι l)) :
    ∃ (S : Finset (Fin (r + 1) →₀ ℕ)) (a : (Fin (r + 1) →₀ ℕ) → A),
      g = ∑ cf ∈ S, (show Γ(P, pullbackChart ι l) from (ι.app (Proj.basicOpen 𝒜r (MvPolynomial.X l))).hom
              ((Proj.awayToSection 𝒜r (MvPolynomial.X l)).hom (algebraMap A (Away 𝒜r (MvPolynomial.X l)) (a cf))))
            * ∏ i, frameUnit ι l i ^ cf i := by
  have hU : IsAffineOpen (Proj.basicOpen 𝒜r (MvPolynomial.X l : MvPolynomial (Fin (r + 1)) A)) :=
    Proj.isAffineOpen_basicOpen _ _ (X_mem_one A r l) one_pos
  obtain ⟨t, ht⟩ := ι.app_surjective _ hU g
  obtain ⟨n, num, hnum, hmk⟩ := Away.mk_surjective 𝒜r (X_mem_one A r l)
    ((Proj.basicOpenIsoAway 𝒜r _ (X_mem_one A r l) one_pos).inv t)
  have hzt : (Proj.awayToSection 𝒜r (MvPolynomial.X l)).hom (Away.mk 𝒜r (X_mem_one A r l) n num hnum) = t := by
    rw [hmk, ← Proj.basicOpenIsoAway_hom 𝒜r _ (X_mem_one A r l) one_pos, ← CommRingCat.comp_apply, Iso.inv_hom_id]
    rfl
  have hnum' : num.IsHomogeneous n := (MvPolynomial.mem_homogeneousSubmodule n num).mp (by simpa using hnum)
  have hdeg : ∀ cf ∈ num.support, (cf : Fin (r + 1) →₀ ℕ).degree = n := fun cf hcf => by
    rw [Finsupp.degree_eq_weight_one]; exact hnum' (MvPolynomial.mem_support_iff.mp hcf)
  have hmon : ∀ cf ∈ num.support, MvPolynomial.monomial cf (num.coeff cf) ∈ 𝒜r (n ⨳ 1) := fun cf hcf =>
    (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_monomial _
      (by rw [hdeg cf hcf, smul_eq_mul, mul_one]))
  have hsum : (⟨num, hnum⟩ : 𝒜r (n ⨳ 1))
      = ∑ cf ∈ num.support.attach, (⟨MvPolynomial.monomial cf.1 (num.coeff cf.1), hmon cf.1 cf.2⟩ : 𝒜r (n ⨳ 1)) := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    change num = ∑ cf ∈ num.support.attach, MvPolynomial.monomial cf.1 (num.coeff cf.1)
    rw [Finset.sum_attach num.support (fun cf => MvPolynomial.monomial cf (num.coeff cf))]
    exact num.as_sum
  refine ⟨num.support, fun cf => num.coeff cf, ?_⟩
  let ψ : Away 𝒜r (MvPolynomial.X l : MvPolynomial (Fin (r + 1)) A) →+* Γ(P, pullbackChart ι l) :=
    (ι.app (Proj.basicOpen 𝒜r (MvPolynomial.X l))).hom.comp (Proj.awayToSection 𝒜r (MvPolynomial.X l)).hom
  have key : g = ψ (awayMkHom (A := A) l n ⟨num, hnum⟩) := by rw [← ht, ← hzt]; rfl
  rw [key, hsum, map_sum, map_sum, ← Finset.sum_attach num.support]
  refine Finset.sum_congr rfl fun cf _ => ?_
  change ψ (Away.mk 𝒜r (X_mem_one A r l) n (MvPolynomial.monomial cf.1 (num.coeff cf.1)) (hmon cf.1 cf.2)) = _
  rw [awayMk_monomial A r l n cf.1 (hdeg cf.1 cf.2), map_mul, map_prod]
  simp only [map_pow]
  rfl

variable (A) in

theorem proj_basicOpen_awayToSection_ratio (N : ℕ) (j i : Fin (N + 1)) :
    (Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A)).basicOpen
        ((Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A) (MvPolynomial.X j)).hom
          (ProjSpace.ratio A N j i))
      = Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A)
          ((MvPolynomial.X j : MvPolynomial (Fin (N + 1)) A) * MvPolynomial.X i) := by
  set 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A with h𝒜
  set z : Away 𝒜 (MvPolynomial.X j : MvPolynomial (Fin (N + 1)) A) := ProjSpace.ratio A N j i with hz
  have hkey : ∀ (x : Proj 𝒜) (hxj : x ∈ Proj.basicOpen 𝒜 (MvPolynomial.X j : MvPolynomial (Fin (N + 1)) A)),
      IsUnit ((Proj 𝒜).presheaf.germ _ x hxj ((Proj.awayToSection 𝒜 (MvPolynomial.X j)).hom z))
        ↔ (MvPolynomial.X i : MvPolynomial (Fin (N + 1)) A) ∉ x.asHomogeneousIdeal := by
    intro x hxj
    have hxj' : (MvPolynomial.X j : MvPolynomial (Fin (N + 1)) A)
        ∈ x.asHomogeneousIdeal.toIdeal.primeCompl := hxj
    have hgerm := congrArg (fun ψ => CommRingCat.Hom.hom ψ z)
      (ProjectiveSpectrum.Proj.awayToSection_germ 𝒜 (MvPolynomial.X j) x hxj)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at hgerm
    erw [hgerm]
    haveI : IsLocalHom (Proj.stalkIso' 𝒜 x).toCommRingCatIso.inv.hom := isLocalHom_of_isIso _
    refine (isUnit_map_iff (Proj.stalkIso' 𝒜 x).toCommRingCatIso.inv.hom _).trans ?_
    rw [← HomogeneousLocalization.isUnit_iff_isUnit_val]
    have hval : (HomogeneousLocalization.mapId 𝒜 (Submonoid.powers_le.mpr hxj') z).val
        = Localization.mk (MvPolynomial.X i)
            ⟨(MvPolynomial.X j : MvPolynomial (Fin (N + 1)) A) ^ 1, pow_mem hxj' 1⟩ := by
      simp only [hz, ProjSpace.ratio, HomogeneousLocalization.Away.mk, HomogeneousLocalization.mapId,
        HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk]
      rfl
    rw [show Submonoid.powers_le.mpr hxj = Submonoid.powers_le.mpr hxj' from rfl, hval,
      Localization.mk_eq_mk', IsLocalization.AtPrime.isUnit_mk'_iff]
    exact Iff.rfl
  ext x
  simp only [SetLike.mem_coe, Proj.basicOpen_mul, Proj.mem_basicOpen, Opens.mem_inf]
  refine ⟨fun hx => ?_, fun ⟨hxj, hxi⟩ => ?_⟩
  · have hxj : x ∈ Proj.basicOpen 𝒜 (MvPolynomial.X j : MvPolynomial (Fin (N + 1)) A) :=
      Scheme.basicOpen_le _ _ hx
    exact ⟨hxj, (hkey x hxj).mp ((Scheme.mem_basicOpen _ _ x hxj).mp hx)⟩
  · exact (Scheme.mem_basicOpen _ _ x hxj).mpr ((hkey x hxj).mpr hxi)

theorem basicOpen_frameUnit (j i : Fin (r + 1)) : P.basicOpen (frameUnit ι j i) = pullbackOverlap ι j i := by
  have h := Scheme.preimage_basicOpen ι
    ((Proj.awayToSection 𝒜r (MvPolynomial.X j)).hom (ProjSpace.ratio A r j i))
  rw [proj_basicOpen_awayToSection_ratio] at h
  exact h.symm

end Constants

section Algebra

variable {A : Type u} [CommRing A] {r : ℕ} {P : Scheme.{u}}

abbrev Mf (ι : P ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A)) [IsAffineHom ι]
    {q : P ⟶ Spec (CommRingCat.of A)} {G : ℕ → OModulePresheaf q}
    {ny : ℕ} {θ : Fin ny → ∀ k : ℕ, AffHom (G k) (G (k + 1))} (hθ : YComm G θ) :
    GradedModule (MvPolynomial (Fin ny) A) r :=
  familyFramesGradedModule ι G θ hθ

variable {ι : P ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A)} [IsAffineHom ι]
  {q : P ⟶ Spec (CommRingCat.of A)} {G : ℕ → OModulePresheaf q}
  {ny : ℕ} {θ : Fin ny → ∀ k : ℕ, AffHom (G k) (G (k + 1))} {hθ : YComm G θ}

theorem res_smul' (F : OModulePresheaf q) {U U' : P.Opens} (h : U ≤ U') (a : Γ(P, U')) (x : F.obj U') :
    F.res h (a ⨳ x) = restrictFun h a ⨳ F.res h x :=
  F.res_smul h a x

variable (ι) in

def uprod (j : Fin (r + 1)) (a : Fin (r + 1) → ℕ) : Γ(P, pullbackChart ι j) := ∏ l, frameUnit ι j l ^ a l

theorem uprod_add (j : Fin (r + 1)) (a b : Fin (r + 1) → ℕ) : uprod ι j (a + b) = uprod ι j a * uprod ι j b := by
  simp only [uprod, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

theorem uprod_single (j l : Fin (r + 1)) (n : ℕ) : uprod ι j (Pi.single l n) = frameUnit ι j l ^ n := by
  rw [uprod, Finset.prod_eq_single l (fun m _ hm => by rw [Pi.single_eq_of_ne hm, pow_zero]) (fun h => absurd (Finset.mem_univ l) h),
    Pi.single_eq_same]

theorem uprod_cocycle (j l : Fin (r + 1)) (cc : Fin (r + 1) → ℕ) :
    restrictFun (pullbackOverlap_le_left ι j l) (uprod ι j cc)
      = restrictFun (pullbackOverlap_le_left ι j l) (frameUnit ι j l) ^ (∑ m, cc m) *
          restrictFun (pullbackOverlap_le_right ι j l) (uprod ι l cc) := by
  simp only [uprod, map_prod, map_pow]
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun m _ => by rw [← mul_pow, frameUnit_cocycle]

theorem framesCompatible_unitProd_smul {F : OModulePresheaf q} {n : ℕ} {g : ∀ j : Fin (r + 1), F.obj (pullbackChart ι j)}
    (hg : FramesCompatible ι F n g) (cc : Fin (r + 1) → ℕ) :
    FramesCompatible ι F (n + ∑ m, cc m) (fun j => uprod ι j cc ⨳ g j) := by
  intro j l
  rw [res_smul', res_smul', hg j l, smul_smul, smul_smul, uprod_cocycle]
  congr 1
  ring

theorem framesCompatible_sub {F : OModulePresheaf q} {n : ℕ} {g g' : ∀ j : Fin (r + 1), F.obj (pullbackChart ι j)}
    (hg : FramesCompatible ι F n g) (hg' : FramesCompatible ι F n g') : FramesCompatible ι F n (fun j => g j - g' j) := fun j l => by
  rw [map_sub, map_sub, smul_sub, hg j l, hg' j l]

theorem framesCompatible_app {n k : ℕ} {g : ∀ j : Fin (r + 1), (G k).obj (pullbackChart ι j)} (hg : FramesCompatible ι (G k) n g)
    (φ : AffHom (G k) (G (k + 1))) : FramesCompatible ι (G (k + 1)) n (fun j => φ.app (framesChart ι j) (g j)) := fun j l => by
  show (G (k + 1)).res _ (φ.app (framesChart ι j) (g j)) = _ ⨳ (G (k + 1)).res _ (φ.app (framesChart ι l) (g l))
  rw [← φ.naturality_apply (U := framesOverlap ι j l) (U' := framesChart ι j),
    ← φ.naturality_apply (U := framesOverlap ι j l) (U' := framesChart ι l), hg j l, φ.app_smul]

variable {k : ℕ}

theorem single_add' (e : ℤ) (g g' : ∀ j : Fin (r + 1), (G k).obj (pullbackChart ι j)) :
    FamilyFrames.single ι G e k (fun j => g j + g' j) = FamilyFrames.single ι G e k g + FamilyFrames.single ι G e k g' := by
  refine FamilyFrames.ext fun e' k' j => ?_
  rw [FamilyFrames.add_apply]
  by_cases he : e' = e
  · subst he
    by_cases hk : k' = k
    · subst hk; simp only [FamilyFrames.single_apply_self]
    · simp only [FamilyFrames.single_apply_of_ne_level _ _ hk, Pi.zero_apply, add_zero]
  · simp only [FamilyFrames.single_apply_of_ne_degree he, Pi.zero_apply, add_zero]

theorem single_C_smul (e : ℤ) (a : A) (g : ∀ j : Fin (r + 1), (G k).obj (pullbackChart ι j)) :
    (MvPolynomial.C a : MvPolynomial (Fin ny) A) ⨳ (show (Mf ι hθ).M from FamilyFrames.single ι G e k g)
      = FamilyFrames.single ι G e k (fun j => a ⨳ g j) := by
  rw [C_smul]
  refine FamilyFrames.ext fun e' k' j => ?_
  show a ⨳ FamilyFrames.single ι G e k g e' k' j = _
  by_cases he : e' = e
  · subst he
    by_cases hk : k' = k
    · subst hk; simp only [FamilyFrames.single_apply_self]
    · simp only [FamilyFrames.single_apply_of_ne_level _ _ hk, Pi.zero_apply, smul_zero]
  · simp only [FamilyFrames.single_apply_of_ne_degree he, Pi.zero_apply, smul_zero]

theorem sum_apply' {X : Type} (S : Finset X) (Fx : X → FamilyFrames ι G) (e : ℤ) (k : ℕ) (j : Fin (r + 1)) :
    (∑ x ∈ S, Fx x) e k j = ∑ x ∈ S, Fx x e k j := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | insert x S hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, FamilyFrames.add_apply, ih]

theorem single_zero' (e : ℤ) : FamilyFrames.single ι G e k (fun _ => 0) = 0 := by
  refine FamilyFrames.ext fun e' k' j => ?_
  rw [FamilyFrames.zero_apply]
  by_cases he : e' = e
  · subst he
    by_cases hk : k' = k
    · subst hk; simp only [FamilyFrames.single_apply_self]
    · simp only [FamilyFrames.single_apply_of_ne_level _ _ hk, Pi.zero_apply]
  · simp only [FamilyFrames.single_apply_of_ne_degree he, Pi.zero_apply]

theorem single_congr {e e' : ℤ} (he : e = e') {g g' : ∀ j : Fin (r + 1), (G k).obj (pullbackChart ι j)} (hg : g = g') :
    FamilyFrames.single ι G e k g = FamilyFrames.single ι G e' k g' := by subst he hg; rfl

private theorem _root_.FamilyFiniteGeneration.monMul_single (cc : Fin (r + 1) → ℕ) (e : ℤ) (g : ∀ j : Fin (r + 1), (G k).obj (pullbackChart ι j)) :
    GradedModule.monMul (Mf ι hθ) cc (FamilyFrames.single ι G e k g)
      = FamilyFrames.single ι G (e + ∑ l, (cc l : ℤ)) k (fun j => uprod ι j cc ⨳ g j) := by
  refine FamilyFrames.ext fun e' k' j => ?_
  rw [monMul_apply]
  by_cases he : e' - ∑ l, (cc l : ℤ) = e
  · have he' : e' = e + ∑ l, (cc l : ℤ) := by rw [← he]; ring
    rw [he, he']
    by_cases hk : k' = k
    · subst hk; rw [FamilyFrames.single_apply_self, FamilyFrames.single_apply_self]; rfl
    · rw [FamilyFrames.single_apply_of_ne_level _ _ hk, FamilyFrames.single_apply_of_ne_level _ _ hk, Pi.zero_apply,
        smul_zero]
  · have he' : e' ≠ e + ∑ l, (cc l : ℤ) := fun h => he (by rw [h]; ring)
    rw [FamilyFrames.single_apply_of_ne_degree he, FamilyFrames.single_apply_of_ne_degree he', Pi.zero_apply,
      Pi.zero_apply, smul_zero]

p2m_export "FamilyFiniteGeneration" "monMul_single"

theorem xMul_pow_single (l : Fin (r + 1)) (n : ℕ) (e : ℤ) (g : ∀ j : Fin (r + 1), (G k).obj (pullbackChart ι j)) :
    ((Mf ι hθ).xMul l ^ n) (FamilyFrames.single ι G e k g)
      = FamilyFrames.single ι G (e + n) k (fun j => frameUnit ι j l ^ n ⨳ g j) := by
  rw [← GradedModule.monMul_single, monMul_single]
  refine single_congr ?_ (funext fun j => by rw [uprod_single])
  congr 1
  rw [Finset.sum_eq_single l (fun m _ hm => by rw [Pi.single_eq_of_ne hm, Nat.cast_zero])
    (fun h => absurd (Finset.mem_univ l) h), Pi.single_eq_same]

theorem yEnd_single (m : Fin ny) (e : ℤ) (g : ∀ j : Fin (r + 1), (G k).obj (pullbackChart ι j)) :
    yEnd ι G θ m (FamilyFrames.single ι G e k g)
      = FamilyFrames.single ι G e (k + 1) (fun j => (θ m k).app (framesChart ι j) (g j)) := by
  refine FamilyFrames.ext fun e' k' j => ?_
  cases k' with
  | zero =>
    rw [yEnd_apply_zero, FamilyFrames.single_apply_of_ne_level _ _ (Nat.succ_ne_zero k).symm]; rfl
  | succ k' =>
    rw [yEnd_apply_succ]
    by_cases he : e' = e
    · subst he
      by_cases hk : k' = k
      · subst hk; rw [FamilyFrames.single_apply_self, FamilyFrames.single_apply_self]
      · rw [FamilyFrames.single_apply_of_ne_level _ _ hk, FamilyFrames.single_apply_of_ne_level _ _ (by omega),
          Pi.zero_apply, Pi.zero_apply, map_zero]
    · rw [FamilyFrames.single_apply_of_ne_degree he, FamilyFrames.single_apply_of_ne_degree he, Pi.zero_apply,
        Pi.zero_apply, Pi.zero_apply, Pi.zero_apply, map_zero]

theorem single_mem_grade_iff (n : ℕ) (g : ∀ j : Fin (r + 1), (G k).obj (pullbackChart ι j)) :
    FamilyFrames.single ι G (n : ℤ) k g ∈ (Mf ι hθ).grade (n : ℤ) ↔ FramesCompatible ι (G k) n g := by
  change IsHomogeneousElem ι G (n : ℤ) (FamilyFrames.single ι G (n : ℤ) k g) ↔ _
  rw [isHomogeneousElem_single_iff]
  refine ⟨fun h => ?_, fun h => ⟨fun h' => absurd h' (by omega), fun _ => ?_⟩⟩
  · have h2 := h.2 (Int.natCast_nonneg n)
    rwa [Int.toNat_natCast] at h2
  · rwa [Int.toNat_natCast]

open scoped IsMulCommutative in
variable (ι hθ) in

private def _root_.FamilyFiniteGeneration.xAlg : MvPolynomial (Fin (r + 1)) (MvPolynomial (Fin ny) A) →ₐ[MvPolynomial (Fin ny) A]
    Module.End (MvPolynomial (Fin ny) A) (Mf ι hθ).M :=
  haveI := Algebra.isMulCommutative_adjoin (MvPolynomial (Fin ny) A) (s := Set.range (Mf ι hθ).xMul)
    (by
      rintro _ ⟨l, rfl⟩ _ ⟨l', rfl⟩
      exact fun _ => (Mf ι hθ).xMul_comm l l')
  (Algebra.adjoin (MvPolynomial (Fin ny) A) (Set.range (Mf ι hθ).xMul)).val.comp
    (MvPolynomial.aeval fun l =>
      (⟨(Mf ι hθ).xMul l, Algebra.subset_adjoin ⟨l, rfl⟩⟩ : Algebra.adjoin (MvPolynomial (Fin ny) A) (Set.range (Mf ι hθ).xMul)))

p2m_export "FamilyFiniteGeneration" "xAlg"
theorem xAlg_X (l : Fin (r + 1)) : xAlg ι hθ (MvPolynomial.X l) = (Mf ι hθ).xMul l := by
  simp only [xAlg, AlgHom.comp_apply, MvPolynomial.aeval_X, Subalgebra.coe_val]

theorem xAlg_C (ρ : MvPolynomial (Fin ny) A) (f : (Mf ι hθ).M) : xAlg ι hθ (MvPolynomial.C ρ) f = ρ ⨳ f := by
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Module.algebraMap_end_apply]

theorem xMul_pow_eq_xAlg (l : Fin (r + 1)) (n : ℕ) : (Mf ι hθ).xMul l ^ n = xAlg ι hθ (MvPolynomial.X l ^ n) := by
  rw [map_pow, xAlg_X]

theorem xAlg_prod (cc : Fin (r + 1) → ℕ) :
    xAlg ι hθ (∏ l, MvPolynomial.X l ^ cc l) = GradedModule.monMul (Mf ι hθ) cc := by
  rw [← Finset.noncommProd_eq_prod, Finset.map_noncommProd]
  unfold GradedModule.monMul
  exact Finset.noncommProd_congr rfl (fun l _ => by rw [map_pow, xAlg_X]) _

theorem xAlg_monomial (cc : Fin (r + 1) →₀ ℕ) (ρ : MvPolynomial (Fin ny) A) (f : (Mf ι hθ).M) :
    xAlg ι hθ (MvPolynomial.monomial cc ρ) f = ρ ⨳ GradedModule.monMul (Mf ι hθ) cc f := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero _), map_mul, Module.End.mul_apply, xAlg_prod,
    xAlg_C]

theorem xAlg_comm_xMul_pow (p : MvPolynomial (Fin (r + 1)) (MvPolynomial (Fin ny) A)) (l : Fin (r + 1)) (n : ℕ)
    (f : (Mf ι hθ).M) : xAlg ι hθ p (((Mf ι hθ).xMul l ^ n) f) = ((Mf ι hθ).xMul l ^ n) (xAlg ι hθ p f) := by
  rw [xMul_pow_eq_xAlg, ← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply]

theorem sum_eq_degree (cc : Fin (r + 1) →₀ ℕ) : (∑ l, cc l) = cc.degree := by
  rw [Finsupp.degree]
  exact Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => Finsupp.notMem_support_iff.mp hj) |>.symm

theorem xAlg_mem_grade {p : MvPolynomial (Fin (r + 1)) (MvPolynomial (Fin ny) A)} {n' e : ℤ}
    (hp : p ∈ GradedModule.freeGrade (MvPolynomial (Fin ny) A) r n') {f : (Mf ι hθ).M} (hf : f ∈ (Mf ι hθ).grade e) :
    xAlg ι hθ p f ∈ (Mf ι hθ).grade (e + n') := by
  by_cases hn : 0 ≤ n'
  · rw [GradedModule.freeGrade_of_nonneg _ _ hn, MvPolynomial.mem_homogeneousSubmodule] at hp
    rw [p.as_sum, map_sum, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun cf hcf => ?_
    rw [xAlg_monomial]
    refine Submodule.smul_mem _ _ ?_
    have hdeg : (∑ l, (cf l : ℤ)) = n' := by
      have h1 : cf.degree = n'.toNat := by rw [Finsupp.degree_eq_weight_one]; exact hp (MvPolynomial.mem_support_iff.mp hcf)
      rw [← Int.toNat_of_nonneg hn, ← h1, ← sum_eq_degree]; push_cast; rfl
    rw [← hdeg]
    exact GradedModule.monMul_mem_grade _ cf e f hf
  · have hp0 : p = 0 := by simpa [GradedModule.freeGrade, hn] using hp
    rw [hp0, map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _

theorem freeGrade_mul_mem {p p' : MvPolynomial (Fin (r + 1)) (MvPolynomial (Fin ny) A)} {n₁ n₂ : ℤ}
    (hp : p ∈ GradedModule.freeGrade (MvPolynomial (Fin ny) A) r n₁)
    (hp' : p' ∈ GradedModule.freeGrade (MvPolynomial (Fin ny) A) r n₂) :
    p * p' ∈ GradedModule.freeGrade (MvPolynomial (Fin ny) A) r (n₁ + n₂) := by
  by_cases h₁ : 0 ≤ n₁
  · by_cases h₂ : 0 ≤ n₂
    · rw [GradedModule.freeGrade_of_nonneg _ _ h₁, MvPolynomial.mem_homogeneousSubmodule] at hp
      rw [GradedModule.freeGrade_of_nonneg _ _ h₂, MvPolynomial.mem_homogeneousSubmodule] at hp'
      rw [GradedModule.freeGrade_of_nonneg _ _ (by omega), MvPolynomial.mem_homogeneousSubmodule, Int.toNat_add h₁ h₂]
      exact hp.mul hp'
    · have : p' = 0 := by simpa [GradedModule.freeGrade, h₂] using hp'
      rw [this, mul_zero]; exact Submodule.zero_mem _
  · have : p = 0 := by simpa [GradedModule.freeGrade, h₁] using hp
    rw [this, zero_mul]; exact Submodule.zero_mem _

end Algebra

section Presentation

variable {A : Type u} [CommRing A] {r : ℕ} {P : Scheme.{u}}
  {ι : P ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A)} [IsAffineHom ι]
  {q : P ⟶ Spec (CommRingCat.of A)} {G : ℕ → OModulePresheaf q}
  {ny : ℕ} {θ : Fin ny → ∀ k : ℕ, AffHom (G k) (G (k + 1))} {hθ : YComm G θ}

local notation "Rx" => MvPolynomial (Fin (r + 1)) (MvPolynomial (Fin ny) A)

variable (ι G) in

structure Gens where

  d₁ : ℕ

  m : ℕ

  sg : Fin m → ∀ j : Fin (r + 1), (G 0).obj (pullbackChart ι j)
  compat : ∀ a, FramesCompatible ι (G 0) d₁ (sg a)
  span_eq_top : ∀ j : Fin (r + 1), Submodule.span Γ(P, pullbackChart ι j) (Set.range fun a => sg a j) = ⊤

variable (𝔤 : Gens ι G)

abbrev F : GradedModule (MvPolynomial (Fin ny) A) r :=
  GradedModule.pi (fun _ : Fin 𝔤.m => GradedModule.FD (MvPolynomial (Fin ny) A) r (-(𝔤.d₁ : ℤ)))

theorem mem_F_grade_iff (e : ℤ) (p : (F (ny := ny) 𝔤).M) :
    p ∈ (F (ny := ny) 𝔤).grade e ↔ ∀ a, p a ∈ GradedModule.freeGrade (MvPolynomial (Fin ny) A) r (e + -(𝔤.d₁ : ℤ)) := by
  change (∀ a ∈ (Set.univ : Set (Fin 𝔤.m)), p a ∈ GradedModule.freeGrade (MvPolynomial (Fin ny) A) r (e + -(𝔤.d₁ : ℤ))) ↔ _
  exact ⟨fun h a => h a (Set.mem_univ a), fun h a _ => h a⟩

theorem F_xMul_apply (l : Fin (r + 1)) (p : (F (ny := ny) 𝔤).M) (a : Fin 𝔤.m) :
    (F (ny := ny) 𝔤).xMul l p a = (MvPolynomial.X l : Rx) * (show Rx from p a) := rfl

variable (hθ) in

def gen (a : Fin 𝔤.m) : (Mf ι hθ).M := FamilyFrames.single ι G (𝔤.d₁ : ℤ) 0 (𝔤.sg a)

theorem gen_mem (a : Fin 𝔤.m) : gen hθ 𝔤 a ∈ (Mf ι hθ).grade (𝔤.d₁ : ℤ) :=
  (single_mem_grade_iff _ _).mpr (𝔤.compat a)

variable (hθ) in

def Φlin : (F (ny := ny) 𝔤).M →ₗ[MvPolynomial (Fin ny) A] (Mf ι hθ).M :=
  ∑ a : Fin 𝔤.m, (LinearMap.applyₗ (gen hθ 𝔤 a)).comp ((xAlg ι hθ).toLinearMap.comp (LinearMap.proj a))

theorem Φlin_apply (p : (F (ny := ny) 𝔤).M) : Φlin hθ 𝔤 p = ∑ a, xAlg ι hθ (p a) (gen hθ 𝔤 a) := by
  simp only [Φlin, LinearMap.sum_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.applyₗ_apply_apply]
  rfl

theorem Φlin_mem_grade {e : ℤ} {p : (F (ny := ny) 𝔤).M} (hp : p ∈ (F (ny := ny) 𝔤).grade e) : Φlin hθ 𝔤 p ∈ (Mf ι hθ).grade e := by
  rw [Φlin_apply]
  refine Submodule.sum_mem _ fun a _ => ?_
  have h := xAlg_mem_grade ((mem_F_grade_iff 𝔤 e p).mp hp a) (gen_mem 𝔤 a) (hθ := hθ)
  rwa [show (𝔤.d₁ : ℤ) + (e + -(𝔤.d₁ : ℤ)) = e by ring] at h

theorem Φlin_xMul (l : Fin (r + 1)) (p : (F (ny := ny) 𝔤).M) :
    Φlin hθ 𝔤 ((F (ny := ny) 𝔤).xMul l p) = (Mf ι hθ).xMul l (Φlin hθ 𝔤 p) := by
  rw [Φlin_apply, Φlin_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [F_xMul_apply, map_mul, xAlg_X, Module.End.mul_apply]

variable (hθ) in

def ΦHom : GradedModule.Hom (F (ny := ny) 𝔤) (Mf ι hθ) where
  toLinearMap := Φlin hθ 𝔤
  mem_grade _ _ hp := Φlin_mem_grade 𝔤 hp
  xMul_comm l := LinearMap.ext fun p => Φlin_xMul 𝔤 l p

theorem Φlin_xMul_pow (l : Fin (r + 1)) (n : ℕ) (p : (F (ny := ny) 𝔤).M) :
    Φlin hθ 𝔤 (((F (ny := ny) 𝔤).xMul l ^ n) p) = ((Mf ι hθ).xMul l ^ n) (Φlin hθ 𝔤 p) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, Φlin_xMul, ih]

theorem Φlin_xAlg (P' : Rx) (p : (F (ny := ny) 𝔤).M) :
    Φlin hθ 𝔤 (fun a => P' * (show Rx from p a)) = xAlg ι hθ P' (Φlin hθ 𝔤 p) := by
  rw [Φlin_apply, Φlin_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, Module.End.mul_apply]

variable (hθ) in

abbrev K : Submodule (MvPolynomial (Fin ny) A) (F (ny := ny) 𝔤).M := LinearMap.ker (Φlin hθ 𝔤)

theorem K_stable (l : Fin (r + 1)) : ∀ p ∈ K hθ 𝔤, (F (ny := ny) 𝔤).xMul l p ∈ K hθ 𝔤 := fun p hp => by
  rw [LinearMap.mem_ker, Φlin_xMul, LinearMap.mem_ker.mp hp, map_zero]

variable (hθ) in

def D : GradedModule (MvPolynomial (Fin ny) A) r := (F (ny := ny) 𝔤).quot (K hθ 𝔤) (K_stable 𝔤)

variable (hθ) in

def pres : GradedModule.Presentation (D hθ 𝔤) where
  J := Fin 𝔤.m
  d₀ _ := -(𝔤.d₁ : ℤ)
  hom :=
    { toLinearMap := (K hθ 𝔤).mkQ
      mem_grade := fun _ p hp => ⟨p, hp, rfl⟩
      xMul_comm := fun l => LinearMap.ext fun p => rfl }
  surj _ _ hz := by
    obtain ⟨p, hp, rfl⟩ := hz
    exact ⟨p, hp, rfl⟩

variable (hθ) in

def hHom : GradedModule.Hom (D hθ 𝔤) (Mf ι hθ) where
  toLinearMap := (K hθ 𝔤).liftQ (Φlin hθ 𝔤) le_rfl
  mem_grade _ _ hz := by
    obtain ⟨p, hp, rfl⟩ := hz
    exact Φlin_mem_grade 𝔤 hp
  xMul_comm l := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun p => ?_)
    show (K hθ 𝔤).liftQ (Φlin hθ 𝔤) le_rfl ((K hθ 𝔤).mapQ (K hθ 𝔤) ((F (ny := ny) 𝔤).xMul l) (K_stable 𝔤 l) ((K hθ 𝔤).mkQ p))
      = (Mf ι hθ).xMul l ((K hθ 𝔤).liftQ (Φlin hθ 𝔤) le_rfl ((K hθ 𝔤).mkQ p))
    rw [Submodule.mkQ_apply, Submodule.mapQ_apply, Submodule.liftQ_apply, Submodule.liftQ_apply, Φlin_xMul]

theorem hHom_injective : Function.Injective (hHom hθ 𝔤).toLinearMap :=
  LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)

theorem hHom_mkQ (p : (F (ny := ny) 𝔤).M) : (hHom hθ 𝔤).toLinearMap ((K hθ 𝔤).mkQ p) = Φlin hθ 𝔤 p := rfl

variable (hθ) in

def Sat (l : Fin (r + 1)) (e : ℤ) (f : (Mf ι hθ).M) : Prop :=
  ∃ (N : ℕ) (p : (F (ny := ny) 𝔤).M), p ∈ (F (ny := ny) 𝔤).grade (e + N) ∧ Φlin hθ 𝔤 p = ((Mf ι hθ).xMul l ^ N) f

variable {𝔤} {l : Fin (r + 1)}

theorem sat_iff_le {e : ℤ} {f : (Mf ι hθ).M} :
    Sat hθ 𝔤 l e f ↔ ∃ N : ℕ, ∀ N' : ℕ, N ≤ N' →
      ∃ p : (F (ny := ny) 𝔤).M, p ∈ (F (ny := ny) 𝔤).grade (e + N') ∧ Φlin hθ 𝔤 p = ((Mf ι hθ).xMul l ^ N') f := by
  refine ⟨fun ⟨N, p, hp, hΦ⟩ => ⟨N, fun N' hN' => ⟨((F (ny := ny) 𝔤).xMul l ^ (N' - N)) p, ?_, ?_⟩⟩,
    fun ⟨N, h⟩ => ⟨N, h N le_rfl⟩⟩
  · have h := GradedModule.xMul_pow_mem_grade (F (ny := ny) 𝔤) l (N' - N) _ p hp
    rwa [show e + (N : ℤ) + ((N' - N : ℕ) : ℤ) = e + N' by push_cast [hN']; ring] at h
  · rw [Φlin_xMul_pow, hΦ, ← Module.End.mul_apply, ← pow_add, Nat.sub_add_cancel hN']

theorem sat_zero (e : ℤ) : Sat hθ 𝔤 l e 0 :=
  ⟨0, 0, Submodule.zero_mem _, by rw [map_zero, map_zero]⟩

theorem Sat.add {e : ℤ} {f f' : (Mf ι hθ).M} (hf : Sat hθ 𝔤 l e f) (hf' : Sat hθ 𝔤 l e f') : Sat hθ 𝔤 l e (f + f') := by
  obtain ⟨N, hN⟩ := sat_iff_le.mp hf
  obtain ⟨N', hN'⟩ := sat_iff_le.mp hf'
  obtain ⟨p, hp, hΦ⟩ := hN (N + N') (Nat.le_add_right N N')
  obtain ⟨p', hp', hΦ'⟩ := hN' (N + N') (Nat.le_add_left N' N)
  exact ⟨N + N', p + p', Submodule.add_mem _ hp hp', by rw [map_add, hΦ, hΦ', map_add]⟩

theorem Sat.smul {e : ℤ} {f : (Mf ι hθ).M} (hf : Sat hθ 𝔤 l e f) (ρ : MvPolynomial (Fin ny) A) : Sat hθ 𝔤 l e (ρ ⨳ f) := by
  obtain ⟨N, p, hp, hΦ⟩ := hf
  exact ⟨N, ρ ⨳ p, Submodule.smul_mem _ ρ hp, by rw [map_smul, hΦ, map_smul]⟩

theorem Sat.sum {e : ℤ} {ι' : Type} (S : Finset ι') {f : ι' → (Mf ι hθ).M} (hf : ∀ i ∈ S, Sat hθ 𝔤 l e (f i)) :
    Sat hθ 𝔤 l e (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact sat_zero e
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i S)).add (ih fun i' hi' => hf i' (Finset.mem_insert_of_mem hi'))

theorem Sat.xAlg {e n' : ℤ} {f : (Mf ι hθ).M} (hf : Sat hθ 𝔤 l e f) {P' : MvPolynomial (Fin (r + 1)) (MvPolynomial (Fin ny) A)}
    (hP' : P' ∈ GradedModule.freeGrade (MvPolynomial (Fin ny) A) r n') : Sat hθ 𝔤 l (e + n') (xAlg ι hθ P' f) := by
  obtain ⟨N, p, hp, hΦ⟩ := hf
  refine ⟨N, fun a => P' * (show Rx from p a), ?_, ?_⟩
  · rw [mem_F_grade_iff] at hp ⊢
    intro a
    have h := freeGrade_mul_mem hP' (hp a)
    rwa [show n' + (e + (N : ℤ) + -(𝔤.d₁ : ℤ)) = e + n' + N + -(𝔤.d₁ : ℤ) by ring] at h
  · rw [Φlin_xAlg, hΦ, xAlg_comm_xMul_pow]

theorem Sat.monMul {e : ℤ} {f : (Mf ι hθ).M} (hf : Sat hθ 𝔤 l e f) (cc : Fin (r + 1) → ℕ) :
    Sat hθ 𝔤 l (e + ∑ m, (cc m : ℤ)) (GradedModule.monMul (Mf ι hθ) cc f) := by
  rw [← xAlg_prod]
  exact hf.xAlg (GradedModule.prod_X_pow_mem_freeGrade cc)

theorem Sat.xMul_pow {e : ℤ} {f : (Mf ι hθ).M} (hf : Sat hθ 𝔤 l e f) (i : Fin (r + 1)) (n : ℕ) :
    Sat hθ 𝔤 l (e + n) (((Mf ι hθ).xMul i ^ n) f) := by
  have h := hf.monMul (Pi.single i n)
  rw [GradedModule.monMul_single, Finset.sum_eq_single i (fun m _ hm => by rw [Pi.single_eq_of_ne hm, Nat.cast_zero])
    (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same] at h
  exact h

theorem Sat.yEnd {e : ℤ} {f : (Mf ι hθ).M} (hf : Sat hθ 𝔤 l e f) (m : Fin ny) : Sat hθ 𝔤 l e (yEnd ι G θ m f) := by
  have h := hf.smul (MvPolynomial.X m)
  rwa [X_smul] at h

theorem Sat.of_xMul_pow {e : ℤ} {f : (Mf ι hθ).M} (n : ℕ) (hf : Sat hθ 𝔤 l (e + n) (((Mf ι hθ).xMul l ^ n) f)) : Sat hθ 𝔤 l e f := by
  obtain ⟨N, p, hp, hΦ⟩ := hf
  refine ⟨N + n, p, ?_, ?_⟩
  · rwa [show e + (n : ℤ) + N = e + ((N + n : ℕ) : ℤ) by push_cast; ring] at hp
  · rw [hΦ, ← Module.End.mul_apply, ← pow_add]

theorem sat_single_of_apply_eq_zero {k : ℕ} (hq : (G k).IsQuasicoherent) {n : ℕ}
    {g : ∀ j : Fin (r + 1), (G k).obj (pullbackChart ι j)} (hg : FramesCompatible ι (G k) n g) (h0 : g l = 0) :
    Sat hθ 𝔤 l (n : ℤ) (FamilyFrames.single ι G (n : ℤ) k g) := by

  have hj : ∀ j, ∃ e : ℕ, frameUnit ι j l ^ e ⨳ g j = 0 := fun j => by
    have e := basicOpen_frameUnit ι j l
    refine ((hq ⟨pullbackChart ι j, isAffineOpen_pullbackChart ι j⟩ (frameUnit ι j l)).2 (g j) ?_)
    have h1 : (G k).res (P.basicOpen_le _) (g j) = (G k).res e.le ((G k).res (pullbackOverlap_le_left ι j l) (g j)) := by
      rw [(G k).res_res]
    rw [h1, hg j l, h0, map_zero, smul_zero, map_zero]
  choose e0 he0 using hj
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ j, e0 j ≤ N := ⟨Finset.univ.sup e0, fun j => Finset.le_sup (f := e0) (Finset.mem_univ j)⟩
  refine ⟨N, 0, Submodule.zero_mem _, ?_⟩
  have hz : (fun j => frameUnit ι j l ^ N ⨳ g j) = fun _ => 0 := funext fun j => by
    rw [← Nat.sub_add_cancel (hN j), pow_add, mul_smul, he0 j, smul_zero]
  rw [map_zero, xMul_pow_single, hz, single_zero']
  rfl

theorem sat_single_congr {k : ℕ} (hq : (G k).IsQuasicoherent) {n : ℕ}
    {g g' : ∀ j : Fin (r + 1), (G k).obj (pullbackChart ι j)} (hg : FramesCompatible ι (G k) n g) (hg' : FramesCompatible ι (G k) n g')
    (hl : g l = g' l) (h : Sat hθ 𝔤 l (n : ℤ) (FamilyFrames.single ι G (n : ℤ) k g')) :
    Sat hθ 𝔤 l (n : ℤ) (FamilyFrames.single ι G (n : ℤ) k g) := by
  have e1 : FamilyFrames.single ι G (n : ℤ) k g
      = FamilyFrames.single ι G (n : ℤ) k g' + FamilyFrames.single ι G (n : ℤ) k (fun j => g j - g' j) := by
    rw [← single_add']; exact single_congr rfl (funext fun j => by abel)
  rw [e1]
  exact h.add (sat_single_of_apply_eq_zero hq (framesCompatible_sub hg hg') (by show g l - g' l = 0; rw [hl, sub_self]))

end Presentation

section Generation

variable {A : Type u} [CommRing A] {r : ℕ} {P : Scheme.{u}}
  {ι : P ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A)} [IsAffineHom ι]
  {q : P ⟶ Spec (CommRingCat.of A)} {G : ℕ → OModulePresheaf q}
  {ny : ℕ} {θ : Fin ny → ∀ k : ℕ, AffHom (G k) (G (k + 1))} {hθ : YComm G θ} {𝔤 : Gens ι G} {l : Fin (r + 1)}

local notation "Rx" => MvPolynomial (Fin (r + 1)) (MvPolynomial (Fin ny) A)

variable (hθ 𝔤 l) in

def GoodAt (k : ℕ) (z : (G k).obj (pullbackChart ι l)) : Prop :=
  ∃ (n : ℕ) (g : ∀ j : Fin (r + 1), (G k).obj (pullbackChart ι j)),
    FramesCompatible ι (G k) n g ∧ Sat hθ 𝔤 l (n : ℤ) (FamilyFrames.single ι G (n : ℤ) k g) ∧ g l = z

variable {k : ℕ}

theorem goodAt_zero : GoodAt hθ 𝔤 l k 0 :=
  ⟨0, fun _ => 0, FramesCompatible.zero _ _, by rw [single_zero']; exact sat_zero _, rfl⟩

theorem framesCompatible_pow_smul {F : OModulePresheaf q} {n : ℕ} {g : ∀ j : Fin (r + 1), F.obj (pullbackChart ι j)}
    (hg : FramesCompatible ι F n g) (e : ℕ) : FramesCompatible ι F (n + e) (fun j => frameUnit ι j l ^ e ⨳ g j) := by
  have h := framesCompatible_unitProd_smul hg (Pi.single l e)
  rw [Finset.sum_eq_single l (fun m _ hm => by rw [Pi.single_eq_of_ne hm]) (fun h => absurd (Finset.mem_univ l) h),
    Pi.single_eq_same] at h
  simpa only [uprod_single] using h

theorem GoodAt.bump {z : (G k).obj (pullbackChart ι l)} {n : ℕ} {g : ∀ j : Fin (r + 1), (G k).obj (pullbackChart ι j)}
    (hg : FramesCompatible ι (G k) n g) (hs : Sat hθ 𝔤 l (n : ℤ) (FamilyFrames.single ι G (n : ℤ) k g)) (hz : g l = z) (e : ℕ) :
    FramesCompatible ι (G k) (n + e) (fun j => frameUnit ι j l ^ e ⨳ g j) ∧
      Sat hθ 𝔤 l ((n + e : ℕ) : ℤ) (FamilyFrames.single ι G ((n + e : ℕ) : ℤ) k (fun j => frameUnit ι j l ^ e ⨳ g j)) ∧
      frameUnit ι l l ^ e ⨳ g l = z := by
  refine ⟨framesCompatible_pow_smul hg e, ?_, by rw [frameUnit_self, one_pow, one_smul, hz]⟩
  have h := hs.xMul_pow l e
  rwa [xMul_pow_single, ← Nat.cast_add] at h

theorem GoodAt.add {z z' : (G k).obj (pullbackChart ι l)} (h : GoodAt hθ 𝔤 l k z) (h' : GoodAt hθ 𝔤 l k z') :
    GoodAt hθ 𝔤 l k (z + z') := by
  obtain ⟨n, g, hg, hs, hz⟩ := h
  obtain ⟨n', g', hg', hs', hz'⟩ := h'
  obtain ⟨hg1, hs1, hz1⟩ := GoodAt.bump hg hs hz n'
  obtain ⟨hg2, hs2, hz2⟩ := GoodAt.bump hg' hs' hz' n
  rw [add_comm n' n] at hg2 hs2
  refine ⟨n + n', fun j => frameUnit ι j l ^ n' ⨳ g j + frameUnit ι j l ^ n ⨳ g' j, hg1.add hg2, ?_, by
    show frameUnit ι l l ^ n' ⨳ g l + frameUnit ι l l ^ n ⨳ g' l = z + z'; rw [hz1, hz2]⟩
  rw [single_add']
  exact hs1.add hs2

theorem GoodAt.sum {ι' : Type} (S : Finset ι') {z : ι' → (G k).obj (pullbackChart ι l)} (h : ∀ i ∈ S, GoodAt hθ 𝔤 l k (z i)) :
    GoodAt hθ 𝔤 l k (∑ i ∈ S, z i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact goodAt_zero
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i S)).add (ih fun i' hi' => h i' (Finset.mem_insert_of_mem hi'))

theorem GoodAt.smul_const_uprod {z : (G k).obj (pullbackChart ι l)} (h : GoodAt hθ 𝔤 l k z) (a : A) (cc : Fin (r + 1) → ℕ) :
    GoodAt hθ 𝔤 l k
      (((Scheme.TwoAffineOpenCover.algebraOfHom q (pullbackChart ι l)).algebraMap a * uprod ι l cc) ⨳ z) := by
  obtain ⟨n, g, hg, hs, hz⟩ := h
  refine ⟨n + ∑ m, cc m, fun j => a ⨳ (uprod ι j cc ⨳ g j), (framesCompatible_unitProd_smul hg cc).smul a, ?_, ?_⟩
  · have h1 := (hs.monMul cc).smul (MvPolynomial.C a)
    rw [monMul_single, single_C_smul, ← Nat.cast_sum, ← Nat.cast_add] at h1
    exact h1
  · letI := Scheme.TwoAffineOpenCover.algebraOfHom q (pullbackChart ι l)
    haveI : IsScalarTower A Γ(P, pullbackChart ι l) ((G k).obj (pullbackChart ι l)) := (G k).isScalarTower _
    show a ⨳ (uprod ι l cc ⨳ g l) = _
    rw [hz, ← smul_assoc, Algebra.smul_def]

theorem GoodAt.smul_fun [IsClosedImmersion ι] (hιq : ι ≫ ProjSpace.π A r = q) {z : (G k).obj (pullbackChart ι l)}
    (h : GoodAt hθ 𝔤 l k z) (gf : Γ(P, pullbackChart ι l)) : GoodAt hθ 𝔤 l k (gf ⨳ z) := by
  subst hιq
  obtain ⟨S, a, hgf⟩ := exists_eq_sum ι l gf
  rw [hgf, Finset.sum_smul]
  refine GoodAt.sum S fun cf _ => ?_
  rw [← algebraMap_eq_app_awayToSection ι l (a cf)]
  exact h.smul_const_uprod (a cf) cf

theorem GoodAt.app {w : (G k).obj (pullbackChart ι l)} (h : GoodAt hθ 𝔤 l k w) (m : Fin ny) :
    GoodAt hθ 𝔤 l (k + 1) ((θ m k).app (framesChart ι l) w) := by
  obtain ⟨n, g, hg, hs, hz⟩ := h
  refine ⟨n, fun j => (θ m k).app (framesChart ι j) (g j), framesCompatible_app hg (θ m k), ?_, by
    show (θ m k).app (framesChart ι l) (g l) = _; rw [hz]⟩
  have h1 := hs.yEnd m
  rwa [yEnd_single] at h1

theorem goodAt_gen (a : Fin 𝔤.m) : GoodAt hθ 𝔤 l 0 (𝔤.sg a l) := by
  refine ⟨𝔤.d₁, 𝔤.sg a, 𝔤.compat a, ⟨0, Pi.single (M := fun _ : Fin 𝔤.m => Rx) a 1, ?_, ?_⟩, rfl⟩
  · rw [mem_F_grade_iff]
    intro a'
    rw [show (𝔤.d₁ : ℤ) + ((0 : ℕ) : ℤ) + -(𝔤.d₁ : ℤ) = 0 by push_cast; ring,
      GradedModule.freeGrade_of_nonneg _ _ le_rfl, Int.toNat_zero]
    by_cases ha : a' = a
    · subst ha
      rw [Pi.single_eq_same]
      exact (MvPolynomial.mem_homogeneousSubmodule 0 (1 : Rx)).mpr (MvPolynomial.isHomogeneous_one _ _)
    · rw [Pi.single_eq_of_ne ha]
      exact Submodule.zero_mem _
  · rw [pow_zero, Module.End.one_apply, Φlin_apply, Finset.sum_eq_single a (fun a' _ ha' => by
      rw [Pi.single_eq_of_ne ha', map_zero, LinearMap.zero_apply]) (fun h => absurd (Finset.mem_univ a) h),
      Pi.single_eq_same, map_one, Module.End.one_apply]
    rfl

theorem goodAt_all [IsClosedImmersion ι] (hιq : ι ≫ ProjSpace.π A r = q)
    (hgen : ∀ (k : ℕ) (U : P.affineOpens), (⨆ m : Fin ny, LinearMap.range ((θ m k).app U)) = ⊤) :
    ∀ (k : ℕ) (z : (G k).obj (pullbackChart ι l)), GoodAt hθ 𝔤 l k z := by
  intro k
  induction k with
  | zero =>
    intro z
    have hz : z ∈ Submodule.span Γ(P, pullbackChart ι l) (Set.range fun a => 𝔤.sg a l) := by
      rw [𝔤.span_eq_top l]; exact Submodule.mem_top
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      exact goodAt_gen a
    | zero => exact goodAt_zero
    | add x y _ _ hx hy => exact hx.add hy
    | smul gf x _ hx => exact hx.smul_fun hιq gf
  | succ k ih =>
    intro z
    have hz : z ∈ ⨆ m : Fin ny, LinearMap.range ((θ m k).app (framesChart ι l)) := by
      rw [hgen k (framesChart ι l)]; exact Submodule.mem_top
    induction hz using Submodule.iSup_induction' with
    | mem m x hx =>
      obtain ⟨w, rfl⟩ := hx
      exact (ih w).app m
    | zero => exact goodAt_zero
    | add x y _ _ hx hy => exact hx.add hy

theorem sat_single [IsClosedImmersion ι] (hιq : ι ≫ ProjSpace.π A r = q)
    (hgen : ∀ (k : ℕ) (U : P.affineOpens), (⨆ m : Fin ny, LinearMap.range ((θ m k).app U)) = ⊤)
    (hq : (G k).IsQuasicoherent) {n : ℕ} {g : ∀ j : Fin (r + 1), (G k).obj (pullbackChart ι j)}
    (hg : FramesCompatible ι (G k) n g) : Sat hθ 𝔤 l (n : ℤ) (FamilyFrames.single ι G (n : ℤ) k g) := by
  obtain ⟨n', g', hg', hs', hz'⟩ := goodAt_all hιq hgen k (g l)

  obtain ⟨hg1, hs1, hz1⟩ := GoodAt.bump hg' hs' hz' n
  rw [add_comm n' n] at hg1 hs1
  have hg2 := framesCompatible_pow_smul (l := l) hg n'
  have hs2 : Sat hθ 𝔤 l ((n + n' : ℕ) : ℤ) (FamilyFrames.single ι G ((n + n' : ℕ) : ℤ) k fun j => frameUnit ι j l ^ n' ⨳ g j) :=
    sat_single_congr hq hg2 hg1 (by rw [hz1, frameUnit_self, one_pow, one_smul]) hs1
  rw [Nat.cast_add, ← xMul_pow_single] at hs2
  exact Sat.of_xMul_pow n' hs2

theorem eq_sum_single {e : ℤ} {f : (Mf ι hθ).M} (hf : f ∈ (Mf ι hθ).grade e) :
    f = ∑ k ∈ hf.2.2.2.toFinset, FamilyFrames.single ι G e k (f e k) := by
  refine FamilyFrames.ext fun e' k' j => ?_
  rw [sum_apply']
  by_cases he : e' = e
  · subst he
    rw [Finset.sum_eq_single k' (fun k _ hk => by rw [FamilyFrames.single_apply_of_ne_level _ _ (Ne.symm hk), Pi.zero_apply])
      (fun hk => by
        have h0 : f e' k' = 0 := by
          by_contra h
          exact hk (hf.2.2.2.mem_toFinset.mpr h)
        rw [FamilyFrames.single_apply_self, h0]; rfl)]
    rw [FamilyFrames.single_apply_self]
  · rw [show f e' k' j = 0 from congrFun (congrFun (hf.1 e' he) k') j]
    exact (Finset.sum_eq_zero fun k _ => by rw [FamilyFrames.single_apply_of_ne_degree he, Pi.zero_apply, Pi.zero_apply]).symm

theorem sat_of_mem_grade [IsClosedImmersion ι] (hιq : ι ≫ ProjSpace.π A r = q)
    (hgen : ∀ (k : ℕ) (U : P.affineOpens), (⨆ m : Fin ny, LinearMap.range ((θ m k).app U)) = ⊤)
    (hq : ∀ k, (G k).IsQuasicoherent) {e : ℤ} {f : (Mf ι hθ).M} (hf : f ∈ (Mf ι hθ).grade e) : Sat hθ 𝔤 l e f := by
  by_cases he : e < 0
  · have h0 : f = 0 := FamilyFrames.ext fun e' k' j => by
      by_cases hee : e' = e
      · subst hee; exact congrFun (congrFun (hf.2.1 he) k') j
      · exact congrFun (congrFun (hf.1 e' hee) k') j
    rw [h0]; exact sat_zero e
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, e = n := ⟨e.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
    rw [eq_sum_single hf]
    refine Sat.sum _ fun k _ => sat_single hιq hgen (hq k) ?_
    have h := hf.2.2.1 (by omega) k
    rwa [Int.toNat_natCast] at h

end Generation

section Main

variable {A : Type u} [CommRing A] {r : ℕ} {P : Scheme.{u}}
  (ι : P ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A)) [IsClosedImmersion ι]
  {q : P ⟶ Spec (CommRingCat.of A)} (hιq : ι ≫ ProjSpace.π A r = q)
  (G : ℕ → OModulePresheaf q) (hc : ∀ k, (G k).IsCoherent) (hq : ∀ k, (G k).IsQuasicoherent)
  {ny : ℕ} (θ : Fin ny → ∀ k : ℕ, AffHom (G k) (G (k + 1))) (hθ : YComm G θ)
  (hgen : ∀ (k : ℕ) (U : P.affineOpens), (⨆ m : Fin ny, LinearMap.range ((θ m k).app U)) = ⊤)

include hιq hc hq hgen in
theorem main :
    ∃ (D : GradedModule (MvPolynomial (Fin ny) A) r) (_ : GradedModule.IsFinitelyGeneratedGradedModule D)
      (h : GradedModule.Hom D (familyFramesGradedModule ι G θ hθ)),
      Function.Injective h.toLinearMap ∧
      ∀ (e : ℤ) (f : (familyFramesGradedModule ι G θ hθ).M),
        f ∈ (familyFramesGradedModule ι G θ hθ).grade e → ∀ l : Fin (r + 1),
          ∃ (N : ℕ) (f' : D.M), f' ∈ D.grade (e + N) ∧
            h.toLinearMap f' = ((familyFramesGradedModule ι G θ hθ).xMul l ^ N) f := by

  obtain ⟨d₀, hd₀⟩ := exists_forall_exists_res_eq_frameUnit_pow_smul_res_and_span_eq_top ι (G 0) (hc 0) (hq 0)
  obtain ⟨m, sg, hcompat, hspan⟩ := hd₀ d₀ le_rfl
  let 𝔤 : Gens ι G := ⟨d₀, m, sg, fun a i j => hcompat a i j, hspan⟩
  refine ⟨D hθ 𝔤, ⟨pres hθ 𝔤⟩, hHom hθ 𝔤, hHom_injective 𝔤, fun e f hf l => ?_⟩
  obtain ⟨N, p, hp, hΦ⟩ := sat_of_mem_grade (hθ := hθ) (𝔤 := 𝔤) (l := l) hιq hgen hq hf
  exact ⟨N, (K hθ 𝔤).mkQ p, ⟨p, hp, rfl⟩, by rw [hHom_mkQ, hΦ]⟩

end Main

end FamilyFiniteGeneration

end

theorem solution
    {A : Type u} [CommRing A] {r : ℕ} {P : Scheme.{u}}
    (ι : P ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A)) [IsClosedImmersion ι]
    {q : P ⟶ Spec (CommRingCat.of A)} (hιq : ι ≫ ProjSpace.π A r = q)
    (G : ℕ → OModulePresheaf q) (hc : ∀ k, (G k).IsCoherent) (hq : ∀ k, (G k).IsQuasicoherent)
    {s : ℕ} (θ : Fin s → ∀ k : ℕ, OModulePresheaf.AffHom (G k) (G (k + 1))) (hθ : OModulePresheaf.YComm G θ)
    (hgen : ∀ (k : ℕ) (U : P.affineOpens), (⨆ m : Fin s, LinearMap.range ((θ m k).app U)) = ⊤) :
    ∃ (D : ProjSpaceCech.GradedModule (MvPolynomial (Fin s) A) r) (_ : ProjSpaceCech.GradedModule.IsFinitelyGeneratedGradedModule D)
      (h : ProjSpaceCech.GradedModule.Hom D (OModulePresheaf.familyFramesGradedModule ι G θ hθ)),
      Function.Injective h.toLinearMap ∧
      ∀ (e : ℤ) (f : (OModulePresheaf.familyFramesGradedModule ι G θ hθ).M),
        f ∈ (OModulePresheaf.familyFramesGradedModule ι G θ hθ).grade e → ∀ l : Fin (r + 1),
          ∃ (N : ℕ) (f' : D.M), f' ∈ D.grade (e + N) ∧
            h.toLinearMap f' = ((OModulePresheaf.familyFramesGradedModule ι G θ hθ).xMul l ^ N) f :=
  FamilyFiniteGeneration.main ι hιq G hc hq θ hθ hgen
end S_AlgebraicGeometry_OModulePresheaf_exists_isFG_hom_injective_saturated_familyFramesGradedModule
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.OModulePresheaf.exists_isFG_hom_injective_saturated_familyFramesGradedModule
    {A : Type u} [CommRing A] {r : ℕ} {P : Scheme.{u}}
    (ι : P ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A)) [IsClosedImmersion ι]
    {q : P ⟶ Spec (CommRingCat.of A)} (hιq : ι ≫ ProjSpace.π A r = q)
    (G : ℕ → OModulePresheaf q) (hc : ∀ k, (G k).IsCoherent) (hq : ∀ k, (G k).IsQuasicoherent)
    {s : ℕ} (θ : Fin s → ∀ k : ℕ, OModulePresheaf.AffHom (G k) (G (k + 1))) (hθ : OModulePresheaf.YComm G θ)
    (hgen : ∀ (k : ℕ) (U : P.affineOpens), (⨆ m : Fin s, LinearMap.range ((θ m k).app U)) = ⊤) :
    ∃ (D : ProjSpaceCech.GradedModule (MvPolynomial (Fin s) A) r) (_ : ProjSpaceCech.GradedModule.IsFinitelyGeneratedGradedModule D)
      (h : ProjSpaceCech.GradedModule.Hom D (OModulePresheaf.familyFramesGradedModule ι G θ hθ)),
      Function.Injective h.toLinearMap ∧
      ∀ (e : ℤ) (f : (OModulePresheaf.familyFramesGradedModule ι G θ hθ).M),
        f ∈ (OModulePresheaf.familyFramesGradedModule ι G θ hθ).grade e → ∀ l : Fin (r + 1),
          ∃ (N : ℕ) (f' : D.M), f' ∈ D.grade (e + N) ∧
            h.toLinearMap f' = ((OModulePresheaf.familyFramesGradedModule ι G θ hθ).xMul l ^ N) f := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_isFG_hom_injective_saturated_familyFramesGradedModule.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_forall_subsingleton_HSucc_tensor_twist_of_forall_ker_eq_pow_smul_top

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace UniformGradedVanishing

theorem exists_fin_span_eq {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A) :
    ∃ (s : ℕ) (g : Fin s → A), Ideal.span (Set.range g) = I :=
  Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian I)

end UniformGradedVanishing

open _root_.AlgebraicGeometry.OModulePresheaf in
theorem solution
    {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A)
    {r : ℕ} {P : Scheme.{u}} (ι : P ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A))
    [IsClosedImmersion ι] {q : P ⟶ Spec (CommRingCat.of A)} (hιq : ι ≫ ProjSpace.π A r = q)
    (F : ℕ → OModulePresheaf q) (hc : ∀ k, (F k).IsCoherent) (hq : ∀ k, (F k).IsQuasicoherent)
    (φ : ∀ k, OModulePresheaf.AffHom (F (k + 1)) (F k))
    (hφs : ∀ (k : ℕ) (U : P.affineOpens), Function.Surjective ((φ k).app U))
    (hφk : ∀ (k : ℕ) (U : P.affineOpens),
      LinearMap.ker ((φ k).app U) = I ^ (k + 1) • (⊤ : Submodule A ((F (k + 1)).obj U.1)))
    (K : ℕ → OModulePresheaf q) (hKc : ∀ k, (K k).IsCoherent) (hKq : ∀ k, (K k).IsQuasicoherent)
    (j : ∀ k, OModulePresheaf.AffHom (K k) (F (k + 1)))
    (hji : ∀ (k : ℕ) (U : P.affineOpens), Function.Injective ((j k).app U))
    (hjr : ∀ (k : ℕ) (U : P.affineOpens), LinearMap.range ((j k).app U) = LinearMap.ker ((φ k).app U)) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ (k i : ℕ),
      Subsingleton (((K k).tensor (ProjSpace.twist q ι d)).HSucc (ProjSpace.stdCoverPullback ι) i) := by

  obtain ⟨s, g, hg⟩ := UniformGradedVanishing.exists_fin_span_eq I
  obtain ⟨θ, -, hcomm, hgen⟩ :=
    AlgebraicGeometry.OModulePresheaf.exists_affHom_apply_eq_smul_comm_iSup_range_eq_top_of_forall_ker_eq_pow_smul_top
      I g hg F φ hφs hφk K j hji hjr

  obtain ⟨D, hD, h, hinj, hsat⟩ :=
    AlgebraicGeometry.OModulePresheaf.exists_isFG_hom_injective_saturated_familyFramesGradedModule
      ι hιq K hKc hKq θ hcomm hgen

  obtain ⟨d₀, hd₀⟩ :=
    ProjSpaceCech.GradedModule.exists_forall_subsingleton_H_shift_of_isFG_of_hom_injective_saturated
      (familyFramesGradedModule ι K θ hcomm) D hD h hinj hsat
  refine ⟨d₀.toNat, fun d hd k i => ?_⟩

  have hv : Subsingleton (ProjSpaceCech.GradedModule.H
      (ProjSpaceCech.GradedModule.shift (familyFramesGradedModule ι K θ hcomm) (d : ℤ)) (i + 1)) :=
    hd₀ (d : ℤ) (by omega) (i + 1) (Nat.succ_le_succ (Nat.zero_le i))
  exact AlgebraicGeometry.OModulePresheaf.subsingleton_HSucc_tensor_twist_of_subsingleton_H_shift_familyFramesGradedModule
    ι K hKq θ hcomm d k i hv
end S_AlgebraicGeometry_OModulePresheaf_exists_forall_subsingleton_HSucc_tensor_twist_of_forall_ker_eq_pow_smul_top
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.OModulePresheaf.familyFramesGradedModule.moduleBase AlgebraicGeometry.OModulePresheaf.FamilyFrames.module AlgebraicGeometry.OModulePresheaf.FamilyFrames.addCommGroup

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.OModulePresheaf.exists_forall_subsingleton_HSucc_tensor_twist_of_forall_ker_eq_pow_smul_top
    {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A)
    {r : ℕ} {P : Scheme.{u}} (ι : P ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A))
    [IsClosedImmersion ι] {q : P ⟶ Spec (CommRingCat.of A)} (hιq : ι ≫ ProjSpace.π A r = q)
    (F : ℕ → OModulePresheaf q) (hc : ∀ k, (F k).IsCoherent) (hq : ∀ k, (F k).IsQuasicoherent)
    (φ : ∀ k, OModulePresheaf.AffHom (F (k + 1)) (F k))
    (hφs : ∀ (k : ℕ) (U : P.affineOpens), Function.Surjective ((φ k).app U))
    (hφk : ∀ (k : ℕ) (U : P.affineOpens),
      LinearMap.ker ((φ k).app U) = I ^ (k + 1) • (⊤ : Submodule A ((F (k + 1)).obj U.1)))
    (K : ℕ → OModulePresheaf q) (hKc : ∀ k, (K k).IsCoherent) (hKq : ∀ k, (K k).IsQuasicoherent)
    (j : ∀ k, OModulePresheaf.AffHom (K k) (F (k + 1)))
    (hji : ∀ (k : ℕ) (U : P.affineOpens), Function.Injective ((j k).app U))
    (hjr : ∀ (k : ℕ) (U : P.affineOpens), LinearMap.range ((j k).app U) = LinearMap.ker ((φ k).app U)) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ (k i : ℕ),
      Subsingleton (((K k).tensor (ProjSpace.twist q ι d)).HSucc (ProjSpace.stdCoverPullback ι) i) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_forall_subsingleton_HSucc_tensor_twist_of_forall_ker_eq_pow_smul_top.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_forall_surjective_H0Map_tensorMap_twist_of_forall_ker_eq_pow_smul_top
attribute [-instance] AlgebraicGeometry.OModulePresheaf.familyFramesGradedModule.moduleBase AlgebraicGeometry.OModulePresheaf.FamilyFrames.module AlgebraicGeometry.OModulePresheaf.FamilyFrames.addCommGroup

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TensorProduct

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace UniformSectionLifting

variable {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A)
  {r : ℕ} {P : Scheme.{u}} (ι : P ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A))
  [IsClosedImmersion ι] {q : P ⟶ Spec (CommRingCat.of A)} (hιq : ι ≫ ProjSpace.π A r = q) [IsSeparated q]
  (F : ℕ → OModulePresheaf q) (hc : ∀ k, (F k).IsCoherent) (hq : ∀ k, (F k).IsQuasicoherent)
  (φ : ∀ k, OModulePresheaf.AffHom (F (k + 1)) (F k))
  (hφs : ∀ (k : ℕ) (U : P.affineOpens), Function.Surjective ((φ k).app U))
  (hφk : ∀ (k : ℕ) (U : P.affineOpens),
    LinearMap.ker ((φ k).app U) = I ^ (k + 1) • (⊤ : Submodule A ((F (k + 1)).obj U.1)))

omit [IsNoetherianRing A] [IsSeparated q] in
include hιq in
theorem locallyOfFiniteType : LocallyOfFiniteType q := by
  subst hιq; infer_instance

omit [IsNoetherianRing A] [IsSeparated q] in

theorem affHom_tensor_ext {F₁ G F₂ : OModulePresheaf q} (α β : OModulePresheaf.AffHom (F₁.tensor G) F₂)
    (h : ∀ (U : P.affineOpens) (x : F₁.obj U.1) (y : G.obj U.1),
      α.app U (show (F₁.tensor G).obj U.1 from x ⊗ₜ y) = β.app U (show (F₁.tensor G).obj U.1 from x ⊗ₜ y)) :
    α = β := by
  refine OModulePresheaf.AffHom.ext_app fun U => LinearMap.ext fun t => ?_
  have key : α.appSections U = β.appSections U := TensorProduct.ext' fun x y => h U x y
  exact LinearMap.congr_fun key t

include hιq hc hq hφs hφk in
theorem main :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ k : ℕ,
      Function.Surjective
        ((OModulePresheaf.AffHom.tensorMap (φ k) (OModulePresheaf.AffHom.id (ProjSpace.twist q ι d))).H0Map
          (ProjSpace.stdCoverPullback ι)) := by
  haveI : LocallyOfFiniteType q := locallyOfFiniteType ι hιq
  haveI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian q

  choose K j hKc hKq hji hjr using
    fun k => AlgebraicGeometry.OModulePresheaf.AffHom.exists_isQuasicoherent_injective_range_eq_ker
      (hq (k + 1)) (hq k) (φ k)
  have hKc' : ∀ k, (K k).IsCoherent := fun k => hKc k inferInstance (hc (k + 1))

  obtain ⟨d₀, hd₀⟩ :=
    AlgebraicGeometry.OModulePresheaf.exists_forall_subsingleton_HSucc_tensor_twist_of_forall_ker_eq_pow_smul_top
      I ι hιq F hc hq φ hφs hφk K hKc' hKq j hji hjr
  refine ⟨d₀, fun d hd k => ?_⟩

  let S : OModulePresheaf.AffSES (K k) (F (k + 1)) (F k) :=
    { inc := j k, proj := φ k, injective := hji k, surjective := hφs k, exact := hjr k }

  set T : OModulePresheaf q := ProjSpace.twist q ι d
  have hflat : ∀ U : P.affineOpens, Module.Flat Γ(P, U.1) (T.obj U.1) :=
    (AlgebraicGeometry.ProjSpace.isCoherent_twist_and_flat q ι d).2
  obtain ⟨S', hS'⟩ := AlgebraicGeometry.OModulePresheaf.exists_affSES_tensor_of_flat S T hflat

  have hproj : S'.proj = OModulePresheaf.AffHom.tensorMap (φ k) (OModulePresheaf.AffHom.id T) := by
    refine affHom_tensor_ext _ _ fun U x y => ?_
    rw [(hS' U).2 x y, OModulePresheaf.AffHom.tensorMap_app_tmul]
    rfl

  obtain ⟨δ₀, δ, hδ₀, -, -, -⟩ :=
    AlgebraicGeometry.OModulePresheaf.AffSES.exists_connectingHom S' (ProjSpace.stdCoverPullback ι)
  haveI : Subsingleton (((K k).tensor T).HSucc (ProjSpace.stdCoverPullback ι) 0) := hd₀ d hd k 0
  have hker : LinearMap.ker δ₀ = ⊤ := by
    rw [eq_top_iff]
    intro x _
    exact LinearMap.mem_ker.mpr (Subsingleton.elim _ _)
  have hrange : LinearMap.range (S'.proj.H0Map (ProjSpace.stdCoverPullback ι)) = ⊤ :=
    top_le_iff.mp (hker ▸ hδ₀)
  rw [hproj] at hrange
  exact LinearMap.range_eq_top.mp hrange

end UniformSectionLifting

theorem solution
    {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A)
    {r : ℕ} {P : Scheme.{u}} (ι : P ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A))
    [IsClosedImmersion ι] {q : P ⟶ Spec (CommRingCat.of A)} (hιq : ι ≫ ProjSpace.π A r = q) [IsSeparated q]
    (F : ℕ → OModulePresheaf q) (hc : ∀ k, (F k).IsCoherent) (hq : ∀ k, (F k).IsQuasicoherent)
    (φ : ∀ k, OModulePresheaf.AffHom (F (k + 1)) (F k))
    (hφs : ∀ (k : ℕ) (U : P.affineOpens), Function.Surjective ((φ k).app U))
    (hφk : ∀ (k : ℕ) (U : P.affineOpens),
      LinearMap.ker ((φ k).app U) = I ^ (k + 1) • (⊤ : Submodule A ((F (k + 1)).obj U.1))) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ k : ℕ,
      Function.Surjective
        ((OModulePresheaf.AffHom.tensorMap (φ k) (OModulePresheaf.AffHom.id (ProjSpace.twist q ι d))).H0Map
          (ProjSpace.stdCoverPullback ι)) :=
  UniformSectionLifting.main I ι hιq F hc hq φ hφs hφk
end S_AlgebraicGeometry_OModulePresheaf_exists_forall_surjective_H0Map_tensorMap_twist_of_forall_ker_eq_pow_smul_top
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.OModulePresheaf.familyFramesGradedModule.moduleBase AlgebraicGeometry.OModulePresheaf.FamilyFrames.module AlgebraicGeometry.OModulePresheaf.FamilyFrames.addCommGroup

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.OModulePresheaf.exists_forall_surjective_H0Map_tensorMap_twist_of_forall_ker_eq_pow_smul_top
    {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A)
    {r : ℕ} {P : Scheme.{u}} (ι : P ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A))
    [IsClosedImmersion ι] {q : P ⟶ Spec (CommRingCat.of A)} (hιq : ι ≫ ProjSpace.π A r = q) [IsSeparated q]
    (F : ℕ → OModulePresheaf q) (hc : ∀ k, (F k).IsCoherent) (hq : ∀ k, (F k).IsQuasicoherent)
    (φ : ∀ k, OModulePresheaf.AffHom (F (k + 1)) (F k))
    (hφs : ∀ (k : ℕ) (U : P.affineOpens), Function.Surjective ((φ k).app U))
    (hφk : ∀ (k : ℕ) (U : P.affineOpens),
      LinearMap.ker ((φ k).app U) = I ^ (k + 1) • (⊤ : Submodule A ((F (k + 1)).obj U.1))) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ k : ℕ,
      Function.Surjective
        ((OModulePresheaf.AffHom.tensorMap (φ k) (OModulePresheaf.AffHom.id (ProjSpace.twist q ι d))).H0Map
          (ProjSpace.stdCoverPullback ι)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_forall_surjective_H0Map_tensorMap_twist_of_forall_ker_eq_pow_smul_top.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_isCoherent_forall_surjective_of_forall_ker_eq_pow_smul_top_of_isClosedImmersion
attribute [-instance] AlgebraicGeometry.OModulePresheaf.familyFramesGradedModule.moduleBase AlgebraicGeometry.OModulePresheaf.FamilyFrames.module AlgebraicGeometry.OModulePresheaf.FamilyFrames.addCommGroup AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.moduleSectionsHomSub AlgebraicGeometry.OModulePresheaf.smulSections
attribute [-simp] AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.internalHom.ofAffHom_apply AlgebraicGeometry.OModulePresheaf.internalHom.toAffHom_app

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace UniformGeneration

variable {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A)
  {r : ℕ} {P : Scheme.{u}} (ι : P ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A))
  [IsClosedImmersion ι] {q : P ⟶ Spec (CommRingCat.of A)} (hιq : ι ≫ ProjSpace.π A r = q)
  (F : ℕ → OModulePresheaf q) (hc : ∀ k, (F k).IsCoherent) (hq : ∀ k, (F k).IsQuasicoherent)
  (φ : ∀ k, OModulePresheaf.AffHom (F (k + 1)) (F k))
  (hφs : ∀ (k : ℕ) (U : P.affineOpens), Function.Surjective ((φ k).app U))
  (hφk : ∀ (k : ℕ) (U : P.affineOpens),
    LinearMap.ker ((φ k).app U) = I ^ (k + 1) • (⊤ : Submodule A ((F (k + 1)).obj U.1)))

omit [IsNoetherianRing A] in
include hιq in
theorem isSeparated : IsSeparated q := by
  subst hιq; infer_instance

theorem exists_compatible_lifts {T : ℕ → Type u} (f : ∀ k, T (k + 1) → T k) (hf : ∀ k, Function.Surjective (f k))
    {m : ℕ} (σ₀ : Fin m → T 0) :
    ∃ σ : ∀ k, Fin m → T k, σ 0 = σ₀ ∧ ∀ k l, f k (σ (k + 1) l) = σ k l := by
  choose g hg using hf
  let σ : ∀ k, Fin m → T k := fun k => Nat.rec σ₀ (fun k t l => g k (t l)) k
  exact ⟨σ, rfl, fun k l => hg k (σ k l)⟩

include hιq hc hq hφs hφk in
theorem main :
    ∃ (E : OModulePresheaf q) (θ : ∀ k, OModulePresheaf.AffHom E (F k)),
      E.IsCoherent ∧ E.IsQuasicoherent ∧
      (∀ (k : ℕ) (U : P.affineOpens), Function.Surjective ((θ k).app U)) ∧
      (∀ (k : ℕ) (U : P.affineOpens), (φ k).app U ∘ₗ (θ (k + 1)).app U = (θ k).app U) := by
  haveI : IsSeparated q := isSeparated ι hιq

  obtain ⟨d₁, hd₁⟩ :=
    AlgebraicGeometry.OModulePresheaf.exists_forall_exists_H0_tensor_twist_span_eq_top ι hιq (F 0) (hc 0) (hq 0)

  obtain ⟨d₀, hd₀⟩ :=
    AlgebraicGeometry.OModulePresheaf.exists_forall_surjective_H0Map_tensorMap_twist_of_forall_ker_eq_pow_smul_top
      I ι hιq F hc hq φ hφs hφk
  set d : ℕ := max d₀ d₁ with hd
  obtain ⟨m, σ₀, hgen⟩ := hd₁ d (le_max_right _ _)
  have hsurj := hd₀ d (le_max_left _ _)

  obtain ⟨σ, hσ0, hσ⟩ := exists_compatible_lifts
    (T := fun k => ↥(((F k).tensor (ProjSpace.twist q ι d)).H0 (ProjSpace.stdCoverPullback ι)))
    (fun k => (OModulePresheaf.AffHom.tensorMap (φ k) (OModulePresheaf.AffHom.id (ProjSpace.twist q ι d))).H0Map
      (ProjSpace.stdCoverPullback ι)) hsurj σ₀
  subst hσ0

  exact AlgebraicGeometry.OModulePresheaf.exists_isCoherent_forall_surjective_of_forall_H0Map_tensorMap_eq_of_span_eq_top
    I ι hιq F hc hq φ hφs hφk d m σ hσ hgen

end UniformGeneration

theorem solution
    {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A)
    {r : ℕ} {P : Scheme.{u}} (ι : P ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A))
    [IsClosedImmersion ι] {q : P ⟶ Spec (CommRingCat.of A)} (hιq : ι ≫ ProjSpace.π A r = q)
    (F : ℕ → OModulePresheaf q) (hc : ∀ k, (F k).IsCoherent) (hq : ∀ k, (F k).IsQuasicoherent)
    (φ : ∀ k, OModulePresheaf.AffHom (F (k + 1)) (F k))
    (hφs : ∀ (k : ℕ) (U : P.affineOpens), Function.Surjective ((φ k).app U))
    (hφk : ∀ (k : ℕ) (U : P.affineOpens),
      LinearMap.ker ((φ k).app U) = I ^ (k + 1) • (⊤ : Submodule A ((F (k + 1)).obj U.1))) :
    ∃ (E : OModulePresheaf q) (θ : ∀ k, OModulePresheaf.AffHom E (F k)),
      E.IsCoherent ∧ E.IsQuasicoherent ∧
      (∀ (k : ℕ) (U : P.affineOpens), Function.Surjective ((θ k).app U)) ∧
      (∀ (k : ℕ) (U : P.affineOpens), (φ k).app U ∘ₗ (θ (k + 1)).app U = (θ k).app U) :=
  UniformGeneration.main I ι hιq F hc hq φ hφs hφk
end S_AlgebraicGeometry_OModulePresheaf_exists_isCoherent_forall_surjective_of_forall_ker_eq_pow_smul_top_of_isClosedImmersion
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.ProjSpace.twistObj.addCommGroup AlgebraicGeometry.ProjSpace.twistFam.module AlgebraicGeometry.ProjSpace.twistObj.module AlgebraicGeometry.ProjSpace.twistObj.moduleSections AlgebraicGeometry.ProjSpace.twistFam.addCommGroup ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicGeometry.OModulePresheaf.familyFramesGradedModule.moduleBase AlgebraicGeometry.OModulePresheaf.FamilyFrames.module AlgebraicGeometry.OModulePresheaf.FamilyFrames.addCommGroup AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.moduleSectionsHomSub AlgebraicGeometry.OModulePresheaf.smulSections
attribute [-simp] AlgebraicGeometry.ProjSpace.twistObj.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.zero_val AlgebraicGeometry.ProjSpace.twistObj.add_val AlgebraicGeometry.ProjSpace.twist_res_val AlgebraicGeometry.ProjSpace.twist_smul_val AlgebraicGeometry.ProjSpace.twistGradeToObj_val AlgebraicGeometry.ProjSpace.twistObj.smul_val AlgebraicGeometry.ProjSpace.twistGradeEquiv_apply_val AlgebraicGeometry.ProjSpace.twistObj.mk.sizeOf_spec ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.internalHom.ofAffHom_apply AlgebraicGeometry.OModulePresheaf.internalHom.toAffHom_app

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.OModulePresheaf.exists_isCoherent_forall_surjective_of_forall_ker_eq_pow_smul_top_of_isClosedImmersion
    {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A)
    {r : ℕ} {P : Scheme.{u}} (ι : P ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A))
    [IsClosedImmersion ι] {q : P ⟶ Spec (CommRingCat.of A)} (hιq : ι ≫ ProjSpace.π A r = q)
    (F : ℕ → OModulePresheaf q) (hc : ∀ k, (F k).IsCoherent) (hq : ∀ k, (F k).IsQuasicoherent)
    (φ : ∀ k, OModulePresheaf.AffHom (F (k + 1)) (F k))
    (hφs : ∀ (k : ℕ) (U : P.affineOpens), Function.Surjective ((φ k).app U))
    (hφk : ∀ (k : ℕ) (U : P.affineOpens),
      LinearMap.ker ((φ k).app U) = I ^ (k + 1) • (⊤ : Submodule A ((F (k + 1)).obj U.1))) :
    ∃ (E : OModulePresheaf q) (θ : ∀ k, OModulePresheaf.AffHom E (F k)),
      E.IsCoherent ∧ E.IsQuasicoherent ∧
      (∀ (k : ℕ) (U : P.affineOpens), Function.Surjective ((θ k).app U)) ∧
      (∀ (k : ℕ) (U : P.affineOpens), (φ k).app U ∘ₗ (θ (k + 1)).app U = (θ k).app U) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_isCoherent_forall_surjective_of_forall_ker_eq_pow_smul_top_of_isClosedImmersion.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_AffHom_exists_isQuasicoherent_surjective_ker_eq_range

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

namespace AffHomCokernel

p2m_open "AlgebraicGeometry.OModulePresheaf"

variable {A : Type u} [CommRing A] {P : Scheme.{u}} {q : P ⟶ Spec (.of A)}
variable {H G : OModulePresheaf q} (h : OModulePresheaf.AffHom H G)

noncomputable def N (U : P.Opens) : Submodule A (G.obj U) where
  carrier := {x | ∀ (W : P.affineOpens) (hW : W.1 ≤ U), G.res hW x ∈ LinearMap.range (h.app W)}
  add_mem' {x y} hx hy W hW := by
    rw [Set.mem_setOf_eq] at hx hy
    rw [map_add]; exact add_mem (hx W hW) (hy W hW)
  zero_mem' W hW := by rw [map_zero]; exact zero_mem _
  smul_mem' a x hx W hW := by
    rw [Set.mem_setOf_eq] at hx
    rw [map_smul]; exact Submodule.smul_mem _ a (hx W hW)

theorem mem_N {U : P.Opens} {x : G.obj U} :
    x ∈ N h U ↔ ∀ (W : P.affineOpens) (hW : W.1 ≤ U), G.res hW x ∈ LinearMap.range (h.app W) :=
  Iff.rfl

theorem range_smul_mem (W : P.affineOpens) (a : Γ(P, W.1)) {y : G.obj W.1}
    (hy : y ∈ LinearMap.range (h.app W)) : a • y ∈ LinearMap.range (h.app W) := by
  obtain ⟨s, rfl⟩ := hy
  exact ⟨a • s, h.app_smul W a s⟩

theorem N_smul_mem (U : P.Opens) (a : Γ(P, U)) {x : G.obj U} (hx : x ∈ N h U) : a • x ∈ N h U := by
  intro W hW
  rw [G.res_smul]
  exact range_smul_mem h W _ (hx W hW)

theorem N_res {U U' : P.Opens} (hUU' : U ≤ U') {x : G.obj U'} (hx : x ∈ N h U') :
    G.res hUU' x ∈ N h U := by
  intro W hW
  rw [G.res_res]
  exact hx W (hW.trans hUU')

theorem N_eq_range (U : P.affineOpens) : N h U.1 = LinearMap.range (h.app U) := by
  ext x
  constructor
  · intro hx
    have hx' := hx U le_rfl
    rwa [G.res_refl_apply] at hx'
  · rintro ⟨s, rfl⟩ W hW
    exact ⟨H.res hW s, h.naturality_apply hW s⟩

@[reducible] noncomputable def qModuleSections (U : P.Opens) : Module Γ(P, U) (G.obj U ⧸ N h U) :=
  letI : SMul Γ(P, U) (G.obj U ⧸ N h U) :=
    ⟨fun a => Quotient.map' (a • ·) fun x y hxy => (Submodule.quotientRel_def _).mpr <| by
      rw [← smul_sub]; exact N_smul_mem h U a ((Submodule.quotientRel_def _).mp hxy)⟩
  Function.Surjective.module Γ(P, U) ⟨⟨Submodule.Quotient.mk, rfl⟩, fun _ _ => rfl⟩
    (Submodule.Quotient.mk_surjective _) (fun _ _ => rfl)

noncomputable def Q : OModulePresheaf q where
  obj U := G.obj U ⧸ N h U
  module U := inferInstance
  moduleSections U := qModuleSections h U
  isScalarTower U := by
    letI := Scheme.TwoAffineOpenCover.algebraOfHom q U
    letI := qModuleSections h U
    exact ⟨fun r a => Quotient.ind' fun x => congrArg Submodule.Quotient.mk (smul_assoc r a x)⟩
  res {U U'} hle := Submodule.mapQ _ _ (G.res hle) fun x hx => N_res h hle hx
  res_smul {U U'} hle a z := z.inductionOn' fun x => congrArg Submodule.Quotient.mk (G.res_smul hle a x)
  res_refl U := LinearMap.ext fun z => z.inductionOn' fun x =>
    congrArg Submodule.Quotient.mk (LinearMap.congr_fun (G.res_refl U) x)
  res_comp {U U' U''} hle hle' := LinearMap.ext fun z => z.inductionOn' fun x =>
    congrArg Submodule.Quotient.mk (LinearMap.congr_fun (G.res_comp hle hle') x)

theorem Q_obj (U : P.Opens) : (Q h).obj U = (G.obj U ⧸ N h U) := rfl

theorem Q_res_mk {U U' : P.Opens} (hle : U ≤ U') (x : G.obj U') :
    (Q h).res hle (Submodule.Quotient.mk x) = Submodule.Quotient.mk (G.res hle x) := rfl

theorem Q_smul_mk (U : P.Opens) (a : Γ(P, U)) (x : G.obj U) :
    (a • (show (Q h).obj U from Submodule.Quotient.mk x))
      = (show (Q h).obj U from Submodule.Quotient.mk (a • x)) := rfl

noncomputable def ρ : AffHom G (Q h) where
  app U := (N h U.1).mkQ
  app_smul _ _ _ := rfl
  naturality _ := rfl

theorem ρ_app (U : P.affineOpens) (x : G.obj U.1) :
    (ρ h).app U x = (show (Q h).obj U.1 from Submodule.Quotient.mk x) := rfl

theorem ρ_surjective (U : P.affineOpens) : Function.Surjective ((ρ h).app U) :=
  Submodule.mkQ_surjective _

theorem ker_ρ (U : P.affineOpens) : LinearMap.ker ((ρ h).app U) = LinearMap.range (h.app U) := by
  rw [← N_eq_range h U]
  exact Submodule.ker_mkQ _

theorem isCoherent_Q (hGc : G.IsCoherent) : (Q h).IsCoherent := by
  intro U
  haveI := hGc U
  let f : G.obj U.1 →ₗ[Γ(P, U.1)] (Q h).obj U.1 :=
    { toFun := Submodule.Quotient.mk
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_surjective f (Submodule.Quotient.mk_surjective _)

theorem isQuasicoherent_Q (hHq : H.IsQuasicoherent) (hGq : G.IsQuasicoherent) :
    (Q h).IsQuasicoherent := by
  intro U f
  obtain ⟨hG1, hG2⟩ := hGq U f
  obtain ⟨hH1, -⟩ := hHq U f
  have hDf : IsAffineOpen (P.basicOpen f) := U.2.basicOpen f
  set D : P.affineOpens := ⟨P.basicOpen f, hDf⟩ with hD
  refine ⟨?_, ?_⟩
  · intro z
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨n, y, hy⟩ := hG1 x
    refine ⟨n, Submodule.Quotient.mk y, ?_⟩
    show Submodule.Quotient.mk (G.res _ y) = Submodule.Quotient.mk (_ • x)
    rw [hy]
  · intro z hz
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z

    have hmem : G.res (P.basicOpen_le f) y ∈ N h (P.basicOpen f) :=
      (Submodule.Quotient.mk_eq_zero _).mp hz
    have hmem' : G.res (P.basicOpen_le f) y ∈ LinearMap.range (h.app D) := by
      rw [← N_eq_range h D]; exact hmem
    obtain ⟨s, hs⟩ := hmem'
    obtain ⟨n, s', hs'⟩ := hH1 s

    have hres : G.res (P.basicOpen_le f) (h.app U s')
        = (P.presheaf.map (homOfLE (P.basicOpen_le f)).op).hom (f ^ n) • G.res (P.basicOpen_le f) y := by
      rw [← h.naturality_apply (U := D) (U' := U) (P.basicOpen_le f) s']
      show h.app D (H.res (P.basicOpen_le f) s') = _
      rw [hs', h.app_smul, hs]
    have h0 : G.res (P.basicOpen_le f) ((f ^ n : Γ(P, U.1)) • y - h.app U s') = 0 := by
      rw [map_sub, G.res_smul, hres, sub_self]
    obtain ⟨m, hm⟩ := hG2 _ h0
    refine ⟨m + n, ?_⟩
    show Submodule.Quotient.mk ((f ^ (m + n) : Γ(P, U.1)) • y) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    suffices hsuff : (f ^ (m + n) : Γ(P, U.1)) • y ∈ LinearMap.range (h.app U) by
      rw [← N_eq_range h U] at hsuff; exact hsuff
    refine ⟨(f ^ m : Γ(P, U.1)) • s', ?_⟩
    rw [h.app_smul, pow_add, mul_smul]
    rw [smul_sub, sub_eq_zero] at hm
    exact hm.symm

theorem main (hHq : H.IsQuasicoherent) (hGq : G.IsQuasicoherent) :
    ∃ (G' : OModulePresheaf q) (ρ : OModulePresheaf.AffHom G G'),
      (G.IsCoherent → G'.IsCoherent) ∧ G'.IsQuasicoherent ∧
      (∀ U : P.affineOpens, Function.Surjective (ρ.app U)) ∧
      (∀ U : P.affineOpens, LinearMap.ker (ρ.app U) = LinearMap.range (h.app U)) :=
  ⟨Q h, ρ h, isCoherent_Q h, isQuasicoherent_Q h hHq hGq, ρ_surjective h, ker_ρ h⟩

end AffHomCokernel

theorem solution
    {A : Type u} [CommRing A] {P : Scheme.{u}} {q : P ⟶ Spec (CommRingCat.of A)}
    {H G : OModulePresheaf q} (hHq : H.IsQuasicoherent) (hGq : G.IsQuasicoherent)
    (h : OModulePresheaf.AffHom H G) :
    ∃ (G' : OModulePresheaf q) (ρ : OModulePresheaf.AffHom G G'),
      (G.IsCoherent → G'.IsCoherent) ∧ G'.IsQuasicoherent ∧
      (∀ U : P.affineOpens, Function.Surjective (ρ.app U)) ∧
      (∀ U : P.affineOpens, LinearMap.ker (ρ.app U) = LinearMap.range (h.app U)) :=
  AffHomCokernel.main h hHq hGq
end S_AlgebraicGeometry_OModulePresheaf_AffHom_exists_isQuasicoherent_surjective_ker_eq_range
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry

universe u

theorem AlgebraicGeometry.OModulePresheaf.AffHom.exists_isQuasicoherent_surjective_ker_eq_range
    {A : Type u} [CommRing A] {P : Scheme.{u}} {q : P ⟶ Spec (CommRingCat.of A)}
    {H G : OModulePresheaf q} (hHq : H.IsQuasicoherent) (hGq : G.IsQuasicoherent)
    (h : OModulePresheaf.AffHom H G) :
    ∃ (G' : OModulePresheaf q) (ρ : OModulePresheaf.AffHom G G'),
      (G.IsCoherent → G'.IsCoherent) ∧ G'.IsQuasicoherent ∧
      (∀ U : P.affineOpens, Function.Surjective (ρ.app U)) ∧
      (∀ U : P.affineOpens, LinearMap.ker (ρ.app U) = LinearMap.range (h.app U)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_AffHom_exists_isQuasicoherent_surjective_ker_eq_range.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_isCoherent_forall_ker_eq_pow_smul_top_of_forall_ker_eq_range_sup

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

namespace CoherentOfPresentation

p2m_open "AlgebraicGeometry.OModulePresheaf"

variable {A : Type u} [CommRing A] {P : Scheme.{u}} {q : P ⟶ Spec (.of A)}

section Lin

variable {M M' N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M']
  [AddCommGroup N] [Module A N]

noncomputable def desc (ρ : M →ₗ[A] M') (hρ : Function.Surjective ρ) (ψ : M →ₗ[A] N)
    (hk : LinearMap.ker ρ ≤ LinearMap.ker ψ) : M' →ₗ[A] N :=
  (LinearMap.ker ρ).liftQ ψ hk ∘ₗ (ρ.quotKerEquivOfSurjective hρ).symm.toLinearMap

theorem desc_apply (ρ : M →ₗ[A] M') (hρ : Function.Surjective ρ) (ψ : M →ₗ[A] N)
    (hk : LinearMap.ker ρ ≤ LinearMap.ker ψ) (x : M) : desc ρ hρ ψ hk (ρ x) = ψ x := by
  have hx : (ρ.quotKerEquivOfSurjective hρ).symm (ρ x) = Submodule.Quotient.mk x :=
    (LinearEquiv.symm_apply_eq _).mpr (LinearMap.quotKerEquivOfSurjective_apply_mk ρ hρ x).symm
  simp only [desc, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hx, Submodule.liftQ_apply]

theorem desc_comp (ρ : M →ₗ[A] M') (hρ : Function.Surjective ρ) (ψ : M →ₗ[A] N)
    (hk : LinearMap.ker ρ ≤ LinearMap.ker ψ) : desc ρ hρ ψ hk ∘ₗ ρ = ψ :=
  LinearMap.ext (desc_apply ρ hρ ψ hk)

theorem ker_desc (ρ : M →ₗ[A] M') (hρ : Function.Surjective ρ) (ψ : M →ₗ[A] N)
    (hk : LinearMap.ker ρ ≤ LinearMap.ker ψ) :
    LinearMap.ker (desc ρ hρ ψ hk) = (LinearMap.ker ψ).map ρ := by
  ext z
  obtain ⟨x, rfl⟩ := hρ z
  rw [LinearMap.mem_ker, desc_apply]
  constructor
  · intro hx; exact ⟨x, hx, rfl⟩
  · rintro ⟨x', hx', hxx'⟩
    have hd : x - x' ∈ LinearMap.ker ρ := by rw [LinearMap.mem_ker, map_sub, hxx', sub_self]
    have := hk hd
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at this
    rw [this]; exact hx'

end Lin

section Card

variable (I : Ideal A) {H G : OModulePresheaf q}
  (hHq : H.IsQuasicoherent) (hGc : G.IsCoherent) (hGq : G.IsQuasicoherent)
  (h : OModulePresheaf.AffHom H G)
  (F : ℕ → OModulePresheaf q) (φ : ∀ k, OModulePresheaf.AffHom (F (k + 1)) (F k))
  (ψ : ∀ k, OModulePresheaf.AffHom G (F k))
  (hψs : ∀ (k : ℕ) (U : P.affineOpens), Function.Surjective ((ψ k).app U))
  (hψk : ∀ (k : ℕ) (U : P.affineOpens),
    LinearMap.ker ((ψ k).app U)
      = LinearMap.range (h.app U) ⊔ I ^ (k + 1) • (⊤ : Submodule A (G.obj U.1)))
  (hψc : ∀ (k : ℕ) (U : P.affineOpens), (φ k).app U ∘ₗ (ψ (k + 1)).app U = (ψ k).app U)

include hHq hGc hGq hψs hψk hψc in
theorem main :
    ∃ (G' : OModulePresheaf q) (ρ : OModulePresheaf.AffHom G G')
      (ψ' : ∀ k, OModulePresheaf.AffHom G' (F k)),
      G'.IsCoherent ∧ G'.IsQuasicoherent ∧
      (∀ U : P.affineOpens, Function.Surjective (ρ.app U)) ∧
      (∀ U : P.affineOpens, LinearMap.ker (ρ.app U) = LinearMap.range (h.app U)) ∧
      (∀ (k : ℕ) (U : P.affineOpens), (ψ' k).app U ∘ₗ ρ.app U = (ψ k).app U) ∧
      (∀ (k : ℕ) (U : P.affineOpens), Function.Surjective ((ψ' k).app U)) ∧
      (∀ (k : ℕ) (U : P.affineOpens),
        LinearMap.ker ((ψ' k).app U) = I ^ (k + 1) • (⊤ : Submodule A (G'.obj U.1))) ∧
      (∀ (k : ℕ) (U : P.affineOpens), (φ k).app U ∘ₗ (ψ' (k + 1)).app U = (ψ' k).app U) := by
  obtain ⟨G', ρ, hc, hq, hρs, hρk⟩ :=
    AlgebraicGeometry.OModulePresheaf.AffHom.exists_isQuasicoherent_surjective_ker_eq_range hHq hGq h

  have hker : ∀ (k : ℕ) (U : P.affineOpens), LinearMap.ker (ρ.app U) ≤ LinearMap.ker ((ψ k).app U) :=
    fun k U => by rw [hρk, hψk]; exact le_sup_left

  let d : ∀ (k : ℕ) (U : P.affineOpens), G'.obj U.1 →ₗ[A] (F k).obj U.1 :=
    fun k U => desc (ρ.app U) (hρs U) ((ψ k).app U) (hker k U)
  have d_ρ : ∀ (k : ℕ) (U : P.affineOpens) (x : G.obj U.1), d k U (ρ.app U x) = (ψ k).app U x :=
    fun k U x => desc_apply _ _ _ _ x
  let ψ' : ∀ k, OModulePresheaf.AffHom G' (F k) := fun k =>
    { app := d k
      app_smul := fun U a z => by
        obtain ⟨x, rfl⟩ := hρs U z
        rw [← ρ.app_smul, d_ρ, d_ρ, (ψ k).app_smul]
      naturality := fun {U U'} hle => LinearMap.ext fun z => by
        obtain ⟨x, rfl⟩ := hρs U' z
        show d k U (G'.res hle (ρ.app U' x)) = (F k).res hle (d k U' (ρ.app U' x))
        rw [← ρ.naturality_apply hle x, d_ρ, d_ρ, (ψ k).naturality_apply hle x] }
  have ψ'_app : ∀ (k : ℕ) (U : P.affineOpens), (ψ' k).app U = d k U := fun _ _ => rfl
  refine ⟨G', ρ, ψ', hc hGc, hq, hρs, hρk, fun k U => desc_comp _ _ _ _, ?_, ?_, ?_⟩
  ·
    intro k U y
    obtain ⟨x, rfl⟩ := hψs k U y
    exact ⟨ρ.app U x, d_ρ k U x⟩
  ·
    intro k U
    have hb : (LinearMap.range (h.app U)).map (ρ.app U) = ⊥ :=
      le_bot_iff.mp (Submodule.map_le_iff_le_comap.mpr (by rw [Submodule.comap_bot, hρk]))
    rw [ψ'_app, show d k U = desc (ρ.app U) (hρs U) ((ψ k).app U) (hker k U) from rfl, ker_desc, hψk,
      Submodule.map_sup, Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr (hρs U),
      hb, bot_sup_eq]
  ·
    intro k U
    refine LinearMap.ext fun z => ?_
    obtain ⟨x, rfl⟩ := hρs U z
    show (φ k).app U (d (k + 1) U (ρ.app U x)) = d k U (ρ.app U x)
    rw [d_ρ, d_ρ, ← hψc k U, LinearMap.comp_apply]

end Card

end CoherentOfPresentation

theorem solution
    {A : Type u} [CommRing A] (I : Ideal A) {P : Scheme.{u}} {q : P ⟶ Spec (CommRingCat.of A)}
    {H G : OModulePresheaf q} (hHq : H.IsQuasicoherent) (hGc : G.IsCoherent) (hGq : G.IsQuasicoherent)
    (h : OModulePresheaf.AffHom H G)
    (F : ℕ → OModulePresheaf q) (φ : ∀ k, OModulePresheaf.AffHom (F (k + 1)) (F k))
    (ψ : ∀ k, OModulePresheaf.AffHom G (F k))
    (hψs : ∀ (k : ℕ) (U : P.affineOpens), Function.Surjective ((ψ k).app U))
    (hψk : ∀ (k : ℕ) (U : P.affineOpens),
      LinearMap.ker ((ψ k).app U)
        = LinearMap.range (h.app U) ⊔ I ^ (k + 1) • (⊤ : Submodule A (G.obj U.1)))
    (hψc : ∀ (k : ℕ) (U : P.affineOpens), (φ k).app U ∘ₗ (ψ (k + 1)).app U = (ψ k).app U) :
    ∃ (G' : OModulePresheaf q) (ρ : OModulePresheaf.AffHom G G')
      (ψ' : ∀ k, OModulePresheaf.AffHom G' (F k)),
      G'.IsCoherent ∧ G'.IsQuasicoherent ∧
      (∀ U : P.affineOpens, Function.Surjective (ρ.app U)) ∧
      (∀ U : P.affineOpens, LinearMap.ker (ρ.app U) = LinearMap.range (h.app U)) ∧
      (∀ (k : ℕ) (U : P.affineOpens), (ψ' k).app U ∘ₗ ρ.app U = (ψ k).app U) ∧
      (∀ (k : ℕ) (U : P.affineOpens), Function.Surjective ((ψ' k).app U)) ∧
      (∀ (k : ℕ) (U : P.affineOpens),
        LinearMap.ker ((ψ' k).app U) = I ^ (k + 1) • (⊤ : Submodule A (G'.obj U.1))) ∧
      (∀ (k : ℕ) (U : P.affineOpens), (φ k).app U ∘ₗ (ψ' (k + 1)).app U = (ψ' k).app U) :=
  CoherentOfPresentation.main I hHq hGc hGq h F φ ψ hψs hψk hψc
end S_AlgebraicGeometry_OModulePresheaf_exists_isCoherent_forall_ker_eq_pow_smul_top_of_forall_ker_eq_range_sup
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry

universe u

theorem AlgebraicGeometry.OModulePresheaf.exists_isCoherent_forall_ker_eq_pow_smul_top_of_forall_ker_eq_range_sup
    {A : Type u} [CommRing A] (I : Ideal A) {P : Scheme.{u}} {q : P ⟶ Spec (CommRingCat.of A)}
    {H G : OModulePresheaf q} (hHq : H.IsQuasicoherent) (hGc : G.IsCoherent) (hGq : G.IsQuasicoherent)
    (h : OModulePresheaf.AffHom H G)
    (F : ℕ → OModulePresheaf q) (φ : ∀ k, OModulePresheaf.AffHom (F (k + 1)) (F k))
    (ψ : ∀ k, OModulePresheaf.AffHom G (F k))
    (hψs : ∀ (k : ℕ) (U : P.affineOpens), Function.Surjective ((ψ k).app U))
    (hψk : ∀ (k : ℕ) (U : P.affineOpens),
      LinearMap.ker ((ψ k).app U)
        = LinearMap.range (h.app U) ⊔ I ^ (k + 1) • (⊤ : Submodule A (G.obj U.1)))
    (hψc : ∀ (k : ℕ) (U : P.affineOpens), (φ k).app U ∘ₗ (ψ (k + 1)).app U = (ψ k).app U) :
    ∃ (G' : OModulePresheaf q) (ρ : OModulePresheaf.AffHom G G')
      (ψ' : ∀ k, OModulePresheaf.AffHom G' (F k)),
      G'.IsCoherent ∧ G'.IsQuasicoherent ∧
      (∀ U : P.affineOpens, Function.Surjective (ρ.app U)) ∧
      (∀ U : P.affineOpens, LinearMap.ker (ρ.app U) = LinearMap.range (h.app U)) ∧
      (∀ (k : ℕ) (U : P.affineOpens), (ψ' k).app U ∘ₗ ρ.app U = (ψ k).app U) ∧
      (∀ (k : ℕ) (U : P.affineOpens), Function.Surjective ((ψ' k).app U)) ∧
      (∀ (k : ℕ) (U : P.affineOpens),
        LinearMap.ker ((ψ' k).app U) = I ^ (k + 1) • (⊤ : Submodule A (G'.obj U.1))) ∧
      (∀ (k : ℕ) (U : P.affineOpens), (φ k).app U ∘ₗ (ψ' (k + 1)).app U = (ψ' k).app U) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_isCoherent_forall_ker_eq_pow_smul_top_of_forall_ker_eq_range_sup.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_isCoherent_forall_ker_eq_pow_smul_top_of_isClosedImmersion_proj_of_isAdicComplete
attribute [-instance] AlgebraicGeometry.ProjSpace.twistObj.addCommGroup AlgebraicGeometry.ProjSpace.twistFam.module AlgebraicGeometry.ProjSpace.twistObj.module AlgebraicGeometry.ProjSpace.twistObj.moduleSections AlgebraicGeometry.ProjSpace.twistFam.addCommGroup ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicGeometry.OModulePresheaf.familyFramesGradedModule.moduleBase AlgebraicGeometry.OModulePresheaf.FamilyFrames.module AlgebraicGeometry.OModulePresheaf.FamilyFrames.addCommGroup AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.moduleSectionsHomSub AlgebraicGeometry.OModulePresheaf.smulSections AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx
attribute [-instance] AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I
attribute [-simp] AlgebraicGeometry.ProjSpace.twistObj.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.zero_val AlgebraicGeometry.ProjSpace.twistObj.add_val AlgebraicGeometry.ProjSpace.twist_res_val AlgebraicGeometry.ProjSpace.twist_smul_val AlgebraicGeometry.ProjSpace.twistGradeToObj_val AlgebraicGeometry.ProjSpace.twistObj.smul_val AlgebraicGeometry.ProjSpace.twistGradeEquiv_apply_val AlgebraicGeometry.ProjSpace.twistObj.mk.sizeOf_spec ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.internalHom.ofAffHom_apply AlgebraicGeometry.OModulePresheaf.internalHom.toAffHom_app AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq
attribute [-simp] DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace ProjectiveGrothendieckExistence

p2m_open "AlgebraicGeometry.OModulePresheaf~ker~coker"

section Generic

variable {A : Type*} [CommRing A]

theorem map_mem_smul_top {M M' : Type*} [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M']
    (J : Ideal A) (g : M →ₗ[A] M') {x : M} (hx : x ∈ J • (⊤ : Submodule A M)) :
    g x ∈ J • (⊤ : Submodule A M') := by
  have h := Submodule.mem_map_of_mem (f := g) hx
  rw [Submodule.map_smul''] at h
  exact Submodule.smul_mono le_rfl le_top h

theorem map_smul_top_of_surjective {M M' : Type*} [AddCommGroup M] [Module A M] [AddCommGroup M']
    [Module A M'] (J : Ideal A) (g : M →ₗ[A] M') (hg : Function.Surjective g) :
    (J • (⊤ : Submodule A M)).map g = J • (⊤ : Submodule A M') := by
  rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr hg]

theorem pow_smul_top_eq_bot {M M' : Type*} [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M']
    (J : Ideal A) (g : M →ₗ[A] M') (hg : Function.Surjective g)
    (hk : LinearMap.ker g = J • (⊤ : Submodule A M)) : J • (⊤ : Submodule A M') = ⊥ := by
  rw [← map_smul_top_of_surjective J g hg, ← hk]
  exact le_bot_iff.mp (Submodule.map_le_iff_le_comap.mpr (by rw [Submodule.comap_bot]))

end Generic

theorem affHom_ext {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)} {F G : OModulePresheaf π}
    (a b : AffHom F G) (h : ∀ (W : V.affineOpens) (x : F.obj W.1), a.app W x = b.app W x) : a = b := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  have : a1 = b1 := funext fun W => LinearMap.ext (h W)
  subst this
  rfl

section Trunc

variable {A : Type u} [CommRing A] (I : Ideal A) {P : Scheme.{u}} {q : P ⟶ Spec (.of A)}
variable (E : OModulePresheaf q)

def T (k : ℕ) (U : P.Opens) : Submodule A (E.obj U) := I ^ (k + 1) • ⊤

theorem T_def (k : ℕ) (U : P.Opens) : T I E k U = I ^ (k + 1) • (⊤ : Submodule A (E.obj U)) := rfl

theorem T_smul_mem (k : ℕ) (U : P.Opens) (a : Γ(P, U)) {x : E.obj U} (hx : x ∈ T I E k U) :
    a • x ∈ T I E k U := by
  letI := Scheme.TwoAffineOpenCover.algebraOfHom q U
  haveI : IsScalarTower A Γ(P, U) (E.obj U) := E.isScalarTower U
  refine Submodule.smul_induction_on hx (fun i hi y _ => ?_) (fun x y hx hy => ?_)
  · rw [T_def, smul_algebra_smul_comm i a y]
    exact Submodule.smul_mem_smul hi Submodule.mem_top
  · rw [smul_add]; exact add_mem hx hy

theorem T_res {U U' : P.Opens} (hle : U ≤ U') (k : ℕ) {x : E.obj U'} (hx : x ∈ T I E k U') :
    E.res hle x ∈ T I E k U :=
  map_mem_smul_top _ (E.res hle) hx

theorem T_anti (k : ℕ) (U : P.Opens) : T I E (k + 1) U ≤ T I E k U :=
  Submodule.smul_mono (Ideal.pow_le_pow_right (Nat.le_succ _)) le_rfl

@[reducible] noncomputable def truncModuleSections (k : ℕ) (U : P.Opens) :
    Module Γ(P, U) (E.obj U ⧸ T I E k U) :=
  letI : SMul Γ(P, U) (E.obj U ⧸ T I E k U) :=
    ⟨fun a => Quotient.map' (a • ·) fun x y hxy => (Submodule.quotientRel_def _).mpr <| by
      rw [← smul_sub]; exact T_smul_mem I E k U a ((Submodule.quotientRel_def _).mp hxy)⟩
  Function.Surjective.module Γ(P, U) ⟨⟨Submodule.Quotient.mk, rfl⟩, fun _ _ => rfl⟩
    (Submodule.Quotient.mk_surjective _) (fun _ _ => rfl)

noncomputable def trunc (k : ℕ) : OModulePresheaf q where
  obj U := E.obj U ⧸ T I E k U
  module U := inferInstance
  moduleSections U := truncModuleSections I E k U
  isScalarTower U := by
    letI := Scheme.TwoAffineOpenCover.algebraOfHom q U
    letI := truncModuleSections I E k U
    exact ⟨fun r a => Quotient.ind' fun x => congrArg Submodule.Quotient.mk (smul_assoc r a x)⟩
  res {U U'} hle := Submodule.mapQ _ _ (E.res hle) fun x hx => T_res I E hle k hx
  res_smul {U U'} hle a z := z.inductionOn' fun x => congrArg Submodule.Quotient.mk (E.res_smul hle a x)
  res_refl U := LinearMap.ext fun z => z.inductionOn' fun x =>
    congrArg Submodule.Quotient.mk (LinearMap.congr_fun (E.res_refl U) x)
  res_comp {U U' U''} hle hle' := LinearMap.ext fun z => z.inductionOn' fun x =>
    congrArg Submodule.Quotient.mk (LinearMap.congr_fun (E.res_comp hle hle') x)

theorem trunc_obj (k : ℕ) (U : P.Opens) : (trunc I E k).obj U = (E.obj U ⧸ T I E k U) := rfl

theorem trunc_res_mk (k : ℕ) {U U' : P.Opens} (hle : U ≤ U') (x : E.obj U') :
    (trunc I E k).res hle (Submodule.Quotient.mk x) = Submodule.Quotient.mk (E.res hle x) := rfl

theorem trunc_smul_mk (k : ℕ) (U : P.Opens) (a : Γ(P, U)) (x : E.obj U) :
    (a • (show (trunc I E k).obj U from Submodule.Quotient.mk x))
      = (show (trunc I E k).obj U from Submodule.Quotient.mk (a • x)) := rfl

noncomputable def truncπ (k : ℕ) : AffHom E (trunc I E k) where
  app U := (T I E k U.1).mkQ
  app_smul _ _ _ := rfl
  naturality _ := rfl

theorem truncπ_app (k : ℕ) (U : P.affineOpens) (x : E.obj U.1) :
    (truncπ I E k).app U x = (show (trunc I E k).obj U.1 from Submodule.Quotient.mk x) := rfl

theorem truncπ_surjective (k : ℕ) (U : P.affineOpens) : Function.Surjective ((truncπ I E k).app U) :=
  Submodule.mkQ_surjective _

theorem ker_truncπ (k : ℕ) (U : P.affineOpens) :
    LinearMap.ker ((truncπ I E k).app U) = I ^ (k + 1) • (⊤ : Submodule A (E.obj U.1)) :=
  Submodule.ker_mkQ _

noncomputable def truncτ (k : ℕ) : AffHom (trunc I E (k + 1)) (trunc I E k) where
  app U := Submodule.mapQ (T I E (k + 1) U.1) (T I E k U.1) LinearMap.id (T_anti I E k U.1)
  app_smul _ _ z := z.inductionOn' fun _ => rfl
  naturality _ := LinearMap.ext fun z => z.inductionOn' fun _ => rfl

theorem truncτ_app_mk (k : ℕ) (U : P.affineOpens) (x : E.obj U.1) :
    (truncτ I E k).app U (Submodule.Quotient.mk x) = (show (trunc I E k).obj U.1 from Submodule.Quotient.mk x) :=
  rfl

theorem truncτ_truncπ (k : ℕ) (U : P.affineOpens) (x : E.obj U.1) :
    (truncτ I E k).app U ((truncπ I E (k + 1)).app U x) = (truncπ I E k).app U x := rfl

theorem truncτ_comp_truncπ (k : ℕ) : (truncτ I E k).comp (truncπ I E (k + 1)) = truncπ I E k :=
  affHom_ext _ _ fun _ _ => rfl

theorem truncτ_surjective (k : ℕ) (U : P.affineOpens) : Function.Surjective ((truncτ I E k).app U) := by
  intro z
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  exact ⟨Submodule.Quotient.mk x, rfl⟩

theorem ker_truncτ (k : ℕ) (U : P.affineOpens) :
    LinearMap.ker ((truncτ I E k).app U)
      = I ^ (k + 1) • (⊤ : Submodule A ((trunc I E (k + 1)).obj U.1)) := by

  have h1 : LinearMap.ker ((truncτ I E k).app U) = (T I E k U.1).map ((truncπ I E (k + 1)).app U) := by
    ext z
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [LinearMap.mem_ker]
    change (Submodule.Quotient.mk x : E.obj U.1 ⧸ T I E k U.1) = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero]
    constructor
    · intro hx; exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      have hd : y - x ∈ T I E (k + 1) U.1 := (Submodule.Quotient.eq _).mp hyx
      have : x = y - (y - x) := by abel
      rw [this]
      exact sub_mem hy (T_anti I E k U.1 hd)
  rw [h1, T_def, map_smul_top_of_surjective _ _ (truncπ_surjective I E (k + 1) U)]

theorem isCoherent_trunc (hEc : E.IsCoherent) (k : ℕ) : (trunc I E k).IsCoherent := by
  intro U
  haveI := hEc U
  let f : E.obj U.1 →ₗ[Γ(P, U.1)] (trunc I E k).obj U.1 :=
    { toFun := Submodule.Quotient.mk
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_surjective f (Submodule.Quotient.mk_surjective _)

theorem isQuasicoherent_trunc (hEq : E.IsQuasicoherent) (k : ℕ) : (trunc I E k).IsQuasicoherent := by
  intro U f
  obtain ⟨hE1, hE2⟩ := hEq U f
  have hDf : IsAffineOpen (P.basicOpen f) := U.2.basicOpen f
  set D : P.affineOpens := ⟨P.basicOpen f, hDf⟩ with hD

  set fD : ℕ → Γ(P, P.basicOpen f) := fun n => (P.presheaf.map (homOfLE (P.basicOpen_le f)).op).hom (f ^ n)
    with hfD
  have hfD_add : ∀ a b, fD (a + b) = fD a * fD b := fun a b => by
    simp only [hfD, pow_add, map_mul]
  have hres_pow : ∀ (n : ℕ) (y : E.obj U.1),
      E.res (P.basicOpen_le f) ((f ^ n : Γ(P, U.1)) • y) = fD n • E.res (P.basicOpen_le f) y :=
    fun n y => E.res_smul _ _ _
  refine ⟨?_, ?_⟩
  · intro z
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨n, y, hy⟩ := hE1 x
    refine ⟨n, Submodule.Quotient.mk y, ?_⟩
    show Submodule.Quotient.mk (E.res _ y) = Submodule.Quotient.mk (_ • x)
    rw [hy]
  · intro z hz
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    have hmem : E.res (P.basicOpen_le f) y ∈ T I E k (P.basicOpen f) :=
      (Submodule.Quotient.mk_eq_zero _).mp hz

    have key : ∀ x ∈ T I E k (P.basicOpen f),
        ∃ (n : ℕ) (w : E.obj U.1), w ∈ T I E k U.1 ∧ E.res (P.basicOpen_le f) w = fD n • x := by
      intro x hx
      refine Submodule.smul_induction_on hx (fun i hi x _ => ?_) (fun x x' hx hx' => ?_)
      · obtain ⟨n, w, hw⟩ := hE1 x
        refine ⟨n, i • w, Submodule.smul_mem_smul hi Submodule.mem_top, ?_⟩
        letI := Scheme.TwoAffineOpenCover.algebraOfHom q (P.basicOpen f)
        haveI : IsScalarTower A Γ(P, P.basicOpen f) (E.obj (P.basicOpen f)) := E.isScalarTower _
        rw [LinearMap.map_smul, hw]
        exact (smul_algebra_smul_comm i (fD n) x).symm
      · obtain ⟨n, w, hw, hwx⟩ := hx
        obtain ⟨n', w', hw', hwx'⟩ := hx'
        refine ⟨n + n', (f ^ n' : Γ(P, U.1)) • w + (f ^ n : Γ(P, U.1)) • w',
          add_mem (T_smul_mem I E k U.1 _ hw) (T_smul_mem I E k U.1 _ hw'), ?_⟩
        rw [map_add, hres_pow, hres_pow, hwx, hwx', smul_smul, smul_smul, ← hfD_add, ← hfD_add,
          Nat.add_comm n' n, smul_add]
    obtain ⟨n, w, hw, hwy⟩ := key _ hmem
    have h0 : E.res (P.basicOpen_le f) ((f ^ n : Γ(P, U.1)) • y - w) = 0 := by
      rw [map_sub, hres_pow, hwy, sub_self]
    obtain ⟨m, hm⟩ := hE2 _ h0
    refine ⟨m + n, ?_⟩
    show Submodule.Quotient.mk ((f ^ (m + n) : Γ(P, U.1)) • y) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    rw [smul_sub, sub_eq_zero, smul_smul, ← pow_add] at hm
    rw [hm]
    exact T_smul_mem I E k U.1 _ hw

end Trunc

section Card

variable {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A) [IsAdicComplete I A]
  {r : ℕ} {P : Scheme.{u}} (ι : P ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A))
  [IsClosedImmersion ι]

theorem main
    (F : ℕ → OModulePresheaf (ι ≫ ProjSpace.π A r)) (hc : ∀ k, (F k).IsCoherent) (hq : ∀ k, (F k).IsQuasicoherent)
    (φ : ∀ k, OModulePresheaf.AffHom (F (k + 1)) (F k))
    (hφs : ∀ (k : ℕ) (U : P.affineOpens), Function.Surjective ((φ k).app U))
    (hφk : ∀ (k : ℕ) (U : P.affineOpens),
      LinearMap.ker ((φ k).app U) = I ^ (k + 1) • (⊤ : Submodule A ((F (k + 1)).obj U.1))) :
    ∃ (G : OModulePresheaf (ι ≫ ProjSpace.π A r)) (ψ : ∀ k, OModulePresheaf.AffHom G (F k)),
      G.IsCoherent ∧ G.IsQuasicoherent ∧
      (∀ (k : ℕ) (U : P.affineOpens), Function.Surjective ((ψ k).app U)) ∧
      (∀ (k : ℕ) (U : P.affineOpens),
        LinearMap.ker ((ψ k).app U) = I ^ (k + 1) • (⊤ : Submodule A (G.obj U.1))) ∧
      (∀ (k : ℕ) (U : P.affineOpens), (φ k).app U ∘ₗ (ψ (k + 1)).app U = (ψ k).app U) := by

  haveI : IsProper (ι ≫ ProjSpace.π A r) := inferInstance
  haveI : LocallyOfFiniteType (ι ≫ ProjSpace.π A r) := inferInstance

  obtain ⟨E, θ, hEc, hEq, hθs, hθc⟩ :=
    AlgebraicGeometry.OModulePresheaf.exists_isCoherent_forall_surjective_of_forall_ker_eq_pow_smul_top_of_isClosedImmersion
      I ι rfl F hc hq φ hφs hφk

  have hFk : ∀ (k : ℕ) (U : P.affineOpens), I ^ (k + 1) • (⊤ : Submodule A ((F k).obj U.1)) = ⊥ :=
    fun k U => pow_smul_top_eq_bot _ ((φ k).app U) (hφs k U) (hφk k U)
  have hTθ : ∀ (k : ℕ) (U : P.affineOpens), T I E k U.1 ≤ LinearMap.ker ((θ k).app U) := by
    intro k U x hx
    rw [LinearMap.mem_ker, ← (Submodule.mem_bot A), ← hFk k U]
    exact map_mem_smul_top _ ((θ k).app U) hx
  let θb : ∀ k, AffHom (trunc I E k) (F k) := fun k =>
    { app := fun U => (T I E k U.1).liftQ ((θ k).app U) (hTθ k U)
      app_smul := fun U a z => z.inductionOn' fun x => (θ k).app_smul U a x
      naturality := fun {U U'} hle => LinearMap.ext fun z => z.inductionOn' fun x =>
        (θ k).naturality_apply hle x }
  have θb_mk : ∀ (k : ℕ) (U : P.affineOpens) (x : E.obj U.1),
      (θb k).app U ((truncπ I E k).app U x) = (θ k).app U x := fun _ _ _ => rfl
  have hθbs : ∀ (k : ℕ) (U : P.affineOpens), Function.Surjective ((θb k).app U) := by
    intro k U y
    obtain ⟨x, rfl⟩ := hθs k U y
    exact ⟨(truncπ I E k).app U x, rfl⟩
  have hθbc : ∀ (k : ℕ) (U : P.affineOpens),
      (φ k).app U ∘ₗ (θb (k + 1)).app U = (θb k).app U ∘ₗ (truncτ I E k).app U := by
    intro k U
    refine LinearMap.ext fun z => ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    show (φ k).app U ((θ (k + 1)).app U x) = (θ k).app U x
    rw [← LinearMap.comp_apply, hθc]

  obtain ⟨K, κ, j, hKc, hKq, hκs, hκk, hjc, hjr⟩ :=
    AlgebraicGeometry.OModulePresheaf.exists_forall_range_eq_ker_of_forall_ker_eq_pow_smul_top I
      (fun k => trunc I E k) F (fun k => isCoherent_trunc I E hEc k) (fun k => isQuasicoherent_trunc I E hEq k)
      hc hq (fun k => truncτ I E k) (fun k => truncτ_surjective I E k) (fun k => ker_truncτ I E k)
      φ hφs hφk θb hθbs hθbc

  obtain ⟨H, lam, hHc, hHq, hls, hlc⟩ :=
    AlgebraicGeometry.OModulePresheaf.exists_isCoherent_forall_surjective_of_forall_ker_eq_pow_smul_top_of_isClosedImmersion
      I ι rfl K hKc hKq κ hκs hκk
  let ψ' : ∀ n, AffHom H (trunc I E n) := fun n => (j n).comp (lam n)
  have hψ' : ∀ n, (truncτ I E n).comp (ψ' (n + 1)) = ψ' n := by
    intro n
    refine affHom_ext _ _ fun U x => ?_
    show ((truncτ I E n).app U ∘ₗ (j (n + 1)).app U) ((lam (n + 1)).app U x)
      = (j n).app U ((lam n).app U x)
    rw [hjc n U, LinearMap.comp_apply, ← LinearMap.comp_apply ((κ n).app U), hlc n U]
  obtain ⟨h, hh, -⟩ :=
    AlgebraicGeometry.OModulePresheaf.existsUnique_affHom_comp_eq_of_isAdicComplete_of_isProper I
      (ι ≫ ProjSpace.π A r) H E hHc hHq hEc hEq (fun n => trunc I E n) (fun n => truncτ I E n)
      (fun n => truncπ I E n) (fun n => truncπ_surjective I E n) (fun n => ker_truncπ I E n)
      (fun n => truncτ_comp_truncπ I E n) ψ' hψ'
  have hh_app : ∀ (n : ℕ) (U : P.affineOpens) (x : H.obj U.1),
      (truncπ I E n).app U (h.app U x) = (j n).app U ((lam n).app U x) := by
    intro n U x
    have := congrArg (fun (g : AffHom H (trunc I E n)) => g.app U x) (hh n)
    exact this

  have hker : ∀ (k : ℕ) (U : P.affineOpens),
      LinearMap.ker ((θ k).app U)
        = LinearMap.range (h.app U) ⊔ I ^ (k + 1) • (⊤ : Submodule A (E.obj U.1)) := by
    intro k U

    have hfac : (θ k).app U = (θb k).app U ∘ₗ (truncπ I E k).app U := LinearMap.ext fun _ => rfl

    have hkb : LinearMap.ker ((θb k).app U) = (LinearMap.range (h.app U)).map ((truncπ I E k).app U) := by
      rw [← hjr k U, ← LinearMap.range_comp]
      have hsurj : LinearMap.range ((j k).app U)
          = LinearMap.range ((j k).app U ∘ₗ (lam k).app U) := by
        rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr (hls k U), Submodule.map_top]
      rw [hsurj]
      congr 1
      exact LinearMap.ext fun x => (hh_app k U x).symm
    rw [hfac, LinearMap.ker_comp, hkb, Submodule.comap_map_eq, ker_truncπ, sup_comm]
  obtain ⟨G, ρ, ψ, hGc, hGq, -, -, -, hψs, hψk, hψc⟩ :=
    AlgebraicGeometry.OModulePresheaf.exists_isCoherent_forall_ker_eq_pow_smul_top_of_forall_ker_eq_range_sup
      I hHq hEc hEq h F φ θ hθs hker hθc
  exact ⟨G, ψ, hGc, hGq, hψs, hψk, hψc⟩

end Card

end ProjectiveGrothendieckExistence

theorem solution
    {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A) [IsAdicComplete I A]
    {r : ℕ} {P : Scheme.{u}} (ι : P ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A))
    [IsClosedImmersion ι] {q : P ⟶ Spec (CommRingCat.of A)} (hιq : ι ≫ ProjSpace.π A r = q)
    (F : ℕ → OModulePresheaf q) (hc : ∀ k, (F k).IsCoherent) (hq : ∀ k, (F k).IsQuasicoherent)
    (φ : ∀ k, OModulePresheaf.AffHom (F (k + 1)) (F k))
    (hφs : ∀ (k : ℕ) (U : P.affineOpens), Function.Surjective ((φ k).app U))
    (hφk : ∀ (k : ℕ) (U : P.affineOpens),
      LinearMap.ker ((φ k).app U) = I ^ (k + 1) • (⊤ : Submodule A ((F (k + 1)).obj U.1))) :
    ∃ (G : OModulePresheaf q) (ψ : ∀ k, OModulePresheaf.AffHom G (F k)),
      G.IsCoherent ∧ G.IsQuasicoherent ∧
      (∀ (k : ℕ) (U : P.affineOpens), Function.Surjective ((ψ k).app U)) ∧
      (∀ (k : ℕ) (U : P.affineOpens),
        LinearMap.ker ((ψ k).app U) = I ^ (k + 1) • (⊤ : Submodule A (G.obj U.1))) ∧
      (∀ (k : ℕ) (U : P.affineOpens), (φ k).app U ∘ₗ (ψ (k + 1)).app U = (ψ k).app U) := by
  subst hιq
  exact ProjectiveGrothendieckExistence.main I ι F hc hq φ hφs hφk
end S_AlgebraicGeometry_OModulePresheaf_exists_isCoherent_forall_ker_eq_pow_smul_top_of_isClosedImmersion_proj_of_isAdicComplete
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.ProjSpace.twistObj.addCommGroup AlgebraicGeometry.ProjSpace.twistFam.module AlgebraicGeometry.ProjSpace.twistObj.module AlgebraicGeometry.ProjSpace.twistObj.moduleSections AlgebraicGeometry.ProjSpace.twistFam.addCommGroup ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicGeometry.OModulePresheaf.familyFramesGradedModule.moduleBase AlgebraicGeometry.OModulePresheaf.FamilyFrames.module AlgebraicGeometry.OModulePresheaf.FamilyFrames.addCommGroup AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.moduleSectionsHomSub AlgebraicGeometry.OModulePresheaf.smulSections AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx
attribute [-instance] AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I
attribute [-simp] AlgebraicGeometry.ProjSpace.twistObj.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.zero_val AlgebraicGeometry.ProjSpace.twistObj.add_val AlgebraicGeometry.ProjSpace.twist_res_val AlgebraicGeometry.ProjSpace.twist_smul_val AlgebraicGeometry.ProjSpace.twistGradeToObj_val AlgebraicGeometry.ProjSpace.twistObj.smul_val AlgebraicGeometry.ProjSpace.twistGradeEquiv_apply_val AlgebraicGeometry.ProjSpace.twistObj.mk.sizeOf_spec ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.internalHom.ofAffHom_apply AlgebraicGeometry.OModulePresheaf.internalHom.toAffHom_app AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq
attribute [-simp] DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.OModulePresheaf.exists_isCoherent_forall_ker_eq_pow_smul_top_of_isClosedImmersion_proj_of_isAdicComplete
    {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A) [IsAdicComplete I A]
    {r : ℕ} {P : Scheme.{u}} (ι : P ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A))
    [IsClosedImmersion ι] {q : P ⟶ Spec (CommRingCat.of A)} (hιq : ι ≫ ProjSpace.π A r = q)
    (F : ℕ → OModulePresheaf q) (hc : ∀ k, (F k).IsCoherent) (hq : ∀ k, (F k).IsQuasicoherent)
    (φ : ∀ k, OModulePresheaf.AffHom (F (k + 1)) (F k))
    (hφs : ∀ (k : ℕ) (U : P.affineOpens), Function.Surjective ((φ k).app U))
    (hφk : ∀ (k : ℕ) (U : P.affineOpens),
      LinearMap.ker ((φ k).app U) = I ^ (k + 1) • (⊤ : Submodule A ((F (k + 1)).obj U.1))) :
    ∃ (G : OModulePresheaf q) (ψ : ∀ k, OModulePresheaf.AffHom G (F k)),
      G.IsCoherent ∧ G.IsQuasicoherent ∧
      (∀ (k : ℕ) (U : P.affineOpens), Function.Surjective ((ψ k).app U)) ∧
      (∀ (k : ℕ) (U : P.affineOpens),
        LinearMap.ker ((ψ k).app U) = I ^ (k + 1) • (⊤ : Submodule A (G.obj U.1))) ∧
      (∀ (k : ℕ) (U : P.affineOpens), (φ k).app U ∘ₗ (ψ (k + 1)).app U = (ψ k).app U) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_isCoherent_forall_ker_eq_pow_smul_top_of_isClosedImmersion_proj_of_isAdicComplete.solution
end
