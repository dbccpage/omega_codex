import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.LerayDoubleComplex
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.OrderedAffineCover.CechExactOnAffine
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.OrderedAffineCover.CechExactDegreeZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.OrderedAffineCover.AugmentationInjective
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_Leray_rows_exact

set_option autoImplicit false

universe u

p2m_open "CategoryTheory AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_OModulePresheaf_Leray_rows_exact.AlgebraicGeometry TopologicalSpace Opposite"

noncomputable section

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Spec Scheme IsSeparated OModulePresheaf.Leray.LerayDoubleComplex OModulePresheaf.Leray.biAug Scheme.OrderedAffineCover OModulePresheaf OModulePresheaf.d OModulePresheaf.unit Scheme.TwoAffineOpenCover Scheme.TwoAffineOpenCover.res_res Scheme.OrderedAffineCoverOf Scheme.OrderedAffineCoverOf.moduleSections Scheme.OrderedAffineCoverOf.res Scheme.OrderedAffineCoverOf.d_apply Scheme.OrderedAffineCoverOf.aug_apply Scheme.OrderedAffineCover.d_toCoverOf Scheme.OrderedAffineCover.isAffineOpen_inter Scheme.OrderedAffineCoverOf.ker_d_succ_le_range_d_of_isAffineOpen Scheme.OrderedAffineCoverOf.ker_d_zero_eq_range_aug Scheme.OrderedAffineCoverOf.aug_injective"
namespace OModulePresheaf
p2m_export "AlgebraicGeometry.OModulePresheaf" "Leray.LerayDoubleComplex Leray.biAug res_res cochain d d_apply unit res obj moduleSections"
namespace Leray
p2m_export "AlgebraicGeometry.OModulePresheaf.Leray" "LerayDoubleComplex biAug biAug_apply rowCoverOf inter_rowCoverOf biOpen dH pullOpen bicomplexTermUncurryVariant horizontalDiff_uncurry"
p2m_open "AlgebraicGeometry.OModulePresheaf.Leray AlgebraicGeometry.OModulePresheaf AlgebraicGeometry"

section Aux

variable {R : Type u} [CommRing R] {V : Scheme.{u}}

theorem res_self' {O : V.Opens} (h : O ≤ O) (x : Γ(V, O)) : (V.presheaf.map (homOfLE h).op).hom x = x := by
  rw [show (homOfLE h : O ⟶ O) = 𝟙 O from rfl, op_id, V.presheaf.map_id]; rfl

theorem unit_d_apply' (π : V ⟶ Spec (.of R)) (K : V.OrderedAffineCover) (i : ℕ)
    (f : (OModulePresheaf.unit π).cochain K i) (s : K.Idx (i + 1)) :
    ((OModulePresheaf.unit π).d K i f s : Γ(V, K.inter s))
      = ∑ j : Fin (i + 2), ((-1 : ℤ) ^ (j : ℕ)) •
          (V.presheaf.map (homOfLE (K.inter_le_inter_face s j)).op).hom (f (K.face s j)) := by
  rw [← Scheme.OrderedAffineCover.d_toCoverOf]
  exact Scheme.OrderedAffineCoverOf.d_apply π K.toCoverOf i f s

end Aux

variable {R : Type u} [CommRing R] {V' Z : Scheme.{u}}
variable (p : V' ⟶ Z) (πZ : Z ⟶ Spec (CommRingCat.of R))
variable (K : Scheme.OrderedAffineCover Z) (K' : Scheme.OrderedAffineCover V')

theorem pullOpen_d_apply' (W : V'.Opens) (a : ℕ) (f : (pullOpen p πZ W).cochain K a) (σ : K.Idx (a + 1)) :
    ((pullOpen p πZ W).d K a f σ : Γ(V', W ⊓ (Opens.map p.base).obj (K.inter σ)))
      = ∑ j : Fin (a + 2), ((-1 : ℤ) ^ (j : ℕ)) •
          (V'.presheaf.map (homOfLE (inf_le_inf_left W
            ((Opens.map p.base).monotone (K.inter_le_inter_face σ j)))).op).hom (f (K.face σ j)) := by
  letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  simp only [OModulePresheaf.d, LinearMap.pi_apply, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => rfl

section Rows

variable [IsSeparated πZ] [IsSeparated (p ≫ πZ)]

def rowCochainEquiv {b : ℕ} (τ : K'.Idx b) (a : ℕ) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    (pullOpen p πZ (K'.inter τ)).cochain K a ≃ₗ[R] (rowCoverOf p πZ K K' τ).cochain a :=
  letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  { toFun := fun f σ => (V'.presheaf.map (homOfLE (inter_rowCoverOf p πZ K K' τ σ).le).op).hom (f σ)
    invFun := fun g σ => (V'.presheaf.map (homOfLE (inter_rowCoverOf p πZ K K' τ σ).ge).op).hom (g σ)
    left_inv := fun f => funext fun σ => by
      show (V'.presheaf.map _).hom ((V'.presheaf.map _).hom (f σ)) = f σ
      rw [Scheme.TwoAffineOpenCover.res_res]; exact res_self' _ _
    right_inv := fun g => funext fun σ => by
      show (V'.presheaf.map _).hom ((V'.presheaf.map _).hom (g σ)) = g σ
      rw [Scheme.TwoAffineOpenCover.res_res]; exact res_self' _ _
    map_add' := fun _ _ => funext fun σ => map_add _ _ _
    map_smul' := fun r f => funext fun σ =>
      (Scheme.OrderedAffineCoverOf.res (p ≫ πZ) (inter_rowCoverOf p πZ K K' τ σ).le).map_smul r (f σ) }

theorem rowCochainEquiv_apply {b : ℕ} (τ : K'.Idx b) (a : ℕ) (f) (σ) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    rowCochainEquiv p πZ K K' τ a f σ = (V'.presheaf.map (homOfLE (inter_rowCoverOf p πZ K K' τ σ).le).op).hom (f σ) :=
  rfl

theorem rowCochainEquiv_comm {b : ℕ} (τ : K'.Idx b) (a : ℕ) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    ∀ f, rowCochainEquiv p πZ K K' τ (a + 1) ((pullOpen p πZ (K'.inter τ)).d K a f)
      = (rowCoverOf p πZ K K' τ).d (p ≫ πZ) a (rowCochainEquiv p πZ K K' τ a f) := by
  letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  intro f; funext σ
  rw [rowCochainEquiv_apply, pullOpen_d_apply', Scheme.OrderedAffineCoverOf.d_apply]
  refine (map_sum ((V'.presheaf.map _).hom) _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
  show (V'.presheaf.map _).hom (((-1 : ℤ) ^ (j : ℕ)) • (V'.presheaf.map _).hom (f (K.face σ j)))
    = ((-1 : ℤ) ^ (j : ℕ)) • (V'.presheaf.map _).hom ((V'.presheaf.map _).hom (f (K.face σ j)))
  rw [map_zsmul, Scheme.TwoAffineOpenCover.res_res]
  exact (congrArg (((-1 : ℤ) ^ (j : ℕ)) • ·) (Scheme.TwoAffineOpenCover.res_res _ _ _)).symm

theorem leray_ker_horizontalDiff_succ_le_range (a b : ℕ) :
    LinearMap.ker ((LerayDoubleComplex p πZ K K').dH (a + 1) b) ≤ LinearMap.range ((LerayDoubleComplex p πZ K K').dH a b) := by
  letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  intro c hc
  have hcτ : ∀ τ, rowCochainEquiv p πZ K K' τ (a + 1) (bicomplexTermUncurryVariant p πZ K K' (a + 1) b c τ)
      ∈ LinearMap.range ((rowCoverOf p πZ K K' τ).d (p ≫ πZ) a) := fun τ =>
    Scheme.OrderedAffineCoverOf.ker_d_succ_le_range_d_of_isAffineOpen (p ≫ πZ) _
      (Scheme.OrderedAffineCover.isAffineOpen_inter (p ≫ πZ) K' τ) a
      (LinearMap.mem_ker.mpr <|
        (rowCochainEquiv_comm p πZ K K' τ (a + 1) _).symm.trans <|
          (congrArg _ ((horizontalDiff_uncurry p πZ K K' (a + 1) b c τ).symm.trans
            ((congrFun (congrArg _ (LinearMap.mem_ker.mp hc)) τ).trans
              (congrFun (map_zero _) τ)))).trans (map_zero _))
  choose g hg using hcτ
  refine ⟨(bicomplexTermUncurryVariant p πZ K K' a b).symm fun τ => (rowCochainEquiv p πZ K K' τ a).symm (g τ),
    (bicomplexTermUncurryVariant p πZ K K' (a + 1) b).injective (funext fun τ =>
      (horizontalDiff_uncurry p πZ K K' a b _ τ).trans ((rowCochainEquiv p πZ K K' τ (a + 1)).injective ?_))⟩
  have hsimp : bicomplexTermUncurryVariant p πZ K K' a b
      ((bicomplexTermUncurryVariant p πZ K K' a b).symm fun τ' => (rowCochainEquiv p πZ K K' τ' a).symm (g τ')) τ
      = (rowCochainEquiv p πZ K K' τ a).symm (g τ) :=
    congrFun ((bicomplexTermUncurryVariant p πZ K K' a b).apply_symm_apply _) τ
  rw [rowCochainEquiv_comm, hsimp, LinearEquiv.apply_symm_apply]
  exact hg τ

theorem leray_ker_horizontalDiff_zero_eq_range_augmentation (b : ℕ) :
    LinearMap.ker ((LerayDoubleComplex p πZ K K').dH 0 b) = LinearMap.range (biAug p πZ K K' b) := by
  letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  have hbridge : ∀ (τ : K'.Idx b) (y : Γ(V', K'.inter τ)),
      rowCochainEquiv p πZ K K' τ 0 (fun σ =>
          (V'.presheaf.map (homOfLE (inf_le_left : biOpen p K K' 0 b σ τ ≤ K'.inter τ)).op).hom y)
        = (rowCoverOf p πZ K K' τ).aug (p ≫ πZ) y :=
    fun τ y => funext fun σ => by
      show (V'.presheaf.map _).hom ((V'.presheaf.map _).hom y) = (V'.presheaf.map _).hom y
      rw [Scheme.TwoAffineOpenCover.res_res]
  refine le_antisymm (fun c hc => ?_) (fun _ ⟨y, hy⟩ => hy ▸ LinearMap.mem_ker.mpr ?_)
  · choose y hy using fun τ => ((Scheme.OrderedAffineCoverOf.ker_d_zero_eq_range_aug (p ≫ πZ)
        (rowCoverOf p πZ K K' τ)).le
      (LinearMap.mem_ker.mpr <|
        (rowCochainEquiv_comm p πZ K K' τ 0 _).symm.trans <|
          (congrArg _ ((horizontalDiff_uncurry p πZ K K' 0 b c τ).symm.trans
            ((congrFun (congrArg _ (LinearMap.mem_ker.mp hc)) τ).trans
              (congrFun (map_zero _) τ)))).trans (map_zero _)))
    refine ⟨y, funext fun ⟨σ, τ⟩ => ?_⟩
    have hkey := congrArg (V'.presheaf.map (homOfLE (inter_rowCoverOf p πZ K K' τ σ).ge).op).hom
      (congrFun (hy τ) σ)
    rw [Scheme.OrderedAffineCoverOf.aug_apply, rowCochainEquiv_apply, Scheme.TwoAffineOpenCover.res_res,
      Scheme.TwoAffineOpenCover.res_res] at hkey
    exact hkey.trans (res_self' _ _)
  · refine (bicomplexTermUncurryVariant p πZ K K' 1 b).injective (funext fun τ => ?_)
    refine (horizontalDiff_uncurry p πZ K K' 0 b _ τ).trans
      (((rowCochainEquiv p πZ K K' τ 1).injective ?_).trans (congrFun (map_zero (bicomplexTermUncurryVariant p πZ K K' 1 b)) τ).symm)
    refine (rowCochainEquiv_comm p πZ K K' τ 0 _).trans
      ((congrArg _ (hbridge τ (y τ))).trans ((LinearMap.mem_ker.mp
        ((Scheme.OrderedAffineCoverOf.ker_d_zero_eq_range_aug (p ≫ πZ) _).ge ⟨y τ, rfl⟩)).trans
        (map_zero (rowCochainEquiv p πZ K K' τ 1)).symm))

theorem biAug_injective (b : ℕ) : Function.Injective (biAug p πZ K K' b) := by
  letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  intro y₁ y₂ hy
  refine funext fun τ => Scheme.OrderedAffineCoverOf.aug_injective (p ≫ πZ) (rowCoverOf p πZ K K' τ) (funext fun σ => ?_)
  have key := congrArg (V'.presheaf.map (homOfLE (inter_rowCoverOf p πZ K K' τ σ).le).op).hom (congrFun hy (σ, τ))
  rw [biAug_apply, biAug_apply, Scheme.TwoAffineOpenCover.res_res, Scheme.TwoAffineOpenCover.res_res] at key
  exact key

end Rows

end AlgebraicGeometry.OModulePresheaf.Leray

end

open _root_.AlgebraicGeometry.OModulePresheaf.Leray _root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_Leray_rows_exact.AlgebraicGeometry.OModulePresheaf.Leray in

theorem solution
    {R : Type u} [CommRing R] {V' Z : Scheme.{u}} (p : V' ⟶ Z) (πZ : Z ⟶ Spec (.of R))
    [IsSeparated πZ] [IsSeparated (p ≫ πZ)] (K : Z.OrderedAffineCover) (K' : V'.OrderedAffineCover) :
    (∀ a b : ℕ, LinearMap.ker ((OModulePresheaf.Leray.LerayDoubleComplex p πZ K K').dH (a + 1) b)
        ≤ LinearMap.range ((OModulePresheaf.Leray.LerayDoubleComplex p πZ K K').dH a b)) ∧
      (∀ b : ℕ, LinearMap.ker ((OModulePresheaf.Leray.LerayDoubleComplex p πZ K K').dH 0 b)
        = LinearMap.range (OModulePresheaf.Leray.biAug p πZ K K' b)) ∧
      ∀ b : ℕ, Function.Injective (OModulePresheaf.Leray.biAug p πZ K K' b) :=
  ⟨leray_ker_horizontalDiff_succ_le_range p πZ K K', leray_ker_horizontalDiff_zero_eq_range_augmentation p πZ K K', biAug_injective p πZ K K'⟩
end S_AlgebraicGeometry_OModulePresheaf_Leray_rows_exact
end FermatProofs
end
section

universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.OModulePresheaf.Leray.rows_exact
    {R : Type u} [CommRing R] {V' Z : Scheme.{u}} (p : V' ⟶ Z) (πZ : Z ⟶ Spec (.of R))
    [IsSeparated πZ] [IsSeparated (p ≫ πZ)] (K : Z.OrderedAffineCover) (K' : V'.OrderedAffineCover) :
    (∀ a b : ℕ, LinearMap.ker ((OModulePresheaf.Leray.LerayDoubleComplex p πZ K K').dH (a + 1) b)
        ≤ LinearMap.range ((OModulePresheaf.Leray.LerayDoubleComplex p πZ K K').dH a b)) ∧
      (∀ b : ℕ, LinearMap.ker ((OModulePresheaf.Leray.LerayDoubleComplex p πZ K K').dH 0 b)
        = LinearMap.range (OModulePresheaf.Leray.biAug p πZ K K' b)) ∧
      ∀ b : ℕ, Function.Injective (OModulePresheaf.Leray.biAug p πZ K K' b) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_Leray_rows_exact.solution
end
