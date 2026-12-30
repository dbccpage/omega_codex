import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.CanonicalMapToProj
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.ProjPresentation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.Functor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SectionRing.Dehomogenization
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.UnionMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SectionRing.SectionExtension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SectionRing.PowerKillsVanishingSection
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SectionRing.NilpotentOfEmptyBasicOpen
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SectionRing.BasicOpenPreimageAffine
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SectionRing.CanonicalToProjCompProjMap
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SectionRing.CanonicalToProjCommSquare
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Proj.BasicOpenMul
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.SectionRing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SectionRing.Existence
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SectionRing.ProjBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafDescent.EffectiveOfCocycle
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.BaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.GradedRings.TensorProductBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Subalgebras.GradingBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SectionRing.BaseChangeIncludeLeft
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SectionRing.BaseChangeIncludeRight
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SectionRing.CocycleCondition
section
namespace FermatProofs.S_Module_FaithfullyFlat_isBaseChange_eqLocus_of_descentDatum

set_option autoImplicit false

open TensorProduct

namespace FaithfullyFlatModuleDescent

universe u v w

section Defs

variable {A : Type u} [CommRing A] {B : Type v} [CommRing B] [Algebra A B]
  {N : Type w} [AddCommGroup N] [Module B N] [Module A N] [IsScalarTower A B N]
  (φ : N ⊗[A] B ≃ₗ[A] B ⊗[A] N)

noncomputable def δ : N →ₗ[A] B ⊗[A] N :=
  (φ : N ⊗[A] B →ₗ[A] B ⊗[A] N) ∘ₗ (TensorProduct.mk A N B).flip 1

variable (A B N) in

noncomputable def ι : N →ₗ[A] B ⊗[A] N := TensorProduct.mk A B N 1

noncomputable def Msub : Submodule A N := LinearMap.eqLocus (δ φ) (ι A B N)

theorem δ_apply (n : N) : δ φ n = φ (n ⊗ₜ 1) := rfl

theorem ι_apply (n : N) : ι A B N n = (1 : B) ⊗ₜ[A] n := rfl

theorem mem_descentSubmodule_iff_tmul_one {n : N} : n ∈ Msub φ ↔ φ (n ⊗ₜ 1) = 1 ⊗ₜ n := Iff.rfl

theorem δ_smul_of_mem (hφ₁ : ∀ (b : B) (x : N ⊗[A] B), φ (b • x) = b • φ x)
    {m : N} (hm : m ∈ Msub φ) (b : B) : δ φ (b • m) = b ⊗ₜ m := by
  rw [δ_apply, show (b • m) ⊗ₜ[A] (1 : B) = b • (m ⊗ₜ[A] (1 : B)) from
    (TensorProduct.smul_tmul' b m (1 : B)).symm, hφ₁, (mem_descentSubmodule_iff_tmul_one φ).mp hm, TensorProduct.smul_tmul',
    smul_eq_mul, mul_one]

theorem lTensor_δ_δ
    (hcoc : (φ : N ⊗[A] B →ₗ[A] B ⊗[A] N).lTensor B ∘ₗ (TensorProduct.assoc A B N B).toLinearMap ∘ₗ
        (φ : N ⊗[A] B →ₗ[A] B ⊗[A] N).rTensor B =
      (TensorProduct.comm A N B).toLinearMap.lTensor B ∘ₗ (TensorProduct.assoc A B N B).toLinearMap ∘ₗ
        (φ : N ⊗[A] B →ₗ[A] B ⊗[A] N).rTensor B ∘ₗ (TensorProduct.assoc A N B B).symm.toLinearMap ∘ₗ
        (TensorProduct.comm A B B).toLinearMap.lTensor N ∘ₗ (TensorProduct.assoc A N B B).toLinearMap)
    (n : N) : (δ φ).lTensor B (δ φ n) = (ι A B N).lTensor B (δ φ n) := by
  have h := LinearMap.congr_fun hcoc ((n ⊗ₜ[A] (1 : B)) ⊗ₜ[A] (1 : B))
  have e1 : ∀ z : B ⊗[A] N, (φ : N ⊗[A] B →ₗ[A] B ⊗[A] N).lTensor B
      (TensorProduct.assoc A B N B (z ⊗ₜ (1 : B))) = (δ φ).lTensor B z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [add_tmul, map_add, hx, hy]
    | tmul b n' => simp [δ_apply]
  have e2 : ∀ z : B ⊗[A] N, (TensorProduct.comm A N B).toLinearMap.lTensor B
      (TensorProduct.assoc A B N B (z ⊗ₜ (1 : B))) = (ι A B N).lTensor B z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [add_tmul, map_add, hx, hy]
    | tmul b n' => simp [ι_apply]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
    TensorProduct.assoc_tmul, TensorProduct.comm_tmul, TensorProduct.assoc_symm_tmul] at h
  rw [e1, e2] at h
  exact h

theorem tmul_one_injective [Module.FaithfullyFlat A B] :
    Function.Injective (fun n : N => n ⊗ₜ[A] (1 : B)) := by

  let g : N →ₗ[A] N ⊗[A] B := (TensorProduct.mk A N B).flip 1
  have hg : ⇑g = fun n : N => n ⊗ₜ[A] (1 : B) := rfl
  rw [← hg]
  let r : B ⊗[A] (N ⊗[A] B) →ₗ[A] B ⊗[A] N :=
    (LinearMap.mul' A B).rTensor N ∘ₗ (TensorProduct.assoc A B B N).symm.toLinearMap ∘ₗ
      (TensorProduct.comm A N B).toLinearMap.lTensor B
  have hr : ∀ z, r (g.lTensor B z) = z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul b n => simp [r, g]
  have hinj : Function.Injective (g.lTensor B) := Function.LeftInverse.injective hr
  letI : AddCommGroup (N ⊗[A] B) := inferInstance
  exact (Module.FaithfullyFlat.lTensor_injective_iff_injective A B g).mp hinj

end Defs

section Main

variable {A : Type u} [CommRing A] (B : Type v) [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B]
  {N : Type w} [AddCommGroup N] [Module B N] [Module A N] [IsScalarTower A B N]
  (φ : N ⊗[A] B ≃ₗ[A] B ⊗[A] N)

theorem isBaseChange_descentSubmodule (hφ₁ : ∀ (b : B) (x : N ⊗[A] B), φ (b • x) = b • φ x)
    (hcoc : (φ : N ⊗[A] B →ₗ[A] B ⊗[A] N).lTensor B ∘ₗ (TensorProduct.assoc A B N B).toLinearMap ∘ₗ
        (φ : N ⊗[A] B →ₗ[A] B ⊗[A] N).rTensor B =
      (TensorProduct.comm A N B).toLinearMap.lTensor B ∘ₗ (TensorProduct.assoc A B N B).toLinearMap ∘ₗ
        (φ : N ⊗[A] B →ₗ[A] B ⊗[A] N).rTensor B ∘ₗ (TensorProduct.assoc A N B B).symm.toLinearMap ∘ₗ
        (TensorProduct.comm A B B).toLinearMap.lTensor N ∘ₗ (TensorProduct.assoc A N B B).toLinearMap) :
    IsBaseChange B (Msub φ).subtype := by
  let θ : B ⊗[A] Msub φ →ₗ[B] N := (Msub φ).subtype.liftBaseChange B
  let κ : B ⊗[A] Msub φ →ₗ[A] B ⊗[A] N := (Msub φ).subtype.lTensor B
  have hδθ : ∀ y, δ φ (θ y) = κ y := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul b m =>
      simp only [θ, κ, LinearMap.liftBaseChange_tmul, LinearMap.lTensor_tmul, Submodule.subtype_apply]
      exact δ_smul_of_mem φ hφ₁ m.2 b
  have hκ : Function.Injective κ :=
    Module.Flat.lTensor_preserves_injective_linearMap _ (Msub φ).injective_subtype
  have hδ : Function.Injective (δ φ) := φ.injective.comp tmul_one_injective
  have hθ : Function.Bijective θ := by
    constructor
    · intro y₁ y₂ h
      apply hκ
      rw [← hδθ, ← hδθ, h]
    · intro n

      have hmem : δ φ n ∈ LinearMap.eqLocus (TensorProduct.AlgebraTensorModule.lTensor A B (δ φ))
          (TensorProduct.AlgebraTensorModule.lTensor A B (ι A B N)) := by
        change TensorProduct.AlgebraTensorModule.lTensor A B (δ φ) (δ φ n) =
          TensorProduct.AlgebraTensorModule.lTensor A B (ι A B N) (δ φ n)
        have := lTensor_δ_δ φ hcoc n
        convert this using 1 <;> rfl
      rw [Module.Flat.eqLocus_lTensor_eq] at hmem
      obtain ⟨y, hy⟩ := hmem
      refine ⟨y, hδ ?_⟩
      rw [hδθ]
      convert hy using 1
      rfl
  refine IsBaseChange.of_equiv (LinearEquiv.ofBijective θ hθ) fun m => ?_
  simp [θ, LinearMap.liftBaseChange_tmul]

theorem φ_tmul_of_mem (hφ₁ : ∀ (b : B) (x : N ⊗[A] B), φ (b • x) = b • φ x)
    (hφ₂ : ∀ (b : B) (x : N ⊗[A] B),
      φ ((LinearMap.mulLeft A b).lTensor N x) = (DistribSMul.toLinearMap A N b).lTensor B (φ x))
    (b b' : B) (m : N) (hm : φ (m ⊗ₜ 1) = 1 ⊗ₜ m) :
    φ ((b • m) ⊗ₜ[A] b') = b ⊗ₜ[A] (b' • m) := by
  have h1 : (b • m) ⊗ₜ[A] b' = (LinearMap.mulLeft A b').lTensor N ((b • m) ⊗ₜ[A] (1 : B)) := by
    simp
  rw [h1, hφ₂, ← δ_apply, δ_smul_of_mem φ hφ₁ hm, LinearMap.lTensor_tmul, DistribSMul.toLinearMap_apply]

end Main

end FaithfullyFlatModuleDescent

namespace CanonicalDescentDatum

universe u v w

variable {A : Type u} [CommRing A] (B : Type v) [CommRing B] [Algebra A B]

structure IsDescentDatum {N : Type w} [AddCommGroup N] [Module B N] [Module A N]
    [IsScalarTower A B N] (φ : N ⊗[A] B ≃ₗ[A] B ⊗[A] N) : Prop where
  left : ∀ (b : B) (x : N ⊗[A] B), φ (b • x) = b • φ x
  right : ∀ (b : B) (x : N ⊗[A] B),
    φ ((LinearMap.mulLeft A b).lTensor N x) = (DistribSMul.toLinearMap A N b).lTensor B (φ x)
  cocycle :
    (φ : N ⊗[A] B →ₗ[A] B ⊗[A] N).lTensor B ∘ₗ (TensorProduct.assoc A B N B).toLinearMap ∘ₗ
        (φ : N ⊗[A] B →ₗ[A] B ⊗[A] N).rTensor B =
      (TensorProduct.comm A N B).toLinearMap.lTensor B ∘ₗ (TensorProduct.assoc A B N B).toLinearMap ∘ₗ
        (φ : N ⊗[A] B →ₗ[A] B ⊗[A] N).rTensor B ∘ₗ (TensorProduct.assoc A N B B).symm.toLinearMap ∘ₗ
        (TensorProduct.comm A B B).toLinearMap.lTensor N ∘ₗ (TensorProduct.assoc A N B B).toLinearMap

variable (M₀ : Type w) [AddCommGroup M₀] [Module A M₀]

noncomputable def canonical : (B ⊗[A] M₀) ⊗[A] B ≃ₗ[A] B ⊗[A] (B ⊗[A] M₀) :=
  TensorProduct.assoc A B M₀ B ≪≫ₗ (TensorProduct.comm A M₀ B).lTensor B

theorem canonical_tmul (b b' : B) (m : M₀) :
    canonical (A := A) B M₀ ((b ⊗ₜ m) ⊗ₜ b') = b ⊗ₜ (b' ⊗ₜ m) := rfl

theorem isDescentDatum_canonical : IsDescentDatum B (canonical (A := A) B M₀) where
  left b x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
    | tmul z b' =>
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [smul_add, add_tmul, map_add, hx, hy]
      | tmul c m =>
        rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, canonical_tmul,
          canonical_tmul, TensorProduct.smul_tmul', smul_eq_mul]
  right b x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
    | tmul z b' =>
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [smul_add, add_tmul, map_add, hx, hy]
      | tmul c m =>
        rw [LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, canonical_tmul, canonical_tmul,
          LinearMap.lTensor_tmul, DistribSMul.toLinearMap_apply, TensorProduct.smul_tmul',
          smul_eq_mul]
  cocycle := by
    apply TensorProduct.ext'
    intro z b''
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [add_tmul, map_add, hx, hy]
    | tmul w b' =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [add_tmul, map_add, hx, hy]
      | tmul b m =>
        simp [canonical_tmul]

end CanonicalDescentDatum

universe u v w

theorem solution
    {A : Type u} [CommRing A] (B : Type v) [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B]
    {N : Type w} [AddCommGroup N] [Module B N] [Module A N] [IsScalarTower A B N]
    (φ : TensorProduct A N B ≃ₗ[A] TensorProduct A B N)
    (hφ₁ : ∀ (b : B) (x : TensorProduct A N B), φ (b • x) = b • φ x)
    (hφ₂ : ∀ (b : B) (x : TensorProduct A N B),
      φ ((LinearMap.mulLeft A b).lTensor N x) = (DistribSMul.toLinearMap A N b).lTensor B (φ x))
    (hcocycle :
      (φ : TensorProduct A N B →ₗ[A] TensorProduct A B N).lTensor B ∘ₗ
          (TensorProduct.assoc A B N B).toLinearMap ∘ₗ
          (φ : TensorProduct A N B →ₗ[A] TensorProduct A B N).rTensor B =
        (TensorProduct.comm A N B).toLinearMap.lTensor B ∘ₗ
          (TensorProduct.assoc A B N B).toLinearMap ∘ₗ
          (φ : TensorProduct A N B →ₗ[A] TensorProduct A B N).rTensor B ∘ₗ
          (TensorProduct.assoc A N B B).symm.toLinearMap ∘ₗ
          (TensorProduct.comm A B B).toLinearMap.lTensor N ∘ₗ
          (TensorProduct.assoc A N B B).toLinearMap) :
    IsBaseChange B (LinearMap.eqLocus
        ((φ : TensorProduct A N B →ₗ[A] TensorProduct A B N) ∘ₗ (TensorProduct.mk A N B).flip 1)
        (TensorProduct.mk A B N 1)).subtype ∧
      ∀ (b b' : B) (m : N), φ (m ⊗ₜ[A] 1) = 1 ⊗ₜ[A] m →
        φ ((b • m) ⊗ₜ[A] b') = b ⊗ₜ[A] (b' • m) :=
  ⟨FaithfullyFlatModuleDescent.isBaseChange_descentSubmodule B φ hφ₁ hcocycle,
    fun b b' m hm => FaithfullyFlatModuleDescent.φ_tmul_of_mem B φ hφ₁ hφ₂ b b' m hm⟩
end S_Module_FaithfullyFlat_isBaseChange_eqLocus_of_descentDatum
end FermatProofs
end
section

universe u v w
theorem Module.FaithfullyFlat.isBaseChange_eqLocus_of_descentDatum
    {A : Type u} [CommRing A] (B : Type v) [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B]
    {N : Type w} [AddCommGroup N] [Module B N] [Module A N] [IsScalarTower A B N]
    (φ : TensorProduct A N B ≃ₗ[A] TensorProduct A B N)
    (hφ₁ : ∀ (b : B) (x : TensorProduct A N B), φ (b • x) = b • φ x)
    (hφ₂ : ∀ (b : B) (x : TensorProduct A N B),
      φ ((LinearMap.mulLeft A b).lTensor N x) = (DistribSMul.toLinearMap A N b).lTensor B (φ x))
    (hcocycle :
      (φ : TensorProduct A N B →ₗ[A] TensorProduct A B N).lTensor B ∘ₗ
          (TensorProduct.assoc A B N B).toLinearMap ∘ₗ
          (φ : TensorProduct A N B →ₗ[A] TensorProduct A B N).rTensor B =
        (TensorProduct.comm A N B).toLinearMap.lTensor B ∘ₗ
          (TensorProduct.assoc A B N B).toLinearMap ∘ₗ
          (φ : TensorProduct A N B →ₗ[A] TensorProduct A B N).rTensor B ∘ₗ
          (TensorProduct.assoc A N B B).symm.toLinearMap ∘ₗ
          (TensorProduct.comm A B B).toLinearMap.lTensor N ∘ₗ
          (TensorProduct.assoc A N B B).toLinearMap) :
    IsBaseChange B (LinearMap.eqLocus
        ((φ : TensorProduct A N B →ₗ[A] TensorProduct A B N) ∘ₗ (TensorProduct.mk A N B).flip 1)
        (TensorProduct.mk A B N 1)).subtype ∧
      ∀ (b b' : B) (m : N), φ (m ⊗ₜ[A] 1) = 1 ⊗ₜ[A] m →
        φ ((b • m) ⊗ₜ[A] b') = b ⊗ₜ[A] (b' • m) := by p2m_exact_reverting @_root_.FermatProofs.S_Module_FaithfullyFlat_isBaseChange_eqLocus_of_descentDatum.solution
end
section
namespace FermatProofs.S_Algebra_bijective_tensorProduct_equalizer_of_faithfullyFlat_of_cocycle

set_option autoImplicit false

universe u

open TensorProduct Algebra.TensorProduct

set_option maxHeartbeats 6400000 in
set_option synthInstance.maxHeartbeats 800000 in
theorem solution
    {S : Type u} [CommRing S] (S' : Type u) [CommRing S'] [Algebra S S'] [Module.FaithfullyFlat S S']
    (A' : Type u) [CommRing A'] [Algebra S A'] [Algebra S' A'] [IsScalarTower S S' A']
    (𝒜' : ℕ → Submodule S' A') [GradedAlgebra 𝒜']
    (φ : A' ⊗[S] S' ≃ₐ[S] S' ⊗[S] A')

    (hφlin : φ.toAlgHom.comp (Algebra.TensorProduct.map (IsScalarTower.toAlgHom S S' A') (AlgHom.id S S')) =
      Algebra.TensorProduct.map (AlgHom.id S S') (IsScalarTower.toAlgHom S S' A'))

    (hφdeg : ∀ (n : ℕ) (a : A'), a ∈ 𝒜' n → ∀ t : S',
      φ (a ⊗ₜ t) ∈ ((𝒜' n).restrictScalars S).baseChange S')

    (hφcoc : (Algebra.TensorProduct.map (AlgHom.id S S') φ.toAlgHom).comp
        ((Algebra.TensorProduct.assoc S S S S' A' S').toAlgHom.comp
          (Algebra.TensorProduct.map φ.toAlgHom (AlgHom.id S S'))) =
      (Algebra.TensorProduct.map (AlgHom.id S S') (Algebra.TensorProduct.comm S A' S').toAlgHom).comp
        ((Algebra.TensorProduct.assoc S S S S' A' S').toAlgHom.comp
          ((Algebra.TensorProduct.map φ.toAlgHom (AlgHom.id S S')).comp
            ((Algebra.TensorProduct.assoc S S S A' S' S').symm.toAlgHom.comp
              ((Algebra.TensorProduct.map (AlgHom.id S A') (Algebra.TensorProduct.comm S S' S').toAlgHom).comp
                (Algebra.TensorProduct.assoc S S S A' S' S').toAlgHom)))))
    :
    let A : Subalgebra S A' :=
      AlgHom.equalizer (φ.toAlgHom.comp (Algebra.TensorProduct.includeLeft : A' →ₐ[S] A' ⊗[S] S'))
        (Algebra.TensorProduct.includeRight : A' →ₐ[S] S' ⊗[S] A')
    Function.Bijective (Algebra.TensorProduct.lift (IsScalarTower.toAlgHom S S' A') A.val (fun s a => Commute.all _ _)) ∧
      (∀ a ∈ A, ∀ n : ℕ, (DirectSum.decompose 𝒜' a n : A') ∈ A) := by
  intro A
  classical

  set φL : A' ⊗[S] S' ≃ₗ[S] S' ⊗[S] A' := φ.toLinearEquiv with hφL
  have φL_apply : ∀ x, φL x = φ x := fun _ => rfl

  have hlin : ∀ (s t : S'), φ (algebraMap S' A' s ⊗ₜ[S] t) = s ⊗ₜ[S] algebraMap S' A' t := by
    intro s t
    have := AlgHom.congr_fun hφlin (s ⊗ₜ[S] t)
    simpa [Algebra.TensorProduct.map_tmul] using this

  have hleft : ∀ (s : S') (y : S' ⊗[S] A'), (s ⊗ₜ[S] (1 : A')) * y = s • y := by
    intro s y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul t a => rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, TensorProduct.smul_tmul', smul_eq_mul]
    | add y z hy hz => rw [mul_add, hy, hz, smul_add]
  have hright : ∀ (b : S') (y : S' ⊗[S] A'),
      ((1 : S') ⊗ₜ[S] algebraMap S' A' b) * y = (DistribSMul.toLinearMap S A' b).lTensor S' y := by
    intro b y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul t a => rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, LinearMap.lTensor_tmul]; simp [Algebra.smul_def]
    | add y z hy hz => rw [mul_add, hy, hz, map_add]

  have hφ₁ : ∀ (b : S') (x : A' ⊗[S] S'), φL (b • x) = b • φL x := by
    intro b x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a t =>
      rw [φL_apply, φL_apply, TensorProduct.smul_tmul', Algebra.smul_def,
        show (algebraMap S' A' b * a) ⊗ₜ[S] t = (algebraMap S' A' b ⊗ₜ[S] (1 : S')) * (a ⊗ₜ[S] t) by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul],
        map_mul, hlin, map_one, hleft]
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

  have hφ₂ : ∀ (b : S') (x : A' ⊗[S] S'),
      φL ((LinearMap.mulLeft S b).lTensor A' x) = (DistribSMul.toLinearMap S A' b).lTensor S' (φL x) := by
    intro b x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a t =>
      rw [LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, φL_apply, φL_apply,
        show a ⊗ₜ[S] (b * t) = ((1 : A') ⊗ₜ[S] b) * (a ⊗ₜ[S] t) by rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul],
        map_mul, show (1 : A') = algebraMap S' A' 1 from (map_one _).symm, hlin, ← hright]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

  have agree_mapL : ∀ w : S' ⊗[S] (A' ⊗[S] S'),
      Algebra.TensorProduct.map (AlgHom.id S S') φ.toAlgHom w = (φL : A' ⊗[S] S' →ₗ[S] S' ⊗[S] A').lTensor S' w := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul s v => rw [Algebra.TensorProduct.map_tmul, LinearMap.lTensor_tmul]; rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have agree_mapR : ∀ w : (A' ⊗[S] S') ⊗[S] S',
      Algebra.TensorProduct.map φ.toAlgHom (AlgHom.id S S') w = (φL : A' ⊗[S] S' →ₗ[S] S' ⊗[S] A').rTensor S' w := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul v s => rw [Algebra.TensorProduct.map_tmul, LinearMap.rTensor_tmul]; rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have agree_commL : ∀ w : S' ⊗[S] (A' ⊗[S] S'),
      Algebra.TensorProduct.map (AlgHom.id S S') (Algebra.TensorProduct.comm S A' S').toAlgHom w =
        (TensorProduct.comm S A' S').toLinearMap.lTensor S' w := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul s v => rw [Algebra.TensorProduct.map_tmul, LinearMap.lTensor_tmul]; congr 1
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have agree_commN : ∀ w : A' ⊗[S] (S' ⊗[S] S'),
      Algebra.TensorProduct.map (AlgHom.id S A') (Algebra.TensorProduct.comm S S' S').toAlgHom w =
        (TensorProduct.comm S S' S').toLinearMap.lTensor A' w := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul a v => rw [Algebra.TensorProduct.map_tmul, LinearMap.lTensor_tmul]; congr 1
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have agree_assoc1 : ∀ w : (S' ⊗[S] A') ⊗[S] S',
      (Algebra.TensorProduct.assoc S S S S' A' S') w = (TensorProduct.assoc S S' A' S') w := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul v s =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | tmul t a => rfl
      | add x y hx hy => rw [TensorProduct.add_tmul, map_add, map_add, hx, hy]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have agree_assoc2 : ∀ w : (A' ⊗[S] S') ⊗[S] S',
      (Algebra.TensorProduct.assoc S S S A' S' S') w = (TensorProduct.assoc S A' S' S') w := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul v s =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | tmul a t => rfl
      | add x y hx hy => rw [TensorProduct.add_tmul, map_add, map_add, hx, hy]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have agree_assoc2s : ∀ w : A' ⊗[S] (S' ⊗[S] S'),
      (Algebra.TensorProduct.assoc S S S A' S' S').symm w = (TensorProduct.assoc S A' S' S').symm w := by
    intro w
    apply (Algebra.TensorProduct.assoc S S S A' S' S').injective
    rw [AlgEquiv.apply_symm_apply, agree_assoc2, LinearEquiv.apply_symm_apply]

  have hcoc :
      (φL : A' ⊗[S] S' →ₗ[S] S' ⊗[S] A').lTensor S' ∘ₗ
          (TensorProduct.assoc S S' A' S').toLinearMap ∘ₗ
          (φL : A' ⊗[S] S' →ₗ[S] S' ⊗[S] A').rTensor S' =
        (TensorProduct.comm S A' S').toLinearMap.lTensor S' ∘ₗ
          (TensorProduct.assoc S S' A' S').toLinearMap ∘ₗ
          (φL : A' ⊗[S] S' →ₗ[S] S' ⊗[S] A').rTensor S' ∘ₗ
          (TensorProduct.assoc S A' S' S').symm.toLinearMap ∘ₗ
          (TensorProduct.comm S S' S').toLinearMap.lTensor A' ∘ₗ
          (TensorProduct.assoc S A' S' S').toLinearMap := by
    apply LinearMap.ext
    intro w
    have key := AlgHom.congr_fun hφcoc w
    simp only [AlgHom.coe_comp, Function.comp_apply, AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe] at key
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
    rw [← agree_mapR, ← agree_assoc1, ← agree_mapL, ← agree_assoc2, ← agree_commN, ← agree_assoc2s, ← agree_mapR,
      ← agree_assoc1, ← agree_commL]
    exact key

  obtain ⟨hbc, -⟩ := Module.FaithfullyFlat.isBaseChange_eqLocus_of_descentDatum S' φL hφ₁ hφ₂ hcoc
  have hEq : LinearMap.eqLocus ((φL : A' ⊗[S] S' →ₗ[S] S' ⊗[S] A') ∘ₗ (TensorProduct.mk S A' S').flip 1)
      (TensorProduct.mk S S' A' 1) = A.toSubmodule := by
    ext a
    simp only [LinearMap.mem_eqLocus, LinearMap.coe_comp, Function.comp_apply, LinearMap.flip_apply,
      TensorProduct.mk_apply, Subalgebra.mem_toSubmodule]
    show φ (a ⊗ₜ[S] 1) = (1 : S') ⊗ₜ[S] a ↔ a ∈ A
    rw [AlgHom.mem_equalizer]
    rfl
  rw [hEq] at hbc
  refine ⟨?_, ?_⟩
  ·
    have hfun : ∀ x : S' ⊗[S] ↥A,
        Algebra.TensorProduct.lift (IsScalarTower.toAlgHom S S' A') A.val (fun s a => Commute.all _ _) x = hbc.equiv x := by
      intro x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul s a =>
        rw [Algebra.TensorProduct.lift_tmul]
        erw [IsBaseChange.equiv_tmul]
        rw [Algebra.smul_def]
        rfl
      | add x y hx hy => rw [map_add, hx, hy]; erw [map_add]
    have : (Algebra.TensorProduct.lift (IsScalarTower.toAlgHom S S' A') A.val (fun s a => Commute.all _ _) :
        S' ⊗[S] ↥A → A') = hbc.equiv := funext hfun
    rw [this]
    exact hbc.equiv.bijective
  ·
    intro a ha n

    let π : A' →ₗ[S] A' :=
      { toFun := fun x => (DirectSum.decompose 𝒜' x n : A')
        map_add' := fun x y => by simp [DirectSum.decompose_add]
        map_smul' := fun s x => by
          rw [RingHom.id_apply, ← IsScalarTower.algebraMap_smul S' s x, ← IsScalarTower.algebraMap_smul S' s]
          rw [DirectSum.decompose_smul]; rfl }
    have hπ : ∀ x, π x = (DirectSum.decompose 𝒜' x n : A') := fun _ => rfl

    have hπm : ∀ (m : ℕ) (y : S' ⊗[S] A'), y ∈ ((𝒜' m).restrictScalars S).baseChange S' →
        π.baseChange S' y = if m = n then y else 0 := by
      intro m y hy
      rw [Submodule.baseChange_eq_span] at hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨x, hx, rfl⟩ := hy
        replace hx : x ∈ 𝒜' m := hx
        rw [TensorProduct.mk_apply, LinearMap.baseChange_tmul, hπ]
        by_cases hmn : m = n
        · subst hmn; rw [if_pos rfl, DirectSum.decompose_of_mem_same 𝒜' hx]
        · rw [if_neg hmn, DirectSum.decompose_of_mem_ne 𝒜' hx hmn, TensorProduct.tmul_zero]
      | zero => simp
      | add y z _ _ hy hz => rw [map_add, hy, hz]; split_ifs <;> simp
      | smul s y _ hy => rw [map_smul, hy]; split_ifs <;> simp

    have hinv : φ (a ⊗ₜ[S] 1) = (1 : S') ⊗ₜ[S] a := (AlgHom.mem_equalizer _ _ a).mp ha
    have hsum : a = ∑ m ∈ (DirectSum.decompose 𝒜' a).support, (DirectSum.decompose 𝒜' a m : A') :=
      (DirectSum.sum_support_decompose 𝒜' a).symm
    have hL : π.baseChange S' (φ (a ⊗ₜ[S] 1)) = φ ((DirectSum.decompose 𝒜' a n : A') ⊗ₜ[S] 1) := by
      conv_lhs => rw [hsum]
      rw [TensorProduct.sum_tmul, map_sum, map_sum]
      rw [Finset.sum_congr rfl (fun m _ => hπm m _ (hφdeg m _ (Subtype.mem _) 1))]
      rw [Finset.sum_ite_eq']
      split_ifs with hn
      · rfl
      · rw [DFinsupp.notMem_support_iff.mp hn]; simp
    have hR : π.baseChange S' ((1 : S') ⊗ₜ[S] a) = (1 : S') ⊗ₜ[S] (DirectSum.decompose 𝒜' a n : A') := by
      rw [LinearMap.baseChange_tmul, hπ]
    apply (AlgHom.mem_equalizer _ _ _).mpr
    show φ ((DirectSum.decompose 𝒜' a n : A') ⊗ₜ[S] 1) = (1 : S') ⊗ₜ[S] (DirectSum.decompose 𝒜' a n : A')
    rw [← hL, ← hR, hinv]
end S_Algebra_bijective_tensorProduct_equalizer_of_faithfullyFlat_of_cocycle
end FermatProofs
end
section

set_option autoImplicit false

universe u

open TensorProduct Algebra.TensorProduct

theorem Algebra.bijective_tensorProduct_equalizer_of_faithfullyFlat_of_cocycle
    {S : Type u} [CommRing S] (S' : Type u) [CommRing S'] [Algebra S S'] [Module.FaithfullyFlat S S']
    (A' : Type u) [CommRing A'] [Algebra S A'] [Algebra S' A'] [IsScalarTower S S' A']
    (𝒜' : ℕ → Submodule S' A') [GradedAlgebra 𝒜']
    (φ : A' ⊗[S] S' ≃ₐ[S] S' ⊗[S] A')

    (hφlin : φ.toAlgHom.comp (Algebra.TensorProduct.map (IsScalarTower.toAlgHom S S' A') (AlgHom.id S S')) =
      Algebra.TensorProduct.map (AlgHom.id S S') (IsScalarTower.toAlgHom S S' A'))

    (hφdeg : ∀ (n : ℕ) (a : A'), a ∈ 𝒜' n → ∀ t : S',
      φ (a ⊗ₜ t) ∈ ((𝒜' n).restrictScalars S).baseChange S')

    (hφcoc : (Algebra.TensorProduct.map (AlgHom.id S S') φ.toAlgHom).comp
        ((Algebra.TensorProduct.assoc S S S S' A' S').toAlgHom.comp
          (Algebra.TensorProduct.map φ.toAlgHom (AlgHom.id S S'))) =
      (Algebra.TensorProduct.map (AlgHom.id S S') (Algebra.TensorProduct.comm S A' S').toAlgHom).comp
        ((Algebra.TensorProduct.assoc S S S S' A' S').toAlgHom.comp
          ((Algebra.TensorProduct.map φ.toAlgHom (AlgHom.id S S')).comp
            ((Algebra.TensorProduct.assoc S S S A' S' S').symm.toAlgHom.comp
              ((Algebra.TensorProduct.map (AlgHom.id S A') (Algebra.TensorProduct.comm S S' S').toAlgHom).comp
                (Algebra.TensorProduct.assoc S S S A' S' S').toAlgHom)))))
    :
    let A : Subalgebra S A' :=
      AlgHom.equalizer (φ.toAlgHom.comp (Algebra.TensorProduct.includeLeft : A' →ₐ[S] A' ⊗[S] S'))
        (Algebra.TensorProduct.includeRight : A' →ₐ[S] S' ⊗[S] A')
    Function.Bijective (Algebra.TensorProduct.lift (IsScalarTower.toAlgHom S S' A') A.val (fun s a => Commute.all _ _)) ∧
      (∀ a ∈ A, ∀ n : ℕ, (DirectSum.decompose 𝒜' a n : A') ∈ A) := by p2m_exact_reverting @_root_.FermatProofs.S_Algebra_bijective_tensorProduct_equalizer_of_faithfullyFlat_of_cocycle.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ClosedImmersionBySections_exists_iSup_eq_top_isFrameOn_of_isSectionRing

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules HomogeneousLocalization"

attribute [local instance] MvPolynomial.gradedAlgebra

theorem solution
    {S : Type u} [CommRing S] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of S)) (L : X.Modules)
    (R : Type u) [CommRing R] [Algebra S R] (𝓡 : ℕ → Submodule S R) [GradedAlgebra 𝓡]
    (ι : ∀ n : ℕ, 𝓡 n → Γ(L.tensorPow n, ⊤)) (hR : AlgebraicGeometry.GradedOAlgebra.IsSectionRing f L R 𝓡 ι)
    (hva : Scheme.Modules.ClosedImmersionBySections L f) :
    ∃ (N : ℕ) (τ : Fin (N + 1) → 𝓡 1) (V : Fin (N + 1) → X.Opens),
      (⨆ i, V i) = ⊤ ∧ ∀ i, AlgebraicGeometry.Scheme.Modules.IsFrameOn (ι 1 (τ i)) (V i) := by
  obtain ⟨N, 𝔓, -⟩ := hva
  have hsurj : ∀ i : Fin (N + 1), ∃ t : 𝓡 1, ι 1 t = (tensorPowOneIso L).symm.hom.app ⊤ (𝔓.σ i) :=
    fun i => (hR.bijective 1).2 _
  choose τ hτ using hsurj
  refine ⟨N, τ, fun i => 𝔓.toProj ⁻¹ᵁ
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) S) (MvPolynomial.X i), ?_, ?_⟩
  · exact 𝔓.toProj.iSup_preimage_eq_top
      (Proj.iSup_basicOpen_eq_top (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) S)
        (fun j => MvPolynomial.X j) (ProjSpace.irrelevant_le_span_X S N))
  · intro i
    rw [hτ i]
    have hfr : IsFrameOn (𝔓.σ i) (𝔓.toProj ⁻¹ᵁ
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) S) (MvPolynomial.X i)) :=
      fun W hWU hWV => 𝔓.frame i W hWV
    exact hfr.map_iso (tensorPowOneIso L).symm
end S_AlgebraicGeometry_Scheme_Modules_ClosedImmersionBySections_exists_iSup_eq_top_isFrameOn_of_isSectionRing
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules HomogeneousLocalization

theorem AlgebraicGeometry.Scheme.Modules.ClosedImmersionBySections.exists_iSup_eq_top_isFrameOn_of_isSectionRing
    {S : Type u} [CommRing S] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of S)) (L : X.Modules)
    (R : Type u) [CommRing R] [Algebra S R] (𝓡 : ℕ → Submodule S R) [GradedAlgebra 𝓡]
    (ι : ∀ n : ℕ, 𝓡 n → Γ(L.tensorPow n, ⊤)) (hR : AlgebraicGeometry.GradedOAlgebra.IsSectionRing f L R 𝓡 ι)
    (hva : Scheme.Modules.ClosedImmersionBySections L f) :
    ∃ (N : ℕ) (τ : Fin (N + 1) → 𝓡 1) (V : Fin (N + 1) → X.Opens),
      (⨆ i, V i) = ⊤ ∧ ∀ i, AlgebraicGeometry.Scheme.Modules.IsFrameOn (ι 1 (τ i)) (V i) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ClosedImmersionBySections_exists_iSup_eq_top_isFrameOn_of_isSectionRing.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsFrameOn_isUnit_of_isFrameOn_smul

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules HomogeneousLocalization"

theorem solution
    {X : Scheme.{u}} {M : X.Modules} {U V W : X.Opens} (s : Γ(M, U))
    (hs : AlgebraicGeometry.Scheme.Modules.IsFrameOn s V) (hWU : W ≤ U) (hWV : W ≤ V) (g : Γ(X, W))
    (hg : AlgebraicGeometry.Scheme.Modules.IsFrameOn (g • M.presheaf.map (homOfLE hWU).op s) W) :
    IsUnit g := by
  have hb := hg (le_refl W) (le_refl W)
  have hid : ∀ t : Γ(M, W), M.presheaf.map (homOfLE (le_refl W)).op t = t := fun t => by
    rw [show (homOfLE (le_refl W)).op = 𝟙 (Opposite.op W) from rfl, CategoryTheory.Functor.map_id]
    rfl
  obtain ⟨g', hg'⟩ := hb.2 (M.presheaf.map (homOfLE hWU).op s)
  dsimp only at hg'
  rw [hid, smul_smul] at hg'
  have h1 : (g' * g) • M.presheaf.map (homOfLE hWU).op s =
      (1 : Γ(X, W)) • M.presheaf.map (homOfLE hWU).op s := by
    rw [hg', one_smul]
  have h2 : g' * g = 1 := (hs hWU hWV).1 h1
  exact isUnit_iff_exists_inv'.2 ⟨g', h2⟩
end S_AlgebraicGeometry_Scheme_Modules_IsFrameOn_isUnit_of_isFrameOn_smul
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules HomogeneousLocalization

theorem AlgebraicGeometry.Scheme.Modules.IsFrameOn.isUnit_of_isFrameOn_smul
    {X : Scheme.{u}} {M : X.Modules} {U V W : X.Opens} (s : Γ(M, U))
    (hs : AlgebraicGeometry.Scheme.Modules.IsFrameOn s V) (hWU : W ≤ U) (hWV : W ≤ V) (g : Γ(X, W))
    (hg : AlgebraicGeometry.Scheme.Modules.IsFrameOn (g • M.presheaf.map (homOfLE hWU).op s) W) :
    IsUnit g := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsFrameOn_isUnit_of_isFrameOn_smul.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Proj_fromOfGlobalSections_appLE_awayToSection_mk_mul_pow

universe u v

open CategoryTheory AlgebraicGeometry HomogeneousLocalization

namespace ToSpecSectionsExt

theorem eq_of_toSpecΓ_comp_eq {X : Scheme.{u}} (U : X.Opens) {B : CommRingCat.{u}}
    (φ₁ φ₂ : B ⟶ Γ(X, U)) (h : U.toSpecΓ ≫ Spec.map φ₁ = U.toSpecΓ ≫ Spec.map φ₂) : φ₁ = φ₂ := by
  have h1 := congrArg Scheme.Hom.appTop h
  simp only [Scheme.Hom.comp_appTop, Scheme.Opens.toSpecΓ_appTop] at h1
  have h2 : (Spec.map φ₁).appTop ≫ (Scheme.ΓSpecIso Γ(X, U)).hom =
      (Spec.map φ₂).appTop ≫ (Scheme.ΓSpecIso Γ(X, U)).hom := by
    have := congrArg (fun q => q ≫ U.topIso.hom) h1
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using this
  rw [Scheme.ΓSpecIso_naturality, Scheme.ΓSpecIso_naturality] at h2
  exact (cancel_epi _).1 h2

end ToSpecSectionsExt

open ToSpecSectionsExt in
theorem solution
    {A : Type u} {σ : Type v} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    {X : Scheme.{u}} (g : A →+* Γ(X, ⊤)) (hg : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map g = ⊤)
    {n : ℕ} (hn : 0 < n) {r : A} (hr : r ∈ 𝒜 n) (k : ℕ) (s : A) (hs : s ∈ 𝒜 (k • n)) :
    (Proj.fromOfGlobalSections 𝒜 g hg).appLE (Proj.basicOpen 𝒜 r) (X.basicOpen (g r))
        (Proj.fromOfGlobalSections_preimage_basicOpen 𝒜 g hg hn hr).ge
        (Proj.awayToSection 𝒜 r (Away.mk 𝒜 hr k s hs)) *
      X.presheaf.map (homOfLE (X.basicOpen_le (g r))).op (g r) ^ k =
    X.presheaf.map (homOfLE (X.basicOpen_le (g r))).op (g s) := by
  classical
  set D : X.Opens := X.basicOpen (g r) with hD

  set ρ : Γ(X, ⊤) →+* Γ(X, D) := (X.presheaf.map (homOfLE (X.basicOpen_le (g r))).op).hom with hρ
  have hu : IsUnit (ρ (g r)) := by
    rw [hρ]
    exact RingedSpace.isUnit_res_basicOpen _ (g r)

  set β : Localization.Away (g r) →+* Γ(X, D) := IsLocalization.Away.lift (g r) hu with hβ
  have hgr : Submonoid.powers r ≤ (Submonoid.powers (g r)).comap g := by
    rw [← Submonoid.map_le_iff_le_comap, Submonoid.map_powers]
  set ψ : Away 𝒜 r →+* Localization.Away (g r) :=
    (IsLocalization.map (M := Submonoid.powers r) (T := Submonoid.powers (g r))
      (Localization.Away (g r)) g hgr).comp (algebraMap (Away 𝒜 r) (Localization.Away r)) with hψ

  have key : Proj.awayToSection 𝒜 r ≫ (Proj.fromOfGlobalSections 𝒜 g hg).appLE (Proj.basicOpen 𝒜 r) D
        (Proj.fromOfGlobalSections_preimage_basicOpen 𝒜 g hg hn hr).ge =
      CommRingCat.ofHom (β.comp ψ) := by
    apply eq_of_toSpecΓ_comp_eq

    rw [Spec.map_comp, ← Category.assoc, Scheme.Opens.toSpecΓ_SpecMap_appLE,
      Proj.fromOfGlobalSections_resLE 𝒜 g hg hn hr, Category.assoc]
    change Proj.toBasicOpenOfGlobalSections 𝒜 g rfl hn hr ≫ Proj.basicOpenToSpec 𝒜 r = _
    rw [← Proj.basicOpenIsoSpec_hom 𝒜 r hr hn]
    simp only [Proj.toBasicOpenOfGlobalSections, Category.assoc, Iso.inv_hom_id, Category.comp_id]

    have Q : D.toSpecΓ ≫ Spec.map (CommRingCat.ofHom β) =
        (X.isoOfEq (X.toSpecΓ_preimage_basicOpen (g r))).inv ≫
          X.toSpecΓ ∣_ PrimeSpectrum.basicOpen (g r) ≫ (basicOpenIsoSpecAway (g r)).hom := by
      rw [← cancel_mono (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) (Localization.Away (g r)))))]
      simp only [Category.assoc, basicOpenIsoSpecAway, IsOpenImmersion.isoOfRangeEq_hom_fac,
        morphismRestrict_ι, Scheme.isoOfEq_inv_ι_assoc]
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hβ, IsLocalization.Away.lift_comp]
      exact Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_top D
    conv_rhs => rw [hψ, CommRingCat.ofHom_comp, Spec.map_comp]
    rw [reassoc_of% Q]

  have hmem : g (r ^ k) ∈ Submonoid.powers (g r) := by
    rw [map_pow]; exact pow_mem (Submonoid.mem_powers _) k
  have key' := congrArg (fun φ : CommRingCat.of (Away 𝒜 r) ⟶ Γ(X, D) => φ (Away.mk 𝒜 hr k s hs)) key
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply] at key'
  have hψv : ψ (Away.mk 𝒜 hr k s hs) =
      IsLocalization.mk' (Localization.Away (g r)) (g s) ⟨g (r ^ k), hmem⟩ := by
    rw [hψ, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, Away.val_mk,
      Localization.mk_eq_mk', IsLocalization.map_mk']
  rw [key', hψv]
  change β _ * ρ (g r) ^ k = ρ (g s)
  have e2 : β (IsLocalization.mk' (Localization.Away (g r)) (g s) ⟨g (r ^ k), hmem⟩) * ρ (g (r ^ k)) =
      ρ (g s) := by
    have e1 := IsLocalization.mk'_spec (Localization.Away (g r)) (g s) ⟨g (r ^ k), hmem⟩
    have := congrArg β e1
    rwa [map_mul, hβ, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at this
  have e3 : ρ (g (r ^ k)) = ρ (g r) ^ k := by rw [map_pow, map_pow]
  rw [e3] at e2
  exact e2
end S_AlgebraicGeometry_Proj_fromOfGlobalSections_appLE_awayToSection_mk_mul_pow
end FermatProofs
end
section

universe u v

open CategoryTheory AlgebraicGeometry HomogeneousLocalization

theorem AlgebraicGeometry.Proj.fromOfGlobalSections_appLE_awayToSection_mk_mul_pow
    {A : Type u} {σ : Type v} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    {X : Scheme.{u}} (g : A →+* Γ(X, ⊤)) (hg : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map g = ⊤)
    {n : ℕ} (hn : 0 < n) {r : A} (hr : r ∈ 𝒜 n) (k : ℕ) (s : A) (hs : s ∈ 𝒜 (k • n)) :
    (Proj.fromOfGlobalSections 𝒜 g hg).appLE (Proj.basicOpen 𝒜 r) (X.basicOpen (g r))
        (Proj.fromOfGlobalSections_preimage_basicOpen 𝒜 g hg hn hr).ge
        (Proj.awayToSection 𝒜 r (Away.mk 𝒜 hr k s hs)) *
      X.presheaf.map (homOfLE (X.basicOpen_le (g r))).op (g r) ^ k =
    X.presheaf.map (homOfLE (X.basicOpen_le (g r))).op (g s) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Proj_fromOfGlobalSections_appLE_awayToSection_mk_mul_pow.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Proj_hom_ext_of_forall_exists_basicOpen

universe u v

open CategoryTheory AlgebraicGeometry HomogeneousLocalization

theorem solution
    {A : Type u} {σ : Type v} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    {W : Scheme.{u}} (a b : W ⟶ Proj 𝒜)
    (h : ∀ w : W, ∃ (n : ℕ) (r : A) (hn : 0 < n) (hr : r ∈ 𝒜 n)
      (e : a ⁻¹ᵁ Proj.basicOpen 𝒜 r = b ⁻¹ᵁ Proj.basicOpen 𝒜 r),
      w ∈ a ⁻¹ᵁ Proj.basicOpen 𝒜 r ∧
        ∀ x : Away 𝒜 r,
          a.appLE (Proj.basicOpen 𝒜 r) (a ⁻¹ᵁ Proj.basicOpen 𝒜 r) le_rfl (Proj.awayToSection 𝒜 r x) =
            b.appLE (Proj.basicOpen 𝒜 r) (a ⁻¹ᵁ Proj.basicOpen 𝒜 r) e.le (Proj.awayToSection 𝒜 r x)) :
    a = b := by
  refine Scheme.hom_ext_of_forall a b fun w => ?_
  obtain ⟨n, r, hn, hr, e, hw, happ⟩ := h w
  refine ⟨a ⁻¹ᵁ Proj.basicOpen 𝒜 r, hw, ?_⟩
  have hsurj : Function.Surjective (Proj.awayToSection 𝒜 r) := by
    rw [← Proj.basicOpenIsoAway_hom 𝒜 r hr hn]
    exact (ConcreteCategory.bijective_of_isIso _).2
  have happLE : a.appLE (Proj.basicOpen 𝒜 r) (a ⁻¹ᵁ Proj.basicOpen 𝒜 r) le_rfl =
      b.appLE (Proj.basicOpen 𝒜 r) (a ⁻¹ᵁ Proj.basicOpen 𝒜 r) e.le := by
    ext x
    obtain ⟨y, rfl⟩ := hsurj x
    exact happ y
  have key : a.resLE (Proj.basicOpen 𝒜 r) (a ⁻¹ᵁ Proj.basicOpen 𝒜 r) le_rfl =
      b.resLE (Proj.basicOpen 𝒜 r) (a ⁻¹ᵁ Proj.basicOpen 𝒜 r) e.le := by
    haveI : IsAffine (Proj.basicOpen 𝒜 r).toScheme := Proj.isAffineOpen_basicOpen 𝒜 r hr hn
    apply ext_of_isAffine
    simp only [Scheme.Hom.appTop, Scheme.Hom.resLE_app_top, happLE]
  have e₁ := Scheme.Hom.resLE_comp_ι a (U := Proj.basicOpen 𝒜 r) (V := a ⁻¹ᵁ Proj.basicOpen 𝒜 r) le_rfl
  have e₂ := Scheme.Hom.resLE_comp_ι b (U := Proj.basicOpen 𝒜 r) (V := a ⁻¹ᵁ Proj.basicOpen 𝒜 r) e.le
  rw [← e₁, ← e₂, key]
end S_AlgebraicGeometry_Proj_hom_ext_of_forall_exists_basicOpen
end FermatProofs
end
section

universe u v

open CategoryTheory AlgebraicGeometry HomogeneousLocalization

theorem AlgebraicGeometry.Proj.hom_ext_of_forall_exists_basicOpen
    {A : Type u} {σ : Type v} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    {W : Scheme.{u}} (a b : W ⟶ Proj 𝒜)
    (h : ∀ w : W, ∃ (n : ℕ) (r : A) (hn : 0 < n) (hr : r ∈ 𝒜 n)
      (e : a ⁻¹ᵁ Proj.basicOpen 𝒜 r = b ⁻¹ᵁ Proj.basicOpen 𝒜 r),
      w ∈ a ⁻¹ᵁ Proj.basicOpen 𝒜 r ∧
        ∀ x : Away 𝒜 r,
          a.appLE (Proj.basicOpen 𝒜 r) (a ⁻¹ᵁ Proj.basicOpen 𝒜 r) le_rfl (Proj.awayToSection 𝒜 r x) =
            b.appLE (Proj.basicOpen 𝒜 r) (a ⁻¹ᵁ Proj.basicOpen 𝒜 r) e.le (Proj.awayToSection 𝒜 r x)) :
    a = b := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Proj_hom_ext_of_forall_exists_basicOpen.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_GradedOAlgebra_IsSectionRing_exists_isCanonicalToProj

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules HomogeneousLocalization"

namespace SectionRingCanonicalToProj

open AlgebraicGeometry.GradedOAlgebra Opposite

variable {X : Scheme.{u}}

theorem op_hom_eq {U V : X.Opens} (i j : op U ⟶ op V) : i = j :=
  Quiver.Hom.unop_inj (Subsingleton.elim _ _)

theorem presheaf_map_congr_apply {U V : X.Opens} (i j : op U ⟶ op V) (x : Γ(X, U)) :
    X.presheaf.map i x = X.presheaf.map j x := by rw [op_hom_eq i j]

theorem presheaf_map_map_apply₃ {U V W : X.Opens} (i : op U ⟶ op V) (j : op V ⟶ op W) (k : op U ⟶ op W) (x : Γ(X, U)) :
    X.presheaf.map j (X.presheaf.map i x) = X.presheaf.map k x := by
  rw [← CategoryTheory.comp_apply, ← Functor.map_comp, op_hom_eq (i ≫ j) k]

theorem Mmap_congr (M : X.Modules) {U V : X.Opens} (i j : op U ⟶ op V) (x : Γ(M, U)) :
    M.presheaf.map i x = M.presheaf.map j x := by rw [op_hom_eq i j]

theorem Mmap_comp (M : X.Modules) {U V W : X.Opens} (i : op U ⟶ op V) (j : op V ⟶ op W) (k : op U ⟶ op W)
    (x : Γ(M, U)) : M.presheaf.map j (M.presheaf.map i x) = M.presheaf.map k x := by
  rw [← CategoryTheory.comp_apply, ← Functor.map_comp, op_hom_eq (i ≫ j) k]

theorem res_chain (U : X.Opens) {D W : (U : Scheme.{u}).Opens} (j : op (⊤ : (U : Scheme.{u}).Opens) ⟶ op D)
    (h : op D ⟶ op W) {W₀ : X.Opens} (i₁ : op (U.ι ''ᵁ W) ⟶ op W₀) (i₂ : op U ⟶ op W₀) (x : Γ(X, U)) :
    X.presheaf.map i₁ ((U : Scheme.{u}).presheaf.map h ((U : Scheme.{u}).presheaf.map j (U.topIso.inv x))) =
      X.presheaf.map i₂ x := by
  change (X.presheaf.map (eqToHom U.ι_image_top).op ≫ X.presheaf.map ((Scheme.Hom.opensFunctor U.ι).map j.unop).op ≫
    X.presheaf.map ((Scheme.Hom.opensFunctor U.ι).map h.unop).op ≫ X.presheaf.map i₁) x = X.presheaf.map i₂ x
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
  exact presheaf_map_congr_apply _ _ x

theorem homOfLE_appTop_topIso_inv {U V : X.Opens} (e : U ≤ V) (i₂ : op V ⟶ op (U.ι ''ᵁ ⊤)) (x : Γ(X, V)) :
    (X.homOfLE e).appTop (V.topIso.inv x) = X.presheaf.map i₂ x := by
  rw [Scheme.homOfLE_appTop]
  change (X.presheaf.map (eqToHom V.ι_image_top).op ≫
    X.presheaf.map (homOfLE (X.ι_image_homOfLE_le_ι_image e ⊤)).op) x = X.presheaf.map i₂ x
  rw [← Functor.map_comp]
  exact presheaf_map_congr_apply _ _ x

section Local

variable {S : Type u} [CommRing S] (R : Type u) [CommRing R] [Algebra S R] (𝓡 : ℕ → Submodule S R) [GradedAlgebra 𝓡]

noncomputable def gOf (U : X.Opens) (φ : R →+* Γ(X, U)) : R →+* Γ(U, ⊤) :=
  (U.topIso.inv).hom.comp φ

theorem gOf_apply (U : X.Opens) (φ : R →+* Γ(X, U)) (r : R) : gOf R U φ r = U.topIso.inv (φ r) := rfl

theorem res_chain_gOf (U : X.Opens) (φ : R →+* Γ(X, U)) {D W : (U : Scheme.{u}).Opens}
    (j : op (⊤ : (U : Scheme.{u}).Opens) ⟶ op D) (h : op D ⟶ op W) {W₀ : X.Opens}
    (i₁ : op (U.ι ''ᵁ W) ⟶ op W₀) (i₂ : op U ⟶ op W₀) (x : R) :
    X.presheaf.map i₁ ((U : Scheme.{u}).presheaf.map h ((U : Scheme.{u}).presheaf.map j (gOf R U φ x))) =
      X.presheaf.map i₂ (φ x) := by
  rw [gOf_apply]
  exact res_chain U j h i₁ i₂ (φ x)

theorem map_irrelevant_eq_top (U : X.Opens) (φ : R →+* Γ(X, U)) (τ : 𝓡 1) (hτ : φ τ = 1) :
    (HomogeneousIdeal.irrelevant 𝓡).toIdeal.map (gOf R U φ) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  have hmem : (τ : R) ∈ (HomogeneousIdeal.irrelevant 𝓡).toIdeal := by
    change (τ : R) ∈ HomogeneousIdeal.irrelevant 𝓡
    rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
      DirectSum.decompose_of_mem_ne 𝓡 τ.2 one_ne_zero]
  have := Ideal.mem_map_of_mem (gOf R U φ) hmem
  rwa [gOf_apply, hτ, map_one] at this

noncomputable def θOf (U : X.Opens) (φ : R →+* Γ(X, U)) (τ : 𝓡 1) (hτ : φ τ = 1) : (U : Scheme.{u}) ⟶ Proj 𝓡 :=
  Proj.fromOfGlobalSections 𝓡 (gOf R U φ) (map_irrelevant_eq_top R 𝓡 U φ τ hτ)

variable {R 𝓡}

theorem θOf_preimage (U : X.Opens) (φ : R →+* Γ(X, U)) (τ : 𝓡 1) (hτ : φ τ = 1)
    (a : (U : Scheme.{u}) ⟶ Proj 𝓡) (ha : a = θOf R 𝓡 U φ τ hτ) {n : ℕ} (hn : 0 < n) (σ : 𝓡 n) :
    a ⁻¹ᵁ Proj.basicOpen 𝓡 (σ : R) = (U : Scheme.{u}).basicOpen (gOf R U φ σ) := by
  subst ha
  exact Proj.fromOfGlobalSections_preimage_basicOpen 𝓡 _ _ hn σ.2

theorem image_θOf_preimage (U : X.Opens) (φ : R →+* Γ(X, U)) (τ : 𝓡 1) (hτ : φ τ = 1)
    (a : (U : Scheme.{u}) ⟶ Proj 𝓡) (ha : a = θOf R 𝓡 U φ τ hτ) {n : ℕ} (hn : 0 < n) (σ : 𝓡 n) :
    U.ι ''ᵁ (a ⁻¹ᵁ Proj.basicOpen 𝓡 (σ : R)) = X.basicOpen (φ σ) := by
  rw [θOf_preimage U φ τ hτ a ha hn σ, gOf_apply]
  exact U.ι_image_basicOpen_topIso_inv (φ σ)

theorem θOf_value (U : X.Opens) (φ : R →+* Γ(X, U)) (τ : 𝓡 1) (hτ : φ τ = 1)
    (a : (U : Scheme.{u}) ⟶ Proj 𝓡) (ha : a = θOf R 𝓡 U φ τ hτ) {n : ℕ} (hn : 0 < n) (σ : 𝓡 n)
    (k : ℕ) (s : R) (hs : s ∈ 𝓡 (k • n)) (W : (U : Scheme.{u}).Opens) (hW : W ≤ a ⁻¹ᵁ Proj.basicOpen 𝓡 (σ : R))
    {W₀ : X.Opens} (i₁ : op (U.ι ''ᵁ W) ⟶ op W₀) (i₂ : op U ⟶ op W₀) :
    X.presheaf.map i₁ (a.appLE (Proj.basicOpen 𝓡 (σ : R)) W hW
        (Proj.awayToSection 𝓡 (σ : R) (Away.mk 𝓡 σ.2 k s hs))) *
      X.presheaf.map i₂ (φ σ) ^ k = X.presheaf.map i₂ (φ s) := by
  subst ha
  have hW' : W ≤ (U : Scheme.{u}).basicOpen (gOf R U φ σ) := by
    rwa [θOf_preimage U φ τ hτ _ rfl hn σ] at hW
  have E := AlgebraicGeometry.Proj.fromOfGlobalSections_appLE_awayToSection_mk_mul_pow 𝓡 (gOf R U φ)
    (map_irrelevant_eq_top R 𝓡 U φ τ hτ) hn σ.2 k s hs
  have hA : (θOf R 𝓡 U φ τ hτ).appLE (Proj.basicOpen 𝓡 (σ : R)) W hW
        (Proj.awayToSection 𝓡 (σ : R) (Away.mk 𝓡 σ.2 k s hs)) =
      (U : Scheme.{u}).presheaf.map (homOfLE hW').op
        ((θOf R 𝓡 U φ τ hτ).appLE (Proj.basicOpen 𝓡 (σ : R)) ((U : Scheme.{u}).basicOpen (gOf R U φ σ))
          (Proj.fromOfGlobalSections_preimage_basicOpen 𝓡 _ _ hn σ.2).ge
          (Proj.awayToSection 𝓡 (σ : R) (Away.mk 𝓡 σ.2 k s hs))) :=
    (ConcreteCategory.congr_hom ((θOf R 𝓡 U φ τ hτ).appLE_map
      (Proj.fromOfGlobalSections_preimage_basicOpen 𝓡 _ _ hn σ.2).ge (homOfLE hW').op)
      (Proj.awayToSection 𝓡 (σ : R) (Away.mk 𝓡 σ.2 k s hs))).symm
  rw [hA]
  have E' := congrArg ((U : Scheme.{u}).presheaf.map (homOfLE hW').op) E
  simp only [map_mul, map_pow] at E'
  have key : ∀ (ρ : Γ((U : Scheme.{u}), W) →+* Γ(X, W₀)) (a b c : Γ((U : Scheme.{u}), W)),
      a * b ^ k = c → ρ a * ρ b ^ k = ρ c := by
    intro ρ a b c h
    simpa only [map_mul, map_pow] using congrArg ρ h
  have E'' := key (ConcreteCategory.hom (X.presheaf.map i₁)) _ _ _ E'
  rw [← res_chain_gOf R U φ (homOfLE ((U : Scheme.{u}).basicOpen_le (gOf R U φ σ))).op (homOfLE hW').op i₁ i₂ σ,
    ← res_chain_gOf R U φ (homOfLE ((U : Scheme.{u}).basicOpen_le (gOf R U φ σ))).op (homOfLE hW').op i₁ i₂ s]
  unfold θOf
  exact E''

end Local

section Frames

variable {M : X.Modules}

theorem isFrameOn_smul_of_isUnit {U V W : X.Opens} (s : Γ(M, U)) (hs : IsFrameOn s V)
    (hWU : W ≤ U) (hWV : W ≤ V) (g : Γ(X, W)) (hg : IsUnit g) :
    IsFrameOn (g • M.presheaf.map (homOfLE hWU).op s) W := by
  intro W' hW'W _
  have e : (fun t : Γ(X, W') => t • M.presheaf.map (homOfLE hW'W).op (g • M.presheaf.map (homOfLE hWU).op s)) =
      (fun t : Γ(X, W') => t • M.presheaf.map (homOfLE (hW'W.trans hWU)).op s) ∘
        (fun t : Γ(X, W') => t * X.presheaf.map (homOfLE hW'W).op g) := by
    funext t
    simp only [Function.comp_apply, Scheme.Modules.map_smul, smul_smul]
    rw [Mmap_comp M _ _ (homOfLE (hW'W.trans hWU)).op]
  rw [e]
  refine (hs (hW'W.trans hWU) (hW'W.trans hWV)).comp ?_
  have hu : IsUnit (X.presheaf.map (homOfLE hW'W).op g) := hg.map _
  exact ⟨fun a b h => hu.mul_left_injective h, fun y => ⟨y * hu.unit⁻¹, by simp [mul_assoc]⟩⟩

theorem isFrameOn_of_restrict {U B : X.Opens} (t : Γ(M, U)) (hBU : B ≤ U)
    (h : IsFrameOn (M.presheaf.map (homOfLE hBU).op t) B) : IsFrameOn t B := by
  intro W' hW'U hW'B
  have e : (fun g : Γ(X, W') => g • M.presheaf.map (homOfLE hW'U).op t) =
      (fun g : Γ(X, W') => g • M.presheaf.map (homOfLE hW'B).op (M.presheaf.map (homOfLE hBU).op t)) := by
    funext g
    rw [Mmap_comp M _ _ (homOfLE hW'U).op]
  rw [e]
  exact h hW'B hW'B

theorem sections_ext {W : X.Opens} {J : Type*} (V : J → X.Opens) (hV : (⨆ i, V i) = ⊤)
    (x y : Γ(M, W))
    (h : ∀ i, M.presheaf.map (homOfLE (inf_le_right : V i ⊓ W ≤ W)).op x =
      M.presheaf.map (homOfLE (inf_le_right : V i ⊓ W ≤ W)).op y) : x = y := by
  let FM : TopCat.Sheaf Ab X.carrier := ⟨M.presheaf, M.isSheaf⟩
  have hcov : W ≤ ⨆ i, (V i ⊓ W) := by
    rw [← iSup_inf_eq, hV, top_inf_eq]
  exact FM.eq_of_locally_eq' (fun i => V i ⊓ W) W (fun i => homOfLE inf_le_right) hcov x y h

end Frames

section Transport

variable {S : Type u} [CommRing S] (L : X.Modules) {R : Type u} [CommRing R] [Algebra S R]
  (𝓡 : ℕ → Submodule S R) (ι : ∀ n : ℕ, 𝓡 n → Γ(L.tensorPow n, ⊤))

theorem isFrameOn_transport {a b : ℕ} (h : a = b) (x : 𝓡 a) (W : X.Opens) :
    IsFrameOn (ι a x) W ↔ IsFrameOn (ι b ⟨(x : R), h ▸ x.2⟩) W := by
  subst h; exact Iff.rfl

theorem smul_eq_transport {a b : ℕ} (h : a = b) (x y : 𝓡 a) {W : X.Opens} (hW : W ≤ ⊤) (g : Γ(X, W)) :
    (g • (L.tensorPow a).presheaf.map (homOfLE hW).op (ι a x) =
        (L.tensorPow a).presheaf.map (homOfLE hW).op (ι a y)) ↔
      (g • (L.tensorPow b).presheaf.map (homOfLE hW).op (ι b ⟨(x : R), h ▸ x.2⟩) =
        (L.tensorPow b).presheaf.map (homOfLE hW).op (ι b ⟨(y : R), h ▸ y.2⟩)) := by
  subst h; exact Iff.rfl

end Transport

end SectionRingCanonicalToProj

open SectionRingCanonicalToProj Opposite in
theorem solution
    {S : Type u} [CommRing S] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of S)) (L : X.Modules)
    (R : Type u) [CommRing R] [Algebra S R] (𝓡 : ℕ → Submodule S R) [GradedAlgebra 𝓡]
    (ι : ∀ n : ℕ, 𝓡 n → Γ(L.tensorPow n, ⊤)) (hR : AlgebraicGeometry.GradedOAlgebra.IsSectionRing f L R 𝓡 ι)
    (hL : Scheme.Modules.IsInvertible L) (hva : Scheme.Modules.ClosedImmersionBySections L f) :
    ∃ θ : X ⟶ Proj 𝓡, AlgebraicGeometry.GradedOAlgebra.IsCanonicalToProj f L R 𝓡 ι θ := by
  classical

  obtain ⟨N, τ, V, hV, hτV⟩ :=
    AlgebraicGeometry.Scheme.Modules.ClosedImmersionBySections.exists_iSup_eq_top_isFrameOn_of_isSectionRing
      f L R 𝓡 ι hR hva
  have dh := fun i =>
    AlgebraicGeometry.GradedOAlgebra.IsSectionRing.exists_ringHom_smul_map_pow_eq f L R 𝓡 ι hR (τ i) (V i) (hτV i)
  choose φ hφa hφb hφc using dh

  have hφτ : ∀ i, φ i (τ i) = 1 := by
    intro i
    have h1 := hφc i 1 ⟨(τ i : R) ^ 1, SetLike.pow_mem_graded 1 (τ i).2⟩
    have hinj := ((hφb i 1) (le_top : V i ≤ ⊤) le_rfl).1
    have h2 : φ i ((τ i : R) ^ 1) = 1 := hinj (h1.trans (one_smul _ _).symm)
    simpa using h2

  have hunit : ∀ i j, IsUnit (X.presheaf.map (homOfLE (inf_le_right : V i ⊓ V j ≤ V j)).op (φ j (τ i))) := by
    intro i j
    have hc := hφc j 1 ⟨(τ i : R) ^ 1, SetLike.pow_mem_graded 1 (τ i).2⟩
    have hc' := congrArg ((L.tensorPow (1 • 1)).presheaf.map (homOfLE (inf_le_right : V i ⊓ V j ≤ V j)).op) hc
    simp only [Scheme.Modules.map_smul] at hc'
    rw [Mmap_comp _ _ _ (homOfLE (le_top : V i ⊓ V j ≤ ⊤)).op,
      Mmap_comp _ _ _ (homOfLE (le_top : V i ⊓ V j ≤ ⊤)).op] at hc'
    have hfr : IsFrameOn ((L.tensorPow (1 • 1)).presheaf.map (homOfLE (le_top : V i ⊓ V j ≤ ⊤)).op
        (ι (1 • 1) ⟨(τ i : R) ^ 1, SetLike.pow_mem_graded 1 (τ i).2⟩)) (V i ⊓ V j) :=
      ((hφb i 1).mono inf_le_left).map (homOfLE (le_top : V i ⊓ V j ≤ ⊤))
    rw [← hc'] at hfr
    have key := AlgebraicGeometry.Scheme.Modules.IsFrameOn.isUnit_of_isFrameOn_smul
      (ι (1 • 1) ⟨(τ j : R) ^ 1, SetLike.pow_mem_graded 1 (τ j).2⟩) (hφb j 1)
      (le_top : V i ⊓ V j ≤ ⊤) inf_le_right _ hfr
    simpa using key

  have hkey : ∀ i j (k : ℕ) (s : R) (hs : s ∈ 𝓡 (k • 1)),
      X.presheaf.map (homOfLE (inf_le_left : V i ⊓ V j ≤ V i)).op (φ i s) *
        X.presheaf.map (homOfLE (inf_le_right : V i ⊓ V j ≤ V j)).op (φ j (τ i)) ^ k =
      X.presheaf.map (homOfLE (inf_le_right : V i ⊓ V j ≤ V j)).op (φ j s) := by
    intro i j k s hs
    apply ((hφb j k) (le_top : V i ⊓ V j ≤ ⊤) inf_le_right).1
    simp only

    have cj : ∀ t : 𝓡 (k • 1), X.presheaf.map (homOfLE (inf_le_right : V i ⊓ V j ≤ V j)).op (φ j t) •
        (L.tensorPow (k • 1)).presheaf.map (homOfLE (le_top : V i ⊓ V j ≤ ⊤)).op
          (ι (k • 1) ⟨(τ j : R) ^ k, SetLike.pow_mem_graded k (τ j).2⟩) =
        (L.tensorPow (k • 1)).presheaf.map (homOfLE (le_top : V i ⊓ V j ≤ ⊤)).op (ι (k • 1) t) := by
      intro t
      have := congrArg ((L.tensorPow (k • 1)).presheaf.map (homOfLE (inf_le_right : V i ⊓ V j ≤ V j)).op) (hφc j k t)
      simp only [Scheme.Modules.map_smul] at this
      rw [Mmap_comp _ _ _ (homOfLE (le_top : V i ⊓ V j ≤ ⊤)).op,
        Mmap_comp _ _ _ (homOfLE (le_top : V i ⊓ V j ≤ ⊤)).op] at this
      exact this
    have ci : ∀ t : 𝓡 (k • 1), X.presheaf.map (homOfLE (inf_le_left : V i ⊓ V j ≤ V i)).op (φ i t) •
        (L.tensorPow (k • 1)).presheaf.map (homOfLE (le_top : V i ⊓ V j ≤ ⊤)).op
          (ι (k • 1) ⟨(τ i : R) ^ k, SetLike.pow_mem_graded k (τ i).2⟩) =
        (L.tensorPow (k • 1)).presheaf.map (homOfLE (le_top : V i ⊓ V j ≤ ⊤)).op (ι (k • 1) t) := by
      intro t
      have := congrArg ((L.tensorPow (k • 1)).presheaf.map (homOfLE (inf_le_left : V i ⊓ V j ≤ V i)).op) (hφc i k t)
      simp only [Scheme.Modules.map_smul] at this
      rw [Mmap_comp _ _ _ (homOfLE (le_top : V i ⊓ V j ≤ ⊤)).op,
        Mmap_comp _ _ _ (homOfLE (le_top : V i ⊓ V j ≤ ⊤)).op] at this
      exact this
    have cjs : X.presheaf.map (homOfLE (inf_le_right : V i ⊓ V j ≤ V j)).op (φ j s) •
        (L.tensorPow (k • 1)).presheaf.map (homOfLE (le_top : V i ⊓ V j ≤ ⊤)).op
          (ι (k • 1) ⟨(τ j : R) ^ k, SetLike.pow_mem_graded k (τ j).2⟩) =
        (L.tensorPow (k • 1)).presheaf.map (homOfLE (le_top : V i ⊓ V j ≤ ⊤)).op (ι (k • 1) ⟨s, hs⟩) := cj ⟨s, hs⟩
    have cjτ : X.presheaf.map (homOfLE (inf_le_right : V i ⊓ V j ≤ V j)).op (φ j ((τ i : R) ^ k)) •
        (L.tensorPow (k • 1)).presheaf.map (homOfLE (le_top : V i ⊓ V j ≤ ⊤)).op
          (ι (k • 1) ⟨(τ j : R) ^ k, SetLike.pow_mem_graded k (τ j).2⟩) =
        (L.tensorPow (k • 1)).presheaf.map (homOfLE (le_top : V i ⊓ V j ≤ ⊤)).op
          (ι (k • 1) ⟨(τ i : R) ^ k, SetLike.pow_mem_graded k (τ i).2⟩) :=
      cj ⟨(τ i : R) ^ k, SetLike.pow_mem_graded k (τ i).2⟩
    have cis : X.presheaf.map (homOfLE (inf_le_left : V i ⊓ V j ≤ V i)).op (φ i s) •
        (L.tensorPow (k • 1)).presheaf.map (homOfLE (le_top : V i ⊓ V j ≤ ⊤)).op
          (ι (k • 1) ⟨(τ i : R) ^ k, SetLike.pow_mem_graded k (τ i).2⟩) =
        (L.tensorPow (k • 1)).presheaf.map (homOfLE (le_top : V i ⊓ V j ≤ ⊤)).op (ι (k • 1) ⟨s, hs⟩) := ci ⟨s, hs⟩
    rw [cjs, mul_smul, ← map_pow, ← map_pow, cjτ, cis]

  let θV : ∀ i, ((V i : X.Opens) : Scheme.{u}) ⟶ Proj 𝓡 := fun i => θOf R 𝓡 (V i) (φ i) (τ i) (hφτ i)
  have hcompat : ∀ i j, X.homOfLE (inf_le_left : V i ⊓ V j ≤ V i) ≫ θV i =
      X.homOfLE (inf_le_right : V i ⊓ V j ≤ V j) ≫ θV j := by
    intro i j
    apply AlgebraicGeometry.Proj.hom_ext_of_forall_exists_basicOpen 𝓡
    intro w
    have hpa : (X.homOfLE (inf_le_left : V i ⊓ V j ≤ V i) ≫ θV i) ⁻¹ᵁ Proj.basicOpen 𝓡 (τ i : R) = ⊤ := by
      rw [Scheme.Hom.comp_preimage, θOf_preimage (V i) (φ i) (τ i) (hφτ i) _ rfl one_pos (τ i), gOf_apply, hφτ i,
        map_one, Scheme.basicOpen_one, Scheme.Hom.preimage_top]
    have hpb : (X.homOfLE (inf_le_right : V i ⊓ V j ≤ V j) ≫ θV j) ⁻¹ᵁ Proj.basicOpen 𝓡 (τ i : R) = ⊤ := by
      rw [Scheme.Hom.comp_preimage, θOf_preimage (V j) (φ j) (τ j) (hφτ j) _ rfl one_pos (τ i),
        Scheme.preimage_basicOpen_top]
      apply Scheme.basicOpen_of_isUnit
      rw [gOf_apply, homOfLE_appTop_topIso_inv _ ((homOfLE (inf_le_right : V i ⊓ V j ≤ V j)).op ≫
        (homOfLE ((V i ⊓ V j).ι_image_le ⊤)).op), Functor.map_comp, CategoryTheory.comp_apply]
      exact (hunit i j).map _
    refine ⟨1, (τ i : R), one_pos, (τ i).2, hpa.trans hpb.symm, by rw [hpa]; trivial, ?_⟩
    intro x
    obtain ⟨k, s, hs, rfl⟩ := Away.mk_surjective 𝓡 (τ i).2 x

    erw [← Scheme.Hom.appLE_comp_appLE (X.homOfLE (inf_le_left : V i ⊓ V j ≤ V i)) (θV i)
        (Proj.basicOpen 𝓡 (τ i : R)) ((θV i) ⁻¹ᵁ Proj.basicOpen 𝓡 (τ i : R))
        ((X.homOfLE (inf_le_left : V i ⊓ V j ≤ V i) ≫ θV i) ⁻¹ᵁ Proj.basicOpen 𝓡 (τ i : R)) le_rfl le_rfl]
    erw [← Scheme.Hom.appLE_comp_appLE (X.homOfLE (inf_le_right : V i ⊓ V j ≤ V j)) (θV j)
        (Proj.basicOpen 𝓡 (τ i : R)) ((θV j) ⁻¹ᵁ Proj.basicOpen 𝓡 (τ i : R))
        ((X.homOfLE (inf_le_left : V i ⊓ V j ≤ V i) ≫ θV i) ⁻¹ᵁ Proj.basicOpen 𝓡 (τ i : R)) le_rfl
        (hpa.trans hpb.symm).le]
    rw [CategoryTheory.comp_apply, CategoryTheory.comp_apply, Scheme.homOfLE_appLE, Scheme.homOfLE_appLE]
    have hΩle : (V i ⊓ V j).ι ''ᵁ ((X.homOfLE (inf_le_left : V i ⊓ V j ≤ V i) ≫ θV i) ⁻¹ᵁ Proj.basicOpen 𝓡 (τ i : R)) ≤
        V i ⊓ V j := (V i ⊓ V j).ι_image_le _
    have key2 : ∀ (m₁ : op ((V i).ι ''ᵁ ((θV i) ⁻¹ᵁ Proj.basicOpen 𝓡 (τ i : R))) ⟶
          op ((V i ⊓ V j).ι ''ᵁ ((X.homOfLE (inf_le_left : V i ⊓ V j ≤ V i) ≫ θV i) ⁻¹ᵁ Proj.basicOpen 𝓡 (τ i : R))))
        (m₂ : op ((V j).ι ''ᵁ ((θV j) ⁻¹ᵁ Proj.basicOpen 𝓡 (τ i : R))) ⟶
          op ((V i ⊓ V j).ι ''ᵁ ((X.homOfLE (inf_le_left : V i ⊓ V j ≤ V i) ≫ θV i) ⁻¹ᵁ Proj.basicOpen 𝓡 (τ i : R)))),
        X.presheaf.map m₁ ((θV i).appLE (Proj.basicOpen 𝓡 (τ i : R)) ((θV i) ⁻¹ᵁ Proj.basicOpen 𝓡 (τ i : R)) le_rfl
          (Proj.awayToSection 𝓡 (τ i : R) (Away.mk 𝓡 (τ i).2 k s hs))) =
        X.presheaf.map m₂ ((θV j).appLE (Proj.basicOpen 𝓡 (τ i : R)) ((θV j) ⁻¹ᵁ Proj.basicOpen 𝓡 (τ i : R)) le_rfl
          (Proj.awayToSection 𝓡 (τ i : R) (Away.mk 𝓡 (τ i).2 k s hs))) := by
      intro m₁ m₂
      have vi := θOf_value (V i) (φ i) (τ i) (hφτ i) (θV i) rfl one_pos (τ i) k s hs
        ((θV i) ⁻¹ᵁ Proj.basicOpen 𝓡 (τ i : R)) le_rfl m₁ (homOfLE (hΩle.trans inf_le_left)).op
      rw [hφτ i, map_one, one_pow, mul_one] at vi
      have vj := θOf_value (V j) (φ j) (τ j) (hφτ j) (θV j) rfl one_pos (τ i) k s hs
        ((θV j) ⁻¹ᵁ Proj.basicOpen 𝓡 (τ i : R)) le_rfl m₂ (homOfLE (hΩle.trans inf_le_right)).op
      have hk := congrArg (X.presheaf.map (homOfLE hΩle).op) (hkey i j k s hs)
      rw [map_mul, map_pow, presheaf_map_map_apply₃ _ _ (homOfLE (hΩle.trans inf_le_left)).op,
        presheaf_map_map_apply₃ _ _ (homOfLE (hΩle.trans inf_le_right)).op, presheaf_map_map_apply₃ _ _ (homOfLE (hΩle.trans inf_le_right)).op,
        ← vi, ← vj] at hk
      have hu : IsUnit (X.presheaf.map (homOfLE (hΩle.trans inf_le_right)).op (φ j (τ i)) ^ k) := by
        have := ((hunit i j).map (ConcreteCategory.hom (X.presheaf.map (homOfLE hΩle).op))).pow k
        rwa [presheaf_map_map_apply₃ _ _ (homOfLE (hΩle.trans inf_le_right)).op] at this
      exact hu.mul_left_inj.mp hk
    exact key2 _ _

  let 𝒰 : X.OpenCover := X.openCoverOfIsOpenCover V hV
  have hglue : ∀ i j, pullback.fst (𝒰.f i) (𝒰.f j) ≫ θV i = pullback.snd (𝒰.f i) (𝒰.f j) ≫ θV j := by
    intro i j
    have P := isPullback_opens_inf (V i) (V j)
    change pullback.fst (V i).ι (V j).ι ≫ θV i = pullback.snd (V i).ι (V j).ι ≫ θV j
    rw [← cancel_epi P.isoPullback.hom, P.isoPullback_hom_fst_assoc, P.isoPullback_hom_snd_assoc]
    exact hcompat i j
  let θ : X ⟶ Proj 𝓡 := 𝒰.glueMorphisms θV hglue
  have hθV : ∀ i, (V i).ι ≫ θ = θV i := fun i => 𝒰.ι_glueMorphisms θV hglue i

  have hVW : ∀ {n : ℕ} (hn : 0 < n) (σ : 𝓡 n) (i),
      V i ⊓ θ ⁻¹ᵁ Proj.basicOpen 𝓡 (σ : R) = X.basicOpen (φ i σ) := by
    intro n hn σ i
    rw [← image_θOf_preimage (V i) (φ i) (τ i) (hφτ i) ((V i).ι ≫ θ) (hθV i) hn σ, Scheme.Hom.comp_preimage,
      Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  have hcovσ : ∀ {n : ℕ} (hn : 0 < n) (σ : 𝓡 n),
      θ ⁻¹ᵁ Proj.basicOpen 𝓡 (σ : R) = ⨆ i, X.basicOpen (φ i σ) := by
    intro n hn σ
    calc θ ⁻¹ᵁ Proj.basicOpen 𝓡 (σ : R) = (⨆ i, V i) ⊓ θ ⁻¹ᵁ Proj.basicOpen 𝓡 (σ : R) := by rw [hV, top_inf_eq]
      _ = ⨆ i, (V i ⊓ θ ⁻¹ᵁ Proj.basicOpen 𝓡 (σ : R)) := iSup_inf_eq _ _
      _ = ⨆ i, X.basicOpen (φ i σ) := by simp_rw [hVW hn σ]
  refine ⟨θ, ⟨?_, ?_, ?_⟩⟩
  ·
    apply 𝒰.hom_ext
    intro i
    change (V i).ι ≫ θ ≫ Proj.toSpecZero 𝓡 ≫ _ = (V i).ι ≫ f
    rw [← Category.assoc, hθV i]
    change Proj.fromOfGlobalSections 𝓡 (gOf R (V i) (φ i)) _ ≫ Proj.toSpecZero 𝓡 ≫ _ = (V i).ι ≫ f
    rw [Proj.fromOfGlobalSections_toSpecZero_assoc, ← Spec.map_comp]
    have hr : (V i).ι ≫ f = ((V i : X.Opens) : Scheme.{u}).toSpecΓ ≫
        Spec.map ((Scheme.ΓSpecIso (CommRingCat.of S)).inv ≫ ((V i).ι ≫ f).appTop) := by
      rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, Category.assoc,
        toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
    rw [hr]
    congr 2
    apply CommRingCat.hom_ext
    ext a
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply,
      Scheme.Hom.comp_appTop]
    have ha0 : algebraMap S R a ∈ 𝓡 0 := by
      rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ a SetLike.GradedOne.one_mem
    have e1 : (GradedRing.projZeroRingHom' 𝓡) (algebraMap S R a) = ⟨algebraMap S R a, ha0⟩ :=
      GradedRing.projZeroRingHom'_apply_coe 𝓡 ⟨algebraMap S R a, ha0⟩
    rw [e1]
    change gOf R (V i) (φ i) (algebraMap S R a) = (V i).ι.appTop (f.appTop ((Scheme.ΓSpecIso (CommRingCat.of S)).inv a))
    rw [gOf_apply, hφa i a, Scheme.Opens.ι_appTop, Scheme.Opens.topIso_inv]
    exact presheaf_map_map_apply₃ _ _ _ _
  ·
    intro n hn σ
    rw [hcovσ hn σ]
    apply AlgebraicGeometry.Scheme.Modules.IsFrameOn.of_iSup_monoidalV2
    intro i
    have hn1 : n = n • 1 := by simp
    rw [isFrameOn_transport L 𝓡 ι hn1 σ]
    have hBV : X.basicOpen (φ i σ) ≤ V i := X.basicOpen_le _
    apply isFrameOn_of_restrict _ (hBV.trans le_top)
    have hc := hφc i n ⟨(σ : R), hn1 ▸ σ.2⟩
    have hc' := congrArg ((L.tensorPow (n • 1)).presheaf.map (homOfLE hBV).op) hc
    simp only [Scheme.Modules.map_smul] at hc'
    rw [Mmap_comp _ _ _ (homOfLE (hBV.trans le_top)).op, Mmap_comp _ _ _ (homOfLE (hBV.trans le_top)).op] at hc'
    rw [← hc']
    exact isFrameOn_smul_of_isUnit _ (hφb i n) le_top hBV _ (RingedSpace.isUnit_res_basicOpen _ (φ i σ))
  ·
    intro n hn σ k s
    have hkn : k • n = (k • n) • 1 := by simp
    apply sections_ext V hV
    intro i
    simp only [Scheme.Modules.map_smul]
    rw [Mmap_comp _ _ _ (homOfLE le_top).op, Mmap_comp _ _ _ (homOfLE le_top).op]

    have hWle : V i ⊓ θ ⁻¹ᵁ Proj.basicOpen 𝓡 (σ : R) ≤ V i := inf_le_left
    have cσ := hφc i (k • n) ⟨((⟨(σ : R) ^ k, SetLike.pow_mem_graded k σ.2⟩ : 𝓡 (k • n)) : R),
      hkn ▸ (⟨(σ : R) ^ k, SetLike.pow_mem_graded k σ.2⟩ : 𝓡 (k • n)).2⟩
    have cs := hφc i (k • n) ⟨(s : R), hkn ▸ s.2⟩
    rw [smul_eq_transport L 𝓡 ι hkn ⟨(σ : R) ^ k, SetLike.pow_mem_graded k σ.2⟩ s]
    have cσ' := congrArg ((L.tensorPow ((k • n) • 1)).presheaf.map (homOfLE hWle).op) cσ
    have cs' := congrArg ((L.tensorPow ((k • n) • 1)).presheaf.map (homOfLE hWle).op) cs
    simp only [Scheme.Modules.map_smul] at cσ' cs'
    rw [Mmap_comp _ _ _ (homOfLE le_top).op, Mmap_comp _ _ _ (homOfLE le_top).op] at cσ' cs'
    rw [← cσ', ← cs', smul_smul]
    congr 1

    have v := θOf_value (V i) (φ i) (τ i) (hφτ i) ((V i).ι ≫ θ) (hθV i) hn σ k (s : R) s.2
      (((V i).ι ≫ θ) ⁻¹ᵁ Proj.basicOpen 𝓡 (σ : R)) le_rfl
      (W₀ := V i ⊓ θ ⁻¹ᵁ Proj.basicOpen 𝓡 (σ : R))
      (homOfLE (by rw [Scheme.Hom.comp_preimage, Scheme.Hom.image_preimage_eq_opensRange_inf,
        Scheme.Opens.opensRange_ι])).op (homOfLE hWle).op
    rw [map_pow, map_pow, ← v]
    congr 1
    rw [← Scheme.Hom.appLE_comp_appLE ((V i).ι) θ (Proj.basicOpen 𝓡 (σ : R)) (θ ⁻¹ᵁ Proj.basicOpen 𝓡 (σ : R))
        (((V i).ι ≫ θ) ⁻¹ᵁ Proj.basicOpen 𝓡 (σ : R)) le_rfl le_rfl, CategoryTheory.comp_apply, Scheme.Opens.ι_appLE]
    exact (presheaf_map_map_apply₃ _ _ _ _).symm
end S_AlgebraicGeometry_GradedOAlgebra_IsSectionRing_exists_isCanonicalToProj
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules HomogeneousLocalization

theorem AlgebraicGeometry.GradedOAlgebra.IsSectionRing.exists_isCanonicalToProj
    {S : Type u} [CommRing S] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of S)) (L : X.Modules)
    (R : Type u) [CommRing R] [Algebra S R] (𝓡 : ℕ → Submodule S R) [GradedAlgebra 𝓡]
    (ι : ∀ n : ℕ, 𝓡 n → Γ(L.tensorPow n, ⊤)) (hR : AlgebraicGeometry.GradedOAlgebra.IsSectionRing f L R 𝓡 ι)
    (hL : Scheme.Modules.IsInvertible L) (hva : Scheme.Modules.ClosedImmersionBySections L f) :
    ∃ θ : X ⟶ Proj 𝓡, AlgebraicGeometry.GradedOAlgebra.IsCanonicalToProj f L R 𝓡 ι θ := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_GradedOAlgebra_IsSectionRing_exists_isCanonicalToProj.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_GradedOAlgebra_IsCanonicalToProj_isIso_morphismRestrict_basicOpen_of_isAffineOpen

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules HomogeneousLocalization"

attribute [local instance] MvPolynomial.gradedAlgebra

theorem solution
    {S : Type u} [CommRing S] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of S)) (L : X.Modules)
    (R : Type u) [CommRing R] [Algebra S R] (𝓡 : ℕ → Submodule S R) [GradedAlgebra 𝓡]
    (ι : ∀ n : ℕ, 𝓡 n → Γ(L.tensorPow n, ⊤)) (hR : AlgebraicGeometry.GradedOAlgebra.IsSectionRing f L R 𝓡 ι)
    (hL : Scheme.Modules.IsInvertible L) (hva : Scheme.Modules.ClosedImmersionBySections L f)
    (θ : X ⟶ Proj 𝓡) (hθ : AlgebraicGeometry.GradedOAlgebra.IsCanonicalToProj f L R 𝓡 ι θ)
    (m : ℕ) (hm : 0 < m) (τ : 𝓡 m) (isAffineOpen_coverInter : IsAffineOpen (θ ⁻¹ᵁ Proj.basicOpen 𝓡 (τ : R))) :
    IsIso (θ ∣_ Proj.basicOpen 𝓡 (τ : R)) := by
  classical

  haveI : IsAffine (Proj.basicOpen 𝓡 (τ : R)) := Proj.isAffineOpen_basicOpen 𝓡 (τ : R) τ.2 hm
  haveI : IsAffine (θ ⁻¹ᵁ Proj.basicOpen 𝓡 (τ : R)) := isAffineOpen_coverInter

  haveI hι : IsIso (Proj.awayToSection 𝓡 (τ : R)) := by
    rw [← Proj.basicOpenIsoAway_hom 𝓡 (τ : R) τ.2 hm]; infer_instance

  have hbij : Function.Bijective (Proj.awayToSection 𝓡 (τ : R) ≫
      θ.appLE (Proj.basicOpen 𝓡 (τ : R)) (θ ⁻¹ᵁ Proj.basicOpen 𝓡 (τ : R)) le_rfl).hom := by

    have aux : ∀ (n k : ℕ) (σ : 𝓡 n), (σ : R) = (τ : R) ^ k → n = k • m →
        Function.Injective fun g : Γ(X, θ ⁻¹ᵁ Proj.basicOpen 𝓡 (τ : R)) =>
          g • ((L.tensorPow n).presheaf.map (homOfLE (le_top : θ ⁻¹ᵁ Proj.basicOpen 𝓡 (τ : R) ≤ ⊤)).op (ι n σ) :
            Γ(L.tensorPow n, θ ⁻¹ᵁ Proj.basicOpen 𝓡 (τ : R))) := by
      intro n k σ hσ hn
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk
        have hn0 : n = 0 := by rw [hn, zero_smul]
        subst hn0
        have hσ1 : σ = ⟨1, SetLike.GradedOne.one_mem⟩ := Subtype.ext (by rw [hσ, pow_zero])
        subst hσ1
        rw [hR.map_one]
        change Function.Injective fun g : Γ(X, θ ⁻¹ᵁ Proj.basicOpen 𝓡 (τ : R)) =>
          g • ((𝟙_ X.Modules).presheaf.map (homOfLE (le_top : θ ⁻¹ᵁ Proj.basicOpen 𝓡 (τ : R) ≤ ⊤)).op
            (Scheme.Modules.unitSection ⊤) : Γ((𝟙_ X.Modules : X.Modules), θ ⁻¹ᵁ Proj.basicOpen 𝓡 (τ : R)))
        rw [Scheme.Modules.map_unitSection]
        exact Scheme.Modules.smul_unitSection_bijective.1
      · have hnpos : 0 < n := by rw [hn, smul_eq_mul]; exact Nat.mul_pos hk hm
        have hfr := hθ.isFrameOn n hnpos σ
        have hle : θ ⁻¹ᵁ Proj.basicOpen 𝓡 (τ : R) ≤ θ ⁻¹ᵁ Proj.basicOpen 𝓡 (σ : R) := by
          rw [hσ, Proj.basicOpen_pow 𝓡 (τ : R) k hk]
        exact (hfr.bijective le_top hle).1

    have hρ : ∀ (k : ℕ) (s : 𝓡 (k • m)),
        ((Proj.awayToSection 𝓡 (τ : R) ≫
            θ.appLE (Proj.basicOpen 𝓡 (τ : R)) (θ ⁻¹ᵁ Proj.basicOpen 𝓡 (τ : R)) le_rfl).hom
              (Away.mk 𝓡 τ.2 k (s : R) s.2)) •
          (L.tensorPow (k • m)).presheaf.map (homOfLE (le_top : θ ⁻¹ᵁ Proj.basicOpen 𝓡 (τ : R) ≤ ⊤)).op
            (ι (k • m) ⟨(τ : R) ^ k, SetLike.pow_mem_graded k τ.2⟩) =
        (L.tensorPow (k • m)).presheaf.map (homOfLE (le_top : θ ⁻¹ᵁ Proj.basicOpen 𝓡 (τ : R) ≤ ⊤)).op (ι (k • m) s) :=
      fun k s => hθ.appLE_awayToSection_smul m hm τ k s
    constructor
    ·
      rw [injective_iff_map_eq_zero]
      intro z hz
      obtain ⟨k, s, hs, rfl⟩ := HomogeneousLocalization.Away.mk_surjective 𝓡 τ.2 z
      have h0 : (L.tensorPow (k • m)).presheaf.map (homOfLE (le_top : θ ⁻¹ᵁ Proj.basicOpen 𝓡 (τ : R) ≤ ⊤)).op
          (ι (k • m) ⟨s, hs⟩) = 0 := by
        rw [← hρ k ⟨s, hs⟩, hz, zero_smul]
      obtain ⟨j, hj⟩ :=
        AlgebraicGeometry.GradedOAlgebra.IsCanonicalToProj.exists_pow_mul_eq_zero_of_map_eq_zero
          f L R 𝓡 ι hR hL hva θ hθ m hm τ (k • m) ⟨s, hs⟩ h0
      apply HomogeneousLocalization.val_injective _
      rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_zero, Localization.mk_eq_mk',
        IsLocalization.mk'_eq_zero_iff]
      exact ⟨⟨(τ : R) ^ j, j, rfl⟩, hj⟩
    ·
      intro g
      obtain ⟨k, t, hkt⟩ :=
        AlgebraicGeometry.GradedOAlgebra.IsCanonicalToProj.exists_smul_map_pow_eq_map_of_section
          f L R 𝓡 ι hR hL hva θ hθ m hm τ g
      refine ⟨Away.mk 𝓡 τ.2 k (t : R) t.2, ?_⟩
      apply aux (k • m) k ⟨(τ : R) ^ k, SetLike.pow_mem_graded k τ.2⟩ rfl rfl
      show _ • _ = _ • _
      rw [hρ k t, hkt]
  have happLE : IsIso (θ.appLE (Proj.basicOpen 𝓡 (τ : R)) (θ ⁻¹ᵁ Proj.basicOpen 𝓡 (τ : R)) le_rfl) := by
    haveI : IsIso (Proj.awayToSection 𝓡 (τ : R) ≫
        θ.appLE (Proj.basicOpen 𝓡 (τ : R)) (θ ⁻¹ᵁ Proj.basicOpen 𝓡 (τ : R)) le_rfl) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr hbij
    exact IsIso.of_isIso_comp_left (Proj.awayToSection 𝓡 (τ : R)) _

  have htop : IsIso ((θ ∣_ Proj.basicOpen 𝓡 (τ : R)).appTop) := by
    have main : ∀ (U' : (Proj 𝓡).Opens) (V' : X.Opens) (hU' : U' = Proj.basicOpen 𝓡 (τ : R))
        (hV' : V' = θ ⁻¹ᵁ Proj.basicOpen 𝓡 (τ : R)) (h : V' ≤ θ ⁻¹ᵁ U'), IsIso (θ.appLE U' V' h) := by
      rintro U' V' rfl rfl h
      exact happLE
    rw [Scheme.Hom.appTop, morphismRestrict_app']
    exact main _ _ (Scheme.Opens.ι_image_top _) (Scheme.Opens.ι_image_top _) _
  have key : (MorphismProperty.isomorphisms Scheme) (θ ∣_ Proj.basicOpen 𝓡 (τ : R)) :=
    (HasAffineProperty.iff_of_isAffine (P := MorphismProperty.isomorphisms Scheme)).mpr ⟨isAffineOpen_coverInter, htop⟩
  exact (MorphismProperty.isomorphisms.iff _).mp key
end S_AlgebraicGeometry_GradedOAlgebra_IsCanonicalToProj_isIso_morphismRestrict_basicOpen_of_isAffineOpen
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules HomogeneousLocalization

theorem AlgebraicGeometry.GradedOAlgebra.IsCanonicalToProj.isIso_morphismRestrict_basicOpen_of_isAffineOpen
    {S : Type u} [CommRing S] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of S)) (L : X.Modules)
    (R : Type u) [CommRing R] [Algebra S R] (𝓡 : ℕ → Submodule S R) [GradedAlgebra 𝓡]
    (ι : ∀ n : ℕ, 𝓡 n → Γ(L.tensorPow n, ⊤)) (hR : AlgebraicGeometry.GradedOAlgebra.IsSectionRing f L R 𝓡 ι)
    (hL : Scheme.Modules.IsInvertible L) (hva : Scheme.Modules.ClosedImmersionBySections L f)
    (θ : X ⟶ Proj 𝓡) (hθ : AlgebraicGeometry.GradedOAlgebra.IsCanonicalToProj f L R 𝓡 ι θ)
    (m : ℕ) (hm : 0 < m) (τ : 𝓡 m) (isAffineOpen_coverInter : IsAffineOpen (θ ⁻¹ᵁ Proj.basicOpen 𝓡 (τ : R))) :
    IsIso (θ ∣_ Proj.basicOpen 𝓡 (τ : R)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_GradedOAlgebra_IsCanonicalToProj_isIso_morphismRestrict_basicOpen_of_isAffineOpen.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_GradedOAlgebra_IsCanonicalToProj_universallyClosed

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules HomogeneousLocalization"

theorem solution
    {S : Type u} [CommRing S] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of S)) (L : X.Modules)
    (R : Type u) [CommRing R] [Algebra S R] (𝓡 : ℕ → Submodule S R) [GradedAlgebra 𝓡]
    (ι : ∀ n : ℕ, 𝓡 n → Γ(L.tensorPow n, ⊤)) (hR : AlgebraicGeometry.GradedOAlgebra.IsSectionRing f L R 𝓡 ι)
    (hL : Scheme.Modules.IsInvertible L) (hva : Scheme.Modules.ClosedImmersionBySections L f)
    (θ : X ⟶ Proj 𝓡) (hθ : AlgebraicGeometry.GradedOAlgebra.IsCanonicalToProj f L R 𝓡 ι θ) :
    UniversallyClosed θ := by
  obtain ⟨N, 𝔓, h𝔓⟩ := hva

  haveI : UniversallyClosed 𝔓.toProj := by haveI := h𝔓; infer_instance
  haveI : UniversallyClosed f := by
    rw [← 𝔓.toProj_π]; infer_instance

  haveI : UniversallyClosed (θ ≫ (Proj.toSpecZero 𝓡 ≫
      Spec.map (CommRingCat.ofHom ((GradedRing.projZeroRingHom' 𝓡).comp (algebraMap S R))))) := by
    rw [hθ.comp_toSpecZero]; infer_instance
  exact UniversallyClosed.of_comp_of_isSeparated θ (Proj.toSpecZero 𝓡 ≫
      Spec.map (CommRingCat.ofHom ((GradedRing.projZeroRingHom' 𝓡).comp (algebraMap S R))))
end S_AlgebraicGeometry_GradedOAlgebra_IsCanonicalToProj_universallyClosed
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules HomogeneousLocalization

theorem AlgebraicGeometry.GradedOAlgebra.IsCanonicalToProj.universallyClosed
    {S : Type u} [CommRing S] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of S)) (L : X.Modules)
    (R : Type u) [CommRing R] [Algebra S R] (𝓡 : ℕ → Submodule S R) [GradedAlgebra 𝓡]
    (ι : ∀ n : ℕ, 𝓡 n → Γ(L.tensorPow n, ⊤)) (hR : AlgebraicGeometry.GradedOAlgebra.IsSectionRing f L R 𝓡 ι)
    (hL : Scheme.Modules.IsInvertible L) (hva : Scheme.Modules.ClosedImmersionBySections L f)
    (θ : X ⟶ Proj 𝓡) (hθ : AlgebraicGeometry.GradedOAlgebra.IsCanonicalToProj f L R 𝓡 ι θ) :
    UniversallyClosed θ := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_GradedOAlgebra_IsCanonicalToProj_universallyClosed.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_GradedOAlgebra_IsCanonicalToProj_denseRange

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules HomogeneousLocalization"

attribute [local instance] MvPolynomial.gradedAlgebra

theorem solution
    {S : Type u} [CommRing S] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of S)) (L : X.Modules)
    (R : Type u) [CommRing R] [Algebra S R] (𝓡 : ℕ → Submodule S R) [GradedAlgebra 𝓡]
    (ι : ∀ n : ℕ, 𝓡 n → Γ(L.tensorPow n, ⊤)) (hR : AlgebraicGeometry.GradedOAlgebra.IsSectionRing f L R 𝓡 ι)
    (hL : Scheme.Modules.IsInvertible L) (hva : Scheme.Modules.ClosedImmersionBySections L f)
    (θ : X ⟶ Proj 𝓡) (hθ : AlgebraicGeometry.GradedOAlgebra.IsCanonicalToProj f L R 𝓡 ι θ) :
    DenseRange θ.base := by
  classical
  refine dense_iff_inter_open.mpr fun O hO hOne => ?_
  obtain ⟨p, hp⟩ := hOne

  have hpO : p ∈ (⟨O, hO⟩ : (Proj 𝓡).Opens) := hp
  obtain ⟨W, ⟨f₀, rfl⟩, hpf, hfO⟩ :=
    (TopologicalSpace.Opens.isBasis_iff_nbhd.mp (Proj.isBasis_basicOpen 𝓡)) hpO
  have hf₀p : f₀ ∉ p.asHomogeneousIdeal := (Proj.mem_basicOpen 𝓡 f₀ p).mp hpf

  have hcomp : ∃ i : ℕ, (DirectSum.decompose 𝓡 f₀ i : R) ∉ p.asHomogeneousIdeal := by
    by_contra h
    push_neg at h
    apply hf₀p
    rw [← DirectSum.sum_support_decompose 𝓡 f₀]
    exact Ideal.sum_mem _ fun i _ => h i
  obtain ⟨i, hi⟩ := hcomp

  have hrel : ∃ (j : ℕ) (h : R), 0 < j ∧ h ∈ 𝓡 j ∧ h ∉ p.asHomogeneousIdeal := by
    by_contra hcon
    push_neg at hcon
    apply p.not_irrelevant_le
    intro a ha
    rw [← DirectSum.sum_support_decompose 𝓡 a]
    refine Ideal.sum_mem _ fun j _ => ?_
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj
      have h0 : (DirectSum.decompose 𝓡 a 0 : R) = 0 := by
        rw [← GradedRing.proj_apply]; exact (HomogeneousIdeal.mem_irrelevant_iff 𝓡 a).mp ha
      rw [h0]; exact Ideal.zero_mem _
    · exact hcon j _ hj (SetLike.coe_mem _)

  obtain ⟨n, σ, hn, hσn, hσp, hσle⟩ : ∃ (n : ℕ) (σ : R), 0 < n ∧ σ ∈ 𝓡 n ∧ σ ∉ p.asHomogeneousIdeal ∧
      Proj.basicOpen 𝓡 σ ≤ Proj.basicOpen 𝓡 f₀ := by
    have hle_i : Proj.basicOpen 𝓡 (DirectSum.decompose 𝓡 f₀ i : R) ≤ Proj.basicOpen 𝓡 f₀ := by
      have := le_iSup (fun i : ℕ => Proj.basicOpen 𝓡 (GradedRing.proj 𝓡 i f₀)) i
      rw [← Proj.basicOpen_eq_iSup_proj 𝓡 f₀, GradedRing.proj_apply] at this
      exact this
    rcases Nat.eq_zero_or_pos i with hi0 | hipos
    · subst hi0
      obtain ⟨j, h, hj, hhj, hhp⟩ := hrel
      refine ⟨0 + j, (DirectSum.decompose 𝓡 f₀ 0 : R) * h, by omega, SetLike.mul_mem_graded (SetLike.coe_mem _) hhj,
        ?_, ?_⟩
      · intro hmem
        rcases p.isPrime.mem_or_mem hmem with h1 | h2
        · exact hi h1
        · exact hhp h2
      · rw [Proj.basicOpen_mul]
        exact inf_le_left.trans hle_i
    · exact ⟨i, _, hipos, SetLike.coe_mem _, hi, hle_i⟩

  have hne : θ ⁻¹ᵁ Proj.basicOpen 𝓡 σ ≠ ⊥ := by
    intro hbot
    obtain ⟨k, hk⟩ :=
      AlgebraicGeometry.GradedOAlgebra.IsCanonicalToProj.exists_pow_eq_zero_of_preimage_basicOpen_eq_bot
        f L R 𝓡 ι hR hL hva θ hθ n hn ⟨σ, hσn⟩ hbot
    apply hσp
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · subst hk0
      rw [pow_zero] at hk
      have : σ = 0 := by rw [← mul_one σ, hk, mul_zero]
      rw [this]; exact Ideal.zero_mem _
    · exact p.isPrime.mem_of_pow_mem k (by rw [show ((⟨σ, hσn⟩ : 𝓡 n) : R) = σ from rfl] at hk; rw [hk]; exact Ideal.zero_mem _)
  obtain ⟨x, hx⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty _).mp hne
  exact ⟨θ.base x, hfO (hσle hx), x, rfl⟩
end S_AlgebraicGeometry_GradedOAlgebra_IsCanonicalToProj_denseRange
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules HomogeneousLocalization

theorem AlgebraicGeometry.GradedOAlgebra.IsCanonicalToProj.denseRange
    {S : Type u} [CommRing S] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of S)) (L : X.Modules)
    (R : Type u) [CommRing R] [Algebra S R] (𝓡 : ℕ → Submodule S R) [GradedAlgebra 𝓡]
    (ι : ∀ n : ℕ, 𝓡 n → Γ(L.tensorPow n, ⊤)) (hR : AlgebraicGeometry.GradedOAlgebra.IsSectionRing f L R 𝓡 ι)
    (hL : Scheme.Modules.IsInvertible L) (hva : Scheme.Modules.ClosedImmersionBySections L f)
    (θ : X ⟶ Proj 𝓡) (hθ : AlgebraicGeometry.GradedOAlgebra.IsCanonicalToProj f L R 𝓡 ι θ) :
    DenseRange θ.base := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_GradedOAlgebra_IsCanonicalToProj_denseRange.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_GradedOAlgebra_IsCanonicalToProj_isIso

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules HomogeneousLocalization"

attribute [local instance] MvPolynomial.gradedAlgebra

theorem solution
    {S : Type u} [CommRing S] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of S)) (L : X.Modules)
    (R : Type u) [CommRing R] [Algebra S R] (𝓡 : ℕ → Submodule S R) [GradedAlgebra 𝓡]
    (ι : ∀ n : ℕ, 𝓡 n → Γ(L.tensorPow n, ⊤)) (hR : AlgebraicGeometry.GradedOAlgebra.IsSectionRing f L R 𝓡 ι)
    (hL : Scheme.Modules.IsInvertible L) (hva : Scheme.Modules.ClosedImmersionBySections L f)
    (θ : X ⟶ Proj 𝓡) (hθ : AlgebraicGeometry.GradedOAlgebra.IsCanonicalToProj f L R 𝓡 ι θ) : IsIso θ := by
  classical
  obtain ⟨N, 𝔓, h𝔓⟩ := hva

  have hτ : ∀ i : Fin (N + 1), ∃ τ : 𝓡 1, (λ_ L).hom.app ⊤ (ι 1 τ) = 𝔓.σ i := by
    intro i
    obtain ⟨τ, hτ⟩ := (hR.bijective 1).2 ((λ_ L).inv.app ⊤ (𝔓.σ i))
    refine ⟨τ, ?_⟩
    rw [hτ]
    change ((λ_ L).inv ≫ (λ_ L).hom).app ⊤ (𝔓.σ i) = 𝔓.σ i
    rw [Iso.inv_hom_id]
    rfl
  choose τ hτ using hτ
  have comp_eq_chart := fun i =>
    AlgebraicGeometry.GradedOAlgebra.IsCanonicalToProj.preimage_basicOpen_eq_preimage_of_projPresentation_of_isClosedImmersion
      f L R 𝓡 ι hR hL ⟨N, 𝔓, h𝔓⟩ θ hθ N 𝔓 h𝔓 i (τ i) (hτ i)

  let U : Fin (N + 1) → (Proj 𝓡).Opens := fun i => Proj.basicOpen 𝓡 ((τ i : 𝓡 1) : R)

  have hiso : ∀ i, IsIso (θ ∣_ U i) := fun i =>
    AlgebraicGeometry.GradedOAlgebra.IsCanonicalToProj.isIso_morphismRestrict_basicOpen_of_isAffineOpen
      f L R 𝓡 ι hR hL ⟨N, 𝔓, h𝔓⟩ θ hθ 1 one_pos (τ i) (comp_eq_chart i).2

  have hpre : θ ⁻¹ᵁ (⨆ i, U i) = ⊤ := by
    rw [Scheme.Hom.preimage_iSup]
    have h1 : (⨆ i, θ ⁻¹ᵁ U i) = ⨆ i, 𝔓.toProj ⁻¹ᵁ
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) S) (MvPolynomial.X i) :=
      iSup_congr fun i => (comp_eq_chart i).1
    rw [h1, ← Scheme.Hom.preimage_iSup,
      Proj.iSup_basicOpen_eq_top _ (fun i => MvPolynomial.X i) (ProjSpace.irrelevant_le_span_X S N),
      Scheme.Hom.preimage_top]

  have hsurj : Function.Surjective θ.base := by
    haveI := AlgebraicGeometry.GradedOAlgebra.IsCanonicalToProj.universallyClosed f L R 𝓡 ι hR hL ⟨N, 𝔓, h𝔓⟩ θ hθ
    have hcl : IsClosed (Set.range θ.base) := θ.isClosedMap.isClosed_range
    have hd := AlgebraicGeometry.GradedOAlgebra.IsCanonicalToProj.denseRange f L R 𝓡 ι hR hL ⟨N, 𝔓, h𝔓⟩ θ hθ
    rw [← Set.range_eq_univ, ← hcl.closure_eq, hd.closure_range]

  have hU : (⨆ i, U i) = ⊤ := by
    refine le_antisymm le_top fun p _ => ?_
    obtain ⟨x, rfl⟩ := hsurj p
    have hx : x ∈ θ ⁻¹ᵁ (⨆ i, U i) := by rw [hpre]; trivial
    exact hx

  have key : (MorphismProperty.isomorphisms Scheme) θ :=
    IsZariskiLocalAtTarget.of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme) U hU
      fun i => (MorphismProperty.isomorphisms.iff _).mpr (hiso i)
  exact (MorphismProperty.isomorphisms.iff _).mp key
end S_AlgebraicGeometry_GradedOAlgebra_IsCanonicalToProj_isIso
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules HomogeneousLocalization

theorem AlgebraicGeometry.GradedOAlgebra.IsCanonicalToProj.isIso
    {S : Type u} [CommRing S] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of S)) (L : X.Modules)
    (R : Type u) [CommRing R] [Algebra S R] (𝓡 : ℕ → Submodule S R) [GradedAlgebra 𝓡]
    (ι : ∀ n : ℕ, 𝓡 n → Γ(L.tensorPow n, ⊤)) (hR : AlgebraicGeometry.GradedOAlgebra.IsSectionRing f L R 𝓡 ι)
    (hL : Scheme.Modules.IsInvertible L) (hva : Scheme.Modules.ClosedImmersionBySections L f)
    (θ : X ⟶ Proj 𝓡) (hθ : AlgebraicGeometry.GradedOAlgebra.IsCanonicalToProj f L R 𝓡 ι θ) : IsIso θ := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_GradedOAlgebra_IsCanonicalToProj_isIso.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_GradedOAlgebra_IsCanonicalToProj_eq_of_preimage_basicOpen_eq

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules HomogeneousLocalization"

namespace CanonicalToProjUniqueness

open AlgebraicGeometry.GradedOAlgebra

variable {S : Type u} [CommRing S] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of S)) (L : X.Modules)
    (R : Type u) [CommRing R] [Algebra S R] (𝓡 : ℕ → Submodule S R) [GradedAlgebra 𝓡]
    (ι : ∀ n : ℕ, 𝓡 n → Γ(L.tensorPow n, ⊤)) (θ₁ θ₂ : X ⟶ Proj 𝓡)
    (h₁ : IsCanonicalToProj f L R 𝓡 ι θ₁) (h₂ : IsCanonicalToProj f L R 𝓡 ι θ₂)
    (hpre : ∀ (n : ℕ), 0 < n → ∀ σ : 𝓡 n,
      θ₁ ⁻¹ᵁ Proj.basicOpen 𝓡 (σ : R) = θ₂ ⁻¹ᵁ Proj.basicOpen 𝓡 (σ : R))
    (hpow : ∀ (n : ℕ), 0 < n → ∀ (σ : 𝓡 n) (k : ℕ),
      Scheme.Modules.IsFrameOn (ι (k • n) ⟨(σ : R) ^ k, SetLike.pow_mem_graded k σ.2⟩) (θ₁ ⁻¹ᵁ Proj.basicOpen 𝓡 (σ : R)))

include h₂ in

theorem appLE_smul_of_eq (n : ℕ) (hn : 0 < n) (σ : 𝓡 n) (k : ℕ) (s : 𝓡 (k • n))
    (W : X.Opens) (hW : W = θ₂ ⁻¹ᵁ Proj.basicOpen 𝓡 (σ : R)) :
    (θ₂.appLE (Proj.basicOpen 𝓡 (σ : R)) W hW.le
        (Proj.awayToSection 𝓡 (σ : R) (Away.mk 𝓡 σ.2 k (s : R) s.2))) •
      (L.tensorPow (k • n)).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op
        (ι (k • n) ⟨(σ : R) ^ k, SetLike.pow_mem_graded k σ.2⟩)
    = (L.tensorPow (k • n)).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (ι (k • n) s) := by
  subst hW
  exact h₂.appLE_awayToSection_smul n hn σ k s

include h₁ h₂ hpre hpow in

theorem appLE_eq (n : ℕ) (hn : 0 < n) (σ : 𝓡 n) :
    θ₁.appLE (Proj.basicOpen 𝓡 (σ : R)) (θ₁ ⁻¹ᵁ Proj.basicOpen 𝓡 (σ : R)) le_rfl =
      θ₂.appLE (Proj.basicOpen 𝓡 (σ : R)) (θ₁ ⁻¹ᵁ Proj.basicOpen 𝓡 (σ : R)) (hpre n hn σ).le := by
  ext x
  have hsurj : Function.Surjective (Proj.awayToSection 𝓡 (σ : R)) := by
    rw [← Proj.basicOpenIsoAway_hom 𝓡 (σ : R) σ.2 hn]
    exact (ConcreteCategory.bijective_of_isIso _).2
  obtain ⟨y, rfl⟩ := hsurj x
  obtain ⟨k, a, ha, rfl⟩ := Away.mk_surjective 𝓡 σ.2 y
  have e₁ := h₁.appLE_awayToSection_smul n hn σ k ⟨a, ha⟩
  have e₂ := appLE_smul_of_eq f L R 𝓡 ι θ₂ h₂ n hn σ k ⟨a, ha⟩ (θ₁ ⁻¹ᵁ Proj.basicOpen 𝓡 (σ : R)) (hpre n hn σ)
  exact ((hpow n hn σ k).existsUnique le_top le_rfl _).unique e₁ e₂

include h₁ h₂ hpre hpow in

theorem resLE_eq (n : ℕ) (hn : 0 < n) (σ : 𝓡 n) :
    θ₁.resLE (Proj.basicOpen 𝓡 (σ : R)) (θ₁ ⁻¹ᵁ Proj.basicOpen 𝓡 (σ : R)) le_rfl =
      θ₂.resLE (Proj.basicOpen 𝓡 (σ : R)) (θ₁ ⁻¹ᵁ Proj.basicOpen 𝓡 (σ : R)) (by rw [hpre n hn σ]) := by
  haveI : IsAffine (Proj.basicOpen 𝓡 (σ : R)).toScheme := Proj.isAffineOpen_basicOpen 𝓡 (σ : R) σ.2 hn
  apply ext_of_isAffine
  simp only [Scheme.Hom.appTop, Scheme.Hom.resLE_app_top, appLE_eq f L R 𝓡 ι θ₁ θ₂ h₁ h₂ hpre hpow n hn σ]

end CanonicalToProjUniqueness

open CanonicalToProjUniqueness in
theorem solution
    {S : Type u} [CommRing S] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of S)) (L : X.Modules)
    (R : Type u) [CommRing R] [Algebra S R] (𝓡 : ℕ → Submodule S R) [GradedAlgebra 𝓡]
    (ι : ∀ n : ℕ, 𝓡 n → Γ(L.tensorPow n, ⊤))
    (θ₁ θ₂ : X ⟶ Proj 𝓡)
    (h₁ : AlgebraicGeometry.GradedOAlgebra.IsCanonicalToProj f L R 𝓡 ι θ₁)
    (h₂ : AlgebraicGeometry.GradedOAlgebra.IsCanonicalToProj f L R 𝓡 ι θ₂)
    (hpre : ∀ (n : ℕ), 0 < n → ∀ σ : 𝓡 n,
      θ₁ ⁻¹ᵁ Proj.basicOpen 𝓡 (σ : R) = θ₂ ⁻¹ᵁ Proj.basicOpen 𝓡 (σ : R))
    (hpow : ∀ (n : ℕ), 0 < n → ∀ (σ : 𝓡 n) (k : ℕ),
      Scheme.Modules.IsFrameOn (ι (k • n) ⟨(σ : R) ^ k, SetLike.pow_mem_graded k σ.2⟩) (θ₁ ⁻¹ᵁ Proj.basicOpen 𝓡 (σ : R))) :
    θ₁ = θ₂ := by
  refine Scheme.hom_ext_of_forall θ₁ θ₂ fun x => ?_
  obtain ⟨i, y, hy⟩ := (Proj.affineOpenCover 𝓡).openCover.exists_eq (θ₁.base x)
  have hx : θ₁.base x ∈ Proj.basicOpen 𝓡 (i.2 : R) := by
    rw [← Proj.opensRange_awayι 𝓡 (i.2 : R) i.2.2 i.1.2]; exact ⟨y, hy⟩
  refine ⟨θ₁ ⁻¹ᵁ Proj.basicOpen 𝓡 (i.2 : R), hx, ?_⟩
  have key := resLE_eq f L R 𝓡 ι θ₁ θ₂ h₁ h₂ hpre hpow i.1.1 i.1.2 i.2
  have e₁ := Scheme.Hom.resLE_comp_ι θ₁ (U := Proj.basicOpen 𝓡 (i.2 : R)) (V := θ₁ ⁻¹ᵁ Proj.basicOpen 𝓡 (i.2 : R)) le_rfl
  have e₂ := Scheme.Hom.resLE_comp_ι θ₂ (U := Proj.basicOpen 𝓡 (i.2 : R)) (V := θ₁ ⁻¹ᵁ Proj.basicOpen 𝓡 (i.2 : R))
    (by rw [hpre i.1.1 i.1.2 i.2])
  rw [← e₁, ← e₂, key]
end S_AlgebraicGeometry_GradedOAlgebra_IsCanonicalToProj_eq_of_preimage_basicOpen_eq
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules HomogeneousLocalization

theorem AlgebraicGeometry.GradedOAlgebra.IsCanonicalToProj.eq_of_preimage_basicOpen_eq
    {S : Type u} [CommRing S] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of S)) (L : X.Modules)
    (R : Type u) [CommRing R] [Algebra S R] (𝓡 : ℕ → Submodule S R) [GradedAlgebra 𝓡]
    (ι : ∀ n : ℕ, 𝓡 n → Γ(L.tensorPow n, ⊤))
    (θ₁ θ₂ : X ⟶ Proj 𝓡)
    (h₁ : AlgebraicGeometry.GradedOAlgebra.IsCanonicalToProj f L R 𝓡 ι θ₁)
    (h₂ : AlgebraicGeometry.GradedOAlgebra.IsCanonicalToProj f L R 𝓡 ι θ₂)
    (hpre : ∀ (n : ℕ), 0 < n → ∀ σ : 𝓡 n,
      θ₁ ⁻¹ᵁ Proj.basicOpen 𝓡 (σ : R) = θ₂ ⁻¹ᵁ Proj.basicOpen 𝓡 (σ : R))
    (hpow : ∀ (n : ℕ), 0 < n → ∀ (σ : 𝓡 n) (k : ℕ),
      Scheme.Modules.IsFrameOn (ι (k • n) ⟨(σ : R) ^ k, SetLike.pow_mem_graded k σ.2⟩) (θ₁ ⁻¹ᵁ Proj.basicOpen 𝓡 (σ : R))) :
    θ₁ = θ₂ := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_GradedOAlgebra_IsCanonicalToProj_eq_of_preimage_basicOpen_eq.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_GradedOAlgebra_IsCanonicalToProj_preimage_basicOpen_comp_projMap_eq

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

universe u

noncomputable section

p2m_open "CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_GradedOAlgebra_IsCanonicalToProj_preimage_basicOpen_comp_projMap_eq.AlgebraicGeometry HomogeneousLocalization"

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.basicOpen_res Proj.opensRange_awayι Scheme.Modules.pullback Proj.basicOpen_pow Spec Spec.map Scheme Proj.awayι Proj.affineOpenCover Proj Scheme.basicOpen_appLE Scheme.Modules.pullbackPushforwardAdjunction Proj.basicOpen Proj.basicOpen_mul Scheme.Modules Proj.awayToSection Proj.map Scheme.Modules.map_smul GradedOAlgebra.IsCanonicalToProj Scheme.Modules.tensorPowMapIso Scheme.Modules.pullbackTensorPowIso GradedOAlgebra.IsSectionRing Scheme.Modules.IsFrameOn Scheme.Modules.IsInvertible GradedOAlgebra.IsCanonicalToProj.comp_projMap GradedOAlgebra.IsCanonicalToProj.comp_of_commSq Proj.basicOpen_mul_eq_basicOpen_awayToSection"
namespace GradedOAlgebra
p2m_export "AlgebraicGeometry.GradedOAlgebra" "IsCanonicalToProj IsSectionRing IsCanonicalToProj.comp_projMap IsCanonicalToProj.comp_of_commSq"
namespace PreimageBasicOpen
p2m_open "AlgebraicGeometry.GradedOAlgebra AlgebraicGeometry"

open AlgebraicGeometry.Scheme.Modules

theorem isUnit_of_isFrameOn_smul {X : Scheme.{u}} {M : X.Modules} {U V W : X.Opens} (s : Γ(M, U))
    (hs : IsFrameOn s V) (hWU : W ≤ U) (hWV : W ≤ V) (g : Γ(X, W))
    (hg : IsFrameOn (g • M.presheaf.map (homOfLE hWU).op s) W) : IsUnit g := by
  have hb := hg (le_refl W) (le_refl W)
  have hid : ∀ t : Γ(M, W), M.presheaf.map (homOfLE (le_refl W)).op t = t := fun t => by
    rw [show (homOfLE (le_refl W)).op = 𝟙 (Opposite.op W) from rfl, CategoryTheory.Functor.map_id]
    rfl
  obtain ⟨g', hg'⟩ := hb.2 (M.presheaf.map (homOfLE hWU).op s)
  dsimp only at hg'
  rw [hid, smul_smul] at hg'
  have h1 : (g' * g) • M.presheaf.map (homOfLE hWU).op s =
      (1 : Γ(X, W)) • M.presheaf.map (homOfLE hWU).op s := by
    rw [hg', one_smul]
  have h2 : g' * g = 1 := (hs hWU hWV).1 h1
  exact isUnit_iff_exists_inv'.2 ⟨g', h2⟩

section SameCharts

variable {S : Type u} [CommRing S] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of S)} {L : X.Modules}
  {R : Type u} [CommRing R] [Algebra S R] {𝓡 : ℕ → Submodule S R} [GradedAlgebra 𝓡]
  {ι : ∀ n : ℕ, 𝓡 n → Γ(L.tensorPow n, ⊤)} {θ₁ θ₂ : X ⟶ Proj 𝓡}

theorem exists_mem_basicOpen (p : Proj 𝓡) :
    ∃ (m : ℕ) (hm : 0 < m) (τ : 𝓡 m), p ∈ Proj.basicOpen 𝓡 (τ : R) := by
  have hp := (Proj.affineOpenCover 𝓡).covers p
  change p ∈ (Proj.awayι 𝓡 _ _ _).opensRange at hp
  rw [Proj.opensRange_awayι] at hp
  exact ⟨_, ((Proj.affineOpenCover 𝓡).idx p).1.2, _, hp⟩

theorem preimage_basicOpen_le (h₁ : IsCanonicalToProj f L R 𝓡 ι θ₁) (h₂ : IsCanonicalToProj f L R 𝓡 ι θ₂)
    {n : ℕ} (hn : 0 < n) (σ : 𝓡 n) :
    θ₂ ⁻¹ᵁ Proj.basicOpen 𝓡 (σ : R) ≤ θ₁ ⁻¹ᵁ Proj.basicOpen 𝓡 (σ : R) := by
  intro x hx₂
  obtain ⟨m, hm, τ, hτ⟩ := exists_mem_basicOpen (𝓡 := 𝓡) (θ₁.base x)

  set M : X.Modules := L.tensorPow (n • m) with hM
  set U₁ : (Proj 𝓡).Opens := Proj.basicOpen 𝓡 (τ : R) with hU₁
  set V₁ : X.Opens := θ₁ ⁻¹ᵁ Proj.basicOpen 𝓡 (τ : R) with hV₁
  set V₂ : X.Opens := θ₂ ⁻¹ᵁ Proj.basicOpen 𝓡 (σ : R) with hV₂
  have hx₁ : x ∈ V₁ := hτ
  have hσm : (σ : R) ^ m ∈ 𝓡 (n • m) := by
    rw [smul_eq_mul, Nat.mul_comm]; exact SetLike.pow_mem_graded m σ.2
  set s₁ : 𝓡 (n • m) := ⟨(σ : R) ^ m, hσm⟩ with hs₁
  set t₁ : 𝓡 (n • m) := ⟨(τ : R) ^ n, SetLike.pow_mem_graded n τ.2⟩ with ht₁

  set g : Γ(X, V₁) := θ₁.appLE U₁ V₁ le_rfl
      (Proj.awayToSection 𝓡 (τ : R) (Away.mk 𝓡 τ.2 n ((σ : R) ^ m) hσm)) with hg
  have key : g • M.presheaf.map (homOfLE (le_top : V₁ ≤ ⊤)).op (ι (n • m) t₁) =
      M.presheaf.map (homOfLE (le_top : V₁ ≤ ⊤)).op (ι (n • m) s₁) :=
    h₁.appLE_awayToSection_smul m hm τ n s₁

  have hnm : 0 < n • m := by rw [smul_eq_mul]; exact Nat.mul_pos hn hm
  have hfr₁ : IsFrameOn (ι (n • m) t₁) V₁ := by
    have := h₁.isFrameOn (n • m) hnm t₁
    rwa [Proj.basicOpen_pow 𝓡 _ n hn] at this
  have hfr₂ : IsFrameOn (ι (n • m) s₁) V₂ := by
    have := h₂.isFrameOn (n • m) hnm s₁
    rwa [Proj.basicOpen_pow 𝓡 _ m hm] at this

  set W : X.Opens := V₁ ⊓ V₂ with hW
  have hxW : x ∈ W := Opens.mem_inf.mpr ⟨hx₁, hx₂⟩
  set gW : Γ(X, W) := X.presheaf.map (homOfLE (inf_le_left : W ≤ V₁)).op g with hgW
  have res : ∀ u : Γ(M, ⊤), M.presheaf.map (homOfLE (inf_le_left : W ≤ V₁)).op
      (M.presheaf.map (homOfLE (le_top : V₁ ≤ ⊤)).op u) = M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op u := by
    intro u
    rw [← CategoryTheory.comp_apply, ← M.presheaf.map_comp]
    rfl
  have keyW : gW • M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (ι (n • m) t₁) =
      M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (ι (n • m) s₁) := by
    have := congrArg (M.presheaf.map (homOfLE (inf_le_left : W ≤ V₁)).op) key
    rwa [Scheme.Modules.map_smul, res, res] at this
  have hgfr : IsFrameOn (gW • M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (ι (n • m) t₁)) W := by
    rw [keyW]
    exact (hfr₂.map (homOfLE (le_top : W ≤ ⊤))).mono inf_le_right
  have hunit : IsUnit gW := isUnit_of_isFrameOn_smul (ι (n • m) t₁) hfr₁ le_top inf_le_left gW hgfr

  have hxg : x ∈ X.basicOpen g := by
    have h := X.basicOpen_of_isUnit hunit
    rw [hgW, Scheme.basicOpen_res] at h
    have : x ∈ W ⊓ X.basicOpen g := by rw [h]; exact hxW
    exact (Opens.mem_inf.mp this).2
  have h52 := AlgebraicGeometry.Proj.basicOpen_mul_eq_basicOpen_awayToSection 𝓡 τ.2 hm σ.2 hn
  change Proj.basicOpen 𝓡 ((τ : R) * σ) =
    (Proj 𝓡).basicOpen (Proj.awayToSection 𝓡 (τ : R) (Away.mk 𝓡 τ.2 n ((σ : R) ^ m) hσm)) at h52
  rw [hg, Scheme.basicOpen_appLE, ← h52, Proj.basicOpen_mul] at hxg
  exact (Opens.mem_inf.mp (Opens.mem_inf.mp hxg).2).2

theorem preimage_basicOpen_eq (h₁ : IsCanonicalToProj f L R 𝓡 ι θ₁) (h₂ : IsCanonicalToProj f L R 𝓡 ι θ₂)
    {n : ℕ} (hn : 0 < n) (σ : 𝓡 n) :
    θ₁ ⁻¹ᵁ Proj.basicOpen 𝓡 (σ : R) = θ₂ ⁻¹ᵁ Proj.basicOpen 𝓡 (σ : R) :=
  le_antisymm (preimage_basicOpen_le h₂ h₁ hn σ) (preimage_basicOpen_le h₁ h₂ hn σ)

end SameCharts

theorem isFrameOn_of_deg_eq_zero {S' : Type u} [CommRing S'] {X' : Scheme.{u}}
    {f' : X' ⟶ Spec (CommRingCat.of S')} {L' : X'.Modules}
    {R' : Type u} [CommRing R'] [Algebra S' R'] {𝓡' : ℕ → Submodule S' R'} [GradedAlgebra 𝓡']
    {ι' : ∀ n : ℕ, 𝓡' n → Γ(L'.tensorPow n, ⊤)} (hR' : IsSectionRing f' L' R' 𝓡' ι')
    {m : ℕ} (hm : m = 0) (x : 𝓡' m) (hx : (x : R') = 1) (V : X'.Opens) :
    IsFrameOn (ι' m x) V := by
  subst hm
  obtain rfl : x = ⟨1, SetLike.GradedOne.one_mem⟩ := Subtype.ext hx
  rw [hR'.map_one]
  exact isFrameOn_unitSection V

end AlgebraicGeometry.GradedOAlgebra.PreimageBasicOpen

end

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_GradedOAlgebra_IsCanonicalToProj_preimage_basicOpen_comp_projMap_eq.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules HomogeneousLocalization"

theorem solution
    {S : Type u} [CommRing S] (S' : Type u) [CommRing S'] [Algebra S S']
    {X X' : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of S)) (f' : X' ⟶ Spec (CommRingCat.of S')) (c : X' ⟶ X)
    (hc : IsPullback c f' f (Spec.map (CommRingCat.ofHom (algebraMap S S'))))
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L) (L' : X'.Modules) (e : (Scheme.Modules.pullback c).obj L ≅ L')
    (R : Type u) [CommRing R] [Algebra S R] (𝓡 : ℕ → Submodule S R) [GradedAlgebra 𝓡]
    (ι : ∀ n : ℕ, 𝓡 n → Γ(L.tensorPow n, ⊤)) (hR : AlgebraicGeometry.GradedOAlgebra.IsSectionRing f L R 𝓡 ι)
    (R' : Type u) [CommRing R'] [Algebra S' R'] [Algebra S R'] [IsScalarTower S S' R']
    (𝓡' : ℕ → Submodule S' R') [GradedAlgebra 𝓡']
    (ι' : ∀ n : ℕ, 𝓡' n → Γ(L'.tensorPow n, ⊤)) (hR' : AlgebraicGeometry.GradedOAlgebra.IsSectionRing f' L' R' 𝓡' ι')
    (ϑ : R →ₐ[S] R') (hϑdeg : ∀ n, ∀ x ∈ 𝓡 n, ϑ x ∈ 𝓡' n)
    (hϑ : ∀ (n : ℕ) (x : 𝓡 n), ι' n ⟨ϑ x, hϑdeg n x x.2⟩ =
        ((Scheme.Modules.pullbackTensorPowIso c L n ≪≫ Scheme.Modules.tensorPowMapIso e n).hom.app ⊤)
          ((((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app (L.tensorPow n)).app ⊤) (ι n x)))
    (hirr : HomogeneousIdeal.irrelevant 𝓡' ≤
      (HomogeneousIdeal.irrelevant 𝓡).map ({ ϑ.toRingHom with map_mem := fun h => hϑdeg _ _ h } : 𝓡 →+*ᵍ 𝓡'))
    (θ : X ⟶ Proj 𝓡) (hθ : AlgebraicGeometry.GradedOAlgebra.IsCanonicalToProj f L R 𝓡 ι θ)
    (θ' : X' ⟶ Proj 𝓡') (hθ' : AlgebraicGeometry.GradedOAlgebra.IsCanonicalToProj f' L' R' 𝓡' ι' θ') :
    ∀ (n : ℕ), 0 < n → ∀ σ : 𝓡 n,
      (θ' ≫ Proj.map ({ ϑ.toRingHom with map_mem := fun h => hϑdeg _ _ h } : 𝓡 →+*ᵍ 𝓡') hirr) ⁻¹ᵁ Proj.basicOpen 𝓡 (σ : R) =
          (c ≫ θ) ⁻¹ᵁ Proj.basicOpen 𝓡 (σ : R) ∧
      ∀ (k : ℕ),
        Scheme.Modules.IsFrameOn
          (((Scheme.Modules.pullbackTensorPowIso c L (k • n) ≪≫ Scheme.Modules.tensorPowMapIso e (k • n)).hom.app ⊤)
            ((((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app (L.tensorPow (k • n))).app ⊤)
              (ι (k • n) ⟨(σ : R) ^ k, SetLike.pow_mem_graded k σ.2⟩)))
          ((θ' ≫ Proj.map ({ ϑ.toRingHom with map_mem := fun h => hϑdeg _ _ h } : 𝓡 →+*ᵍ 𝓡') hirr) ⁻¹ᵁ Proj.basicOpen 𝓡 (σ : R)) := by
  open AlgebraicGeometry.GradedOAlgebra.PreimageBasicOpen in
  intro n hn σ

  have h₁ := AlgebraicGeometry.GradedOAlgebra.IsCanonicalToProj.comp_projMap S' f' L' R 𝓡 R' 𝓡' ι' ϑ hϑdeg
    hirr θ' hθ'
  have h₂ := AlgebraicGeometry.GradedOAlgebra.IsCanonicalToProj.comp_of_commSq S' f f' c hc.w L L' e R 𝓡 ι θ hθ
  have hι : (fun (n : ℕ) (x : 𝓡 n) => ι' n ⟨ϑ x, hϑdeg n x x.2⟩) =
      (fun (n : ℕ) (x : 𝓡 n) =>
        ((Scheme.Modules.pullbackTensorPowIso c L n ≪≫ Scheme.Modules.tensorPowMapIso e n).hom.app ⊤)
          ((((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app (L.tensorPow n)).app ⊤) (ι n x))) :=
    funext fun n => funext fun x => hϑ n x
  rw [hι] at h₁
  refine ⟨AlgebraicGeometry.GradedOAlgebra.PreimageBasicOpen.preimage_basicOpen_eq h₁ h₂ hn σ, fun k => ?_⟩
  cases k with
  | zero =>
    rw [← hϑ]
    exact AlgebraicGeometry.GradedOAlgebra.PreimageBasicOpen.isFrameOn_of_deg_eq_zero hR' (by simp) _
      (by simp) _
  | succ k =>
    have := h₁.isFrameOn ((k + 1) • n) (by rw [smul_eq_mul]; exact Nat.mul_pos k.succ_pos hn)
      ⟨(σ : R) ^ (k + 1), SetLike.pow_mem_graded (k + 1) σ.2⟩
    rwa [Proj.basicOpen_pow 𝓡 _ (k + 1) k.succ_pos] at this
end S_AlgebraicGeometry_GradedOAlgebra_IsCanonicalToProj_preimage_basicOpen_comp_projMap_eq
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules HomogeneousLocalization

theorem AlgebraicGeometry.GradedOAlgebra.IsCanonicalToProj.preimage_basicOpen_comp_projMap_eq
    {S : Type u} [CommRing S] (S' : Type u) [CommRing S'] [Algebra S S']
    {X X' : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of S)) (f' : X' ⟶ Spec (CommRingCat.of S')) (c : X' ⟶ X)
    (hc : IsPullback c f' f (Spec.map (CommRingCat.ofHom (algebraMap S S'))))
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L) (L' : X'.Modules) (e : (Scheme.Modules.pullback c).obj L ≅ L')
    (R : Type u) [CommRing R] [Algebra S R] (𝓡 : ℕ → Submodule S R) [GradedAlgebra 𝓡]
    (ι : ∀ n : ℕ, 𝓡 n → Γ(L.tensorPow n, ⊤)) (hR : AlgebraicGeometry.GradedOAlgebra.IsSectionRing f L R 𝓡 ι)
    (R' : Type u) [CommRing R'] [Algebra S' R'] [Algebra S R'] [IsScalarTower S S' R']
    (𝓡' : ℕ → Submodule S' R') [GradedAlgebra 𝓡']
    (ι' : ∀ n : ℕ, 𝓡' n → Γ(L'.tensorPow n, ⊤)) (hR' : AlgebraicGeometry.GradedOAlgebra.IsSectionRing f' L' R' 𝓡' ι')
    (ϑ : R →ₐ[S] R') (hϑdeg : ∀ n, ∀ x ∈ 𝓡 n, ϑ x ∈ 𝓡' n)
    (hϑ : ∀ (n : ℕ) (x : 𝓡 n), ι' n ⟨ϑ x, hϑdeg n x x.2⟩ =
        ((Scheme.Modules.pullbackTensorPowIso c L n ≪≫ Scheme.Modules.tensorPowMapIso e n).hom.app ⊤)
          ((((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app (L.tensorPow n)).app ⊤) (ι n x)))
    (hirr : HomogeneousIdeal.irrelevant 𝓡' ≤
      (HomogeneousIdeal.irrelevant 𝓡).map ({ ϑ.toRingHom with map_mem := fun h => hϑdeg _ _ h } : 𝓡 →+*ᵍ 𝓡'))
    (θ : X ⟶ Proj 𝓡) (hθ : AlgebraicGeometry.GradedOAlgebra.IsCanonicalToProj f L R 𝓡 ι θ)
    (θ' : X' ⟶ Proj 𝓡') (hθ' : AlgebraicGeometry.GradedOAlgebra.IsCanonicalToProj f' L' R' 𝓡' ι' θ') :
    ∀ (n : ℕ), 0 < n → ∀ σ : 𝓡 n,
      (θ' ≫ Proj.map ({ ϑ.toRingHom with map_mem := fun h => hϑdeg _ _ h } : 𝓡 →+*ᵍ 𝓡') hirr) ⁻¹ᵁ Proj.basicOpen 𝓡 (σ : R) =
          (c ≫ θ) ⁻¹ᵁ Proj.basicOpen 𝓡 (σ : R) ∧
      ∀ (k : ℕ),
        Scheme.Modules.IsFrameOn
          (((Scheme.Modules.pullbackTensorPowIso c L (k • n) ≪≫ Scheme.Modules.tensorPowMapIso e (k • n)).hom.app ⊤)
            ((((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app (L.tensorPow (k • n))).app ⊤)
              (ι (k • n) ⟨(σ : R) ^ k, SetLike.pow_mem_graded k σ.2⟩)))
          ((θ' ≫ Proj.map ({ ϑ.toRingHom with map_mem := fun h => hϑdeg _ _ h } : 𝓡 →+*ᵍ 𝓡') hirr) ⁻¹ᵁ Proj.basicOpen 𝓡 (σ : R)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_GradedOAlgebra_IsCanonicalToProj_preimage_basicOpen_comp_projMap_eq.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_GradedOAlgebra_IsCanonicalToProj_comp_map_eq_comp

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules HomogeneousLocalization"

theorem solution
    {S : Type u} [CommRing S] (S' : Type u) [CommRing S'] [Algebra S S']
    {X X' : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of S)) (f' : X' ⟶ Spec (CommRingCat.of S')) (c : X' ⟶ X)
    (hc : IsPullback c f' f (Spec.map (CommRingCat.ofHom (algebraMap S S'))))
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L) (L' : X'.Modules) (e : (Scheme.Modules.pullback c).obj L ≅ L')
    (R : Type u) [CommRing R] [Algebra S R] (𝓡 : ℕ → Submodule S R) [GradedAlgebra 𝓡]
    (ι : ∀ n : ℕ, 𝓡 n → Γ(L.tensorPow n, ⊤)) (hR : AlgebraicGeometry.GradedOAlgebra.IsSectionRing f L R 𝓡 ι)
    (R' : Type u) [CommRing R'] [Algebra S' R'] [Algebra S R'] [IsScalarTower S S' R']
    (𝓡' : ℕ → Submodule S' R') [GradedAlgebra 𝓡']
    (ι' : ∀ n : ℕ, 𝓡' n → Γ(L'.tensorPow n, ⊤)) (hR' : AlgebraicGeometry.GradedOAlgebra.IsSectionRing f' L' R' 𝓡' ι')
    (ϑ : R →ₐ[S] R') (hϑdeg : ∀ n, ∀ x ∈ 𝓡 n, ϑ x ∈ 𝓡' n)
    (hϑ : ∀ (n : ℕ) (x : 𝓡 n), ι' n ⟨ϑ x, hϑdeg n x x.2⟩ =
        ((Scheme.Modules.pullbackTensorPowIso c L n ≪≫ Scheme.Modules.tensorPowMapIso e n).hom.app ⊤)
          ((((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app (L.tensorPow n)).app ⊤) (ι n x)))
    (hirr : HomogeneousIdeal.irrelevant 𝓡' ≤
      (HomogeneousIdeal.irrelevant 𝓡).map ({ ϑ.toRingHom with map_mem := fun h => hϑdeg _ _ h } : 𝓡 →+*ᵍ 𝓡'))
    (θ : X ⟶ Proj 𝓡) (hθ : AlgebraicGeometry.GradedOAlgebra.IsCanonicalToProj f L R 𝓡 ι θ)
    (θ' : X' ⟶ Proj 𝓡') (hθ' : AlgebraicGeometry.GradedOAlgebra.IsCanonicalToProj f' L' R' 𝓡' ι' θ') :
    θ' ≫ Proj.map ({ ϑ.toRingHom with map_mem := fun h => hϑdeg _ _ h } : 𝓡 →+*ᵍ 𝓡') hirr = c ≫ θ := by

  have hsq : c ≫ f = f' ≫ Spec.map (CommRingCat.ofHom (algebraMap S S')) := hc.w

  have hPB := AlgebraicGeometry.GradedOAlgebra.IsCanonicalToProj.comp_of_commSq S' f f' c hsq L L' e R 𝓡 ι θ hθ

  have hMAP := AlgebraicGeometry.GradedOAlgebra.IsCanonicalToProj.comp_projMap S' f' L' R 𝓡 R' 𝓡' ι' ϑ hϑdeg hirr θ' hθ'

  have hι : (fun (n : ℕ) (x : 𝓡 n) => ι' n ⟨ϑ x, hϑdeg n x x.2⟩) =
      (fun (n : ℕ) (x : 𝓡 n) =>
        ((Scheme.Modules.pullbackTensorPowIso c L n ≪≫ Scheme.Modules.tensorPowMapIso e n).hom.app ⊤)
          ((((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app (L.tensorPow n)).app ⊤) (ι n x))) := by
    funext n x; exact hϑ n x
  rw [hι] at hMAP

  have hPRE := AlgebraicGeometry.GradedOAlgebra.IsCanonicalToProj.preimage_basicOpen_comp_projMap_eq S' f f' c hc L hL L' e
    R 𝓡 ι hR R' 𝓡' ι' hR' ϑ hϑdeg hϑ hirr θ hθ θ' hθ'
  exact AlgebraicGeometry.GradedOAlgebra.IsCanonicalToProj.eq_of_preimage_basicOpen_eq
    (f' ≫ Spec.map (CommRingCat.ofHom (algebraMap S S'))) L' R 𝓡 _ _ _ hMAP hPB
    (fun n hn σ => (hPRE n hn σ).1) (fun n hn σ k => (hPRE n hn σ).2 k)
end S_AlgebraicGeometry_GradedOAlgebra_IsCanonicalToProj_comp_map_eq_comp
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules HomogeneousLocalization

theorem AlgebraicGeometry.GradedOAlgebra.IsCanonicalToProj.comp_map_eq_comp
    {S : Type u} [CommRing S] (S' : Type u) [CommRing S'] [Algebra S S']
    {X X' : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of S)) (f' : X' ⟶ Spec (CommRingCat.of S')) (c : X' ⟶ X)
    (hc : IsPullback c f' f (Spec.map (CommRingCat.ofHom (algebraMap S S'))))
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L) (L' : X'.Modules) (e : (Scheme.Modules.pullback c).obj L ≅ L')
    (R : Type u) [CommRing R] [Algebra S R] (𝓡 : ℕ → Submodule S R) [GradedAlgebra 𝓡]
    (ι : ∀ n : ℕ, 𝓡 n → Γ(L.tensorPow n, ⊤)) (hR : AlgebraicGeometry.GradedOAlgebra.IsSectionRing f L R 𝓡 ι)
    (R' : Type u) [CommRing R'] [Algebra S' R'] [Algebra S R'] [IsScalarTower S S' R']
    (𝓡' : ℕ → Submodule S' R') [GradedAlgebra 𝓡']
    (ι' : ∀ n : ℕ, 𝓡' n → Γ(L'.tensorPow n, ⊤)) (hR' : AlgebraicGeometry.GradedOAlgebra.IsSectionRing f' L' R' 𝓡' ι')
    (ϑ : R →ₐ[S] R') (hϑdeg : ∀ n, ∀ x ∈ 𝓡 n, ϑ x ∈ 𝓡' n)
    (hϑ : ∀ (n : ℕ) (x : 𝓡 n), ι' n ⟨ϑ x, hϑdeg n x x.2⟩ =
        ((Scheme.Modules.pullbackTensorPowIso c L n ≪≫ Scheme.Modules.tensorPowMapIso e n).hom.app ⊤)
          ((((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app (L.tensorPow n)).app ⊤) (ι n x)))
    (hirr : HomogeneousIdeal.irrelevant 𝓡' ≤
      (HomogeneousIdeal.irrelevant 𝓡).map ({ ϑ.toRingHom with map_mem := fun h => hϑdeg _ _ h } : 𝓡 →+*ᵍ 𝓡'))
    (θ : X ⟶ Proj 𝓡) (hθ : AlgebraicGeometry.GradedOAlgebra.IsCanonicalToProj f L R 𝓡 ι θ)
    (θ' : X' ⟶ Proj 𝓡') (hθ' : AlgebraicGeometry.GradedOAlgebra.IsCanonicalToProj f' L' R' 𝓡' ι' θ') :
    θ' ≫ Proj.map ({ ϑ.toRingHom with map_mem := fun h => hϑdeg _ _ h } : 𝓡 →+*ᵍ 𝓡') hirr = c ≫ θ := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_GradedOAlgebra_IsCanonicalToProj_comp_map_eq_comp.solution
end
section
namespace FermatProofs.S_HomogeneousIdeal_irrelevant_le_map_of_forall_le_span_image

set_option autoImplicit false

universe u

theorem solution
    {S : Type u} [CommRing S] {S' : Type u} [CommRing S']
    (R : Type u) [CommRing R] [Algebra S R] (𝓡 : ℕ → Submodule S R) [GradedAlgebra 𝓡]
    (R' : Type u) [CommRing R'] [Algebra S' R'] (𝓡' : ℕ → Submodule S' R') [GradedAlgebra 𝓡']
    (ϑ : R →+* R') (hϑdeg : ∀ n, ∀ x ∈ 𝓡 n, ϑ x ∈ 𝓡' n)
    (hspan : ∀ n, 0 < n → 𝓡' n ≤ Submodule.span S' (ϑ '' (𝓡 n : Set R))) :
    HomogeneousIdeal.irrelevant 𝓡' ≤
      (HomogeneousIdeal.irrelevant 𝓡).map ({ ϑ with map_mem := fun h => hϑdeg _ _ h } : 𝓡 →+*ᵍ 𝓡') := by
  classical
  refine toIdeal_le_toIdeal_iff.mp fun x hx => ?_
  rw [HomogeneousIdeal.toIdeal_map]
  rw [← DirectSum.sum_support_decompose 𝓡' x]
  refine Ideal.sum_mem _ fun n _ => ?_
  by_cases h0 : n = 0
  · subst h0
    have h00 : (DirectSum.decompose 𝓡' x 0 : R') = 0 := by
      simpa [HomogeneousIdeal.mem_iff, HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply] using hx
    rw [h00]
    exact Ideal.zero_mem _
  · have hmem : (DirectSum.decompose 𝓡' x n : R') ∈ Submodule.span S' (ϑ '' (𝓡 n : Set R)) :=
      hspan n (Nat.pos_of_ne_zero h0) (DirectSum.decompose 𝓡' x n).2
    have hT : ϑ '' (𝓡 n : Set R) ⊆
        ((((HomogeneousIdeal.irrelevant 𝓡).toIdeal.map
          ({ ϑ with map_mem := fun h => hϑdeg _ _ h } : 𝓡 →+*ᵍ 𝓡')).restrictScalars S' : Submodule S' R') : Set R') := by
      rintro _ ⟨r, hr, rfl⟩
      exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem 𝓡 (Nat.pos_of_ne_zero h0) hr)
    exact Submodule.span_le.mpr hT hmem
end S_HomogeneousIdeal_irrelevant_le_map_of_forall_le_span_image
end FermatProofs
end
section

set_option autoImplicit false

universe u

theorem HomogeneousIdeal.irrelevant_le_map_of_forall_le_span_image
    {S : Type u} [CommRing S] {S' : Type u} [CommRing S']
    (R : Type u) [CommRing R] [Algebra S R] (𝓡 : ℕ → Submodule S R) [GradedAlgebra 𝓡]
    (R' : Type u) [CommRing R'] [Algebra S' R'] (𝓡' : ℕ → Submodule S' R') [GradedAlgebra 𝓡']
    (ϑ : R →+* R') (hϑdeg : ∀ n, ∀ x ∈ 𝓡 n, ϑ x ∈ 𝓡' n)
    (hspan : ∀ n, 0 < n → 𝓡' n ≤ Submodule.span S' (ϑ '' (𝓡 n : Set R))) :
    HomogeneousIdeal.irrelevant 𝓡' ≤
      (HomogeneousIdeal.irrelevant 𝓡).map ({ ϑ with map_mem := fun h => hϑdeg _ _ h } : 𝓡 →+*ᵍ 𝓡') := by p2m_exact_reverting @_root_.FermatProofs.S_HomogeneousIdeal_irrelevant_le_map_of_forall_le_span_image.solution
end
section
namespace FermatProofs.S_Algebra_TensorProduct_descent_datum_trans_symm_of_apply_tmul

set_option autoImplicit false

universe u

open TensorProduct Algebra.TensorProduct

theorem solution
    {S : Type u} [CommRing S] (S' : Type u) [CommRing S'] [Algebra S S']
    (A' : Type u) [CommRing A'] [Algebra S A'] [Algebra S' A'] [IsScalarTower S S' A']
    (𝒜' : ℕ → Submodule S' A')
    (A'' : Type u) [CommRing A''] [Algebra (S' ⊗[S] S') A''] [Algebra S A''] [IsScalarTower S (S' ⊗[S] S') A'']
    (𝒜'' : ℕ → Submodule (S' ⊗[S] S') A'')
    (ϑ₁ ϑ₂ : A' →ₐ[S] A'')
    (hϑ₁lin : ∀ (s : S') (a : A'), ϑ₁ (s • a) = algebraMap (S' ⊗[S] S') A'' (s ⊗ₜ 1) * ϑ₁ a)
    (hϑ₂lin : ∀ (s : S') (a : A'), ϑ₂ (s • a) = algebraMap (S' ⊗[S] S') A'' (1 ⊗ₜ s) * ϑ₂ a)
    (hϑ₁deg : ∀ n, ∀ a ∈ 𝒜' n, ϑ₁ a ∈ 𝒜'' n)
    (hspan₂ : ∀ n, 𝒜'' n ≤ Submodule.span (S' ⊗[S] S') (ϑ₂ '' (𝒜' n : Set A')))
    (β₁ : A' ⊗[S] S' ≃ₐ[S] A'')
    (hβ₁ : ∀ (a : A') (t : S'), β₁ (a ⊗ₜ t) = ϑ₁ a * algebraMap (S' ⊗[S] S') A'' (1 ⊗ₜ t))
    (β₂ : S' ⊗[S] A' ≃ₐ[S] A'')
    (hβ₂ : ∀ (s : S') (a : A'), β₂ (s ⊗ₜ a) = algebraMap (S' ⊗[S] S') A'' (s ⊗ₜ 1) * ϑ₂ a) :
    let φ : A' ⊗[S] S' ≃ₐ[S] S' ⊗[S] A' := β₁.trans β₂.symm
    φ.toAlgHom.comp (Algebra.TensorProduct.map (IsScalarTower.toAlgHom S S' A') (AlgHom.id S S')) =
        Algebra.TensorProduct.map (AlgHom.id S S') (IsScalarTower.toAlgHom S S' A') ∧
      (∀ (n : ℕ) (a : A'), a ∈ 𝒜' n → ∀ t : S', φ (a ⊗ₜ t) ∈ ((𝒜' n).restrictScalars S).baseChange S') ∧
      (∀ a : A',
        a ∈ AlgHom.equalizer (φ.toAlgHom.comp (Algebra.TensorProduct.includeLeft : A' →ₐ[S] A' ⊗[S] S'))
              (Algebra.TensorProduct.includeRight : A' →ₐ[S] S' ⊗[S] A') ↔
          ϑ₁ a = ϑ₂ a) := by
  intro φ
  have hφ : ∀ x, φ x = β₂.symm (β₁ x) := fun _ => rfl

  have e1 : ∀ s t : S', β₁ (algebraMap S' A' s ⊗ₜ t) = algebraMap (S' ⊗[S] S') A'' (s ⊗ₜ t) := fun s t => by
    rw [hβ₁, Algebra.algebraMap_eq_smul_one (A := A') s, hϑ₁lin, map_one, mul_one, ← map_mul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have e2 : ∀ s t : S', β₂ (s ⊗ₜ algebraMap S' A' t) = algebraMap (S' ⊗[S] S') A'' (s ⊗ₜ t) := fun s t => by
    rw [hβ₂, Algebra.algebraMap_eq_smul_one (A := A') t, hϑ₂lin, map_one, mul_one, ← map_mul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hβ₂st : ∀ s t : S', β₂.symm (algebraMap (S' ⊗[S] S') A'' (s ⊗ₜ t)) = s ⊗ₜ algebraMap S' A' t :=
    fun s t => by rw [AlgEquiv.symm_apply_eq, e2]
  have hβ₂ϑ : ∀ a : A', β₂.symm (ϑ₂ a) = 1 ⊗ₜ a := fun a => by
    rw [AlgEquiv.symm_apply_eq, hβ₂, ← Algebra.TensorProduct.one_def, map_one, one_mul]
  refine ⟨?_, ?_, ?_⟩
  ·
    refine Algebra.TensorProduct.ext' fun s t => ?_
    change φ (algebraMap S' A' s ⊗ₜ t) = s ⊗ₜ algebraMap S' A' t
    rw [hφ, AlgEquiv.symm_apply_eq, e1, e2]
  ·
    intro n a ha t
    set P : Submodule S' (S' ⊗[S] A') := ((𝒜' n).restrictScalars S).baseChange S' with hP

    have hstab : ∀ (s c : S') (z : S' ⊗[S] A'), z ∈ P → (s ⊗ₜ[S] algebraMap S' A' c) * z ∈ P := by
      intro s c z hz
      rw [hP, Submodule.baseChange_eq_span] at hz ⊢
      induction hz using Submodule.span_induction with
      | mem z h =>
        obtain ⟨m, hm, rfl⟩ := h
        change (s ⊗ₜ[S] algebraMap S' A' c) * ((1 : S') ⊗ₜ[S] (m : A')) ∈ _
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← Algebra.smul_def, ← mul_one s, ← smul_eq_mul,
          ← TensorProduct.smul_tmul']
        refine Submodule.smul_mem _ s (Submodule.subset_span ⟨c • m, ?_, rfl⟩)
        exact (𝒜' n).smul_mem c hm
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
      | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx

    have hstab' : ∀ (u : S' ⊗[S] S') (z : S' ⊗[S] A'), z ∈ P →
        β₂.symm (algebraMap (S' ⊗[S] S') A'' u) * z ∈ P := by
      intro u z hz
      induction u using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero, zero_mul]; exact Submodule.zero_mem _
      | tmul s c => rw [hβ₂st]; exact hstab s c z hz
      | add u₁ u₂ h₁ h₂ => rw [map_add, map_add, add_mul]; exact Submodule.add_mem _ h₁ h₂

    have key : ∀ y ∈ Submodule.span (S' ⊗[S] S') (ϑ₂ '' (𝒜' n : Set A')), β₂.symm y ∈ P := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y h =>
        obtain ⟨a', ha', rfl⟩ := h
        rw [hβ₂ϑ, hP]
        exact Submodule.tmul_mem_baseChange_of_mem 1 ha'
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | smul u y _ hy => rw [Algebra.smul_def, map_mul]; exact hstab' u _ hy

    rw [hφ, hβ₁]
    refine key _ (hspan₂ n ?_)
    rw [mul_comm, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (hϑ₁deg n a ha)
  ·
    intro a
    rw [AlgHom.mem_equalizer]
    change φ (a ⊗ₜ 1) = 1 ⊗ₜ a ↔ ϑ₁ a = ϑ₂ a
    rw [hφ, AlgEquiv.symm_apply_eq, hβ₁, hβ₂, ← Algebra.TensorProduct.one_def, map_one, mul_one, one_mul]
end S_Algebra_TensorProduct_descent_datum_trans_symm_of_apply_tmul
end FermatProofs
end
section

set_option autoImplicit false

universe u

open TensorProduct Algebra.TensorProduct

theorem Algebra.TensorProduct.descent_datum_trans_symm_of_apply_tmul
    {S : Type u} [CommRing S] (S' : Type u) [CommRing S'] [Algebra S S']
    (A' : Type u) [CommRing A'] [Algebra S A'] [Algebra S' A'] [IsScalarTower S S' A']
    (𝒜' : ℕ → Submodule S' A')
    (A'' : Type u) [CommRing A''] [Algebra (S' ⊗[S] S') A''] [Algebra S A''] [IsScalarTower S (S' ⊗[S] S') A'']
    (𝒜'' : ℕ → Submodule (S' ⊗[S] S') A'')
    (ϑ₁ ϑ₂ : A' →ₐ[S] A'')
    (hϑ₁lin : ∀ (s : S') (a : A'), ϑ₁ (s • a) = algebraMap (S' ⊗[S] S') A'' (s ⊗ₜ 1) * ϑ₁ a)
    (hϑ₂lin : ∀ (s : S') (a : A'), ϑ₂ (s • a) = algebraMap (S' ⊗[S] S') A'' (1 ⊗ₜ s) * ϑ₂ a)
    (hϑ₁deg : ∀ n, ∀ a ∈ 𝒜' n, ϑ₁ a ∈ 𝒜'' n)
    (hspan₂ : ∀ n, 𝒜'' n ≤ Submodule.span (S' ⊗[S] S') (ϑ₂ '' (𝒜' n : Set A')))
    (β₁ : A' ⊗[S] S' ≃ₐ[S] A'')
    (hβ₁ : ∀ (a : A') (t : S'), β₁ (a ⊗ₜ t) = ϑ₁ a * algebraMap (S' ⊗[S] S') A'' (1 ⊗ₜ t))
    (β₂ : S' ⊗[S] A' ≃ₐ[S] A'')
    (hβ₂ : ∀ (s : S') (a : A'), β₂ (s ⊗ₜ a) = algebraMap (S' ⊗[S] S') A'' (s ⊗ₜ 1) * ϑ₂ a) :
    let φ : A' ⊗[S] S' ≃ₐ[S] S' ⊗[S] A' := β₁.trans β₂.symm
    φ.toAlgHom.comp (Algebra.TensorProduct.map (IsScalarTower.toAlgHom S S' A') (AlgHom.id S S')) =
        Algebra.TensorProduct.map (AlgHom.id S S') (IsScalarTower.toAlgHom S S' A') ∧
      (∀ (n : ℕ) (a : A'), a ∈ 𝒜' n → ∀ t : S', φ (a ⊗ₜ t) ∈ ((𝒜' n).restrictScalars S).baseChange S') ∧
      (∀ a : A',
        a ∈ AlgHom.equalizer (φ.toAlgHom.comp (Algebra.TensorProduct.includeLeft : A' →ₐ[S] A' ⊗[S] S'))
              (Algebra.TensorProduct.includeRight : A' →ₐ[S] S' ⊗[S] A') ↔
          ϑ₁ a = ϑ₂ a) := by p2m_exact_reverting @_root_.FermatProofs.S_Algebra_TensorProduct_descent_datum_trans_symm_of_apply_tmul.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_exists_descent_of_faithfullyFlat_of_cocycle
attribute [-instance] AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free PresheafOfModules.ExteriorPower.instModulePresheafAb
attribute [-simp] AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app Algebra.DescentCofaces.i₁_apply Algebra.DescentCofaces.i₂_apply Algebra.DescentCofaces.c₁₂_tmul Algebra.DescentCofaces.c₂₃_tmul Algebra.DescentCofaces.c₁₃_tmul AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.Scheme.Hom.kaehlerPresheaf_obj PresheafOfModules.exteriorPower_map_ιMulti PresheafOfModules.ExteriorPower.appₗ_apply AlgebraicGeometry.Scheme.Modules.exteriorPower_obj AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_ofRelEffDivisor AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_I AlgebraicGeometry.mapOnProdOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.mk.sizeOf_spec AlgebraicGeometry.RelEffCartierDiv.mk.injEq AlgebraicGeometry.mapOnProdOver_snd AlgebraicGeometry.mapOnProdOver_fst AlgebraicGeometry.mapOnProdOver_snd_assoc
attribute [-simp] AlgebraicGeometry.mapOnProdOver_id AlgebraicCurve.RelEffDivisor.mk.sizeOf_spec AlgebraicCurve.mapOnProd_fst AlgebraicCurve.mapOnProd_fst_assoc AlgebraicCurve.mapOnProd_snd AlgebraicCurve.UnivDivisorPack.mk.injEq AlgebraicCurve.RelEffDivisor.mk.injEq AlgebraicCurve.UnivDivisorPack.mk.sizeOf_spec AlgebraicCurve.mapOnProd_snd_assoc AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection AlgebraicGeometry.Scheme.Modules.pullbackSection_def AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules HomogeneousLocalization"
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

theorem solution
    {S : Type u} [CommRing S] (S' : Type u) [CommRing S'] [Algebra S S'] [Module.FaithfullyFlat S S']
    (X' : Scheme.{u}) (f' : X' ⟶ Spec (CommRingCat.of S'))
    (L' : X'.Modules) (hL' : Scheme.Modules.IsInvertible L') (hva : Scheme.Modules.ClosedImmersionBySections L' f')
    (X'' : Scheme.{u}) (f'' : X'' ⟶ Spec (CommRingCat.of (S' ⊗[S] S')))
    (a₁ a₂ : X'' ⟶ X')
    (ha₁ : IsPullback a₁ f'' f' (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S').toRingHom)))
    (ha₂ : IsPullback a₂ f'' f' (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').toRingHom)))
    (X''' : Scheme.{u}) (f''' : X''' ⟶ Spec (CommRingCat.of (S' ⊗[S] (S' ⊗[S] S'))))
    (b₁₂ b₁₃ b₂₃ : X''' ⟶ X'')
    (hb₁₂ : IsPullback b₁₂ f''' f'' (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.map (AlgHom.id S S') (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S')).toRingHom)))
    (hb₁₃ : IsPullback b₁₃ f''' f'' (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.map (AlgHom.id S S') (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S')).toRingHom)))
    (hb₂₃ : IsPullback b₂₃ f''' f'' (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : S' ⊗[S] S' →ₐ[S] S' ⊗[S] (S' ⊗[S] S')).toRingHom)))
    (h₁ : b₁₂ ≫ a₁ = b₁₃ ≫ a₁) (h₂ : b₁₂ ≫ a₂ = b₂₃ ≫ a₁) (h₃ : b₁₃ ≫ a₂ = b₂₃ ≫ a₂)
    (ψ : (Scheme.Modules.pullback a₁).obj L' ≅ (Scheme.Modules.pullback a₂).obj L')
    (hψ : ((Scheme.Modules.pullbackCongr h₁).app L').symm ≪≫ ((Scheme.Modules.pullbackComp b₁₂ a₁).app L').symm ≪≫ (Scheme.Modules.pullback b₁₂).mapIso ψ ≪≫ ((Scheme.Modules.pullbackComp b₁₂ a₂).app L') ≪≫
          ((Scheme.Modules.pullbackCongr h₂).app L') ≪≫ ((Scheme.Modules.pullbackComp b₂₃ a₁).app L').symm ≪≫ (Scheme.Modules.pullback b₂₃).mapIso ψ ≪≫ ((Scheme.Modules.pullbackComp b₂₃ a₂).app L') ≪≫ ((Scheme.Modules.pullbackCongr h₃).app L').symm
        = ((Scheme.Modules.pullbackComp b₁₃ a₁).app L').symm ≪≫ (Scheme.Modules.pullback b₁₃).mapIso ψ ≪≫ ((Scheme.Modules.pullbackComp b₁₃ a₂).app L')) :
    ∃ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of S)) (c : X' ⟶ X)
      (_ : IsPullback c f' f (Spec.map (CommRingCat.ofHom (algebraMap S S')))),
      a₁ ≫ c = a₂ ≫ c ∧
      ∃ (L : X.Modules), Scheme.Modules.IsInvertible L ∧
        Nonempty ((Scheme.Modules.pullback c).obj L ≅ L') := by
  classical

  obtain ⟨N, 𝔓, h𝔓⟩ := hva
  haveI : IsClosedImmersion 𝔓.toProj := h𝔓
  haveI : IsProper f' := by rw [← 𝔓.toProj_π]; infer_instance
  have hva' : Scheme.Modules.ClosedImmersionBySections L' f' := ⟨N, 𝔓, h𝔓⟩

  have hincl : (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S').toRingHom = algebraMap S' (S' ⊗[S] S') :=
    RingHom.ext fun _ => rfl
  have ha₁' : IsPullback a₁ f'' f' (Spec.map (CommRingCat.ofHom (algebraMap S' (S' ⊗[S] S')))) := by
    rw [← hincl]; exact ha₁

  obtain ⟨R', _, _, 𝓡', _, ι', hR'⟩ := AlgebraicGeometry.GradedOAlgebra.exists_isSectionRing f' L' hL'
  letI : Algebra S R' := ((algebraMap S' R').comp (algebraMap S S')).toAlgebra
  haveI : IsScalarTower S S' R' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hL'' : Scheme.Modules.IsInvertible ((Scheme.Modules.pullback a₁).obj L') := hL'.pullback a₁
  obtain ⟨R'', _, _, 𝓡'', _, ι'', hR''⟩ :=
    AlgebraicGeometry.GradedOAlgebra.exists_isSectionRing f'' ((Scheme.Modules.pullback a₁).obj L') hL''
  letI : Algebra S R'' := ((algebraMap (S' ⊗[S] S') R'').comp (algebraMap S (S' ⊗[S] S'))).toAlgebra
  haveI : IsScalarTower S (S' ⊗[S] S') R'' :=
    IsScalarTower.of_algebraMap_eq (R := S) (S := S' ⊗[S] S') (A := R'') (fun _ => rfl)

  obtain ⟨ϑ₁, hϑ₁deg, hϑ₁, hϑ₁lin, hspan₁, hbij₁⟩ :=
    AlgebraicGeometry.GradedOAlgebra.IsSectionRing.exists_algHom_bijective_lift_of_isPullback_includeLeft
      S' f' f'' a₁ ha₁ L' hL' _ (Iso.refl _) R' 𝓡' ι' hR' R'' 𝓡'' ι'' hR''
  obtain ⟨ϑ₂, hϑ₂deg, hϑ₂, hϑ₂lin, hspan₂, hbij₂⟩ :=
    AlgebraicGeometry.GradedOAlgebra.IsSectionRing.exists_algHom_bijective_lift_of_isPullback_includeRight
      S' f' f'' a₂ ha₂ L' hL' _ ψ.symm R' 𝓡' ι' hR' R'' 𝓡'' ι'' hR''
  set β₁ : R' ⊗[S] S' ≃ₐ[S] R'' := AlgEquiv.ofBijective _ hbij₁ with hβ₁def
  set β₂ : S' ⊗[S] R' ≃ₐ[S] R'' := AlgEquiv.ofBijective _ hbij₂ with hβ₂def
  have hβ₁ : ∀ (r : R') (t : S'), β₁ (r ⊗ₜ t) = ϑ₁ r * algebraMap (S' ⊗[S] S') R'' (1 ⊗ₜ t) := by
    intro r t; simp [hβ₁def, Algebra.TensorProduct.lift_tmul]
  have hβ₂ : ∀ (s : S') (r : R'), β₂ (s ⊗ₜ r) = algebraMap (S' ⊗[S] S') R'' (s ⊗ₜ 1) * ϑ₂ r := by
    intro s r; simp [hβ₂def, Algebra.TensorProduct.lift_tmul]

  obtain ⟨hφlin, hφdeg, hφeq⟩ :=
    Algebra.TensorProduct.descent_datum_trans_symm_of_apply_tmul S' R' 𝓡' R'' 𝓡'' ϑ₁ ϑ₂ hϑ₁lin hϑ₂lin
      hϑ₁deg hspan₂ β₁ hβ₁ β₂ hβ₂
  have hφcoc :=
    AlgebraicGeometry.GradedOAlgebra.IsSectionRing.cocycle_trans_symm_of_cocycle S' X' f' L' hL' hva' X'' f'' a₁ a₂
      ha₁ ha₂ X''' f''' b₁₂ b₁₃ b₂₃ hb₁₂ hb₁₃ hb₂₃ h₁ h₂ h₃ ψ hψ R' 𝓡' ι' hR' R'' 𝓡'' ι'' hR'' ϑ₁ ϑ₂ hϑ₁deg hϑ₂deg
      hϑ₁ hϑ₂ hϑ₁lin hϑ₂lin β₁ hβ₁ β₂ hβ₂

  obtain ⟨hbijA, hhomA⟩ :=
    Algebra.bijective_tensorProduct_equalizer_of_faithfullyFlat_of_cocycle S' R' 𝓡' (β₁.trans β₂.symm) hφlin hφdeg hφcoc
  set A : Subalgebra S R' :=
    AlgHom.equalizer ((β₁.trans β₂.symm).toAlgHom.comp (Algebra.TensorProduct.includeLeft : R' →ₐ[S] R' ⊗[S] S'))
      (Algebra.TensorProduct.includeRight : R' →ₐ[S] S' ⊗[S] R') with hAdef
  obtain ⟨𝓐, _, h𝓐, -, hbcA, hirrA⟩ :=
    Subalgebra.exists_gradedAlgebra_isBaseChange_of_bijective_of_decompose_mem S' R' 𝓡' A hbijA hhomA

  have hc₀ := AlgebraicGeometry.GradedOAlgebra.isPullback_projMap_of_isBaseChange S' A 𝓐 R' 𝓡' A.val h𝓐 hbcA hirrA

  obtain ⟨θ', hθ'⟩ := AlgebraicGeometry.GradedOAlgebra.IsSectionRing.exists_isCanonicalToProj f' L' R' 𝓡' ι' hR' hL' hva'
  haveI : IsIso θ' := AlgebraicGeometry.GradedOAlgebra.IsCanonicalToProj.isIso f' L' R' 𝓡' ι' hR' hL' hva' θ' hθ'
  have hva'' : Scheme.Modules.ClosedImmersionBySections ((Scheme.Modules.pullback a₁).obj L') f'' := by
    obtain ⟨𝔓'', -, -, hsq⟩ := AlgebraicGeometry.Scheme.Modules.ProjPresentation.exists_baseChange_of_isPullback ha₁' 𝔓
    exact ⟨N, 𝔓'', MorphismProperty.of_isPullback (P := @IsClosedImmersion) hsq h𝔓⟩
  obtain ⟨θ'', hθ''⟩ :=
    AlgebraicGeometry.GradedOAlgebra.IsSectionRing.exists_isCanonicalToProj f'' _ R'' 𝓡'' ι'' hR'' hL'' hva''

  have hirr₁ := HomogeneousIdeal.irrelevant_le_map_of_forall_le_span_image R' 𝓡' R'' 𝓡'' ϑ₁.toRingHom hϑ₁deg
    (fun n _ => hspan₁ n)
  have hirr₂ := HomogeneousIdeal.irrelevant_le_map_of_forall_le_span_image R' 𝓡' R'' 𝓡'' ϑ₂.toRingHom hϑ₂deg
    (fun n _ => hspan₂ n)
  have hnat₁ : θ'' ≫ Proj.map ({ ϑ₁.toRingHom with map_mem := fun h => hϑ₁deg _ _ h } : 𝓡' →+*ᵍ 𝓡'') hirr₁ = a₁ ≫ θ' := by
    letI : Algebra S' R'' := ((algebraMap (S' ⊗[S] S') R'').comp (algebraMap S' (S' ⊗[S] S'))).toAlgebra
    haveI : IsScalarTower S' (S' ⊗[S] S') R'' :=
      IsScalarTower.of_algebraMap_eq (R := S') (S := S' ⊗[S] S') (A := R'') (fun _ => rfl)
    let ϑ₁' : R' →ₐ[S'] R'' :=
      { toRingHom := ϑ₁.toRingHom
        commutes' := fun s => by
          change ϑ₁ (algebraMap S' R' s) = algebraMap (S' ⊗[S] S') R'' (algebraMap S' (S' ⊗[S] S') s)
          rw [Algebra.algebraMap_eq_smul_one, hϑ₁lin, map_one, mul_one]; rfl }
    exact AlgebraicGeometry.GradedOAlgebra.IsCanonicalToProj.comp_map_eq_comp (S' ⊗[S] S') f' f'' a₁ ha₁' L' hL' _
      (Iso.refl _) R' 𝓡' ι' hR' R'' 𝓡'' ι'' hR'' ϑ₁' hϑ₁deg hϑ₁ hirr₁ θ' hθ' θ'' hθ''
  have hnat₂ : θ'' ≫ Proj.map ({ ϑ₂.toRingHom with map_mem := fun h => hϑ₂deg _ _ h } : 𝓡' →+*ᵍ 𝓡'') hirr₂ = a₂ ≫ θ' := by
    letI instR : Algebra S' (S' ⊗[S] S') := Algebra.TensorProduct.rightAlgebra
    letI : Algebra S' R'' :=
      ((algebraMap (S' ⊗[S] S') R'').comp (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').toRingHom).toAlgebra

    haveI hst := IsScalarTower.of_algebraMap_eq (R := S') (S := S' ⊗[S] S') (A := R'') (fun _ => rfl)
    let ϑ₂' : R' →ₐ[S'] R'' :=
      { toRingHom := ϑ₂.toRingHom
        commutes' := fun s => by
          change ϑ₂ (algebraMap S' R' s) = algebraMap (S' ⊗[S] S') R'' ((1 : S') ⊗ₜ s)
          rw [Algebra.algebraMap_eq_smul_one, hϑ₂lin, map_one, mul_one] }
    exact AlgebraicGeometry.GradedOAlgebra.IsCanonicalToProj.comp_map_eq_comp (S' ⊗[S] S') f' f'' a₂ ha₂ L' hL' _
      ψ.symm R' 𝓡' ι' hR' R'' 𝓡'' ι'' hR'' ϑ₂' hϑ₂deg hϑ₂ hirr₂ θ' hθ' θ'' hθ''

  have map_congr : ∀ (g₁ g₂ : 𝓐 →+*ᵍ 𝓡'') (_ : g₁ = g₂)
      (p₁ : HomogeneousIdeal.irrelevant 𝓡'' ≤ (HomogeneousIdeal.irrelevant 𝓐).map g₁)
      (p₂ : HomogeneousIdeal.irrelevant 𝓡'' ≤ (HomogeneousIdeal.irrelevant 𝓐).map g₂), Proj.map g₁ p₁ = Proj.map g₂ p₂ := by
    rintro g₁ _ rfl _ _; rfl
  have hca : a₁ ≫ θ' ≫ Proj.map ({ A.val.toRingHom with map_mem := fun h => h𝓐 _ _ h } : 𝓐 →+*ᵍ 𝓡') hirrA =
      a₂ ≫ θ' ≫ Proj.map ({ A.val.toRingHom with map_mem := fun h => h𝓐 _ _ h } : 𝓐 →+*ᵍ 𝓡') hirrA := by
    rw [← Category.assoc, ← hnat₁, ← Category.assoc a₂, ← hnat₂, Category.assoc, Category.assoc, ← Proj.map_comp,
      ← Proj.map_comp]
    congr 1
    refine map_congr _ _ ?_ _ _
    ext x
    change ϑ₁ (x : R') = ϑ₂ (x : R')
    exact (hφeq x).mp x.2
  have hsq : IsPullback θ' f'
      (Proj.toSpecZero 𝓡' ≫ Spec.map (CommRingCat.ofHom ((GradedRing.projZeroRingHom' 𝓡').comp (algebraMap S' R'))))
      (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id]; exact hθ'.comp_toSpecZero⟩
  have hc := hsq.paste_horiz hc₀
  rw [Category.id_comp] at hc
  refine ⟨Proj 𝓐, _, _, hc, hca, ?_⟩
  exact AlgebraicGeometry.Scheme.Modules.IsInvertible.exists_isInvertible_pullback_iso_of_cocycle_of_isPullback S' X' f' L'
    hL' X'' f'' a₁ a₂ ha₁ ha₂ X''' f''' b₁₂ b₁₃ b₂₃ hb₁₂ hb₁₃ hb₂₃ h₁ h₂ h₃ ψ hψ (Proj 𝓐) _ _ hc hca
end S_AlgebraicGeometry_exists_descent_of_faithfullyFlat_of_cocycle
end FermatProofs
end
section
attribute [-instance] PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx
attribute [-instance] AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free PresheafOfModules.ExteriorPower.instModulePresheafAb
attribute [-simp] PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app Algebra.DescentCofaces.i₁_apply Algebra.DescentCofaces.i₂_apply Algebra.DescentCofaces.c₁₂_tmul Algebra.DescentCofaces.c₂₃_tmul Algebra.DescentCofaces.c₁₃_tmul AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec
attribute [-simp] AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.Scheme.Hom.kaehlerPresheaf_obj PresheafOfModules.exteriorPower_map_ιMulti PresheafOfModules.ExteriorPower.appₗ_apply AlgebraicGeometry.Scheme.Modules.exteriorPower_obj AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_ofRelEffDivisor AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_I AlgebraicGeometry.mapOnProdOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.mk.sizeOf_spec AlgebraicGeometry.RelEffCartierDiv.mk.injEq AlgebraicGeometry.mapOnProdOver_snd AlgebraicGeometry.mapOnProdOver_fst AlgebraicGeometry.mapOnProdOver_snd_assoc AlgebraicGeometry.mapOnProdOver_id AlgebraicCurve.RelEffDivisor.mk.sizeOf_spec AlgebraicCurve.mapOnProd_fst AlgebraicCurve.mapOnProd_fst_assoc AlgebraicCurve.mapOnProd_snd AlgebraicCurve.UnivDivisorPack.mk.injEq AlgebraicCurve.RelEffDivisor.mk.injEq AlgebraicCurve.UnivDivisorPack.mk.sizeOf_spec AlgebraicCurve.mapOnProd_snd_assoc AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection AlgebraicGeometry.Scheme.Modules.pullbackSection_def AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

theorem AlgebraicGeometry.exists_descent_of_faithfullyFlat_of_cocycle
    {S : Type u} [CommRing S] (S' : Type u) [CommRing S'] [Algebra S S'] [Module.FaithfullyFlat S S']
    (X' : Scheme.{u}) (f' : X' ⟶ Spec (CommRingCat.of S'))
    (L' : X'.Modules) (hL' : Scheme.Modules.IsInvertible L') (hva : Scheme.Modules.ClosedImmersionBySections L' f')
    (X'' : Scheme.{u}) (f'' : X'' ⟶ Spec (CommRingCat.of (S' ⊗[S] S')))
    (a₁ a₂ : X'' ⟶ X')
    (ha₁ : IsPullback a₁ f'' f' (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S').toRingHom)))
    (ha₂ : IsPullback a₂ f'' f' (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').toRingHom)))
    (X''' : Scheme.{u}) (f''' : X''' ⟶ Spec (CommRingCat.of (S' ⊗[S] (S' ⊗[S] S'))))
    (b₁₂ b₁₃ b₂₃ : X''' ⟶ X'')
    (hb₁₂ : IsPullback b₁₂ f''' f'' (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.map (AlgHom.id S S') (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S')).toRingHom)))
    (hb₁₃ : IsPullback b₁₃ f''' f'' (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.map (AlgHom.id S S') (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S')).toRingHom)))
    (hb₂₃ : IsPullback b₂₃ f''' f'' (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : S' ⊗[S] S' →ₐ[S] S' ⊗[S] (S' ⊗[S] S')).toRingHom)))
    (h₁ : b₁₂ ≫ a₁ = b₁₃ ≫ a₁) (h₂ : b₁₂ ≫ a₂ = b₂₃ ≫ a₁) (h₃ : b₁₃ ≫ a₂ = b₂₃ ≫ a₂)
    (ψ : (Scheme.Modules.pullback a₁).obj L' ≅ (Scheme.Modules.pullback a₂).obj L')
    (hψ : ((Scheme.Modules.pullbackCongr h₁).app L').symm ≪≫ ((Scheme.Modules.pullbackComp b₁₂ a₁).app L').symm ≪≫ (Scheme.Modules.pullback b₁₂).mapIso ψ ≪≫ ((Scheme.Modules.pullbackComp b₁₂ a₂).app L') ≪≫
          ((Scheme.Modules.pullbackCongr h₂).app L') ≪≫ ((Scheme.Modules.pullbackComp b₂₃ a₁).app L').symm ≪≫ (Scheme.Modules.pullback b₂₃).mapIso ψ ≪≫ ((Scheme.Modules.pullbackComp b₂₃ a₂).app L') ≪≫ ((Scheme.Modules.pullbackCongr h₃).app L').symm
        = ((Scheme.Modules.pullbackComp b₁₃ a₁).app L').symm ≪≫ (Scheme.Modules.pullback b₁₃).mapIso ψ ≪≫ ((Scheme.Modules.pullbackComp b₁₃ a₂).app L')) :
    ∃ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of S)) (c : X' ⟶ X)
      (_ : IsPullback c f' f (Spec.map (CommRingCat.ofHom (algebraMap S S')))),
      a₁ ≫ c = a₂ ≫ c ∧
      ∃ (L : X.Modules), Scheme.Modules.IsInvertible L ∧
        Nonempty ((Scheme.Modules.pullback c).obj L ≅ L') := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_descent_of_faithfullyFlat_of_cocycle.solution
end
