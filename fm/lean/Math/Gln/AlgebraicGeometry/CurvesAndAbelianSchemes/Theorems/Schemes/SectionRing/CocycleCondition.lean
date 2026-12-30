import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.SectionRing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.Functor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SectionRing.PullbackAlgHom
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SectionRing.FlatBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.GradedRings.TensorProductBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModulePullback.CompTensor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModulePullback.CompUnit
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModulePullback.TensorUnitIso
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModulePullback.AdjunctionUnitComposition
import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.ProjPresentation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SectionRing.Existence
section
namespace FermatProofs.S_AlgebraicGeometry_GradedOAlgebra_IsSectionRing_exists_algHom_bijective_lift_tensorProduct_of_isPullback
attribute [-instance] AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free PresheafOfModules.ExteriorPower.instModulePresheafAb
attribute [-simp] AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.Scheme.Hom.kaehlerPresheaf_obj PresheafOfModules.exteriorPower_map_ιMulti PresheafOfModules.ExteriorPower.appₗ_apply AlgebraicGeometry.Scheme.Modules.exteriorPower_obj

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules"
open scoped TensorProduct

theorem solution
    {S : Type u} [CommRing S] (S' : Type u) [CommRing S'] [Algebra S S']
    (B : Type u) [CommRing B] [Algebra S B] [Module.Flat S B]
    {X' X'' : Scheme.{u}} (f' : X' ⟶ Spec (CommRingCat.of S')) [QuasiCompact f'] [IsSeparated f']
    (f'' : X'' ⟶ Spec (CommRingCat.of (S' ⊗[S] B))) (a : X'' ⟶ X')
    (ha : IsPullback a f'' f' (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] B).toRingHom)))
    (L' : X'.Modules) (hL' : Scheme.Modules.IsInvertible L') (L'' : X''.Modules) (e : (Scheme.Modules.pullback a).obj L' ≅ L'')
    (R' : Type u) [CommRing R'] [Algebra S' R'] [Algebra S R'] [IsScalarTower S S' R']
    (𝓡' : ℕ → Submodule S' R') [GradedAlgebra 𝓡']
    (ι' : ∀ n : ℕ, 𝓡' n → Γ(L'.tensorPow n, ⊤)) (hR' : AlgebraicGeometry.GradedOAlgebra.IsSectionRing f' L' R' 𝓡' ι')
    (R'' : Type u) [CommRing R''] [Algebra (S' ⊗[S] B) R''] [Algebra S R''] [IsScalarTower S (S' ⊗[S] B) R'']
    (𝓡'' : ℕ → Submodule (S' ⊗[S] B) R'') [GradedAlgebra 𝓡'']
    (ι'' : ∀ n : ℕ, 𝓡'' n → Γ(L''.tensorPow n, ⊤)) (hR'' : AlgebraicGeometry.GradedOAlgebra.IsSectionRing f'' L'' R'' 𝓡'' ι'') :
    ∃ (ϑ : R' →ₐ[S] R'') (hϑdeg : ∀ n, ∀ x ∈ 𝓡' n, ϑ x ∈ 𝓡'' n),
      (∀ (n : ℕ) (x : 𝓡' n), ι'' n ⟨ϑ x, hϑdeg n x x.2⟩ =
        ((Scheme.Modules.pullbackTensorPowIso a L' n ≪≫ Scheme.Modules.tensorPowMapIso e n).hom.app ⊤)
          ((((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app (L'.tensorPow n)).app ⊤) (ι' n x))) ∧
      (∀ (s : S') (x : R'), ϑ (s • x) = algebraMap (S' ⊗[S] B) R'' (s ⊗ₜ 1) * ϑ x) ∧
      (∀ n, 𝓡'' n ≤ Submodule.span (S' ⊗[S] B) (ϑ '' (𝓡' n : Set R'))) ∧
      Function.Bijective
        (Algebra.TensorProduct.lift ϑ
          ((IsScalarTower.toAlgHom S (S' ⊗[S] B) R'').comp (Algebra.TensorProduct.includeRight : B →ₐ[S] S' ⊗[S] B))
          (fun _ _ => Commute.all _ _) : R' ⊗[S] B →ₐ[S] R'') := by
  classical

  have hincl : (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] B).toRingHom = algebraMap S' (S' ⊗[S] B) :=
    RingHom.ext fun _ => rfl
  have ha' : IsPullback a f'' f' (Spec.map (CommRingCat.ofHom (algebraMap S' (S' ⊗[S] B)))) := by
    rw [← hincl]; exact ha

  letI : Algebra S' R'' := ((algebraMap (S' ⊗[S] B) R'').comp (algebraMap S' (S' ⊗[S] B))).toAlgebra
  haveI : IsScalarTower S' (S' ⊗[S] B) R'' :=
    IsScalarTower.of_algebraMap_eq (R := S') (S := S' ⊗[S] B) (A := R'') (fun _ => rfl)
  haveI : IsScalarTower S S' R'' :=
    IsScalarTower.of_algebraMap_eq (R := S) (S := S') (A := R'') (fun s => by
      change algebraMap S R'' s = algebraMap (S' ⊗[S] B) R'' (algebraMap S' (S' ⊗[S] B) (algebraMap S S' s))
      rw [← IsScalarTower.algebraMap_apply S S' (S' ⊗[S] B) s, ← IsScalarTower.algebraMap_apply S (S' ⊗[S] B) R'' s])

  obtain ⟨θ, hθdeg, hθ⟩ :=
    AlgebraicGeometry.GradedOAlgebra.IsSectionRing.exists_algHom_apply_eq_pullback_of_isPullback (S' ⊗[S] B) f' f'' a ha'
      L' L'' e R' 𝓡' ι' hR' R'' 𝓡'' ι'' hR''
  have hbc := fun n =>
    AlgebraicGeometry.GradedOAlgebra.IsSectionRing.isBaseChange_of_apply_eq_pullback_of_flat (S' ⊗[S] B) f' f'' a ha'
      L' hL' L'' e R' 𝓡' ι' hR' R'' 𝓡'' ι'' hR'' θ hθdeg hθ n

  have hbij := GradedAlgebra.bijective_tensorProduct_lift_of_forall_isBaseChange (S' ⊗[S] B) R' 𝓡' R'' 𝓡'' θ hθdeg hbc
  refine ⟨θ.restrictScalars S, hθdeg, hθ, ?_, ?_, ?_⟩
  ·
    intro s x
    change θ (s • x) = _
    rw [Algebra.smul_def, _root_.map_mul, AlgHom.commutes]; rfl
  ·
    intro n y hy
    obtain ⟨t, ht⟩ := (hbc n).equiv.surjective ⟨y, hy⟩
    rw [show y = ((hbc n).equiv t : R'') by rw [ht]]
    clear ht
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u x =>
      rw [IsBaseChange.equiv_tmul]
      change u • (θ (x : R')) ∈ _
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, x.2, rfl⟩)
    | add t₁ t₂ h₁ h₂ =>
      rw [_root_.map_add, Submodule.coe_add]
      exact Submodule.add_mem _ h₁ h₂
  ·
    let κ := Algebra.TensorProduct.cancelBaseChange S S' S' R' B
    have hfun : ⇑(Algebra.TensorProduct.lift (θ.restrictScalars S)
          ((IsScalarTower.toAlgHom S (S' ⊗[S] B) R'').comp (Algebra.TensorProduct.includeRight : B →ₐ[S] S' ⊗[S] B))
          (fun _ _ => Commute.all _ _) : R' ⊗[S] B →ₐ[S] R'') =
        ⇑(Algebra.TensorProduct.lift θ (IsScalarTower.toAlgHom S' (S' ⊗[S] B) R'') (fun _ _ => Commute.all _ _)) ∘ ⇑κ.symm := by
      funext z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul r t => simp [κ, Algebra.TensorProduct.lift_tmul]
      | add z₁ z₂ h₁ h₂ => simp only [_root_.map_add, Function.comp_apply] at h₁ h₂ ⊢; rw [h₁, h₂]
    rw [hfun]
    exact hbij.comp κ.symm.bijective
end S_AlgebraicGeometry_GradedOAlgebra_IsSectionRing_exists_algHom_bijective_lift_tensorProduct_of_isPullback
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free PresheafOfModules.ExteriorPower.instModulePresheafAb
attribute [-simp] AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.Scheme.Hom.kaehlerPresheaf_obj PresheafOfModules.exteriorPower_map_ιMulti PresheafOfModules.ExteriorPower.appₗ_apply AlgebraicGeometry.Scheme.Modules.exteriorPower_obj

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct

theorem AlgebraicGeometry.GradedOAlgebra.IsSectionRing.exists_algHom_bijective_lift_tensorProduct_of_isPullback
    {S : Type u} [CommRing S] (S' : Type u) [CommRing S'] [Algebra S S']
    (B : Type u) [CommRing B] [Algebra S B] [Module.Flat S B]
    {X' X'' : Scheme.{u}} (f' : X' ⟶ Spec (CommRingCat.of S')) [QuasiCompact f'] [IsSeparated f']
    (f'' : X'' ⟶ Spec (CommRingCat.of (S' ⊗[S] B))) (a : X'' ⟶ X')
    (ha : IsPullback a f'' f' (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] B).toRingHom)))
    (L' : X'.Modules) (hL' : Scheme.Modules.IsInvertible L') (L'' : X''.Modules) (e : (Scheme.Modules.pullback a).obj L' ≅ L'')
    (R' : Type u) [CommRing R'] [Algebra S' R'] [Algebra S R'] [IsScalarTower S S' R']
    (𝓡' : ℕ → Submodule S' R') [GradedAlgebra 𝓡']
    (ι' : ∀ n : ℕ, 𝓡' n → Γ(L'.tensorPow n, ⊤)) (hR' : AlgebraicGeometry.GradedOAlgebra.IsSectionRing f' L' R' 𝓡' ι')
    (R'' : Type u) [CommRing R''] [Algebra (S' ⊗[S] B) R''] [Algebra S R''] [IsScalarTower S (S' ⊗[S] B) R'']
    (𝓡'' : ℕ → Submodule (S' ⊗[S] B) R'') [GradedAlgebra 𝓡'']
    (ι'' : ∀ n : ℕ, 𝓡'' n → Γ(L''.tensorPow n, ⊤)) (hR'' : AlgebraicGeometry.GradedOAlgebra.IsSectionRing f'' L'' R'' 𝓡'' ι'') :
    ∃ (ϑ : R' →ₐ[S] R'') (hϑdeg : ∀ n, ∀ x ∈ 𝓡' n, ϑ x ∈ 𝓡'' n),
      (∀ (n : ℕ) (x : 𝓡' n), ι'' n ⟨ϑ x, hϑdeg n x x.2⟩ =
        ((Scheme.Modules.pullbackTensorPowIso a L' n ≪≫ Scheme.Modules.tensorPowMapIso e n).hom.app ⊤)
          ((((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app (L'.tensorPow n)).app ⊤) (ι' n x))) ∧
      (∀ (s : S') (x : R'), ϑ (s • x) = algebraMap (S' ⊗[S] B) R'' (s ⊗ₜ 1) * ϑ x) ∧
      (∀ n, 𝓡'' n ≤ Submodule.span (S' ⊗[S] B) (ϑ '' (𝓡' n : Set R'))) ∧
      Function.Bijective
        (Algebra.TensorProduct.lift ϑ
          ((IsScalarTower.toAlgHom S (S' ⊗[S] B) R'').comp (Algebra.TensorProduct.includeRight : B →ₐ[S] S' ⊗[S] B))
          (fun _ _ => Commute.all _ _) : R' ⊗[S] B →ₐ[S] R'') := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_GradedOAlgebra_IsSectionRing_exists_algHom_bijective_lift_tensorProduct_of_isPullback.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_GradedOAlgebra_ringHom_apply_eq_of_apply_eq_pullback

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules"
open scoped TensorProduct

theorem solution
    {X X' : Scheme.{u}} (c : X' ⟶ X) (L : X.Modules) (L' : X'.Modules)
    (e e' : (Scheme.Modules.pullback c).obj L ≅ L') (he : e = e')
    {S S' : Type u} [CommRing S] [CommRing S']
    (R : Type u) [CommRing R] [Algebra S R] (𝓡 : ℕ → Submodule S R) [GradedAlgebra 𝓡]
    (R' : Type u) [CommRing R'] [Algebra S' R'] (𝓡' : ℕ → Submodule S' R')
    (ι : ∀ n : ℕ, 𝓡 n → Γ(L.tensorPow n, ⊤)) (ι' : ∀ n : ℕ, 𝓡' n → Γ(L'.tensorPow n, ⊤))
    (hι' : ∀ n, Function.Injective (ι' n))
    (ϑ : R →+* R') (hϑdeg : ∀ n, ∀ x ∈ 𝓡 n, ϑ x ∈ 𝓡' n)
    (ϑ' : R →+* R') (hϑ'deg : ∀ n, ∀ x ∈ 𝓡 n, ϑ' x ∈ 𝓡' n)
    (hϑ : ∀ (n : ℕ) (x : 𝓡 n), ι' n ⟨ϑ x, hϑdeg n x x.2⟩ =
        ((Scheme.Modules.pullbackTensorPowIso c L n ≪≫ Scheme.Modules.tensorPowMapIso e n).hom.app ⊤)
          ((((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app (L.tensorPow n)).app ⊤) (ι n x)))
    (hϑ' : ∀ (n : ℕ) (x : 𝓡 n), ι' n ⟨ϑ' x, hϑ'deg n x x.2⟩ =
        ((Scheme.Modules.pullbackTensorPowIso c L n ≪≫ Scheme.Modules.tensorPowMapIso e' n).hom.app ⊤)
          ((((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app (L.tensorPow n)).app ⊤) (ι n x))) :
    ∀ x : R, ϑ x = ϑ' x := by
  classical
  subst he

  have exists_opens_agree_mem : ∀ (n : ℕ) (x : 𝓡 n), ϑ x = ϑ' x := fun n x =>
    congrArg Subtype.val (hι' n ((hϑ n x).trans (hϑ' n x).symm))

  intro x
  rw [← DirectSum.sum_support_decompose 𝓡 x, map_sum, map_sum]
  exact Finset.sum_congr rfl fun n _ => exists_opens_agree_mem n (DirectSum.decompose 𝓡 x n)
end S_AlgebraicGeometry_GradedOAlgebra_ringHom_apply_eq_of_apply_eq_pullback
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct

theorem AlgebraicGeometry.GradedOAlgebra.ringHom_apply_eq_of_apply_eq_pullback
    {X X' : Scheme.{u}} (c : X' ⟶ X) (L : X.Modules) (L' : X'.Modules)
    (e e' : (Scheme.Modules.pullback c).obj L ≅ L') (he : e = e')
    {S S' : Type u} [CommRing S] [CommRing S']
    (R : Type u) [CommRing R] [Algebra S R] (𝓡 : ℕ → Submodule S R) [GradedAlgebra 𝓡]
    (R' : Type u) [CommRing R'] [Algebra S' R'] (𝓡' : ℕ → Submodule S' R')
    (ι : ∀ n : ℕ, 𝓡 n → Γ(L.tensorPow n, ⊤)) (ι' : ∀ n : ℕ, 𝓡' n → Γ(L'.tensorPow n, ⊤))
    (hι' : ∀ n, Function.Injective (ι' n))
    (ϑ : R →+* R') (hϑdeg : ∀ n, ∀ x ∈ 𝓡 n, ϑ x ∈ 𝓡' n)
    (ϑ' : R →+* R') (hϑ'deg : ∀ n, ∀ x ∈ 𝓡 n, ϑ' x ∈ 𝓡' n)
    (hϑ : ∀ (n : ℕ) (x : 𝓡 n), ι' n ⟨ϑ x, hϑdeg n x x.2⟩ =
        ((Scheme.Modules.pullbackTensorPowIso c L n ≪≫ Scheme.Modules.tensorPowMapIso e n).hom.app ⊤)
          ((((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app (L.tensorPow n)).app ⊤) (ι n x)))
    (hϑ' : ∀ (n : ℕ) (x : 𝓡 n), ι' n ⟨ϑ' x, hϑ'deg n x x.2⟩ =
        ((Scheme.Modules.pullbackTensorPowIso c L n ≪≫ Scheme.Modules.tensorPowMapIso e' n).hom.app ⊤)
          ((((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app (L.tensorPow n)).app ⊤) (ι n x))) :
    ∀ x : R, ϑ x = ϑ' x := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_GradedOAlgebra_ringHom_apply_eq_of_apply_eq_pullback.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_pullbackTensorPowIso_trans_tensorPowMapIso_comp
attribute [-simp] AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_ofRelEffDivisor AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_I AlgebraicGeometry.mapOnProdOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.mk.sizeOf_spec AlgebraicGeometry.RelEffCartierDiv.mk.injEq AlgebraicGeometry.mapOnProdOver_snd AlgebraicGeometry.mapOnProdOver_fst AlgebraicGeometry.mapOnProdOver_snd_assoc AlgebraicGeometry.mapOnProdOver_id AlgebraicCurve.RelEffDivisor.mk.sizeOf_spec AlgebraicCurve.mapOnProd_fst AlgebraicCurve.mapOnProd_fst_assoc AlgebraicCurve.mapOnProd_snd AlgebraicCurve.UnivDivisorPack.mk.injEq AlgebraicCurve.RelEffDivisor.mk.injEq AlgebraicCurve.UnivDivisorPack.mk.sizeOf_spec AlgebraicCurve.mapOnProd_snd_assoc AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection AlgebraicGeometry.Scheme.Modules.pullbackSection_def AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules"

theorem solution
    {X X' X'' : Scheme.{u}} (c : X' ⟶ X) (d : X'' ⟶ X')
    (L : X.Modules) (L' : X'.Modules) (L'' : X''.Modules)
    (e : (Scheme.Modules.pullback c).obj L ≅ L') (e' : (Scheme.Modules.pullback d).obj L' ≅ L'') (n : ℕ) :
    Scheme.Modules.pullbackTensorPowIso (d ≫ c) L n ≪≫
        Scheme.Modules.tensorPowMapIso (((Scheme.Modules.pullbackComp d c).app L).symm ≪≫ (Scheme.Modules.pullback d).mapIso e ≪≫ e') n
      = ((Scheme.Modules.pullbackComp d c).app (L.tensorPow n)).symm ≪≫
          (Scheme.Modules.pullback d).mapIso (Scheme.Modules.pullbackTensorPowIso c L n ≪≫ Scheme.Modules.tensorPowMapIso e n) ≪≫
          (Scheme.Modules.pullbackTensorPowIso d L' n ≪≫ Scheme.Modules.tensorPowMapIso e' n) := by

  have nat : ∀ {X₁ Y₁ X₂ Y₂ : X'.Modules} (p : X₁ ⟶ Y₁) (q : X₂ ⟶ Y₂) {Z : X''.Modules}
      (h : (Scheme.Modules.pullback d).obj (Y₁ ⊗ Y₂) ⟶ Z),
      (Scheme.Modules.pullbackTensorObjIso d X₁ X₂).inv ≫ (Scheme.Modules.pullback d).map (p ⊗ₘ q) ≫ h
        = ((Scheme.Modules.pullback d).map p ⊗ₘ (Scheme.Modules.pullback d).map q) ≫ (Scheme.Modules.pullbackTensorObjIso d Y₁ Y₂).inv ≫ h := by
    intro X₁ Y₁ X₂ Y₂ p q Z h
    simp only [Scheme.Modules.pullbackTensorObjIso, Iso.symm_inv, Functor.Monoidal.μIso_hom,
      Functor.LaxMonoidal.μ_natural_assoc]

  have step : ∀ (M : X.Modules) (N' M' : X'.Modules) (K N'' M'' : X''.Modules)
      (A1 : (Scheme.Modules.pullback (d ≫ c)).obj M ≅ K) (A2 : K ≅ M'')
      (C1 : (Scheme.Modules.pullback c).obj M ≅ N') (C2 : N' ≅ M')
      (D1 : (Scheme.Modules.pullback d).obj M' ≅ N'') (D2 : N'' ≅ M''),
      A1 ≪≫ A2 = ((Scheme.Modules.pullbackComp d c).app M).symm ≪≫ (Scheme.Modules.pullback d).mapIso (C1 ≪≫ C2) ≪≫ (D1 ≪≫ D2) →
      (Scheme.Modules.pullbackTensorObjIso (d ≫ c) M L ≪≫ whiskerRightIso A1 ((Scheme.Modules.pullback (d ≫ c)).obj L)) ≪≫
          tensorIso A2 (((Scheme.Modules.pullbackComp d c).app L).symm ≪≫ (Scheme.Modules.pullback d).mapIso e ≪≫ e')
        = ((Scheme.Modules.pullbackComp d c).app (M ⊗ L)).symm ≪≫
            (Scheme.Modules.pullback d).mapIso ((Scheme.Modules.pullbackTensorObjIso c M L ≪≫ whiskerRightIso C1 ((Scheme.Modules.pullback c).obj L)) ≪≫ tensorIso C2 e) ≪≫
            ((Scheme.Modules.pullbackTensorObjIso d M' L' ≪≫ whiskerRightIso D1 ((Scheme.Modules.pullback d).obj L')) ≪≫ tensorIso D2 e') := by
    intro M N' M' K N'' M'' A1 A2 C1 C2 D1 D2 ih
    have ihh := congrArg Iso.hom ih
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_inv] at ihh

    have hP := congrArg Iso.inv (AlgebraicGeometry.Scheme.Modules.pullbackComp_app_tensorObj d c M L)
    simp only [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, tensorIso_inv, Iso.app_inv, Category.assoc] at hP
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_inv, tensorIso_hom, whiskerRightIso_hom,
      Category.assoc]
    rw [hP]
    dsimp only [Functor.comp_obj] at ihh ⊢
    simp only [Category.assoc, Functor.map_comp, Iso.map_inv_hom_id_assoc]
    simp only [← tensorHom_id, ← Functor.map_comp_assoc, tensorHom_comp_tensorHom, Category.id_comp]
    rw [nat]
    simp only [Iso.inv_hom_id_assoc, tensorHom_comp_tensorHom]
    rw [ihh]
  induction n with
  | zero =>
    simp only [Scheme.Modules.pullbackTensorPowIso, Scheme.Modules.tensorPowMapIso]
    dsimp only [Scheme.Modules.tensorPow_zero]
    simp only [AlgebraicGeometry.Scheme.Modules.pullbackTensorUnitObjIso_eq_pullbackUnitIso, Iso.trans_refl]
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
    exact (Iso.eq_inv_comp _).mpr (AlgebraicGeometry.Scheme.Modules.pullbackComp_hom_app_comp_pullbackUnitIso_hom d c)
  | succ n ih =>
    simp only [Scheme.Modules.pullbackTensorPowIso, Scheme.Modules.tensorPowMapIso]
    exact step (L.tensorPow n) _ _ _ _ _ _ _ _ _ _ _ ih
end S_AlgebraicGeometry_Scheme_Modules_pullbackTensorPowIso_trans_tensorPowMapIso_comp
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.Scheme.Hom.opensMapFinal AlgebraicGeometry.RelPicard.RigidifiedLineBundle.setoid AlgebraicGeometry.RelPicard.RigidifiedLineBundle.instInhabited
attribute [-simp] AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.injEq NeronModelInfra.specGenericFibreInclusion_eq NeronModelInfra.genericFibreRestrict_coe_comp_snd NeronModelInfra.genericFibreRestrict_coe_comp_fst AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_ofRelEffDivisor AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_I AlgebraicGeometry.mapOnProdOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.mk.sizeOf_spec AlgebraicGeometry.RelEffCartierDiv.mk.injEq AlgebraicGeometry.mapOnProdOver_snd AlgebraicGeometry.mapOnProdOver_fst AlgebraicGeometry.mapOnProdOver_snd_assoc AlgebraicGeometry.mapOnProdOver_id AlgebraicCurve.RelEffDivisor.mk.sizeOf_spec AlgebraicCurve.mapOnProd_fst AlgebraicCurve.mapOnProd_fst_assoc AlgebraicCurve.mapOnProd_snd AlgebraicCurve.UnivDivisorPack.mk.injEq AlgebraicCurve.RelEffDivisor.mk.injEq AlgebraicCurve.UnivDivisorPack.mk.sizeOf_spec AlgebraicCurve.mapOnProd_snd_assoc AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection AlgebraicGeometry.Scheme.Modules.pullbackSection_def AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry open AlgebraicGeometry.Scheme.Modules hiding pullbackUnitIso pullbackComp_app_tensorObj pullbackComp_hom_app_comp_pullbackUnitIso_hom

theorem AlgebraicGeometry.Scheme.Modules.pullbackTensorPowIso_trans_tensorPowMapIso_comp
    {X X' X'' : Scheme.{u}} (c : X' ⟶ X) (d : X'' ⟶ X')
    (L : X.Modules) (L' : X'.Modules) (L'' : X''.Modules)
    (e : (Scheme.Modules.pullback c).obj L ≅ L') (e' : (Scheme.Modules.pullback d).obj L' ≅ L'') (n : ℕ) :
    Scheme.Modules.pullbackTensorPowIso (d ≫ c) L n ≪≫
        Scheme.Modules.tensorPowMapIso (((Scheme.Modules.pullbackComp d c).app L).symm ≪≫ (Scheme.Modules.pullback d).mapIso e ≪≫ e') n
      = ((Scheme.Modules.pullbackComp d c).app (L.tensorPow n)).symm ≪≫
          (Scheme.Modules.pullback d).mapIso (Scheme.Modules.pullbackTensorPowIso c L n ≪≫ Scheme.Modules.tensorPowMapIso e n) ≪≫
          (Scheme.Modules.pullbackTensorPowIso d L' n ≪≫ Scheme.Modules.tensorPowMapIso e' n) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_pullbackTensorPowIso_trans_tensorPowMapIso_comp.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_app_pullbackTensorPowIso_tensorPowMapIso_comp
attribute [-instance] AlgebraicGeometry.Scheme.Hom.opensMapFinal AlgebraicGeometry.RelPicard.RigidifiedLineBundle.setoid AlgebraicGeometry.RelPicard.RigidifiedLineBundle.instInhabited
attribute [-simp] AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.injEq NeronModelInfra.specGenericFibreInclusion_eq NeronModelInfra.genericFibreRestrict_coe_comp_snd NeronModelInfra.genericFibreRestrict_coe_comp_fst AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_ofRelEffDivisor AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_I AlgebraicGeometry.mapOnProdOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.mk.sizeOf_spec AlgebraicGeometry.RelEffCartierDiv.mk.injEq AlgebraicGeometry.mapOnProdOver_snd AlgebraicGeometry.mapOnProdOver_fst AlgebraicGeometry.mapOnProdOver_snd_assoc AlgebraicGeometry.mapOnProdOver_id AlgebraicCurve.RelEffDivisor.mk.sizeOf_spec AlgebraicCurve.mapOnProd_fst AlgebraicCurve.mapOnProd_fst_assoc AlgebraicCurve.mapOnProd_snd AlgebraicCurve.UnivDivisorPack.mk.injEq AlgebraicCurve.RelEffDivisor.mk.injEq AlgebraicCurve.UnivDivisorPack.mk.sizeOf_spec AlgebraicCurve.mapOnProd_snd_assoc AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection AlgebraicGeometry.Scheme.Modules.pullbackSection_def AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules"

theorem solution
    {X X' X'' : Scheme.{u}} (c : X' ⟶ X) (d : X'' ⟶ X')
    (L : X.Modules) (L' : X'.Modules) (L'' : X''.Modules)
    (e : (Scheme.Modules.pullback c).obj L ≅ L') (e' : (Scheme.Modules.pullback d).obj L' ≅ L'')
    (n : ℕ) (s : Γ(L.tensorPow n, ⊤)) :
    ((Scheme.Modules.pullbackTensorPowIso (d ≫ c) L n ≪≫ Scheme.Modules.tensorPowMapIso (((Scheme.Modules.pullbackComp d c).app L).symm ≪≫ (Scheme.Modules.pullback d).mapIso e ≪≫ e') n).hom.app ⊤)
        ((((Scheme.Modules.pullbackPushforwardAdjunction (d ≫ c)).unit.app (L.tensorPow n)).app ⊤) s)
      = ((Scheme.Modules.pullbackTensorPowIso d L' n ≪≫ Scheme.Modules.tensorPowMapIso e' n).hom.app ⊤)
          ((((Scheme.Modules.pullbackPushforwardAdjunction d).unit.app (L'.tensorPow n)).app ⊤)
            (((Scheme.Modules.pullbackTensorPowIso c L n ≪≫ Scheme.Modules.tensorPowMapIso e n).hom.app ⊤)
              ((((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app (L.tensorPow n)).app ⊤) s))) := by

  have h5 := AlgebraicGeometry.Scheme.Modules.unit_app_comp_pullbackComp_inv d c (L.tensorPow n) ⊤
  have h5s := congrArg (fun k => k s) h5
  simp only [CategoryTheory.comp_apply] at h5s
  have ha : (((Scheme.Modules.pullbackComp d c).inv.app (L.tensorPow n)).app ⊤)
        ((((Scheme.Modules.pullbackPushforwardAdjunction (d ≫ c)).unit.app (L.tensorPow n)).app ⊤) s)
      = (((Scheme.Modules.pullbackPushforwardAdjunction d).unit.app ((Scheme.Modules.pullback c).obj (L.tensorPow n))).app ⊤)
          ((((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app (L.tensorPow n)).app ⊤) s) := h5s

  have hb : ∀ y : Γ((Scheme.Modules.pullback c).obj (L.tensorPow n), ⊤),
      (((Scheme.Modules.pullback d).map (Scheme.Modules.pullbackTensorPowIso c L n ≪≫ Scheme.Modules.tensorPowMapIso e n).hom).app ⊤)
          ((((Scheme.Modules.pullbackPushforwardAdjunction d).unit.app ((Scheme.Modules.pullback c).obj (L.tensorPow n))).app ⊤) y)
        = (((Scheme.Modules.pullbackPushforwardAdjunction d).unit.app (L'.tensorPow n)).app ⊤) (((Scheme.Modules.pullbackTensorPowIso c L n ≪≫ Scheme.Modules.tensorPowMapIso e n).hom.app ⊤) y) := by
    intro y
    have h := congrArg (fun k => Scheme.Modules.Hom.app k ⊤ y)
      ((Scheme.Modules.pullbackPushforwardAdjunction d).unit.naturality (Scheme.Modules.pullbackTensorPowIso c L n ≪≫ Scheme.Modules.tensorPowMapIso e n).hom)
    simp only [Functor.id_map, Functor.comp_map, Scheme.Modules.Hom.comp_app, CategoryTheory.comp_apply] at h
    exact h.symm

  rw [AlgebraicGeometry.Scheme.Modules.pullbackTensorPowIso_trans_tensorPowMapIso_comp c d L L' L'' e e' n]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_inv, Scheme.Modules.Hom.comp_app,
    CategoryTheory.comp_apply]
  exact congrArg (fun z => (Scheme.Modules.tensorPowMapIso e' n).hom.app ⊤ ((Scheme.Modules.pullbackTensorPowIso d L' n).hom.app ⊤ z))
    ((congrArg (fun z => ((Scheme.Modules.pullback d).map (Scheme.Modules.pullbackTensorPowIso c L n ≪≫ Scheme.Modules.tensorPowMapIso e n).hom).app ⊤ z) ha).trans (hb _))
end S_AlgebraicGeometry_Scheme_Modules_app_pullbackTensorPowIso_tensorPowMapIso_comp
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.Scheme.Hom.opensMapFinal AlgebraicGeometry.RelPicard.RigidifiedLineBundle.setoid AlgebraicGeometry.RelPicard.RigidifiedLineBundle.instInhabited
attribute [-simp] AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.injEq NeronModelInfra.specGenericFibreInclusion_eq NeronModelInfra.genericFibreRestrict_coe_comp_snd NeronModelInfra.genericFibreRestrict_coe_comp_fst AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_ofRelEffDivisor AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_I AlgebraicGeometry.mapOnProdOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.mk.sizeOf_spec AlgebraicGeometry.RelEffCartierDiv.mk.injEq AlgebraicGeometry.mapOnProdOver_snd AlgebraicGeometry.mapOnProdOver_fst AlgebraicGeometry.mapOnProdOver_snd_assoc AlgebraicGeometry.mapOnProdOver_id AlgebraicCurve.RelEffDivisor.mk.sizeOf_spec AlgebraicCurve.mapOnProd_fst AlgebraicCurve.mapOnProd_fst_assoc AlgebraicCurve.mapOnProd_snd AlgebraicCurve.UnivDivisorPack.mk.injEq AlgebraicCurve.RelEffDivisor.mk.injEq AlgebraicCurve.UnivDivisorPack.mk.sizeOf_spec AlgebraicCurve.mapOnProd_snd_assoc AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection AlgebraicGeometry.Scheme.Modules.pullbackSection_def AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry open AlgebraicGeometry.Scheme.Modules hiding unit_app_comp_pullbackComp_inv pullbackComp_app_tensorObj

theorem AlgebraicGeometry.Scheme.Modules.app_pullbackTensorPowIso_tensorPowMapIso_comp
    {X X' X'' : Scheme.{u}} (c : X' ⟶ X) (d : X'' ⟶ X')
    (L : X.Modules) (L' : X'.Modules) (L'' : X''.Modules)
    (e : (Scheme.Modules.pullback c).obj L ≅ L') (e' : (Scheme.Modules.pullback d).obj L' ≅ L'')
    (n : ℕ) (s : Γ(L.tensorPow n, ⊤)) :
    ((Scheme.Modules.pullbackTensorPowIso (d ≫ c) L n ≪≫ Scheme.Modules.tensorPowMapIso (((Scheme.Modules.pullbackComp d c).app L).symm ≪≫ (Scheme.Modules.pullback d).mapIso e ≪≫ e') n).hom.app ⊤)
        ((((Scheme.Modules.pullbackPushforwardAdjunction (d ≫ c)).unit.app (L.tensorPow n)).app ⊤) s)
      = ((Scheme.Modules.pullbackTensorPowIso d L' n ≪≫ Scheme.Modules.tensorPowMapIso e' n).hom.app ⊤)
          ((((Scheme.Modules.pullbackPushforwardAdjunction d).unit.app (L'.tensorPow n)).app ⊤)
            (((Scheme.Modules.pullbackTensorPowIso c L n ≪≫ Scheme.Modules.tensorPowMapIso e n).hom.app ⊤)
              ((((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app (L.tensorPow n)).app ⊤) s))) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_app_pullbackTensorPowIso_tensorPowMapIso_comp.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_GradedOAlgebra_apply_comp_eq_pullback_comp_of_apply_eq_pullback
attribute [-simp] AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_ofRelEffDivisor AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_I AlgebraicGeometry.mapOnProdOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.mk.sizeOf_spec AlgebraicGeometry.RelEffCartierDiv.mk.injEq AlgebraicGeometry.mapOnProdOver_snd AlgebraicGeometry.mapOnProdOver_fst AlgebraicGeometry.mapOnProdOver_snd_assoc AlgebraicGeometry.mapOnProdOver_id AlgebraicCurve.RelEffDivisor.mk.sizeOf_spec AlgebraicCurve.mapOnProd_fst AlgebraicCurve.mapOnProd_fst_assoc AlgebraicCurve.mapOnProd_snd AlgebraicCurve.UnivDivisorPack.mk.injEq AlgebraicCurve.RelEffDivisor.mk.injEq AlgebraicCurve.UnivDivisorPack.mk.sizeOf_spec AlgebraicCurve.mapOnProd_snd_assoc AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection AlgebraicGeometry.Scheme.Modules.pullbackSection_def AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules"
open scoped TensorProduct

theorem solution
    {X X' X'' : Scheme.{u}} (c : X' ⟶ X) (d : X'' ⟶ X')
    (L : X.Modules) (L' : X'.Modules) (L'' : X''.Modules)
    (e : (Scheme.Modules.pullback c).obj L ≅ L') (e' : (Scheme.Modules.pullback d).obj L' ≅ L'')
    {S S' S'' : Type u} [CommRing S] [CommRing S'] [CommRing S'']
    (R : Type u) [CommRing R] [Algebra S R] (𝓡 : ℕ → Submodule S R)
    (R' : Type u) [CommRing R'] [Algebra S' R'] (𝓡' : ℕ → Submodule S' R')
    (R'' : Type u) [CommRing R''] [Algebra S'' R''] (𝓡'' : ℕ → Submodule S'' R'')
    (ι : ∀ n : ℕ, 𝓡 n → Γ(L.tensorPow n, ⊤)) (ι' : ∀ n : ℕ, 𝓡' n → Γ(L'.tensorPow n, ⊤))
    (ι'' : ∀ n : ℕ, 𝓡'' n → Γ(L''.tensorPow n, ⊤))
    (ϑ : R →+* R') (hϑdeg : ∀ n, ∀ x ∈ 𝓡 n, ϑ x ∈ 𝓡' n)
    (ϑ' : R' →+* R'') (hϑ'deg : ∀ n, ∀ x ∈ 𝓡' n, ϑ' x ∈ 𝓡'' n)
    (hϑ : ∀ (n : ℕ) (x : 𝓡 n), ι' n ⟨ϑ x, hϑdeg n x x.2⟩ =
        ((Scheme.Modules.pullbackTensorPowIso c L n ≪≫ Scheme.Modules.tensorPowMapIso e n).hom.app ⊤)
          ((((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app (L.tensorPow n)).app ⊤) (ι n x)))
    (hϑ' : ∀ (n : ℕ) (x : 𝓡' n), ι'' n ⟨ϑ' x, hϑ'deg n x x.2⟩ =
        ((Scheme.Modules.pullbackTensorPowIso d L' n ≪≫ Scheme.Modules.tensorPowMapIso e' n).hom.app ⊤)
          ((((Scheme.Modules.pullbackPushforwardAdjunction d).unit.app (L'.tensorPow n)).app ⊤) (ι' n x))) :
    ∀ (n : ℕ) (x : 𝓡 n), ι'' n ⟨ϑ' (ϑ x), hϑ'deg n _ (hϑdeg n x x.2)⟩ =
        ((Scheme.Modules.pullbackTensorPowIso (d ≫ c) L n ≪≫ Scheme.Modules.tensorPowMapIso (((Scheme.Modules.pullbackComp d c).app L).symm ≪≫ (Scheme.Modules.pullback d).mapIso e ≪≫ e') n).hom.app ⊤)
          ((((Scheme.Modules.pullbackPushforwardAdjunction (d ≫ c)).unit.app (L.tensorPow n)).app ⊤) (ι n x)) := by
  intro n x
  have h₁ := hϑ' n ⟨ϑ x, hϑdeg n x x.2⟩
  have h₂ := hϑ n x
  rw [h₂] at h₁
  exact h₁.trans (AlgebraicGeometry.Scheme.Modules.app_pullbackTensorPowIso_tensorPowMapIso_comp c d L L' L'' e e' n (ι n x)).symm
end S_AlgebraicGeometry_GradedOAlgebra_apply_comp_eq_pullback_comp_of_apply_eq_pullback
end FermatProofs
end
section
attribute [-simp] AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_ofRelEffDivisor AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_I AlgebraicGeometry.mapOnProdOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.mk.sizeOf_spec AlgebraicGeometry.RelEffCartierDiv.mk.injEq AlgebraicGeometry.mapOnProdOver_snd AlgebraicGeometry.mapOnProdOver_fst AlgebraicGeometry.mapOnProdOver_snd_assoc AlgebraicGeometry.mapOnProdOver_id AlgebraicCurve.RelEffDivisor.mk.sizeOf_spec AlgebraicCurve.mapOnProd_fst AlgebraicCurve.mapOnProd_fst_assoc AlgebraicCurve.mapOnProd_snd AlgebraicCurve.UnivDivisorPack.mk.injEq AlgebraicCurve.RelEffDivisor.mk.injEq AlgebraicCurve.UnivDivisorPack.mk.sizeOf_spec AlgebraicCurve.mapOnProd_snd_assoc AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection AlgebraicGeometry.Scheme.Modules.pullbackSection_def AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct

theorem AlgebraicGeometry.GradedOAlgebra.apply_comp_eq_pullback_comp_of_apply_eq_pullback
    {X X' X'' : Scheme.{u}} (c : X' ⟶ X) (d : X'' ⟶ X')
    (L : X.Modules) (L' : X'.Modules) (L'' : X''.Modules)
    (e : (Scheme.Modules.pullback c).obj L ≅ L') (e' : (Scheme.Modules.pullback d).obj L' ≅ L'')
    {S S' S'' : Type u} [CommRing S] [CommRing S'] [CommRing S'']
    (R : Type u) [CommRing R] [Algebra S R] (𝓡 : ℕ → Submodule S R)
    (R' : Type u) [CommRing R'] [Algebra S' R'] (𝓡' : ℕ → Submodule S' R')
    (R'' : Type u) [CommRing R''] [Algebra S'' R''] (𝓡'' : ℕ → Submodule S'' R'')
    (ι : ∀ n : ℕ, 𝓡 n → Γ(L.tensorPow n, ⊤)) (ι' : ∀ n : ℕ, 𝓡' n → Γ(L'.tensorPow n, ⊤))
    (ι'' : ∀ n : ℕ, 𝓡'' n → Γ(L''.tensorPow n, ⊤))
    (ϑ : R →+* R') (hϑdeg : ∀ n, ∀ x ∈ 𝓡 n, ϑ x ∈ 𝓡' n)
    (ϑ' : R' →+* R'') (hϑ'deg : ∀ n, ∀ x ∈ 𝓡' n, ϑ' x ∈ 𝓡'' n)
    (hϑ : ∀ (n : ℕ) (x : 𝓡 n), ι' n ⟨ϑ x, hϑdeg n x x.2⟩ =
        ((Scheme.Modules.pullbackTensorPowIso c L n ≪≫ Scheme.Modules.tensorPowMapIso e n).hom.app ⊤)
          ((((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app (L.tensorPow n)).app ⊤) (ι n x)))
    (hϑ' : ∀ (n : ℕ) (x : 𝓡' n), ι'' n ⟨ϑ' x, hϑ'deg n x x.2⟩ =
        ((Scheme.Modules.pullbackTensorPowIso d L' n ≪≫ Scheme.Modules.tensorPowMapIso e' n).hom.app ⊤)
          ((((Scheme.Modules.pullbackPushforwardAdjunction d).unit.app (L'.tensorPow n)).app ⊤) (ι' n x))) :
    ∀ (n : ℕ) (x : 𝓡 n), ι'' n ⟨ϑ' (ϑ x), hϑ'deg n _ (hϑdeg n x x.2)⟩ =
        ((Scheme.Modules.pullbackTensorPowIso (d ≫ c) L n ≪≫ Scheme.Modules.tensorPowMapIso (((Scheme.Modules.pullbackComp d c).app L).symm ≪≫ (Scheme.Modules.pullback d).mapIso e ≪≫ e') n).hom.app ⊤)
          ((((Scheme.Modules.pullbackPushforwardAdjunction (d ≫ c)).unit.app (L.tensorPow n)).app ⊤) (ι n x)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_GradedOAlgebra_apply_comp_eq_pullback_comp_of_apply_eq_pullback.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_GradedOAlgebra_apply_eq_pullback_congr_hom

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules"
open scoped TensorProduct

theorem solution
    {X X' : Scheme.{u}} (c c' : X' ⟶ X) (h : c = c') (L : X.Modules) (L' : X'.Modules)
    (e : (Scheme.Modules.pullback c).obj L ≅ L')
    {S S' : Type u} [CommRing S] [CommRing S']
    (R : Type u) [CommRing R] [Algebra S R] (𝓡 : ℕ → Submodule S R)
    (R' : Type u) [CommRing R'] [Algebra S' R'] (𝓡' : ℕ → Submodule S' R')
    (ι : ∀ n : ℕ, 𝓡 n → Γ(L.tensorPow n, ⊤)) (ι' : ∀ n : ℕ, 𝓡' n → Γ(L'.tensorPow n, ⊤))
    (ϑ : R →+* R') (hϑdeg : ∀ n, ∀ x ∈ 𝓡 n, ϑ x ∈ 𝓡' n)
    (hϑ : ∀ (n : ℕ) (x : 𝓡 n), ι' n ⟨ϑ x, hϑdeg n x x.2⟩ =
        ((Scheme.Modules.pullbackTensorPowIso c L n ≪≫ Scheme.Modules.tensorPowMapIso e n).hom.app ⊤)
          ((((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app (L.tensorPow n)).app ⊤) (ι n x))) :
    ∀ (n : ℕ) (x : 𝓡 n), ι' n ⟨ϑ x, hϑdeg n x x.2⟩ =
        ((Scheme.Modules.pullbackTensorPowIso c' L n ≪≫ Scheme.Modules.tensorPowMapIso (((Scheme.Modules.pullbackCongr h).app L).symm ≪≫ e) n).hom.app ⊤)
          ((((Scheme.Modules.pullbackPushforwardAdjunction c').unit.app (L.tensorPow n)).app ⊤) (ι n x)) := by
  subst h
  intro n x
  rw [hϑ n x]
  have hI : ((Scheme.Modules.pullbackCongr (rfl : c = c)).app L).symm ≪≫ e = e := by
    ext : 1
    simp [Scheme.Modules.pullbackCongr]
  rw [hI]
end S_AlgebraicGeometry_GradedOAlgebra_apply_eq_pullback_congr_hom
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct

theorem AlgebraicGeometry.GradedOAlgebra.apply_eq_pullback_congr_hom
    {X X' : Scheme.{u}} (c c' : X' ⟶ X) (h : c = c') (L : X.Modules) (L' : X'.Modules)
    (e : (Scheme.Modules.pullback c).obj L ≅ L')
    {S S' : Type u} [CommRing S] [CommRing S']
    (R : Type u) [CommRing R] [Algebra S R] (𝓡 : ℕ → Submodule S R)
    (R' : Type u) [CommRing R'] [Algebra S' R'] (𝓡' : ℕ → Submodule S' R')
    (ι : ∀ n : ℕ, 𝓡 n → Γ(L.tensorPow n, ⊤)) (ι' : ∀ n : ℕ, 𝓡' n → Γ(L'.tensorPow n, ⊤))
    (ϑ : R →+* R') (hϑdeg : ∀ n, ∀ x ∈ 𝓡 n, ϑ x ∈ 𝓡' n)
    (hϑ : ∀ (n : ℕ) (x : 𝓡 n), ι' n ⟨ϑ x, hϑdeg n x x.2⟩ =
        ((Scheme.Modules.pullbackTensorPowIso c L n ≪≫ Scheme.Modules.tensorPowMapIso e n).hom.app ⊤)
          ((((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app (L.tensorPow n)).app ⊤) (ι n x))) :
    ∀ (n : ℕ) (x : 𝓡 n), ι' n ⟨ϑ x, hϑdeg n x x.2⟩ =
        ((Scheme.Modules.pullbackTensorPowIso c' L n ≪≫ Scheme.Modules.tensorPowMapIso (((Scheme.Modules.pullbackCongr h).app L).symm ≪≫ e) n).hom.app ⊤)
          ((((Scheme.Modules.pullbackPushforwardAdjunction c').unit.app (L.tensorPow n)).app ⊤) (ι n x)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_GradedOAlgebra_apply_eq_pullback_congr_hom.solution
end
section
namespace FermatProofs.S_Algebra_TensorProduct_cocycle_trans_symm_of_comparison_identities

set_option autoImplicit false

universe u

open TensorProduct Algebra.TensorProduct

section AlgebraTowers

variable {S : Type u} [CommRing S] {S' : Type u} [CommRing S'] [Algebra S S']
  {R' : Type u} [CommRing R'] [Algebra S R']
  {R'' : Type u} [CommRing R''] [Algebra (S' ⊗[S] S') R''] [Algebra S R'']
  [IsScalarTower S (S' ⊗[S] S') R'']
  {R''' : Type u} [CommRing R'''] [Algebra (S' ⊗[S] (S' ⊗[S] S')) R''']
  [Algebra S R'''] [IsScalarTower S (S' ⊗[S] (S' ⊗[S] S')) R''']

namespace K6

variable (S') in

noncomputable def bT (ρ : R' →ₐ[S] R''') (w : S' →ₐ[S] S' ⊗[S] (S' ⊗[S] S')) :
    (R' ⊗[S] S') →ₐ[S] R''' :=
  Algebra.TensorProduct.lift ρ ((IsScalarTower.toAlgHom S (S' ⊗[S] (S' ⊗[S] S')) R''').comp w) fun _ _ => Commute.all _ _

variable (S') in

noncomputable def bS (w : S' →ₐ[S] S' ⊗[S] (S' ⊗[S] S')) (ρ : R' →ₐ[S] R''') :
    (S' ⊗[S] R') →ₐ[S] R''' :=
  Algebra.TensorProduct.lift ((IsScalarTower.toAlgHom S (S' ⊗[S] (S' ⊗[S] S')) R''').comp w) ρ fun _ _ => Commute.all _ _

variable (S') in

noncomputable def outL {B : Type u} [CommRing B] [Algebra S B] (g : B →ₐ[S] R''') :
    (S' ⊗[S] B) →ₐ[S] R''' :=
  Algebra.TensorProduct.lift
    ((IsScalarTower.toAlgHom S (S' ⊗[S] (S' ⊗[S] S')) R''').comp (includeLeft : S' →ₐ[S] S' ⊗[S] (S' ⊗[S] S')))
    g fun _ _ => Commute.all _ _

variable (S') in

noncomputable def outR {B : Type u} [CommRing B] [Algebra S B] (g : B →ₐ[S] R''')
    (w : S' →ₐ[S] S' ⊗[S] (S' ⊗[S] S')) : (B ⊗[S] S') →ₐ[S] R''' :=
  Algebra.TensorProduct.lift g ((IsScalarTower.toAlgHom S (S' ⊗[S] (S' ⊗[S] S')) R''').comp w) fun _ _ => Commute.all _ _

lemma bT_tmul_eq_mul (ρ : R' →ₐ[S] R''') (w : S' →ₐ[S] S' ⊗[S] (S' ⊗[S] S'))
    (r : R') (t : S') :
    bT S' ρ w (r ⊗ₜ t) = ρ r * (IsScalarTower.toAlgHom S (S' ⊗[S] (S' ⊗[S] S')) R''') (w t) := by
  simp [bT]

lemma bS_tmul_eq_mul (w : S' →ₐ[S] S' ⊗[S] (S' ⊗[S] S')) (ρ : R' →ₐ[S] R''')
    (s : S') (r : R') :
    bS S' w ρ (s ⊗ₜ r) = (IsScalarTower.toAlgHom S (S' ⊗[S] (S' ⊗[S] S')) R''') (w s) * ρ r := by
  simp [bS]

lemma outL_tmul {B : Type u} [CommRing B] [Algebra S B] (g : B →ₐ[S] R''')
    (s : S') (y : B) :
    outL S' g (s ⊗ₜ y) = (IsScalarTower.toAlgHom S (S' ⊗[S] (S' ⊗[S] S')) R''') (s ⊗ₜ (1 : S' ⊗[S] S')) * g y := by
  simp [outL]

lemma outR_tmul {B : Type u} [CommRing B] [Algebra S B] (g : B →ₐ[S] R''')
    (w : S' →ₐ[S] S' ⊗[S] (S' ⊗[S] S')) (y : B) (u : S') :
    outR S' g w (y ⊗ₜ u) = g y * (IsScalarTower.toAlgHom S (S' ⊗[S] (S' ⊗[S] S')) R''') (w u) := by
  simp [outR]

lemma outL_map_assoc (D : (S' ⊗[S] R') →ₐ[S] R''') (ψ : (R' ⊗[S] S') →ₐ[S] S' ⊗[S] R') :
    (outL S' D).comp ((Algebra.TensorProduct.map (AlgHom.id S S') ψ).comp
      (Algebra.TensorProduct.assoc S S S S' R' S').toAlgHom) =
    Algebra.TensorProduct.lift
      (outL S' (D.comp (ψ.comp (includeLeft : R' →ₐ[S] R' ⊗[S] S'))))
      (D.comp (ψ.comp (includeRight : S' →ₐ[S] R' ⊗[S] S')))
      (fun _ _ => Commute.all _ _) := by
  refine AlgHom.toLinearMap_injective (TensorProduct.ext_threefold fun s r u => ?_)
  simp [Algebra.TensorProduct.assoc_tmul, outL_tmul, Algebra.TensorProduct.lift_tmul]
  rw [mul_assoc, ← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

lemma sigma_beta_eq_bT (σ : R'' →ₐ[S] R''') (ϑ₁ : R' →ₐ[S] R'') (ρ : R' →ₐ[S] R''')
    (hρ : ∀ x, σ (ϑ₁ x) = ρ x)
    (c : (S' ⊗[S] S') →ₐ[S] S' ⊗[S] (S' ⊗[S] S'))
    (hσ : σ.comp (IsScalarTower.toAlgHom S (S' ⊗[S] S') R'') = (IsScalarTower.toAlgHom S (S' ⊗[S] (S' ⊗[S] S')) R''').comp c)
    (β₁ : (R' ⊗[S] S') ≃ₐ[S] R'')
    (hβ₁ : ∀ (r : R') (t : S'), β₁ (r ⊗ₜ t) = ϑ₁ r * algebraMap (S' ⊗[S] S') R'' ((1:S') ⊗ₜ t))
    (y : R' ⊗[S] S') :
    σ (β₁ y) = bT S' ρ (c.comp (includeRight : S' →ₐ[S] S' ⊗[S] S')) y := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul r t =>
    rw [hβ₁, map_mul, hρ, bT_tmul_eq_mul]
    congr 1
    have h := AlgHom.congr_fun hσ ((1:S') ⊗ₜ t)
    simpa using h
  | add a b ha hb => simp only [map_add, ha, hb]

lemma sigma_beta_eq_bS (σ : R'' →ₐ[S] R''') (ϑ₂ : R' →ₐ[S] R'') (ρ : R' →ₐ[S] R''')
    (hρ : ∀ x, σ (ϑ₂ x) = ρ x)
    (c : (S' ⊗[S] S') →ₐ[S] S' ⊗[S] (S' ⊗[S] S'))
    (hσ : σ.comp (IsScalarTower.toAlgHom S (S' ⊗[S] S') R'') = (IsScalarTower.toAlgHom S (S' ⊗[S] (S' ⊗[S] S')) R''').comp c)
    (β₂ : (S' ⊗[S] R') ≃ₐ[S] R'')
    (hβ₂ : ∀ (s : S') (r : R'), β₂ (s ⊗ₜ r) = algebraMap (S' ⊗[S] S') R'' (s ⊗ₜ (1:S')) * ϑ₂ r)
    (z : S' ⊗[S] R') :
    σ (β₂ z) = bS S' (c.comp (includeLeft : S' →ₐ[S] S' ⊗[S] S')) ρ z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul s r =>
    rw [hβ₂, map_mul, hρ, bS_tmul_eq_mul]
    congr 1
    have h := AlgHom.congr_fun hσ (s ⊗ₜ (1:S'))
    simpa using h
  | add a b ha hb => simp only [map_add, ha, hb]

end K6

end AlgebraTowers

theorem solution
    {S : Type u} [CommRing S] (S' : Type u) [CommRing S'] [Algebra S S']
    (R' : Type u) [CommRing R'] [Algebra S R']
    (R'' : Type u) [CommRing R''] [Algebra (S' ⊗[S] S') R''] [Algebra S R''] [IsScalarTower S (S' ⊗[S] S') R'']
    (R''' : Type u) [CommRing R'''] [Algebra (S' ⊗[S] (S' ⊗[S] S')) R'''] [Algebra S R'''] [IsScalarTower S (S' ⊗[S] (S' ⊗[S] S')) R''']
    (ϑ₁ ϑ₂ : R' →ₐ[S] R'')
    (β₁ : R' ⊗[S] S' ≃ₐ[S] R'')
    (hβ₁ : ∀ (r : R') (t : S'), β₁ (r ⊗ₜ t) = ϑ₁ r * algebraMap (S' ⊗[S] S') R'' (1 ⊗ₜ t))
    (β₂ : S' ⊗[S] R' ≃ₐ[S] R'')
    (hβ₂ : ∀ (s : S') (r : R'), β₂ (s ⊗ₜ r) = algebraMap (S' ⊗[S] S') R'' (s ⊗ₜ 1) * ϑ₂ r)
    (σ₁₂ σ₁₃ σ₂₃ : R'' →ₐ[S] R''')
    (hσ₁₂ : σ₁₂.comp (IsScalarTower.toAlgHom S (S' ⊗[S] S') R'') =
      ((IsScalarTower.toAlgHom S (S' ⊗[S] (S' ⊗[S] S')) R''').comp
        (Algebra.TensorProduct.map (AlgHom.id S S') (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S'))))
    (hσ₁₃ : σ₁₃.comp (IsScalarTower.toAlgHom S (S' ⊗[S] S') R'') =
      ((IsScalarTower.toAlgHom S (S' ⊗[S] (S' ⊗[S] S')) R''').comp
        (Algebra.TensorProduct.map (AlgHom.id S S') (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S'))))
    (hσ₂₃ : σ₂₃.comp (IsScalarTower.toAlgHom S (S' ⊗[S] S') R'') =
      ((IsScalarTower.toAlgHom S (S' ⊗[S] (S' ⊗[S] S')) R''').comp
        (Algebra.TensorProduct.includeRight (R := S) (A := S') (B := S' ⊗[S] S'))))
    (hA : ∀ x : R', σ₁₃ (ϑ₁ x) = σ₁₂ (ϑ₁ x)) (hB : ∀ x : R', σ₂₃ (ϑ₁ x) = σ₁₂ (ϑ₂ x))
    (hC : ∀ x : R', σ₂₃ (ϑ₂ x) = σ₁₃ (ϑ₂ x))
    (hbij : Function.Bijective
      (Algebra.TensorProduct.lift (σ₁₂.comp ϑ₁)
        ((IsScalarTower.toAlgHom S (S' ⊗[S] (S' ⊗[S] S')) R''').comp
          (Algebra.TensorProduct.includeRight (R := S) (A := S') (B := S' ⊗[S] S')))
        (fun _ _ => Commute.all _ _) : R' ⊗[S] (S' ⊗[S] S') →ₐ[S] R''')) :
    let φ : R' ⊗[S] S' ≃ₐ[S] S' ⊗[S] R' := β₁.trans β₂.symm
    (Algebra.TensorProduct.map (AlgHom.id S S') φ.toAlgHom).comp
        ((Algebra.TensorProduct.assoc S S S S' R' S').toAlgHom.comp
          (Algebra.TensorProduct.map φ.toAlgHom (AlgHom.id S S'))) =
      (Algebra.TensorProduct.map (AlgHom.id S S') (Algebra.TensorProduct.comm S R' S').toAlgHom).comp
        ((Algebra.TensorProduct.assoc S S S S' R' S').toAlgHom.comp
          ((Algebra.TensorProduct.map φ.toAlgHom (AlgHom.id S S')).comp
            ((Algebra.TensorProduct.assoc S S S R' S' S').symm.toAlgHom.comp
              ((Algebra.TensorProduct.map (AlgHom.id S R') (Algebra.TensorProduct.comm S S' S').toAlgHom).comp
                (Algebra.TensorProduct.assoc S S S R' S' S').toAlgHom)))) := by
  intro φ
  have hφ : ∀ y : R' ⊗[S] S', φ y = β₂.symm (β₁ y) := fun _ => rfl
  have h23b1 := K6.sigma_beta_eq_bT σ₂₃ ϑ₁ (σ₁₂.comp ϑ₂) hB _ hσ₂₃ β₁ hβ₁
  have h23b2 := K6.sigma_beta_eq_bS σ₂₃ ϑ₂ (σ₁₃.comp ϑ₂) hC _ hσ₂₃ β₂ hβ₂
  have h13b1 := K6.sigma_beta_eq_bT σ₁₃ ϑ₁ (σ₁₂.comp ϑ₁) hA _ hσ₁₃ β₁ hβ₁
  have h13b2 := K6.sigma_beta_eq_bS σ₁₃ ϑ₂ (σ₁₃.comp ϑ₂) (fun _ => rfl) _ hσ₁₃ β₂ hβ₂
  have h12b1 := K6.sigma_beta_eq_bT σ₁₂ ϑ₁ (σ₁₂.comp ϑ₁) (fun _ => rfl) _ hσ₁₂ β₁ hβ₁
  have h12b2 := K6.sigma_beta_eq_bS σ₁₂ ϑ₂ (σ₁₂.comp ϑ₂) (fun _ => rfl) _ hσ₁₂ β₂ hβ₂
  have hβφ : ∀ y : R' ⊗[S] S', β₂ (φ.toAlgHom y) = β₁ y := fun y => by
    show β₂ (φ y) = β₁ y
    rw [hφ y, AlgEquiv.apply_symm_apply]
  have hβφ' : ∀ y : R' ⊗[S] S', β₂ (φ y) = β₁ y := fun y => by
    rw [hφ y, AlgEquiv.apply_symm_apply]
  have hL : ∀ (r : R') (t u : S'),
      K6.outL S' (K6.bS S' ((Algebra.TensorProduct.includeRight (R := S) (A := S') (B := S' ⊗[S] S')).comp (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S')) (σ₁₃.comp ϑ₂))
        (((Algebra.TensorProduct.map (AlgHom.id S S') φ.toAlgHom).comp
          ((Algebra.TensorProduct.assoc S S S S' R' S').toAlgHom.comp
            (Algebra.TensorProduct.map φ.toAlgHom (AlgHom.id S S')))) ((r ⊗ₜ t) ⊗ₜ u)) =
      σ₁₂ (ϑ₁ r) *
        (IsScalarTower.toAlgHom S (S' ⊗[S] (S' ⊗[S] S')) R''') ((1:S') ⊗ₜ (t ⊗ₜ u)) := by
    intro r t u
    simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    have hpipe := AlgHom.congr_fun (K6.outL_map_assoc (K6.bS S' ((Algebra.TensorProduct.includeRight (R := S) (A := S') (B := S' ⊗[S] S')).comp (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S')) (σ₁₃.comp ϑ₂)) φ.toAlgHom)
      ((φ.toAlgHom (r ⊗ₜ t)) ⊗ₜ u)
    simp only [AlgHom.comp_apply] at hpipe
    rw [hpipe, Algebra.TensorProduct.lift_tmul]
    have hf2 : ((K6.bS S' ((Algebra.TensorProduct.includeRight (R := S) (A := S') (B := S' ⊗[S] S')).comp (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S')) (σ₁₃.comp ϑ₂)).comp (φ.toAlgHom.comp
        (Algebra.TensorProduct.includeRight : S' →ₐ[S] R' ⊗[S] S'))) u =
        (IsScalarTower.toAlgHom S (S' ⊗[S] (S' ⊗[S] S')) R''') ((1:S') ⊗ₜ ((1:S') ⊗ₜ u)) := by
      simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeRight_apply]
      rw [← h23b2, hβφ, h23b1, K6.bT_tmul_eq_mul]
      simp
    have hg : ∀ z : S' ⊗[S] R', K6.outL S' ((K6.bS S' ((Algebra.TensorProduct.includeRight (R := S) (A := S') (B := S' ⊗[S] S')).comp (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S')) (σ₁₃.comp ϑ₂)).comp (φ.toAlgHom.comp
        (Algebra.TensorProduct.includeLeft : R' →ₐ[S] R' ⊗[S] S'))) z
        = K6.bS S' ((Algebra.TensorProduct.map (AlgHom.id S S') (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S')).comp (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S'))
            (σ₁₂.comp ϑ₂) z := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul s r' =>
        have hr' : (K6.bS S' ((Algebra.TensorProduct.includeRight (R := S) (A := S') (B := S' ⊗[S] S')).comp (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S')) (σ₁₃.comp ϑ₂)) (φ.toAlgHom ((Algebra.TensorProduct.includeLeft :
            R' →ₐ[S] R' ⊗[S] S') r')) = σ₁₂ (ϑ₂ r') := by
          simp only [Algebra.TensorProduct.includeLeft_apply]
          rw [← h23b2, hβφ, h23b1, K6.bT_tmul_eq_mul]
          simp [← Algebra.TensorProduct.one_def]
        rw [K6.outL_tmul, K6.bS_tmul_eq_mul, AlgHom.comp_apply, AlgHom.comp_apply, hr']
        simp
      | add a b ha hb => simp only [map_add, ha, hb]
    rw [hf2, hg, ← h12b2, hβφ, h12b1, K6.bT_tmul_eq_mul]
    rw [mul_assoc, ← map_mul]
    congr 1
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  have hR : ∀ (r : R') (t u : S'),
      K6.outL S' (K6.bS S' ((Algebra.TensorProduct.includeRight (R := S) (A := S') (B := S' ⊗[S] S')).comp (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S')) (σ₁₃.comp ϑ₂))
        (((Algebra.TensorProduct.map (AlgHom.id S S') (Algebra.TensorProduct.comm S R' S').toAlgHom).comp
          ((Algebra.TensorProduct.assoc S S S S' R' S').toAlgHom.comp
            ((Algebra.TensorProduct.map φ.toAlgHom (AlgHom.id S S')).comp
              ((Algebra.TensorProduct.assoc S S S R' S' S').symm.toAlgHom.comp
                ((Algebra.TensorProduct.map (AlgHom.id S R')
                    (Algebra.TensorProduct.comm S S' S').toAlgHom).comp
                  (Algebra.TensorProduct.assoc S S S R' S' S').toAlgHom)))))
          ((r ⊗ₜ t) ⊗ₜ u)) =
      σ₁₂ (ϑ₁ r) * (IsScalarTower.toAlgHom S (S' ⊗[S] (S' ⊗[S] S')) R''') ((1:S') ⊗ₜ (t ⊗ₜ u)) := by
    intro r t u
    simp only [AlgHom.comp_apply]
    simp only [Algebra.TensorProduct.assoc_tmul, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.assoc_symm_tmul,
      AlgHom.id_apply, AlgEquiv.coe_algHom]
    have hpipe2 := AlgHom.congr_fun (K6.outL_map_assoc (K6.bS S' ((Algebra.TensorProduct.includeRight (R := S) (A := S') (B := S' ⊗[S] S')).comp (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S')) (σ₁₃.comp ϑ₂)) (Algebra.TensorProduct.comm S R' S').toAlgHom)
      ((φ.toAlgHom (r ⊗ₜ u)) ⊗ₜ t)
    simp only [AlgHom.comp_apply, AlgEquiv.coe_algHom] at hpipe2
    rw [hpipe2, Algebra.TensorProduct.lift_tmul]
    have hf2 : ((K6.bS S' ((Algebra.TensorProduct.includeRight (R := S) (A := S') (B := S' ⊗[S] S')).comp (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S')) (σ₁₃.comp ϑ₂)).comp ((Algebra.TensorProduct.comm S R' S').toAlgHom.comp
        (Algebra.TensorProduct.includeRight : S' →ₐ[S] R' ⊗[S] S'))) t =
        (IsScalarTower.toAlgHom S (S' ⊗[S] (S' ⊗[S] S')) R''') ((1:S') ⊗ₜ (t ⊗ₜ (1:S'))) := by
      simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeRight_apply]
      simp only [AlgEquiv.coe_algHom, Algebra.TensorProduct.comm_tmul, K6.bS_tmul_eq_mul, AlgHom.coe_comp,
        Function.comp_apply, Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
        IsScalarTower.coe_toAlgHom', map_one, mul_one]
    have hg2 : ∀ z : S' ⊗[S] R', K6.outL S' ((K6.bS S' ((Algebra.TensorProduct.includeRight (R := S) (A := S') (B := S' ⊗[S] S')).comp (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S')) (σ₁₃.comp ϑ₂)).comp ((Algebra.TensorProduct.comm S R' S').toAlgHom.comp
        (Algebra.TensorProduct.includeLeft : R' →ₐ[S] R' ⊗[S] S'))) z
        = K6.bS S' ((Algebra.TensorProduct.map (AlgHom.id S S')
            (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S')).comp
            (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S')) (σ₁₃.comp ϑ₂) z := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul s r' =>
        have hr2 : (K6.bS S' ((Algebra.TensorProduct.includeRight (R := S) (A := S') (B := S' ⊗[S] S')).comp (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S')) (σ₁₃.comp ϑ₂)) ((Algebra.TensorProduct.comm S R' S').toAlgHom ((Algebra.TensorProduct.includeLeft :
            R' →ₐ[S] R' ⊗[S] S') r')) = σ₁₃ (ϑ₂ r') := by
          simp only [Algebra.TensorProduct.includeLeft_apply, AlgEquiv.coe_algHom, Algebra.TensorProduct.comm_tmul,
            K6.bS_tmul_eq_mul, AlgHom.coe_comp, Function.comp_apply, map_one, one_mul]
        rw [K6.outL_tmul, K6.bS_tmul_eq_mul, AlgHom.comp_apply, AlgHom.comp_apply, hr2]
        simp
      | add a b ha hb => simp only [map_add, ha, hb]
    rw [hf2, hg2, ← h13b2, hβφ', h13b1, K6.bT_tmul_eq_mul]
    rw [mul_assoc, ← map_mul]
    congr 1
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  have hcomp : (K6.outL S' (K6.bS S' ((Algebra.TensorProduct.includeRight (R := S) (A := S') (B := S' ⊗[S] S')).comp (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S')) (σ₁₃.comp ϑ₂))).comp ((Algebra.TensorProduct.map (AlgHom.id S S') (Algebra.TensorProduct.comm S R' S').toAlgHom).comp ((Algebra.TensorProduct.assoc S S S S' R' S').toAlgHom.comp ((Algebra.TensorProduct.map φ.toAlgHom (AlgHom.id S S')).comp ((Algebra.TensorProduct.assoc S S S R' S' S').symm.toAlgHom.comp ((Algebra.TensorProduct.map (AlgHom.id S R') (Algebra.TensorProduct.comm S S' S').toAlgHom).comp (Algebra.TensorProduct.assoc S S S R' S' S').toAlgHom))))) =
      (Algebra.TensorProduct.lift (σ₁₂.comp ϑ₁) ((IsScalarTower.toAlgHom S (S' ⊗[S] (S' ⊗[S] S')) R''').comp (Algebra.TensorProduct.includeRight (R := S) (A := S') (B := S' ⊗[S] S'))) (fun _ _ => Commute.all _ _)).comp (Algebra.TensorProduct.assoc S S S R' S' S').toAlgHom := by
    refine AlgHom.toLinearMap_injective (TensorProduct.ext_threefold fun r t u => ?_)
    simp only [AlgHom.toLinearMap_apply, AlgHom.comp_apply]
    have h := hR r t u
    simp only [AlgHom.comp_apply] at h
    rw [h]
    simp [Algebra.TensorProduct.assoc_tmul, Algebra.TensorProduct.lift_tmul]
  have hbijGA : Function.Bijective ⇑((Algebra.TensorProduct.lift (σ₁₂.comp ϑ₁) ((IsScalarTower.toAlgHom S (S' ⊗[S] (S' ⊗[S] S')) R''').comp (Algebra.TensorProduct.includeRight (R := S) (A := S') (B := S' ⊗[S] S'))) (fun _ _ => Commute.all _ _)).comp (Algebra.TensorProduct.assoc S S S R' S' S').toAlgHom) := by
    simp only [AlgHom.coe_comp, AlgEquiv.coe_algHom]
    exact hbij.comp (Algebra.TensorProduct.assoc S S S R' S' S').bijective
  have hsurjR : Function.Surjective ⇑((Algebra.TensorProduct.map (AlgHom.id S S') (Algebra.TensorProduct.comm S R' S').toAlgHom).comp ((Algebra.TensorProduct.assoc S S S S' R' S').toAlgHom.comp ((Algebra.TensorProduct.map φ.toAlgHom (AlgHom.id S S')).comp ((Algebra.TensorProduct.assoc S S S R' S' S').symm.toAlgHom.comp ((Algebra.TensorProduct.map (AlgHom.id S R') (Algebra.TensorProduct.comm S S' S').toAlgHom).comp (Algebra.TensorProduct.assoc S S S R' S' S').toAlgHom))))) := by
    simp only [AlgHom.coe_comp, AlgEquiv.coe_algHom]
    refine Function.Surjective.comp ?_ (Function.Surjective.comp ?_
      (Function.Surjective.comp ?_ (Function.Surjective.comp ?_
        (Function.Surjective.comp ?_ ?_))))
    · exact (Algebra.TensorProduct.congr AlgEquiv.refl (Algebra.TensorProduct.comm S R' S')).surjective
    · exact (Algebra.TensorProduct.assoc S S S S' R' S').surjective
    · exact (Algebra.TensorProduct.congr φ AlgEquiv.refl).surjective
    · exact (Algebra.TensorProduct.assoc S S S R' S' S').symm.surjective
    · exact (Algebra.TensorProduct.congr AlgEquiv.refl (Algebra.TensorProduct.comm S S' S')).surjective
    · exact (Algebra.TensorProduct.assoc S S S R' S' S').surjective
  have hinjg : Function.Injective ⇑(K6.outL S' (K6.bS S' ((Algebra.TensorProduct.includeRight (R := S) (A := S') (B := S' ⊗[S] S')).comp (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S')) (σ₁₃.comp ϑ₂))) := by
    intro a b hab
    obtain ⟨a', rfl⟩ := hsurjR a
    obtain ⟨b', rfl⟩ := hsurjR b
    have h3 := ((AlgHom.congr_fun hcomp a').symm.trans hab).trans (AlgHom.congr_fun hcomp b')
    exact congrArg _ (hbijGA.injective h3)
  refine AlgHom.toLinearMap_injective (TensorProduct.ext_threefold fun r t u => ?_)
  simp only [AlgHom.toLinearMap_apply]
  exact hinjg ((hL r t u).trans ((hR r t u).symm))
end S_Algebra_TensorProduct_cocycle_trans_symm_of_comparison_identities
end FermatProofs
end
section

set_option autoImplicit false

universe u

open TensorProduct Algebra.TensorProduct

theorem Algebra.TensorProduct.cocycle_trans_symm_of_comparison_identities
    {S : Type u} [CommRing S] (S' : Type u) [CommRing S'] [Algebra S S']
    (R' : Type u) [CommRing R'] [Algebra S R']
    (R'' : Type u) [CommRing R''] [Algebra (S' ⊗[S] S') R''] [Algebra S R''] [IsScalarTower S (S' ⊗[S] S') R'']
    (R''' : Type u) [CommRing R'''] [Algebra (S' ⊗[S] (S' ⊗[S] S')) R'''] [Algebra S R'''] [IsScalarTower S (S' ⊗[S] (S' ⊗[S] S')) R''']
    (ϑ₁ ϑ₂ : R' →ₐ[S] R'')
    (β₁ : R' ⊗[S] S' ≃ₐ[S] R'')
    (hβ₁ : ∀ (r : R') (t : S'), β₁ (r ⊗ₜ t) = ϑ₁ r * algebraMap (S' ⊗[S] S') R'' (1 ⊗ₜ t))
    (β₂ : S' ⊗[S] R' ≃ₐ[S] R'')
    (hβ₂ : ∀ (s : S') (r : R'), β₂ (s ⊗ₜ r) = algebraMap (S' ⊗[S] S') R'' (s ⊗ₜ 1) * ϑ₂ r)
    (σ₁₂ σ₁₃ σ₂₃ : R'' →ₐ[S] R''')
    (hσ₁₂ : σ₁₂.comp (IsScalarTower.toAlgHom S (S' ⊗[S] S') R'') =
      ((IsScalarTower.toAlgHom S (S' ⊗[S] (S' ⊗[S] S')) R''').comp
        (Algebra.TensorProduct.map (AlgHom.id S S') (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S'))))
    (hσ₁₃ : σ₁₃.comp (IsScalarTower.toAlgHom S (S' ⊗[S] S') R'') =
      ((IsScalarTower.toAlgHom S (S' ⊗[S] (S' ⊗[S] S')) R''').comp
        (Algebra.TensorProduct.map (AlgHom.id S S') (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S'))))
    (hσ₂₃ : σ₂₃.comp (IsScalarTower.toAlgHom S (S' ⊗[S] S') R'') =
      ((IsScalarTower.toAlgHom S (S' ⊗[S] (S' ⊗[S] S')) R''').comp
        (Algebra.TensorProduct.includeRight (R := S) (A := S') (B := S' ⊗[S] S'))))
    (hA : ∀ x : R', σ₁₃ (ϑ₁ x) = σ₁₂ (ϑ₁ x)) (hB : ∀ x : R', σ₂₃ (ϑ₁ x) = σ₁₂ (ϑ₂ x))
    (hC : ∀ x : R', σ₂₃ (ϑ₂ x) = σ₁₃ (ϑ₂ x))
    (hbij : Function.Bijective
      (Algebra.TensorProduct.lift (σ₁₂.comp ϑ₁)
        ((IsScalarTower.toAlgHom S (S' ⊗[S] (S' ⊗[S] S')) R''').comp
          (Algebra.TensorProduct.includeRight (R := S) (A := S') (B := S' ⊗[S] S')))
        (fun _ _ => Commute.all _ _) : R' ⊗[S] (S' ⊗[S] S') →ₐ[S] R''')) :
    let φ : R' ⊗[S] S' ≃ₐ[S] S' ⊗[S] R' := β₁.trans β₂.symm
    (Algebra.TensorProduct.map (AlgHom.id S S') φ.toAlgHom).comp
        ((Algebra.TensorProduct.assoc S S S S' R' S').toAlgHom.comp
          (Algebra.TensorProduct.map φ.toAlgHom (AlgHom.id S S'))) =
      (Algebra.TensorProduct.map (AlgHom.id S S') (Algebra.TensorProduct.comm S R' S').toAlgHom).comp
        ((Algebra.TensorProduct.assoc S S S S' R' S').toAlgHom.comp
          ((Algebra.TensorProduct.map φ.toAlgHom (AlgHom.id S S')).comp
            ((Algebra.TensorProduct.assoc S S S R' S' S').symm.toAlgHom.comp
              ((Algebra.TensorProduct.map (AlgHom.id S R') (Algebra.TensorProduct.comm S S' S').toAlgHom).comp
                (Algebra.TensorProduct.assoc S S S R' S' S').toAlgHom)))) := by p2m_exact_reverting @_root_.FermatProofs.S_Algebra_TensorProduct_cocycle_trans_symm_of_comparison_identities.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_pullback_iso_trans_eq_of_cocycle

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem solution
    (X' X'' X''' : Scheme.{u}) (a₁ a₂ : X'' ⟶ X') (b₁₂ b₁₃ b₂₃ : X''' ⟶ X'')
    (h₁ : b₁₂ ≫ a₁ = b₁₃ ≫ a₁) (h₂ : b₁₂ ≫ a₂ = b₂₃ ≫ a₁) (h₃ : b₁₃ ≫ a₂ = b₂₃ ≫ a₂)
    (L' : X'.Modules)
    (ψ : (Scheme.Modules.pullback a₁).obj L' ≅ (Scheme.Modules.pullback a₂).obj L')
    (hψ : ((Scheme.Modules.pullbackCongr h₁).app L').symm ≪≫ ((Scheme.Modules.pullbackComp b₁₂ a₁).app L').symm ≪≫ (Scheme.Modules.pullback b₁₂).mapIso ψ ≪≫ ((Scheme.Modules.pullbackComp b₁₂ a₂).app L') ≪≫
          ((Scheme.Modules.pullbackCongr h₂).app L') ≪≫ ((Scheme.Modules.pullbackComp b₂₃ a₁).app L').symm ≪≫ (Scheme.Modules.pullback b₂₃).mapIso ψ ≪≫ ((Scheme.Modules.pullbackComp b₂₃ a₂).app L') ≪≫ ((Scheme.Modules.pullbackCongr h₃).app L').symm
        = ((Scheme.Modules.pullbackComp b₁₃ a₁).app L').symm ≪≫ (Scheme.Modules.pullback b₁₃).mapIso ψ ≪≫ ((Scheme.Modules.pullbackComp b₁₃ a₂).app L')) :
    (((Scheme.Modules.pullbackCongr h₁).app L').symm ≪≫ (((Scheme.Modules.pullbackComp b₁₂ a₁).app L').symm ≪≫ (Scheme.Modules.pullback b₁₂).mapIso (Iso.refl ((Scheme.Modules.pullback a₁).obj L')) ≪≫ (Iso.refl ((Scheme.Modules.pullback b₁₂).obj ((Scheme.Modules.pullback a₁).obj L'))))
        = (((Scheme.Modules.pullbackComp b₁₃ a₁).app L').symm ≪≫ (Scheme.Modules.pullback b₁₃).mapIso (Iso.refl ((Scheme.Modules.pullback a₁).obj L')) ≪≫ (((Scheme.Modules.pullbackComp b₁₃ a₁).app L') ≪≫ ((Scheme.Modules.pullbackCongr h₁).app L').symm ≪≫ ((Scheme.Modules.pullbackComp b₁₂ a₁).app L').symm))) ∧
    (((Scheme.Modules.pullbackCongr h₂).app L').symm ≪≫ (((Scheme.Modules.pullbackComp b₁₂ a₂).app L').symm ≪≫ (Scheme.Modules.pullback b₁₂).mapIso ψ.symm ≪≫ (Iso.refl ((Scheme.Modules.pullback b₁₂).obj ((Scheme.Modules.pullback a₁).obj L'))))
        = (((Scheme.Modules.pullbackComp b₂₃ a₁).app L').symm ≪≫ (Scheme.Modules.pullback b₂₃).mapIso (Iso.refl ((Scheme.Modules.pullback a₁).obj L')) ≪≫ (((Scheme.Modules.pullbackComp b₂₃ a₁).app L') ≪≫ ((Scheme.Modules.pullbackCongr h₂).app L').symm ≪≫ ((Scheme.Modules.pullbackComp b₁₂ a₂).app L').symm ≪≫ (Scheme.Modules.pullback b₁₂).mapIso ψ.symm))) ∧
    (((Scheme.Modules.pullbackCongr h₃).app L').symm ≪≫ (((Scheme.Modules.pullbackComp b₁₃ a₂).app L').symm ≪≫ (Scheme.Modules.pullback b₁₃).mapIso ψ.symm ≪≫ (((Scheme.Modules.pullbackComp b₁₃ a₁).app L') ≪≫ ((Scheme.Modules.pullbackCongr h₁).app L').symm ≪≫ ((Scheme.Modules.pullbackComp b₁₂ a₁).app L').symm))
        = (((Scheme.Modules.pullbackComp b₂₃ a₂).app L').symm ≪≫ (Scheme.Modules.pullback b₂₃).mapIso ψ.symm ≪≫ (((Scheme.Modules.pullbackComp b₂₃ a₁).app L') ≪≫ ((Scheme.Modules.pullbackCongr h₂).app L').symm ≪≫ ((Scheme.Modules.pullbackComp b₁₂ a₂).app L').symm ≪≫ (Scheme.Modules.pullback b₁₂).mapIso ψ.symm))) := by

  have Pih : ∀ {Y Z W : Scheme.{u}} {T : Y.Modules} (g : Y ⟶ Z) (f : Z ⟶ W) (M : W.Modules)
      (k : (Scheme.Modules.pullback (g ≫ f)).obj M ⟶ T),
      (Scheme.Modules.pullbackComp g f).inv.app M ≫ (Scheme.Modules.pullbackComp g f).hom.app M ≫ k = k :=
    fun g f M k => Iso.inv_hom_id_app_assoc _ _ _
  have Phi : ∀ {Y Z W : Scheme.{u}} (g : Y ⟶ Z) (f : Z ⟶ W) (M : W.Modules),
      (Scheme.Modules.pullbackComp g f).hom.app M ≫ (Scheme.Modules.pullbackComp g f).inv.app M =
        𝟙 ((Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback f).obj M)) :=
    fun g f M => Iso.hom_inv_id_app _ _
  dsimp only [Functor.comp_obj] at Pih Phi

  have hinv := congrArg Iso.inv hψ
  simp only [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Iso.app_hom, Iso.app_inv, Category.assoc] at hinv
  dsimp only [Functor.comp_obj] at hinv
  refine ⟨Iso.ext ?_, Iso.ext ?_, Iso.ext ?_⟩
  · simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.refl_hom, CategoryTheory.Functor.map_id,
      Iso.app_hom, Iso.app_inv]
    dsimp only [Functor.comp_obj]
    simp only [Category.comp_id, Category.id_comp, Pih]
  · simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.refl_hom, CategoryTheory.Functor.map_id,
      Iso.app_hom, Iso.app_inv]
    dsimp only [Functor.comp_obj]
    simp only [Category.comp_id, Category.id_comp, Pih]
  · simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_hom, Iso.app_inv]
    dsimp only [Functor.comp_obj]
    rw [← reassoc_of% hinv]
    simp only [Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app_assoc, Phi, Category.comp_id]
end S_AlgebraicGeometry_Scheme_Modules_pullback_iso_trans_eq_of_cocycle
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.pullback_iso_trans_eq_of_cocycle
    (X' X'' X''' : Scheme.{u}) (a₁ a₂ : X'' ⟶ X') (b₁₂ b₁₃ b₂₃ : X''' ⟶ X'')
    (h₁ : b₁₂ ≫ a₁ = b₁₃ ≫ a₁) (h₂ : b₁₂ ≫ a₂ = b₂₃ ≫ a₁) (h₃ : b₁₃ ≫ a₂ = b₂₃ ≫ a₂)
    (L' : X'.Modules)
    (ψ : (Scheme.Modules.pullback a₁).obj L' ≅ (Scheme.Modules.pullback a₂).obj L')
    (hψ : ((Scheme.Modules.pullbackCongr h₁).app L').symm ≪≫ ((Scheme.Modules.pullbackComp b₁₂ a₁).app L').symm ≪≫ (Scheme.Modules.pullback b₁₂).mapIso ψ ≪≫ ((Scheme.Modules.pullbackComp b₁₂ a₂).app L') ≪≫
          ((Scheme.Modules.pullbackCongr h₂).app L') ≪≫ ((Scheme.Modules.pullbackComp b₂₃ a₁).app L').symm ≪≫ (Scheme.Modules.pullback b₂₃).mapIso ψ ≪≫ ((Scheme.Modules.pullbackComp b₂₃ a₂).app L') ≪≫ ((Scheme.Modules.pullbackCongr h₃).app L').symm
        = ((Scheme.Modules.pullbackComp b₁₃ a₁).app L').symm ≪≫ (Scheme.Modules.pullback b₁₃).mapIso ψ ≪≫ ((Scheme.Modules.pullbackComp b₁₃ a₂).app L')) :
    (((Scheme.Modules.pullbackCongr h₁).app L').symm ≪≫ (((Scheme.Modules.pullbackComp b₁₂ a₁).app L').symm ≪≫ (Scheme.Modules.pullback b₁₂).mapIso (Iso.refl ((Scheme.Modules.pullback a₁).obj L')) ≪≫ (Iso.refl ((Scheme.Modules.pullback b₁₂).obj ((Scheme.Modules.pullback a₁).obj L'))))
        = (((Scheme.Modules.pullbackComp b₁₃ a₁).app L').symm ≪≫ (Scheme.Modules.pullback b₁₃).mapIso (Iso.refl ((Scheme.Modules.pullback a₁).obj L')) ≪≫ (((Scheme.Modules.pullbackComp b₁₃ a₁).app L') ≪≫ ((Scheme.Modules.pullbackCongr h₁).app L').symm ≪≫ ((Scheme.Modules.pullbackComp b₁₂ a₁).app L').symm))) ∧
    (((Scheme.Modules.pullbackCongr h₂).app L').symm ≪≫ (((Scheme.Modules.pullbackComp b₁₂ a₂).app L').symm ≪≫ (Scheme.Modules.pullback b₁₂).mapIso ψ.symm ≪≫ (Iso.refl ((Scheme.Modules.pullback b₁₂).obj ((Scheme.Modules.pullback a₁).obj L'))))
        = (((Scheme.Modules.pullbackComp b₂₃ a₁).app L').symm ≪≫ (Scheme.Modules.pullback b₂₃).mapIso (Iso.refl ((Scheme.Modules.pullback a₁).obj L')) ≪≫ (((Scheme.Modules.pullbackComp b₂₃ a₁).app L') ≪≫ ((Scheme.Modules.pullbackCongr h₂).app L').symm ≪≫ ((Scheme.Modules.pullbackComp b₁₂ a₂).app L').symm ≪≫ (Scheme.Modules.pullback b₁₂).mapIso ψ.symm))) ∧
    (((Scheme.Modules.pullbackCongr h₃).app L').symm ≪≫ (((Scheme.Modules.pullbackComp b₁₃ a₂).app L').symm ≪≫ (Scheme.Modules.pullback b₁₃).mapIso ψ.symm ≪≫ (((Scheme.Modules.pullbackComp b₁₃ a₁).app L') ≪≫ ((Scheme.Modules.pullbackCongr h₁).app L').symm ≪≫ ((Scheme.Modules.pullbackComp b₁₂ a₁).app L').symm))
        = (((Scheme.Modules.pullbackComp b₂₃ a₂).app L').symm ≪≫ (Scheme.Modules.pullback b₂₃).mapIso ψ.symm ≪≫ (((Scheme.Modules.pullbackComp b₂₃ a₁).app L') ≪≫ ((Scheme.Modules.pullbackCongr h₂).app L').symm ≪≫ ((Scheme.Modules.pullbackComp b₁₂ a₂).app L').symm ≪≫ (Scheme.Modules.pullback b₁₂).mapIso ψ.symm))) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_pullback_iso_trans_eq_of_cocycle.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_GradedOAlgebra_IsSectionRing_cocycle_trans_symm_of_cocycle
attribute [-instance] AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free PresheafOfModules.ExteriorPower.instModulePresheafAb
attribute [-simp] AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.Scheme.Hom.kaehlerPresheaf_obj PresheafOfModules.exteriorPower_map_ιMulti PresheafOfModules.ExteriorPower.appₗ_apply AlgebraicGeometry.Scheme.Modules.exteriorPower_obj AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_ofRelEffDivisor AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_I AlgebraicGeometry.mapOnProdOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.mk.sizeOf_spec AlgebraicGeometry.RelEffCartierDiv.mk.injEq AlgebraicGeometry.mapOnProdOver_snd AlgebraicGeometry.mapOnProdOver_fst AlgebraicGeometry.mapOnProdOver_snd_assoc AlgebraicGeometry.mapOnProdOver_id AlgebraicCurve.RelEffDivisor.mk.sizeOf_spec AlgebraicCurve.mapOnProd_fst AlgebraicCurve.mapOnProd_fst_assoc AlgebraicCurve.mapOnProd_snd AlgebraicCurve.UnivDivisorPack.mk.injEq
attribute [-simp] AlgebraicCurve.RelEffDivisor.mk.injEq AlgebraicCurve.UnivDivisorPack.mk.sizeOf_spec AlgebraicCurve.mapOnProd_snd_assoc AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection AlgebraicGeometry.Scheme.Modules.pullbackSection_def AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules"
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem exists_algebra_tower {S T A : Type u} [CommRing S] [CommRing T] [CommRing A] [Algebra S T]
    (iTA : Algebra T A) :
    ∃ (i : Algebra S A), @IsScalarTower S T A _ iTA.toSMul i.toSMul := by
  letI : Algebra S A := Algebra.compHom A (algebraMap S T)
  exact ⟨this, IsScalarTower.of_algebraMap_eq fun _ => rfl⟩

private theorem exists_coface_algebras {S S'' T A : Type u} [CommRing S] [CommRing S''] [CommRing T] [CommRing A]
    [Algebra S S''] [Algebra S T] [Algebra S A] (iTA : Algebra T A) [@IsScalarTower S T A _ iTA.toSMul _]
    (g : S'' →ₐ[S] T) :
    ∃ (i₁ : Algebra S'' T) (i₂ : Algebra S'' A),
      @IsScalarTower S'' T A i₁.toSMul iTA.toSMul i₂.toSMul ∧ @IsScalarTower S S'' A _ i₂.toSMul _ ∧
      (∀ u, @algebraMap S'' T _ _ i₁ u = g u) ∧ (∀ u, @algebraMap S'' A _ _ i₂ u = algebraMap T A (g u)) := by
  letI i₁ : Algebra S'' T := g.toRingHom.toAlgebra
  letI i₂ : Algebra S'' A := ((algebraMap T A).comp g.toRingHom).toAlgebra
  refine ⟨i₁, i₂, IsScalarTower.of_algebraMap_eq fun _ => rfl, ?_, fun _ => rfl, fun _ => rfl⟩
  exact IsScalarTower.of_algebraMap_eq fun s => by
    change algebraMap S A s = algebraMap T A (g (algebraMap S S'' s))
    rw [AlgHom.commutes]
    exact IsScalarTower.algebraMap_apply S T A s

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
        = ((Scheme.Modules.pullbackComp b₁₃ a₁).app L').symm ≪≫ (Scheme.Modules.pullback b₁₃).mapIso ψ ≪≫ ((Scheme.Modules.pullbackComp b₁₃ a₂).app L'))
    (R' : Type u) [CommRing R'] [Algebra S' R'] [Algebra S R'] [IsScalarTower S S' R']
    (𝓡' : ℕ → Submodule S' R') [GradedAlgebra 𝓡']
    (ι' : ∀ n : ℕ, 𝓡' n → Γ(L'.tensorPow n, ⊤)) (hR' : AlgebraicGeometry.GradedOAlgebra.IsSectionRing f' L' R' 𝓡' ι')
    (R'' : Type u) [CommRing R''] [Algebra (S' ⊗[S] S') R''] [Algebra S R''] [IsScalarTower S (S' ⊗[S] S') R'']
    (𝓡'' : ℕ → Submodule (S' ⊗[S] S') R'') [GradedAlgebra 𝓡'']
    (ι'' : ∀ n : ℕ, 𝓡'' n → Γ(((Scheme.Modules.pullback a₁).obj L').tensorPow n, ⊤))
    (hR'' : AlgebraicGeometry.GradedOAlgebra.IsSectionRing f'' ((Scheme.Modules.pullback a₁).obj L') R'' 𝓡'' ι'')
    (ϑ₁ ϑ₂ : R' →ₐ[S] R'')
    (hϑ₁deg : ∀ n, ∀ x ∈ 𝓡' n, ϑ₁ x ∈ 𝓡'' n) (hϑ₂deg : ∀ n, ∀ x ∈ 𝓡' n, ϑ₂ x ∈ 𝓡'' n)
    (hϑ₁ : ∀ (n : ℕ) (x : 𝓡' n), ι'' n ⟨ϑ₁ x, hϑ₁deg n x x.2⟩ =
        ((Scheme.Modules.pullbackTensorPowIso a₁ L' n ≪≫
            Scheme.Modules.tensorPowMapIso (Iso.refl ((Scheme.Modules.pullback a₁).obj L')) n).hom.app ⊤)
          ((((Scheme.Modules.pullbackPushforwardAdjunction a₁).unit.app (L'.tensorPow n)).app ⊤) (ι' n x)))
    (hϑ₂ : ∀ (n : ℕ) (x : 𝓡' n), ι'' n ⟨ϑ₂ x, hϑ₂deg n x x.2⟩ =
        ((Scheme.Modules.pullbackTensorPowIso a₂ L' n ≪≫ Scheme.Modules.tensorPowMapIso ψ.symm n).hom.app ⊤)
          ((((Scheme.Modules.pullbackPushforwardAdjunction a₂).unit.app (L'.tensorPow n)).app ⊤) (ι' n x)))
    (hϑ₁lin : ∀ (s : S') (x : R'), ϑ₁ (s • x) = algebraMap (S' ⊗[S] S') R'' (s ⊗ₜ 1) * ϑ₁ x)
    (hϑ₂lin : ∀ (s : S') (x : R'), ϑ₂ (s • x) = algebraMap (S' ⊗[S] S') R'' (1 ⊗ₜ s) * ϑ₂ x)
    (β₁ : R' ⊗[S] S' ≃ₐ[S] R'')
    (hβ₁ : ∀ (r : R') (t : S'), β₁ (r ⊗ₜ t) = ϑ₁ r * algebraMap (S' ⊗[S] S') R'' (1 ⊗ₜ t))
    (β₂ : S' ⊗[S] R' ≃ₐ[S] R'')
    (hβ₂ : ∀ (s : S') (r : R'), β₂ (s ⊗ₜ r) = algebraMap (S' ⊗[S] S') R'' (s ⊗ₜ 1) * ϑ₂ r) :
    let φ : R' ⊗[S] S' ≃ₐ[S] S' ⊗[S] R' := β₁.trans β₂.symm
    (Algebra.TensorProduct.map (AlgHom.id S S') φ.toAlgHom).comp
        ((Algebra.TensorProduct.assoc S S S S' R' S').toAlgHom.comp
          (Algebra.TensorProduct.map φ.toAlgHom (AlgHom.id S S'))) =
      (Algebra.TensorProduct.map (AlgHom.id S S') (Algebra.TensorProduct.comm S R' S').toAlgHom).comp
        ((Algebra.TensorProduct.assoc S S S S' R' S').toAlgHom.comp
          ((Algebra.TensorProduct.map φ.toAlgHom (AlgHom.id S S')).comp
            ((Algebra.TensorProduct.assoc S S S R' S' S').symm.toAlgHom.comp
              ((Algebra.TensorProduct.map (AlgHom.id S R') (Algebra.TensorProduct.comm S S' S').toAlgHom).comp
                (Algebra.TensorProduct.assoc S S S R' S' S').toAlgHom)))) := by
  classical

  obtain ⟨N, 𝔓, h𝔓⟩ := hva
  haveI : IsClosedImmersion 𝔓.toProj := h𝔓
  haveI : IsProper f' := by rw [← 𝔓.toProj_π]; infer_instance

  have hL''' : Scheme.Modules.IsInvertible ((Scheme.Modules.pullback b₁₂).obj ((Scheme.Modules.pullback a₁).obj L')) := (hL'.pullback a₁).pullback b₁₂
  obtain ⟨R''', _, iR3, 𝓡''', _, ι''', hR'''⟩ :=
    AlgebraicGeometry.GradedOAlgebra.exists_isSectionRing f''' ((Scheme.Modules.pullback b₁₂).obj ((Scheme.Modules.pullback a₁).obj L')) hL'''
  obtain ⟨iS3, hst3⟩ := exists_algebra_tower (S := S) iR3
  have hι''' : ∀ n, Function.Injective (ι''' n) := fun n => (hR'''.bijective n).1

  obtain ⟨σ₁₂, hσ₁₂deg, hσ₁₂f, hσ₁₂lin⟩ : ∃ (σ : R'' →ₐ[S] R''') (hdeg : ∀ n, ∀ x ∈ 𝓡'' n, σ x ∈ 𝓡''' n),
      (∀ (n : ℕ) (x : 𝓡'' n), ι''' n ⟨σ x, hdeg n x x.2⟩ =
        ((Scheme.Modules.pullbackTensorPowIso b₁₂ ((Scheme.Modules.pullback a₁).obj L') n ≪≫ Scheme.Modules.tensorPowMapIso (Iso.refl ((Scheme.Modules.pullback b₁₂).obj ((Scheme.Modules.pullback a₁).obj L'))) n).hom.app ⊤)
          ((((Scheme.Modules.pullbackPushforwardAdjunction b₁₂).unit.app (((Scheme.Modules.pullback a₁).obj L').tensorPow n)).app ⊤) (ι'' n x))) ∧
      σ.comp (IsScalarTower.toAlgHom S (S' ⊗[S] S') R'') = (IsScalarTower.toAlgHom S (S' ⊗[S] (S' ⊗[S] S')) R''').comp (Algebra.TensorProduct.map (AlgHom.id S S') (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S')) := by
    obtain ⟨iA, iB, t1, t2, hg1, hg2⟩ := exists_coface_algebras (S := S) iR3 (Algebra.TensorProduct.map (AlgHom.id S S') (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S'))
    have hb : IsPullback b₁₂ f''' f'' (Spec.map (CommRingCat.ofHom (algebraMap (S' ⊗[S] S') (S' ⊗[S] (S' ⊗[S] S'))))) := by
      convert hb₁₂ using 3
      exact RingHom.ext hg1
    obtain ⟨θ, hdeg, hθ⟩ :=
      AlgebraicGeometry.GradedOAlgebra.IsSectionRing.exists_algHom_apply_eq_pullback_of_isPullback (S := (S' ⊗[S] S')) (S' ⊗[S] (S' ⊗[S] S'))
        f'' f''' b₁₂ hb ((Scheme.Modules.pullback a₁).obj L') _ (Iso.refl ((Scheme.Modules.pullback b₁₂).obj ((Scheme.Modules.pullback a₁).obj L'))) R'' 𝓡'' ι'' hR'' R''' 𝓡''' ι''' hR'''
    refine ⟨θ.restrictScalars S, hdeg, hθ, AlgHom.ext fun u => ?_⟩
    change θ (algebraMap (S' ⊗[S] S') R'' u) = algebraMap (S' ⊗[S] (S' ⊗[S] S')) R''' ((Algebra.TensorProduct.map (AlgHom.id S S') (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S')) u)
    exact (θ.commutes u).trans (hg2 u)

  obtain ⟨σ₁₃, hσ₁₃deg, hσ₁₃f, hσ₁₃lin⟩ : ∃ (σ : R'' →ₐ[S] R''') (hdeg : ∀ n, ∀ x ∈ 𝓡'' n, σ x ∈ 𝓡''' n),
      (∀ (n : ℕ) (x : 𝓡'' n), ι''' n ⟨σ x, hdeg n x x.2⟩ =
        ((Scheme.Modules.pullbackTensorPowIso b₁₃ ((Scheme.Modules.pullback a₁).obj L') n ≪≫ Scheme.Modules.tensorPowMapIso (((Scheme.Modules.pullbackComp b₁₃ a₁).app L') ≪≫ ((Scheme.Modules.pullbackCongr h₁).app L').symm ≪≫ ((Scheme.Modules.pullbackComp b₁₂ a₁).app L').symm) n).hom.app ⊤)
          ((((Scheme.Modules.pullbackPushforwardAdjunction b₁₃).unit.app (((Scheme.Modules.pullback a₁).obj L').tensorPow n)).app ⊤) (ι'' n x))) ∧
      σ.comp (IsScalarTower.toAlgHom S (S' ⊗[S] S') R'') = (IsScalarTower.toAlgHom S (S' ⊗[S] (S' ⊗[S] S')) R''').comp (Algebra.TensorProduct.map (AlgHom.id S S') (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S')) := by
    obtain ⟨iA, iB, t1, t2, hg1, hg2⟩ := exists_coface_algebras (S := S) iR3 (Algebra.TensorProduct.map (AlgHom.id S S') (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S'))
    have hb : IsPullback b₁₃ f''' f'' (Spec.map (CommRingCat.ofHom (algebraMap (S' ⊗[S] S') (S' ⊗[S] (S' ⊗[S] S'))))) := by
      convert hb₁₃ using 3
      exact RingHom.ext hg1
    obtain ⟨θ, hdeg, hθ⟩ :=
      AlgebraicGeometry.GradedOAlgebra.IsSectionRing.exists_algHom_apply_eq_pullback_of_isPullback (S := (S' ⊗[S] S')) (S' ⊗[S] (S' ⊗[S] S'))
        f'' f''' b₁₃ hb ((Scheme.Modules.pullback a₁).obj L') _ (((Scheme.Modules.pullbackComp b₁₃ a₁).app L') ≪≫ ((Scheme.Modules.pullbackCongr h₁).app L').symm ≪≫ ((Scheme.Modules.pullbackComp b₁₂ a₁).app L').symm) R'' 𝓡'' ι'' hR'' R''' 𝓡''' ι''' hR'''
    refine ⟨θ.restrictScalars S, hdeg, hθ, AlgHom.ext fun u => ?_⟩
    change θ (algebraMap (S' ⊗[S] S') R'' u) = algebraMap (S' ⊗[S] (S' ⊗[S] S')) R''' ((Algebra.TensorProduct.map (AlgHom.id S S') (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S')) u)
    exact (θ.commutes u).trans (hg2 u)

  obtain ⟨σ₂₃, hσ₂₃deg, hσ₂₃f, hσ₂₃lin⟩ : ∃ (σ : R'' →ₐ[S] R''') (hdeg : ∀ n, ∀ x ∈ 𝓡'' n, σ x ∈ 𝓡''' n),
      (∀ (n : ℕ) (x : 𝓡'' n), ι''' n ⟨σ x, hdeg n x x.2⟩ =
        ((Scheme.Modules.pullbackTensorPowIso b₂₃ ((Scheme.Modules.pullback a₁).obj L') n ≪≫ Scheme.Modules.tensorPowMapIso (((Scheme.Modules.pullbackComp b₂₃ a₁).app L') ≪≫ ((Scheme.Modules.pullbackCongr h₂).app L').symm ≪≫ ((Scheme.Modules.pullbackComp b₁₂ a₂).app L').symm ≪≫ (Scheme.Modules.pullback b₁₂).mapIso ψ.symm) n).hom.app ⊤)
          ((((Scheme.Modules.pullbackPushforwardAdjunction b₂₃).unit.app (((Scheme.Modules.pullback a₁).obj L').tensorPow n)).app ⊤) (ι'' n x))) ∧
      σ.comp (IsScalarTower.toAlgHom S (S' ⊗[S] S') R'') = (IsScalarTower.toAlgHom S (S' ⊗[S] (S' ⊗[S] S')) R''').comp (Algebra.TensorProduct.includeRight (R := S) (A := S') (B := S' ⊗[S] S')) := by
    obtain ⟨iA, iB, t1, t2, hg1, hg2⟩ := exists_coface_algebras (S := S) iR3 (Algebra.TensorProduct.includeRight (R := S) (A := S') (B := S' ⊗[S] S'))
    have hb : IsPullback b₂₃ f''' f'' (Spec.map (CommRingCat.ofHom (algebraMap (S' ⊗[S] S') (S' ⊗[S] (S' ⊗[S] S'))))) := by
      convert hb₂₃ using 3
      exact RingHom.ext hg1
    obtain ⟨θ, hdeg, hθ⟩ :=
      AlgebraicGeometry.GradedOAlgebra.IsSectionRing.exists_algHom_apply_eq_pullback_of_isPullback (S := (S' ⊗[S] S')) (S' ⊗[S] (S' ⊗[S] S'))
        f'' f''' b₂₃ hb ((Scheme.Modules.pullback a₁).obj L') _ (((Scheme.Modules.pullbackComp b₂₃ a₁).app L') ≪≫ ((Scheme.Modules.pullbackCongr h₂).app L').symm ≪≫ ((Scheme.Modules.pullbackComp b₁₂ a₂).app L').symm ≪≫ (Scheme.Modules.pullback b₁₂).mapIso ψ.symm) R'' 𝓡'' ι'' hR'' R''' 𝓡''' ι''' hR'''
    refine ⟨θ.restrictScalars S, hdeg, hθ, AlgHom.ext fun u => ?_⟩
    change θ (algebraMap (S' ⊗[S] S') R'' u) = algebraMap (S' ⊗[S] (S' ⊗[S] S')) R''' ((Algebra.TensorProduct.includeRight (R := S) (A := S') (B := S' ⊗[S] S')) u)
    exact (θ.commutes u).trans (hg2 u)

  have c12_1 := AlgebraicGeometry.GradedOAlgebra.apply_comp_eq_pullback_comp_of_apply_eq_pullback a₁ b₁₂ L' ((Scheme.Modules.pullback a₁).obj L') ((Scheme.Modules.pullback b₁₂).obj ((Scheme.Modules.pullback a₁).obj L'))
      (Iso.refl ((Scheme.Modules.pullback a₁).obj L')) (Iso.refl ((Scheme.Modules.pullback b₁₂).obj ((Scheme.Modules.pullback a₁).obj L'))) R' 𝓡' R'' 𝓡'' R''' 𝓡''' ι' ι'' ι''' ϑ₁.toRingHom hϑ₁deg σ₁₂.toRingHom hσ₁₂deg hϑ₁ hσ₁₂f
  have c12_2 := AlgebraicGeometry.GradedOAlgebra.apply_comp_eq_pullback_comp_of_apply_eq_pullback a₂ b₁₂ L' ((Scheme.Modules.pullback a₁).obj L') ((Scheme.Modules.pullback b₁₂).obj ((Scheme.Modules.pullback a₁).obj L'))
      ψ.symm (Iso.refl ((Scheme.Modules.pullback b₁₂).obj ((Scheme.Modules.pullback a₁).obj L'))) R' 𝓡' R'' 𝓡'' R''' 𝓡''' ι' ι'' ι''' ϑ₂.toRingHom hϑ₂deg σ₁₂.toRingHom hσ₁₂deg hϑ₂ hσ₁₂f
  have c13_1 := AlgebraicGeometry.GradedOAlgebra.apply_comp_eq_pullback_comp_of_apply_eq_pullback a₁ b₁₃ L' ((Scheme.Modules.pullback a₁).obj L') ((Scheme.Modules.pullback b₁₂).obj ((Scheme.Modules.pullback a₁).obj L'))
      (Iso.refl ((Scheme.Modules.pullback a₁).obj L')) (((Scheme.Modules.pullbackComp b₁₃ a₁).app L') ≪≫ ((Scheme.Modules.pullbackCongr h₁).app L').symm ≪≫ ((Scheme.Modules.pullbackComp b₁₂ a₁).app L').symm) R' 𝓡' R'' 𝓡'' R''' 𝓡''' ι' ι'' ι''' ϑ₁.toRingHom hϑ₁deg σ₁₃.toRingHom hσ₁₃deg hϑ₁ hσ₁₃f
  have c13_2 := AlgebraicGeometry.GradedOAlgebra.apply_comp_eq_pullback_comp_of_apply_eq_pullback a₂ b₁₃ L' ((Scheme.Modules.pullback a₁).obj L') ((Scheme.Modules.pullback b₁₂).obj ((Scheme.Modules.pullback a₁).obj L'))
      ψ.symm (((Scheme.Modules.pullbackComp b₁₃ a₁).app L') ≪≫ ((Scheme.Modules.pullbackCongr h₁).app L').symm ≪≫ ((Scheme.Modules.pullbackComp b₁₂ a₁).app L').symm) R' 𝓡' R'' 𝓡'' R''' 𝓡''' ι' ι'' ι''' ϑ₂.toRingHom hϑ₂deg σ₁₃.toRingHom hσ₁₃deg hϑ₂ hσ₁₃f
  have c23_1 := AlgebraicGeometry.GradedOAlgebra.apply_comp_eq_pullback_comp_of_apply_eq_pullback a₁ b₂₃ L' ((Scheme.Modules.pullback a₁).obj L') ((Scheme.Modules.pullback b₁₂).obj ((Scheme.Modules.pullback a₁).obj L'))
      (Iso.refl ((Scheme.Modules.pullback a₁).obj L')) (((Scheme.Modules.pullbackComp b₂₃ a₁).app L') ≪≫ ((Scheme.Modules.pullbackCongr h₂).app L').symm ≪≫ ((Scheme.Modules.pullbackComp b₁₂ a₂).app L').symm ≪≫ (Scheme.Modules.pullback b₁₂).mapIso ψ.symm) R' 𝓡' R'' 𝓡'' R''' 𝓡''' ι' ι'' ι''' ϑ₁.toRingHom hϑ₁deg σ₂₃.toRingHom hσ₂₃deg hϑ₁ hσ₂₃f
  have c23_2 := AlgebraicGeometry.GradedOAlgebra.apply_comp_eq_pullback_comp_of_apply_eq_pullback a₂ b₂₃ L' ((Scheme.Modules.pullback a₁).obj L') ((Scheme.Modules.pullback b₁₂).obj ((Scheme.Modules.pullback a₁).obj L'))
      ψ.symm (((Scheme.Modules.pullbackComp b₂₃ a₁).app L') ≪≫ ((Scheme.Modules.pullbackCongr h₂).app L').symm ≪≫ ((Scheme.Modules.pullbackComp b₁₂ a₂).app L').symm ≪≫ (Scheme.Modules.pullback b₁₂).mapIso ψ.symm) R' 𝓡' R'' 𝓡'' R''' 𝓡''' ι' ι'' ι''' ϑ₂.toRingHom hϑ₂deg σ₂₃.toRingHom hσ₂₃deg hϑ₂ hσ₂₃f

  have c12_1' := AlgebraicGeometry.GradedOAlgebra.apply_eq_pullback_congr_hom (b₁₂ ≫ a₁) (b₁₃ ≫ a₁) h₁ L' ((Scheme.Modules.pullback b₁₂).obj ((Scheme.Modules.pullback a₁).obj L'))
      (((Scheme.Modules.pullbackComp b₁₂ a₁).app L').symm ≪≫ (Scheme.Modules.pullback b₁₂).mapIso (Iso.refl ((Scheme.Modules.pullback a₁).obj L')) ≪≫ (Iso.refl ((Scheme.Modules.pullback b₁₂).obj ((Scheme.Modules.pullback a₁).obj L')))) R' 𝓡' R''' 𝓡''' ι' ι''' (σ₁₂.toRingHom.comp ϑ₁.toRingHom) (fun n x hx => hσ₁₂deg n _ (hϑ₁deg n x hx)) c12_1
  have c12_2' := AlgebraicGeometry.GradedOAlgebra.apply_eq_pullback_congr_hom (b₁₂ ≫ a₂) (b₂₃ ≫ a₁) h₂ L' ((Scheme.Modules.pullback b₁₂).obj ((Scheme.Modules.pullback a₁).obj L'))
      (((Scheme.Modules.pullbackComp b₁₂ a₂).app L').symm ≪≫ (Scheme.Modules.pullback b₁₂).mapIso ψ.symm ≪≫ (Iso.refl ((Scheme.Modules.pullback b₁₂).obj ((Scheme.Modules.pullback a₁).obj L')))) R' 𝓡' R''' 𝓡''' ι' ι''' (σ₁₂.toRingHom.comp ϑ₂.toRingHom) (fun n x hx => hσ₁₂deg n _ (hϑ₂deg n x hx)) c12_2
  have c13_2' := AlgebraicGeometry.GradedOAlgebra.apply_eq_pullback_congr_hom (b₁₃ ≫ a₂) (b₂₃ ≫ a₂) h₃ L' ((Scheme.Modules.pullback b₁₂).obj ((Scheme.Modules.pullback a₁).obj L'))
      (((Scheme.Modules.pullbackComp b₁₃ a₂).app L').symm ≪≫ (Scheme.Modules.pullback b₁₃).mapIso ψ.symm ≪≫ (((Scheme.Modules.pullbackComp b₁₃ a₁).app L') ≪≫ ((Scheme.Modules.pullbackCongr h₁).app L').symm ≪≫ ((Scheme.Modules.pullbackComp b₁₂ a₁).app L').symm)) R' 𝓡' R''' 𝓡''' ι' ι''' (σ₁₃.toRingHom.comp ϑ₂.toRingHom) (fun n x hx => hσ₁₃deg n _ (hϑ₂deg n x hx)) c13_2

  obtain ⟨isoA, isoB, isoC⟩ := AlgebraicGeometry.Scheme.Modules.pullback_iso_trans_eq_of_cocycle X' X'' X''' a₁ a₂ b₁₂ b₁₃ b₂₃
    h₁ h₂ h₃ L' ψ hψ

  have hA : ∀ x : R', σ₁₃ (ϑ₁ x) = σ₁₂ (ϑ₁ x) := AlgebraicGeometry.GradedOAlgebra.ringHom_apply_eq_of_apply_eq_pullback (b₁₃ ≫ a₁) L' ((Scheme.Modules.pullback b₁₂).obj ((Scheme.Modules.pullback a₁).obj L'))
      (((Scheme.Modules.pullbackComp b₁₃ a₁).app L').symm ≪≫ (Scheme.Modules.pullback b₁₃).mapIso (Iso.refl ((Scheme.Modules.pullback a₁).obj L')) ≪≫ (((Scheme.Modules.pullbackComp b₁₃ a₁).app L') ≪≫ ((Scheme.Modules.pullbackCongr h₁).app L').symm ≪≫ ((Scheme.Modules.pullbackComp b₁₂ a₁).app L').symm)) (((Scheme.Modules.pullbackCongr h₁).app L').symm ≪≫ (((Scheme.Modules.pullbackComp b₁₂ a₁).app L').symm ≪≫ (Scheme.Modules.pullback b₁₂).mapIso (Iso.refl ((Scheme.Modules.pullback a₁).obj L')) ≪≫ (Iso.refl ((Scheme.Modules.pullback b₁₂).obj ((Scheme.Modules.pullback a₁).obj L'))))) isoA.symm R' 𝓡' R''' 𝓡''' ι' ι''' hι''' (σ₁₃.toRingHom.comp ϑ₁.toRingHom) (fun n x hx => hσ₁₃deg n _ (hϑ₁deg n x hx))
      (σ₁₂.toRingHom.comp ϑ₁.toRingHom) (fun n x hx => hσ₁₂deg n _ (hϑ₁deg n x hx)) c13_1 c12_1'
  have hB : ∀ x : R', σ₂₃ (ϑ₁ x) = σ₁₂ (ϑ₂ x) := AlgebraicGeometry.GradedOAlgebra.ringHom_apply_eq_of_apply_eq_pullback (b₂₃ ≫ a₁) L' ((Scheme.Modules.pullback b₁₂).obj ((Scheme.Modules.pullback a₁).obj L'))
      (((Scheme.Modules.pullbackComp b₂₃ a₁).app L').symm ≪≫ (Scheme.Modules.pullback b₂₃).mapIso (Iso.refl ((Scheme.Modules.pullback a₁).obj L')) ≪≫ (((Scheme.Modules.pullbackComp b₂₃ a₁).app L') ≪≫ ((Scheme.Modules.pullbackCongr h₂).app L').symm ≪≫ ((Scheme.Modules.pullbackComp b₁₂ a₂).app L').symm ≪≫ (Scheme.Modules.pullback b₁₂).mapIso ψ.symm)) (((Scheme.Modules.pullbackCongr h₂).app L').symm ≪≫ (((Scheme.Modules.pullbackComp b₁₂ a₂).app L').symm ≪≫ (Scheme.Modules.pullback b₁₂).mapIso ψ.symm ≪≫ (Iso.refl ((Scheme.Modules.pullback b₁₂).obj ((Scheme.Modules.pullback a₁).obj L'))))) isoB.symm R' 𝓡' R''' 𝓡''' ι' ι''' hι''' (σ₂₃.toRingHom.comp ϑ₁.toRingHom) (fun n x hx => hσ₂₃deg n _ (hϑ₁deg n x hx))
      (σ₁₂.toRingHom.comp ϑ₂.toRingHom) (fun n x hx => hσ₁₂deg n _ (hϑ₂deg n x hx)) c23_1 c12_2'
  have hC : ∀ x : R', σ₂₃ (ϑ₂ x) = σ₁₃ (ϑ₂ x) := AlgebraicGeometry.GradedOAlgebra.ringHom_apply_eq_of_apply_eq_pullback (b₂₃ ≫ a₂) L' ((Scheme.Modules.pullback b₁₂).obj ((Scheme.Modules.pullback a₁).obj L'))
      (((Scheme.Modules.pullbackComp b₂₃ a₂).app L').symm ≪≫ (Scheme.Modules.pullback b₂₃).mapIso ψ.symm ≪≫ (((Scheme.Modules.pullbackComp b₂₃ a₁).app L') ≪≫ ((Scheme.Modules.pullbackCongr h₂).app L').symm ≪≫ ((Scheme.Modules.pullbackComp b₁₂ a₂).app L').symm ≪≫ (Scheme.Modules.pullback b₁₂).mapIso ψ.symm)) (((Scheme.Modules.pullbackCongr h₃).app L').symm ≪≫ (((Scheme.Modules.pullbackComp b₁₃ a₂).app L').symm ≪≫ (Scheme.Modules.pullback b₁₃).mapIso ψ.symm ≪≫ (((Scheme.Modules.pullbackComp b₁₃ a₁).app L') ≪≫ ((Scheme.Modules.pullbackCongr h₁).app L').symm ≪≫ ((Scheme.Modules.pullbackComp b₁₂ a₁).app L').symm))) isoC.symm R' 𝓡' R''' 𝓡''' ι' ι''' hι''' (σ₂₃.toRingHom.comp ϑ₂.toRingHom) (fun n x hx => hσ₂₃deg n _ (hϑ₂deg n x hx))
      (σ₁₃.toRingHom.comp ϑ₂.toRingHom) (fun n x hx => hσ₁₃deg n _ (hϑ₂deg n x hx)) c23_2 c13_2'

  have hq : IsPullback (b₁₂ ≫ a₁) f''' f'
      (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] (S' ⊗[S] S')).toRingHom)) := by
    have hp := hb₁₂.paste_horiz ha₁
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp] at hp
    convert hp using 3 <;> try rfl
  obtain ⟨ρ, hρdeg, hρ, -, -, hρbij⟩ :=
    AlgebraicGeometry.GradedOAlgebra.IsSectionRing.exists_algHom_bijective_lift_tensorProduct_of_isPullback S' (S' ⊗[S] S') f' f'''
      (b₁₂ ≫ a₁) hq L' hL' ((Scheme.Modules.pullback b₁₂).obj ((Scheme.Modules.pullback a₁).obj L')) (((Scheme.Modules.pullbackComp b₁₂ a₁).app L').symm ≪≫ (Scheme.Modules.pullback b₁₂).mapIso (Iso.refl ((Scheme.Modules.pullback a₁).obj L')) ≪≫ (Iso.refl ((Scheme.Modules.pullback b₁₂).obj ((Scheme.Modules.pullback a₁).obj L')))) R' 𝓡' ι' hR' R''' 𝓡''' ι''' hR'''
  have hρeq : ∀ x : R', ρ x = σ₁₂ (ϑ₁ x) :=
    AlgebraicGeometry.GradedOAlgebra.ringHom_apply_eq_of_apply_eq_pullback (b₁₂ ≫ a₁) L' ((Scheme.Modules.pullback b₁₂).obj ((Scheme.Modules.pullback a₁).obj L'))
      (((Scheme.Modules.pullbackComp b₁₂ a₁).app L').symm ≪≫ (Scheme.Modules.pullback b₁₂).mapIso (Iso.refl ((Scheme.Modules.pullback a₁).obj L')) ≪≫ (Iso.refl ((Scheme.Modules.pullback b₁₂).obj ((Scheme.Modules.pullback a₁).obj L')))) (((Scheme.Modules.pullbackComp b₁₂ a₁).app L').symm ≪≫ (Scheme.Modules.pullback b₁₂).mapIso (Iso.refl ((Scheme.Modules.pullback a₁).obj L')) ≪≫ (Iso.refl ((Scheme.Modules.pullback b₁₂).obj ((Scheme.Modules.pullback a₁).obj L')))) rfl R' 𝓡' R''' 𝓡''' ι' ι''' hι''' ρ.toRingHom hρdeg
      (σ₁₂.toRingHom.comp ϑ₁.toRingHom) (fun n x hx => hσ₁₂deg n _ (hϑ₁deg n x hx)) hρ c12_1
  have hρ' : ρ = σ₁₂.comp ϑ₁ := AlgHom.ext hρeq
  subst hρ'

  exact Algebra.TensorProduct.cocycle_trans_symm_of_comparison_identities S' R' R'' R''' ϑ₁ ϑ₂ β₁ hβ₁ β₂ hβ₂ σ₁₂ σ₁₃ σ₂₃
    hσ₁₂lin hσ₁₃lin hσ₂₃lin hA hB hC hρbij
end S_AlgebraicGeometry_GradedOAlgebra_IsSectionRing_cocycle_trans_symm_of_cocycle
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free PresheafOfModules.ExteriorPower.instModulePresheafAb
attribute [-simp] AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.Scheme.Hom.kaehlerPresheaf_obj PresheafOfModules.exteriorPower_map_ιMulti PresheafOfModules.ExteriorPower.appₗ_apply AlgebraicGeometry.Scheme.Modules.exteriorPower_obj AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_ofRelEffDivisor AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_I AlgebraicGeometry.mapOnProdOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.mk.sizeOf_spec AlgebraicGeometry.RelEffCartierDiv.mk.injEq AlgebraicGeometry.mapOnProdOver_snd AlgebraicGeometry.mapOnProdOver_fst AlgebraicGeometry.mapOnProdOver_snd_assoc AlgebraicGeometry.mapOnProdOver_id AlgebraicCurve.RelEffDivisor.mk.sizeOf_spec AlgebraicCurve.mapOnProd_fst AlgebraicCurve.mapOnProd_fst_assoc AlgebraicCurve.mapOnProd_snd AlgebraicCurve.UnivDivisorPack.mk.injEq
attribute [-simp] AlgebraicCurve.RelEffDivisor.mk.injEq AlgebraicCurve.UnivDivisorPack.mk.sizeOf_spec AlgebraicCurve.mapOnProd_snd_assoc AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection AlgebraicGeometry.Scheme.Modules.pullbackSection_def AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct

theorem AlgebraicGeometry.GradedOAlgebra.IsSectionRing.cocycle_trans_symm_of_cocycle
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
        = ((Scheme.Modules.pullbackComp b₁₃ a₁).app L').symm ≪≫ (Scheme.Modules.pullback b₁₃).mapIso ψ ≪≫ ((Scheme.Modules.pullbackComp b₁₃ a₂).app L'))
    (R' : Type u) [CommRing R'] [Algebra S' R'] [Algebra S R'] [IsScalarTower S S' R']
    (𝓡' : ℕ → Submodule S' R') [GradedAlgebra 𝓡']
    (ι' : ∀ n : ℕ, 𝓡' n → Γ(L'.tensorPow n, ⊤)) (hR' : AlgebraicGeometry.GradedOAlgebra.IsSectionRing f' L' R' 𝓡' ι')
    (R'' : Type u) [CommRing R''] [Algebra (S' ⊗[S] S') R''] [Algebra S R''] [IsScalarTower S (S' ⊗[S] S') R'']
    (𝓡'' : ℕ → Submodule (S' ⊗[S] S') R'') [GradedAlgebra 𝓡'']
    (ι'' : ∀ n : ℕ, 𝓡'' n → Γ(((Scheme.Modules.pullback a₁).obj L').tensorPow n, ⊤))
    (hR'' : AlgebraicGeometry.GradedOAlgebra.IsSectionRing f'' ((Scheme.Modules.pullback a₁).obj L') R'' 𝓡'' ι'')
    (ϑ₁ ϑ₂ : R' →ₐ[S] R'')
    (hϑ₁deg : ∀ n, ∀ x ∈ 𝓡' n, ϑ₁ x ∈ 𝓡'' n) (hϑ₂deg : ∀ n, ∀ x ∈ 𝓡' n, ϑ₂ x ∈ 𝓡'' n)
    (hϑ₁ : ∀ (n : ℕ) (x : 𝓡' n), ι'' n ⟨ϑ₁ x, hϑ₁deg n x x.2⟩ =
        ((Scheme.Modules.pullbackTensorPowIso a₁ L' n ≪≫
            Scheme.Modules.tensorPowMapIso (Iso.refl ((Scheme.Modules.pullback a₁).obj L')) n).hom.app ⊤)
          ((((Scheme.Modules.pullbackPushforwardAdjunction a₁).unit.app (L'.tensorPow n)).app ⊤) (ι' n x)))
    (hϑ₂ : ∀ (n : ℕ) (x : 𝓡' n), ι'' n ⟨ϑ₂ x, hϑ₂deg n x x.2⟩ =
        ((Scheme.Modules.pullbackTensorPowIso a₂ L' n ≪≫ Scheme.Modules.tensorPowMapIso ψ.symm n).hom.app ⊤)
          ((((Scheme.Modules.pullbackPushforwardAdjunction a₂).unit.app (L'.tensorPow n)).app ⊤) (ι' n x)))
    (hϑ₁lin : ∀ (s : S') (x : R'), ϑ₁ (s • x) = algebraMap (S' ⊗[S] S') R'' (s ⊗ₜ 1) * ϑ₁ x)
    (hϑ₂lin : ∀ (s : S') (x : R'), ϑ₂ (s • x) = algebraMap (S' ⊗[S] S') R'' (1 ⊗ₜ s) * ϑ₂ x)
    (β₁ : R' ⊗[S] S' ≃ₐ[S] R'')
    (hβ₁ : ∀ (r : R') (t : S'), β₁ (r ⊗ₜ t) = ϑ₁ r * algebraMap (S' ⊗[S] S') R'' (1 ⊗ₜ t))
    (β₂ : S' ⊗[S] R' ≃ₐ[S] R'')
    (hβ₂ : ∀ (s : S') (r : R'), β₂ (s ⊗ₜ r) = algebraMap (S' ⊗[S] S') R'' (s ⊗ₜ 1) * ϑ₂ r) :
    let φ : R' ⊗[S] S' ≃ₐ[S] S' ⊗[S] R' := β₁.trans β₂.symm
    (Algebra.TensorProduct.map (AlgHom.id S S') φ.toAlgHom).comp
        ((Algebra.TensorProduct.assoc S S S S' R' S').toAlgHom.comp
          (Algebra.TensorProduct.map φ.toAlgHom (AlgHom.id S S'))) =
      (Algebra.TensorProduct.map (AlgHom.id S S') (Algebra.TensorProduct.comm S R' S').toAlgHom).comp
        ((Algebra.TensorProduct.assoc S S S S' R' S').toAlgHom.comp
          ((Algebra.TensorProduct.map φ.toAlgHom (AlgHom.id S S')).comp
            ((Algebra.TensorProduct.assoc S S S R' S' S').symm.toAlgHom.comp
              ((Algebra.TensorProduct.map (AlgHom.id S R') (Algebra.TensorProduct.comm S S' S').toAlgHom).comp
                (Algebra.TensorProduct.assoc S S S R' S' S').toAlgHom)))) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_GradedOAlgebra_IsSectionRing_cocycle_trans_symm_of_cocycle.solution
end
