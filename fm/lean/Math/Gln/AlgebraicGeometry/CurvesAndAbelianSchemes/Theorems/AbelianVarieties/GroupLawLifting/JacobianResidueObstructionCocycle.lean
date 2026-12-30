import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.TwoAffineOpenCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.RelativeGroupLaw
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.Deformations.SquareZeroDeformation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.Deformations.SquareZeroRelativeTangent
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.Deformations.SmallExtensionPairRing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.Deformations.TangentCoordinatesOfPair
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.Deformations.SmallExtensionTangentCoordinates
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.Deformations.TangentCoordinatesInChart
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.Algebra.PointDerivations
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SmallExtension.TangentCoordinatesExist
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SmallExtension.TangentCoordinatesPointDerivations
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativePicardZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.OrderedAffineCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.CoverComap
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.Hom
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SmallExtension.TangentCoordinatesComp
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SmallExtension.TangentCoordinatesAdd
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.TwoAffineOpenCover.SectionsFlat
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.NilpotentThickenings.PullbackSpecQuotient
section
namespace FermatProofs.S_AlgebraicGeometry_SmallExtension_exists_pointDerivations_isTangentCoordsOfPairAt_of_flat

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct IsLocalRing AlgebraicGeometry.SmallExtension AlgebraicGeometry.Scheme.TwoAffineOpenCover GoodReductionJacobian NeronModelInfra"

universe u

theorem solution
    {T' : Type u} [CommRing T'] [IsLocalRing T'] [IsArtinianRing T']
    (I : Ideal T') (hI : I ≤ maximalIdeal T') (hsmall : I * maximalIdeal T' = ⊥)
    (V : Type u) [AddCommGroup V] [Module (ResidueField T') V] [Module (ResidueField T')ᵐᵒᵖ V]
    [IsCentralScalar (ResidueField T') V] [Module.Finite (ResidueField T') V]
    [Module T' V] [IsScalarTower T' (ResidueField T') V]
    (ι : V →ₗ[T'] T') (hι : Function.Injective ι) (hιI : LinearMap.range ι = Submodule.restrictScalars T' I)
    (C : Type u) [CommRing C] [Algebra T' C] [Module.Flat T' C]
    {Y : Scheme.{u}} (qY : Y ⟶ Spec (CommRingCat.of T'))
    (u : Spec (CommRingCat.of C) ⟶ Y) (hu : u ≫ qY = Spec.map (CommRingCat.ofHom (algebraMap T' C)))
    (v : Spec (CommRingCat.of C) ⟶ Y) (hv : v ≫ qY = Spec.map (CommRingCat.ofHom (algebraMap T' C)))
    (huv : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap T' C)))) ≫ u
      = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap T' C)))) ≫ v)
    {Ak : Scheme.{u}} (xk : Ak ⟶ Spec (CommRingCat.of (ResidueField T'))) (Lk : RelativeGroupLaw (ResidueField T') xk)
    (ak : Ak ⟶ Y) (hak : IsPullback ak xk qY (Spec.map (CommRingCat.ofHom (residue T'))))
    (Ue : Ak.Opens) (hUe : IsAffineOpen Ue)
    (e₁ : Spec (CommRingCat.of (ResidueField T')) ⟶ (Ue : Scheme.{u})) (he₁ : e₁ ≫ Ue.ι = (Lk.one (𝟙 _)).1) :
    letI := algebraOfHom xk Ue
    ∃ δ : ↥(Algebra.PointDerivations (ResidueField T') Γ(Ak, Ue)
          ((Ue.topIso.inv ≫ e₁.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of (ResidueField T'))).hom).hom)
          (Module.Dual (ResidueField T') V →ₗ[ResidueField T'] (ResidueField T' ⊗[T'] C))),
      IsTangentCoordsOfPairAt I V ι C u v xk Lk ak Ue
        (fun a => (δ : Γ(Ak, Ue) →ₗ[ResidueField T'] (Module.Dual (ResidueField T') V →ₗ[ResidueField T'] (ResidueField T' ⊗[T'] C))) a) := by
  obtain ⟨c, hc⟩ := exists_isTangentCoordsOfPairAt I hI hsmall V ι hι hιI C qY u hu xk Lk ak hak Ue hUe e₁ he₁ v hv huv
  obtain ⟨w₀, hw₀, w₁, hpair, hw₁, hcw⟩ := hc
  have h1 : (w₁ ≫ Ue.ι) ≫ xk = RelTangentPoints.base V (thickeningSnd T' V C) := by
    rw [hw₁]
    exact (RelTangentPoints.translate xk Lk V (reductionBase T' C) (thickeningFst T' V C) (thickeningSnd T' V C)
      (thickening_isPullback V C) w₀ hw₀).2.1
  have h2 : SquareZero.zeroSection V (reductionBase T' C) (thickeningFst T' V C) (thickeningSnd T' V C) (thickening_isPullback V C)
      ≫ w₁ ≫ Ue.ι = reductionBase T' C ≫ (Lk.one (𝟙 _)).1 := by
    rw [hw₁]
    exact (RelTangentPoints.translate xk Lk V (reductionBase T' C) (thickeningFst T' V C) (thickeningSnd T' V C)
      (thickening_isPullback V C) w₀ hw₀).2.2
  obtain ⟨D, hD⟩ := (mem_pointDerivations_tangentCoords_and_injective_and_surjective V C xk (Lk.one (𝟙 _)).1
    (Lk.one (𝟙 _)).2 Ue hUe e₁ he₁).1 w₁ h1 h2
  refine ⟨D, w₀, hw₀, w₁, hpair, hw₁, ?_⟩
  rw [← hcw]
  exact funext fun a => (hD a).trans (congrFun hcw a).symm
end S_AlgebraicGeometry_SmallExtension_exists_pointDerivations_isTangentCoordsOfPairAt_of_flat
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct IsLocalRing open AlgebraicGeometry.SmallExtension hiding existsUnique_isTangentOfPair_of_flat mem_pointDerivations_tangentCoords_and_injective_and_surjective open Scheme.TwoAffineOpenCover GoodReductionJacobian NeronModelInfra

universe u

theorem AlgebraicGeometry.SmallExtension.exists_pointDerivations_isTangentCoordsOfPairAt_of_flat
    {T' : Type u} [CommRing T'] [IsLocalRing T'] [IsArtinianRing T']
    (I : Ideal T') (hI : I ≤ maximalIdeal T') (hsmall : I * maximalIdeal T' = ⊥)
    (V : Type u) [AddCommGroup V] [Module (ResidueField T') V] [Module (ResidueField T')ᵐᵒᵖ V]
    [IsCentralScalar (ResidueField T') V] [Module.Finite (ResidueField T') V]
    [Module T' V] [IsScalarTower T' (ResidueField T') V]
    (ι : V →ₗ[T'] T') (hι : Function.Injective ι) (hιI : LinearMap.range ι = Submodule.restrictScalars T' I)
    (C : Type u) [CommRing C] [Algebra T' C] [Module.Flat T' C]
    {Y : Scheme.{u}} (qY : Y ⟶ Spec (CommRingCat.of T'))
    (u : Spec (CommRingCat.of C) ⟶ Y) (hu : u ≫ qY = Spec.map (CommRingCat.ofHom (algebraMap T' C)))
    (v : Spec (CommRingCat.of C) ⟶ Y) (hv : v ≫ qY = Spec.map (CommRingCat.ofHom (algebraMap T' C)))
    (huv : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap T' C)))) ≫ u
      = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap T' C)))) ≫ v)
    {Ak : Scheme.{u}} (xk : Ak ⟶ Spec (CommRingCat.of (ResidueField T'))) (Lk : RelativeGroupLaw (ResidueField T') xk)
    (ak : Ak ⟶ Y) (hak : IsPullback ak xk qY (Spec.map (CommRingCat.ofHom (residue T'))))
    (Ue : Ak.Opens) (hUe : IsAffineOpen Ue)
    (e₁ : Spec (CommRingCat.of (ResidueField T')) ⟶ (Ue : Scheme.{u})) (he₁ : e₁ ≫ Ue.ι = (Lk.one (𝟙 _)).1) :
    letI := algebraOfHom xk Ue
    ∃ δ : ↥(Algebra.PointDerivations (ResidueField T') Γ(Ak, Ue)
          ((Ue.topIso.inv ≫ e₁.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of (ResidueField T'))).hom).hom)
          (Module.Dual (ResidueField T') V →ₗ[ResidueField T'] (ResidueField T' ⊗[T'] C))),
      IsTangentCoordsOfPairAt I V ι C u v xk Lk ak Ue
        (fun a => (δ : Γ(Ak, Ue) →ₗ[ResidueField T'] (Module.Dual (ResidueField T') V →ₗ[ResidueField T'] (ResidueField T' ⊗[T'] C))) a) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_SmallExtension_exists_pointDerivations_isTangentCoordsOfPairAt_of_flat.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_d_comap_slice_eq_of_isTangentCoordsOfPairAt_slice_anyResidueField

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian IsLocalRing TensorProduct AlgebraicGeometry.SmallExtension AlgebraicGeometry.Scheme.TwoAffineOpenCover"

universe u

noncomputable section

namespace SliceTangentCoordinates

p2m_open "AlgebraicGeometry.Scheme.TwoAffineOpenCover TensorProduct"

theorem appLE_congr_hom {X Y : Scheme.{u}} {f g : X ⟶ Y} (hfg : f = g) (U : Y.Opens) (V : X.Opens)
    (h : V ≤ f ⁻¹ᵁ U) (h' : V ≤ g ⁻¹ᵁ U) : f.appLE U V h = g.appLE U V h' := by
  subst hfg; rfl

section Phi

variable {T' : Type u} [CommRing T'] [IsLocalRing T']
  {A Ak : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of T'))
  (fk : Ak ⟶ Spec (CommRingCat.of (ResidueField T'))) (ak : Ak ⟶ A)
  (hak : ak ≫ f = fk ≫ Spec.map (CommRingCat.ofHom (residue T')))

@[reducible] def algT (U' : Ak.Opens) : Algebra T' Γ(Ak, U') :=
  algebraOfHom (fk ≫ Spec.map (CommRingCat.ofHom (residue T'))) U'

theorem ΓSpecIso_inv_residue (r : T') :
    ((Spec.map (CommRingCat.ofHom (residue T'))).appTop).hom ((Scheme.ΓSpecIso (CommRingCat.of T')).inv.hom r) =
      (Scheme.ΓSpecIso (CommRingCat.of (ResidueField T'))).inv.hom (residue T' r) := by
  have h2 := congrArg (fun φ => φ.hom r) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (residue T')))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h2
  exact h2.symm

theorem algebraMap_sectionsAlgebra₂ (U' : Ak.Opens) (r : T') :
    letI := algebraOfHom fk U'
    (algT fk U').algebraMap r = algebraMap (ResidueField T') Γ(Ak, U') (residue T' r) := by
  letI := algebraOfHom fk U'
  change ((fk ≫ Spec.map (CommRingCat.ofHom (residue T'))).appLE ⊤ U' le_top).hom
      ((Scheme.ΓSpecIso (CommRingCat.of T')).inv.hom r) =
    (fk.appLE ⊤ U' le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of (ResidueField T'))).inv.hom (residue T' r))
  rw [Scheme.Hom.comp_appLE, ← ΓSpecIso_inv_residue]
  rfl

def phiK (U' : Ak.Opens) :
    letI := algT fk U'
    ResidueField T' →ₐ[T'] Γ(Ak, U') :=
  letI := algT fk U'
  letI iK := algebraOfHom fk U'
  { toRingHom := iK.algebraMap
    commutes' := fun r => by
      change algebraMap (ResidueField T') Γ(Ak, U') (residue T' r) = (algT fk U').algebraMap r
      rw [algebraMap_sectionsAlgebra₂] }

def phiA (W : A.Opens) (U' : Ak.Opens) (h : U' ≤ ak ⁻¹ᵁ W) :
    letI := algebraOfHom f W
    letI := algT fk U'
    Γ(A, W) →ₐ[T'] Γ(Ak, U') :=
  letI := algebraOfHom f W
  letI := algT fk U'
  { toRingHom := (ak.appLE W U' h).hom
    commutes' := fun r => by
      change (ak.appLE W U' h).hom ((f.appLE ⊤ W le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of T')).inv.hom r)) =
        ((fk ≫ Spec.map (CommRingCat.ofHom (residue T'))).appLE ⊤ U' le_top).hom
          ((Scheme.ΓSpecIso (CommRingCat.of T')).inv.hom r)
      change (f.appLE ⊤ W le_top ≫ ak.appLE W U' h).hom _ = _
      rw [Scheme.Hom.appLE_comp_appLE, appLE_congr_hom hak ⊤ U' _ le_top] }

def Phi (W : A.Opens) (U' : Ak.Opens) (h : U' ≤ ak ⁻¹ᵁ W) :
    letI := algebraOfHom f W
    letI := algT fk U'
    ResidueField T' ⊗[T'] Γ(A, W) →ₐ[T'] Γ(Ak, U') :=
  letI := algebraOfHom f W
  letI := algT fk U'
  Algebra.TensorProduct.lift (phiK fk U') (phiA f fk ak hak W U' h) (fun _ _ => Commute.all _ _)

theorem Phi_tmul (W : A.Opens) (U' : Ak.Opens) (h : U' ≤ ak ⁻¹ᵁ W) (a : ResidueField T') (x : Γ(A, W)) :
    letI := algebraOfHom f W
    letI := algebraOfHom fk U'
    Phi f fk ak hak W U' h (a ⊗ₜ[T'] x) = algebraMap (ResidueField T') Γ(Ak, U') a * (ak.appLE W U' h).hom x := by
  letI := algebraOfHom f W
  letI := algT fk U'
  show Algebra.TensorProduct.lift (phiK fk U') (phiA f fk ak hak W U' h) _ (a ⊗ₜ[T'] x) = _
  rw [Algebra.TensorProduct.lift_tmul]
  rfl

theorem res_Phi (W W₂ : A.Opens) (hW : W₂ ≤ W) (U' U₂ : Ak.Opens) (hU : U₂ ≤ U') (h : U' ≤ ak ⁻¹ᵁ W)
    (h₂ : U₂ ≤ ak ⁻¹ᵁ W₂) (y : letI := algebraOfHom f W; ResidueField T' ⊗[T'] Γ(A, W)) :
    letI := algebraOfHom f W
    letI := algebraOfHom f W₂
    (Ak.presheaf.map (homOfLE hU).op).hom (Phi f fk ak hak W U' h y) =
      Phi f fk ak hak W₂ U₂ h₂
        ((Algebra.TensorProduct.map (AlgHom.id (ResidueField T') (ResidueField T'))
          (restrictAlgHom f hW)).toLinearMap y) := by
  letI := algebraOfHom f W
  letI := algebraOfHom f W₂
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a x =>
    rw [AlgHom.toLinearMap_apply, Algebra.TensorProduct.map_tmul, Phi_tmul, Phi_tmul, map_mul]
    congr 1
    · letI := algebraOfHom fk U'; letI := algebraOfHom fk U₂
      change (fk.appLE ⊤ U' le_top ≫ Ak.presheaf.map (homOfLE hU).op).hom _ = (fk.appLE ⊤ U₂ le_top).hom _
      rw [Scheme.Hom.appLE_map]; rfl
    · change (ak.appLE W U' h ≫ Ak.presheaf.map (homOfLE hU).op).hom x =
        (A.presheaf.map (homOfLE hW).op ≫ ak.appLE W₂ U₂ h₂).hom x
      rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
  | add y z hy hz => simp only [map_add, hy, hz]

end Phi

end SliceTangentCoordinates

end

noncomputable section

namespace SliceTangentCoordinates

p2m_open "AlgebraicGeometry.Scheme.TwoAffineOpenCover TensorProduct"

section Sigma

variable {T' : Type u} [CommRing T'] [IsLocalRing T']
  {A Ak P Pk : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of T'))
  (fk : Ak ⟶ Spec (CommRingCat.of (ResidueField T'))) (ak : Ak ⟶ A)
  (hak : ak ≫ f = fk ≫ Spec.map (CommRingCat.ofHom (residue T')))
  (qP : P ⟶ Spec (CommRingCat.of T')) (bk : Pk ⟶ P) (yk : Pk ⟶ Spec (CommRingCat.of (ResidueField T')))
  (s : A ⟶ P) (iS : Ak ⟶ Pk)

theorem sigma_push (hiP : iS ≫ bk = ak ≫ s) (hiSy : iS ≫ yk = fk) (W : P.Opens) (Wk : Pk.Opens) (hWk : Wk ≤ bk ⁻¹ᵁ W) (U' : Ak.Opens) (hU' : U' ≤ iS ⁻¹ᵁ Wk)
    (h : U' ≤ ak ⁻¹ᵁ (s ⁻¹ᵁ W))
    (σ : letI := algebraOfHom qP W; ResidueField T' ⊗[T'] Γ(P, W) ≃+* Γ(Pk, Wk))
    (hσ₁ : ∀ x : Γ(P, W), letI := algebraOfHom qP W;
      σ ((1 : ResidueField T') ⊗ₜ[T'] x) = (Pk.presheaf.map (homOfLE hWk).op).hom ((bk.app W).hom x))
    (hσ₂ : ∀ a : ResidueField T', letI := algebraOfHom qP W; letI := algebraOfHom yk Wk;
      σ (a ⊗ₜ[T'] (1 : Γ(P, W))) = algebraMap (ResidueField T') Γ(Pk, Wk) a)
    (hS : letI := algebraOfHom qP W; letI := algebraOfHom f (s ⁻¹ᵁ W); Γ(P, W) →ₐ[T'] Γ(A, s ⁻¹ᵁ W))
    (hhS : ∀ x, hS x = (s.appLE W (s ⁻¹ᵁ W) le_rfl).hom x)
    (z : letI := algebraOfHom qP W; ResidueField T' ⊗[T'] Γ(P, W)) :
    letI := algebraOfHom qP W
    letI := algebraOfHom f (s ⁻¹ᵁ W)
    (Ak.presheaf.map (homOfLE hU').op).hom ((iS.app Wk).hom (σ z)) =
      Phi f fk ak hak (s ⁻¹ᵁ W) U' h
        ((Algebra.TensorProduct.map (AlgHom.id (ResidueField T') (ResidueField T')) hS).toLinearMap z) := by
  letI := algebraOfHom qP W
  letI := algebraOfHom f (s ⁻¹ᵁ W)
  letI := algebraOfHom yk Wk
  letI := algebraOfHom fk U'
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul a x =>
    rw [AlgHom.toLinearMap_apply, Algebra.TensorProduct.map_tmul, Phi_tmul, AlgHom.id_apply, hhS]
    have hax : a ⊗ₜ[T'] x = (a ⊗ₜ[T'] (1 : Γ(P, W))) * ((1 : ResidueField T') ⊗ₜ[T'] x) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [hax, map_mul, hσ₁, hσ₂, map_mul, map_mul]
    congr 1
    ·
      change (yk.appLE ⊤ Wk le_top ≫ iS.app Wk ≫ Ak.presheaf.map (homOfLE hU').op).hom
          ((Scheme.ΓSpecIso (CommRingCat.of (ResidueField T'))).inv.hom a) =
        (fk.appLE ⊤ U' le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of (ResidueField T'))).inv.hom a)
      congr 2
      rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map, Scheme.Hom.appLE_comp_appLE,
        appLE_congr_hom hiSy ⊤ U' _ le_top]
    ·
      change (bk.app W ≫ Pk.presheaf.map (homOfLE hWk).op ≫ iS.app Wk ≫ Ak.presheaf.map (homOfLE hU').op).hom x =
        (s.appLE W (s ⁻¹ᵁ W) le_rfl ≫ ak.appLE (s ⁻¹ᵁ W) U' h).hom x
      congr 2
      rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map_assoc, Scheme.Hom.app_eq_appLE,
        Scheme.Hom.appLE_map, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE,
        appLE_congr_hom hiP W U' _ _]

end Sigma

end SliceTangentCoordinates

end

noncomputable section

namespace SliceTangentCoordinates

p2m_open "AlgebraicGeometry.Scheme.TwoAffineOpenCover TensorProduct AlgebraicGeometry.SmallExtension"

theorem fromSpec_comp_eq {R : Type u} [CommRing R] {X : Scheme.{u}} (q : X ⟶ Spec (CommRingCat.of R))
    {U : X.Opens} (hU : IsAffineOpen U) :
    letI := algebraOfHom q U
    hU.fromSpec ≫ q = Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, U))) := by
  letI := algebraOfHom q U
  have h1 : CommRingCat.ofHom (algebraMap R Γ(X, U)) = (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ q.appLE ⊤ U le_top := rfl
  rw [h1, Spec.map_comp, ← Scheme.isoSpec_Spec_inv, ← IsAffineOpen.fromSpec_top,
    IsAffineOpen.SpecMap_appLE_fromSpec q (isAffineOpen_top (Spec (CommRingCat.of R))) hU le_top]

section Coords

variable {T' : Type u} [CommRing T'] [IsLocalRing T']
  {A P : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of T')) (qP : P ⟶ Spec (CommRingCat.of T'))
  (s : A ⟶ P) (hsq : s ≫ qP = f)

def sliceAlgHom (W : P.Opens) :
    letI := algebraOfHom qP W
    letI := algebraOfHom f (s ⁻¹ᵁ W)
    Γ(P, W) →ₐ[T'] Γ(A, s ⁻¹ᵁ W) :=
  letI := algebraOfHom qP W
  letI := algebraOfHom f (s ⁻¹ᵁ W)
  { toRingHom := (s.appLE W (s ⁻¹ᵁ W) le_rfl).hom
    commutes' := fun r => by
      change (qP.appLE ⊤ W le_top ≫ s.appLE W (s ⁻¹ᵁ W) le_rfl).hom ((Scheme.ΓSpecIso (CommRingCat.of T')).inv.hom r) =
        (f.appLE ⊤ (s ⁻¹ᵁ W) le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of T')).inv.hom r)
      rw [Scheme.Hom.appLE_comp_appLE, appLE_congr_hom hsq ⊤ (s ⁻¹ᵁ W) _ le_top] }

theorem ofHom_sliceAlgHom (W : P.Opens) :
    letI := algebraOfHom qP W
    letI := algebraOfHom f (s ⁻¹ᵁ W)
    CommRingCat.ofHom (sliceAlgHom f qP s hsq W).toRingHom = s.appLE W (s ⁻¹ᵁ W) le_rfl := rfl

end Coords

section CoordsEq

variable {T' : Type u} [CommRing T'] [IsLocalRing T'] [IsArtinianRing T']
  (I : Ideal T') (hI : I ≤ maximalIdeal T') (hsmall : I * maximalIdeal T' = ⊥)
  (V : Type u) [AddCommGroup V] [Module (ResidueField T') V] [Module (ResidueField T')ᵐᵒᵖ V]
  [IsCentralScalar (ResidueField T') V] [Module.Finite (ResidueField T') V]
  [Module T' V] [IsScalarTower T' (ResidueField T') V]
  (ι : V →ₗ[T'] T') (hι : Function.Injective ι) (hιI : LinearMap.range ι = Submodule.restrictScalars T' I)
  {A Ak P : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of T')) [Flat f] (qP : P ⟶ Spec (CommRingCat.of T'))
  (fk : Ak ⟶ Spec (CommRingCat.of (ResidueField T'))) (Lk : RelativeGroupLaw (ResidueField T') fk)
  (ak : Ak ⟶ A) (hak : IsPullback ak fk f (Spec.map (CommRingCat.ofHom (residue T'))))
  (Ue : Ak.Opens) (hUe : IsAffineOpen Ue)
  (e₁ : Spec (CommRingCat.of (ResidueField T')) ⟶ (Ue : Scheme.{u})) (he₁ : e₁ ≫ Ue.ι = (Lk.one (𝟙 _)).1)
  (s : A ⟶ P) (hsq : s ≫ qP = f)

include hI hsmall hι hιI hak hUe he₁

theorem slice_coords_eq_sub (W₀ W₁ Wt : P.Opens) (hW₀ : Wt ≤ W₀) (hW₁ : Wt ≤ W₁)
    (hWt : IsAffineOpen Wt) (hD₀ : IsAffineOpen (s ⁻¹ᵁ W₀)) (hD₁ : IsAffineOpen (s ⁻¹ᵁ W₁))
    (hDt : IsAffineOpen (s ⁻¹ᵁ Wt))
    (m₀ : (W₀ : Scheme.{u}) ⟶ A) (m₁ : (W₁ : Scheme.{u}) ⟶ A)
    (hm₀ : m₀ ≫ f = W₀.ι ≫ qP) (hm₁ : m₁ ≫ f = W₁.ι ≫ qP)
    (cs : letI := algebraOfHom qP Wt
      Γ(Ak, Ue) → (Module.Dual (ResidueField T') V →ₗ[ResidueField T'] (ResidueField T' ⊗[T'] Γ(P, Wt))))
    (hcs : letI := algebraOfHom qP Wt
      IsTangentCoordsOfPairAt I V ι Γ(P, Wt) (hWt.isoSpec.inv ≫ P.homOfLE hW₀ ≫ m₀)
        (hWt.isoSpec.inv ≫ P.homOfLE hW₁ ≫ m₁) fk Lk ak Ue cs)
    (b₀ : letI := algebraOfHom f (s ⁻¹ᵁ W₀)
      Γ(Ak, Ue) → (Module.Dual (ResidueField T') V →ₗ[ResidueField T'] (ResidueField T' ⊗[T'] Γ(A, s ⁻¹ᵁ W₀))))
    (b₁ : letI := algebraOfHom f (s ⁻¹ᵁ W₁)
      Γ(Ak, Ue) → (Module.Dual (ResidueField T') V →ₗ[ResidueField T'] (ResidueField T' ⊗[T'] Γ(A, s ⁻¹ᵁ W₁))))
    (hbmod₀ : letI := algebraOfHom f (s ⁻¹ᵁ W₀)
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap T' Γ(A, s ⁻¹ᵁ W₀))))) ≫ hD₀.fromSpec =
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap T' Γ(A, s ⁻¹ᵁ W₀))))) ≫
          (hD₀.isoSpec.inv ≫ (s ∣_ W₀) ≫ m₀))
    (hbmod₁ : letI := algebraOfHom f (s ⁻¹ᵁ W₁)
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap T' Γ(A, s ⁻¹ᵁ W₁))))) ≫ hD₁.fromSpec =
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap T' Γ(A, s ⁻¹ᵁ W₁))))) ≫
          (hD₁.isoSpec.inv ≫ (s ∣_ W₁) ≫ m₁))
    (hb₀ : letI := algebraOfHom f (s ⁻¹ᵁ W₀)
      IsTangentCoordsOfPairAt I V ι Γ(A, s ⁻¹ᵁ W₀) hD₀.fromSpec (hD₀.isoSpec.inv ≫ (s ∣_ W₀) ≫ m₀) fk Lk ak Ue b₀)
    (hb₁ : letI := algebraOfHom f (s ⁻¹ᵁ W₁)
      IsTangentCoordsOfPairAt I V ι Γ(A, s ⁻¹ᵁ W₁) hD₁.fromSpec (hD₁.isoSpec.inv ≫ (s ∣_ W₁) ≫ m₁) fk Lk ak Ue b₁)
    (a : Γ(Ak, Ue)) :
    letI := algebraOfHom qP Wt
    letI := algebraOfHom f (s ⁻¹ᵁ W₀)
    letI := algebraOfHom f (s ⁻¹ᵁ W₁)
    letI := algebraOfHom f (s ⁻¹ᵁ Wt)
    (Algebra.TensorProduct.map (AlgHom.id (ResidueField T') (ResidueField T')) (sliceAlgHom f qP s hsq Wt)).toLinearMap ∘ₗ cs a =
      (Algebra.TensorProduct.map (AlgHom.id (ResidueField T') (ResidueField T'))
          (restrictAlgHom f (show s ⁻¹ᵁ Wt ≤ s ⁻¹ᵁ W₁ from fun x hx => hW₁ hx))).toLinearMap ∘ₗ b₁ a -
      (Algebra.TensorProduct.map (AlgHom.id (ResidueField T') (ResidueField T'))
          (restrictAlgHom f (show s ⁻¹ᵁ Wt ≤ s ⁻¹ᵁ W₀ from fun x hx => hW₀ hx))).toLinearMap ∘ₗ b₀ a := by
  letI := algebraOfHom qP Wt
  letI i₀ := algebraOfHom f (s ⁻¹ᵁ W₀)
  letI i₁ := algebraOfHom f (s ⁻¹ᵁ W₁)
  letI it := algebraOfHom f (s ⁻¹ᵁ Wt)
  haveI : Module.Flat T' Γ(A, s ⁻¹ᵁ Wt) := flat_sections_of_flat f (s ⁻¹ᵁ Wt) hDt
  have le₀ : s ⁻¹ᵁ Wt ≤ s ⁻¹ᵁ W₀ := fun x hx => hW₀ hx
  have le₁ : s ⁻¹ᵁ Wt ≤ s ⁻¹ᵁ W₁ := fun x hx => hW₁ hx

  have R₀ := isTangentCoordsOfPairAt_comp_of_flat I hI hsmall V ι hι hιI Γ(A, s ⁻¹ᵁ W₀) Γ(A, s ⁻¹ᵁ Wt)
    (restrictAlgHom f le₀) _ _ fk Lk ak Ue b₀ hb₀
  have R₁ := isTangentCoordsOfPairAt_comp_of_flat I hI hsmall V ι hι hιI Γ(A, s ⁻¹ᵁ W₁) Γ(A, s ⁻¹ᵁ Wt)
    (restrictAlgHom f le₁) _ _ fk Lk ak Ue b₁ hb₁
  have Rt := isTangentCoordsOfPairAt_comp_of_flat I hI hsmall V ι hι hιI Γ(P, Wt) Γ(A, s ⁻¹ᵁ Wt)
    (sliceAlgHom f qP s hsq Wt) _ _ fk Lk ak Ue cs hcs

  have hρ₀ : CommRingCat.ofHom (restrictAlgHom f le₀).toRingHom = A.presheaf.map (homOfLE le₀).op := rfl
  have hρ₁ : CommRingCat.ofHom (restrictAlgHom f le₁).toRingHom = A.presheaf.map (homOfLE le₁).op := rfl
  have M1₀ : Spec.map (CommRingCat.ofHom (restrictAlgHom f le₀).toRingHom) ≫ hD₀.fromSpec = hDt.fromSpec := by
    rw [hρ₀]; exact IsAffineOpen.map_fromSpec hD₀ hDt (homOfLE le₀).op
  have M1₁ : Spec.map (CommRingCat.ofHom (restrictAlgHom f le₁).toRingHom) ≫ hD₁.fromSpec = hDt.fromSpec := by
    rw [hρ₁]; exact IsAffineOpen.map_fromSpec hD₁ hDt (homOfLE le₁).op
  have M2₀ : Spec.map (CommRingCat.ofHom (restrictAlgHom f le₀).toRingHom) ≫ hD₀.isoSpec.inv ≫ (s ∣_ W₀) =
      hDt.isoSpec.inv ≫ (s ∣_ Wt) ≫ P.homOfLE hW₀ := by
    rw [← cancel_mono W₀.ι]
    simp only [Category.assoc, morphismRestrict_ι, Scheme.homOfLE_ι]
    rw [IsAffineOpen.isoSpec_inv_ι_assoc, IsAffineOpen.isoSpec_inv_ι_assoc, ← Category.assoc, M1₀]
  have M2₁ : Spec.map (CommRingCat.ofHom (restrictAlgHom f le₁).toRingHom) ≫ hD₁.isoSpec.inv ≫ (s ∣_ W₁) =
      hDt.isoSpec.inv ≫ (s ∣_ Wt) ≫ P.homOfLE hW₁ := by
    rw [← cancel_mono W₁.ι]
    simp only [Category.assoc, morphismRestrict_ι, Scheme.homOfLE_ι]
    rw [IsAffineOpen.isoSpec_inv_ι_assoc, IsAffineOpen.isoSpec_inv_ι_assoc, ← Category.assoc, M1₁]
  have M3 : Spec.map (CommRingCat.ofHom (sliceAlgHom f qP s hsq Wt).toRingHom) ≫ hWt.isoSpec.inv =
      hDt.isoSpec.inv ≫ (s ∣_ Wt) := by
    rw [← cancel_mono Wt.ι, ofHom_sliceAlgHom]
    simp only [Category.assoc, morphismRestrict_ι]
    rw [IsAffineOpen.isoSpec_inv_ι, IsAffineOpen.isoSpec_inv_ι_assoc,
      IsAffineOpen.SpecMap_appLE_fromSpec s hWt hDt le_rfl]

  have M2₀' := congrArg (· ≫ m₀) M2₀
  have M2₁' := congrArg (· ≫ m₁) M2₁
  have M3₀ := congrArg (· ≫ (P.homOfLE hW₀ ≫ m₀)) M3
  have M3₁ := congrArg (· ≫ (P.homOfLE hW₁ ≫ m₁)) M3
  simp only [Category.assoc] at M2₀' M2₁' M3₀ M3₁
  rw [M1₀, M2₀'] at R₀
  rw [M1₁, M2₁'] at R₁
  rw [M3₀, M3₁] at Rt

  have hu : hDt.fromSpec ≫ f = Spec.map (CommRingCat.ofHom (algebraMap T' Γ(A, s ⁻¹ᵁ Wt))) :=
    fromSpec_comp_eq f hDt
  have hy : ∀ {W : P.Opens} (hW : Wt ≤ W) (mW : (W : Scheme.{u}) ⟶ A) (hmW : mW ≫ f = W.ι ≫ qP),
      (hDt.isoSpec.inv ≫ (s ∣_ Wt) ≫ P.homOfLE hW ≫ mW) ≫ f =
        Spec.map (CommRingCat.ofHom (algebraMap T' Γ(A, s ⁻¹ᵁ Wt))) := by
    intro W hW mW hmW
    rw [← hu, ← IsAffineOpen.isoSpec_inv_ι]
    simp only [Category.assoc]
    rw [hmW, Scheme.homOfLE_ι_assoc, morphismRestrict_ι_assoc, hsq]
  have hquot : ∀ {W : P.Opens} (leW : s ⁻¹ᵁ Wt ≤ s ⁻¹ᵁ W),
      letI := algebraOfHom f (s ⁻¹ᵁ W)
      ∃ ρbar : (Γ(A, s ⁻¹ᵁ W) ⧸ I.map (algebraMap T' Γ(A, s ⁻¹ᵁ W))) →+*
          (Γ(A, s ⁻¹ᵁ Wt) ⧸ I.map (algebraMap T' Γ(A, s ⁻¹ᵁ Wt))),
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap T' Γ(A, s ⁻¹ᵁ Wt))))) ≫ Spec.map (CommRingCat.ofHom (restrictAlgHom f leW).toRingHom) =
          Spec.map (CommRingCat.ofHom ρbar) ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap T' Γ(A, s ⁻¹ᵁ W))))) := by
    intro W leW
    letI iW := algebraOfHom f (s ⁻¹ᵁ W)
    have hle : I.map (algebraMap T' Γ(A, s ⁻¹ᵁ W)) ≤
        (I.map (algebraMap T' Γ(A, s ⁻¹ᵁ Wt))).comap (restrictAlgHom f leW).toRingHom := by
      rw [Ideal.map_le_iff_le_comap]
      intro r hr
      simp only [Ideal.mem_comap]
      have h1 : (restrictAlgHom f leW).toRingHom (algebraMap T' Γ(A, s ⁻¹ᵁ W) r) = algebraMap T' Γ(A, s ⁻¹ᵁ Wt) r :=
        (restrictAlgHom f leW).commutes r
      rw [h1]
      exact Ideal.mem_map_of_mem _ hr
    refine ⟨Ideal.quotientMap _ (restrictAlgHom f leW).toRingHom hle, ?_⟩
    have hq : (Ideal.Quotient.mk (I.map (algebraMap T' Γ(A, s ⁻¹ᵁ Wt)))).comp (restrictAlgHom f leW).toRingHom =
        (Ideal.quotientMap _ (restrictAlgHom f leW).toRingHom hle).comp (Ideal.Quotient.mk _) :=
      (Ideal.quotientMap_comp_mk hle).symm
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hq]
  have huv₀ : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap T' Γ(A, s ⁻¹ᵁ Wt))))) ≫ hDt.fromSpec =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap T' Γ(A, s ⁻¹ᵁ Wt))))) ≫ (hDt.isoSpec.inv ≫ (s ∣_ Wt) ≫ P.homOfLE hW₀ ≫ m₀) := by
    obtain ⟨ρbar, hρbar⟩ := hquot le₀
    calc Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap T' Γ(A, s ⁻¹ᵁ Wt))))) ≫ hDt.fromSpec
        = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap T' Γ(A, s ⁻¹ᵁ Wt))))) ≫ (Spec.map (CommRingCat.ofHom (restrictAlgHom f le₀).toRingHom) ≫ hD₀.fromSpec) := by rw [M1₀]
      _ = (Spec.map (CommRingCat.ofHom ρbar) ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap T' Γ(A, s ⁻¹ᵁ W₀)))))) ≫ hD₀.fromSpec := by rw [← Category.assoc, hρbar]
      _ = Spec.map (CommRingCat.ofHom ρbar) ≫ (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap T' Γ(A, s ⁻¹ᵁ W₀))))) ≫ hD₀.fromSpec) := by rw [Category.assoc]
      _ = Spec.map (CommRingCat.ofHom ρbar) ≫ (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap T' Γ(A, s ⁻¹ᵁ W₀))))) ≫ (hD₀.isoSpec.inv ≫ (s ∣_ W₀) ≫ m₀)) := by rw [hbmod₀]
      _ = (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap T' Γ(A, s ⁻¹ᵁ Wt))))) ≫ Spec.map (CommRingCat.ofHom (restrictAlgHom f le₀).toRingHom)) ≫ (hD₀.isoSpec.inv ≫ (s ∣_ W₀) ≫ m₀) := by
          rw [← Category.assoc (Spec.map (CommRingCat.ofHom ρbar)), ← hρbar]
      _ = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap T' Γ(A, s ⁻¹ᵁ Wt))))) ≫ (Spec.map (CommRingCat.ofHom (restrictAlgHom f le₀).toRingHom) ≫ hD₀.isoSpec.inv ≫ (s ∣_ W₀) ≫ m₀) := by rw [Category.assoc]
      _ = _ := by rw [M2₀']
  have huv₁ : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap T' Γ(A, s ⁻¹ᵁ Wt))))) ≫ hDt.fromSpec =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap T' Γ(A, s ⁻¹ᵁ Wt))))) ≫ (hDt.isoSpec.inv ≫ (s ∣_ Wt) ≫ P.homOfLE hW₁ ≫ m₁) := by
    obtain ⟨ρbar, hρbar⟩ := hquot le₁
    calc Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap T' Γ(A, s ⁻¹ᵁ Wt))))) ≫ hDt.fromSpec
        = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap T' Γ(A, s ⁻¹ᵁ Wt))))) ≫ (Spec.map (CommRingCat.ofHom (restrictAlgHom f le₁).toRingHom) ≫ hD₁.fromSpec) := by rw [M1₁]
      _ = (Spec.map (CommRingCat.ofHom ρbar) ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap T' Γ(A, s ⁻¹ᵁ W₁)))))) ≫ hD₁.fromSpec := by rw [← Category.assoc, hρbar]
      _ = Spec.map (CommRingCat.ofHom ρbar) ≫ (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap T' Γ(A, s ⁻¹ᵁ W₁))))) ≫ hD₁.fromSpec) := by rw [Category.assoc]
      _ = Spec.map (CommRingCat.ofHom ρbar) ≫ (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap T' Γ(A, s ⁻¹ᵁ W₁))))) ≫ (hD₁.isoSpec.inv ≫ (s ∣_ W₁) ≫ m₁)) := by rw [hbmod₁]
      _ = (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap T' Γ(A, s ⁻¹ᵁ Wt))))) ≫ Spec.map (CommRingCat.ofHom (restrictAlgHom f le₁).toRingHom)) ≫ (hD₁.isoSpec.inv ≫ (s ∣_ W₁) ≫ m₁) := by
          rw [← Category.assoc (Spec.map (CommRingCat.ofHom ρbar)), ← hρbar]
      _ = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap T' Γ(A, s ⁻¹ᵁ Wt))))) ≫ (Spec.map (CommRingCat.ofHom (restrictAlgHom f le₁).toRingHom) ≫ hD₁.isoSpec.inv ≫ (s ∣_ W₁) ≫ m₁) := by rw [Category.assoc]
      _ = _ := by rw [M2₁']
  have hadd := isTangentCoordsOfPairAt_add I hI hsmall V ι hι hιI Γ(A, s ⁻¹ᵁ Wt) f
    hDt.fromSpec (hDt.isoSpec.inv ≫ (s ∣_ Wt) ≫ P.homOfLE hW₀ ≫ m₀) (hDt.isoSpec.inv ≫ (s ∣_ Wt) ≫ P.homOfLE hW₁ ≫ m₁)
    hu (hy hW₀ m₀ hm₀) (hy hW₁ m₁ hm₁) huv₀ (huv₀.symm.trans huv₁) fk Lk ak hak Ue hUe e₁ he₁ _ _ _ R₀ Rt R₁
  have := congrFun hadd a
  simp only [Pi.add_apply] at this
  rw [this]
  exact (add_sub_cancel_left ((Algebra.TensorProduct.map (AlgHom.id (ResidueField T') (ResidueField T')) (restrictAlgHom f le₀)).toLinearMap ∘ₗ b₀ a) _).symm

end CoordsEq

end SliceTangentCoordinates

end

noncomputable section

namespace SliceTangentCoordinates

p2m_open "AlgebraicGeometry.Scheme.TwoAffineOpenCover TensorProduct AlgebraicGeometry.SmallExtension"

section Core

variable {T' : Type u} [CommRing T'] [IsLocalRing T'] [IsArtinianRing T']
  (I : Ideal T') (hI : I ≤ maximalIdeal T') (hsmall : I * maximalIdeal T' = ⊥)
  (V : Type u) [AddCommGroup V] [Module (ResidueField T') V] [Module (ResidueField T')ᵐᵒᵖ V]
  [IsCentralScalar (ResidueField T') V] [Module.Finite (ResidueField T') V]
  [Module T' V] [IsScalarTower T' (ResidueField T') V]
  (ι : V →ₗ[T'] T') (hι : Function.Injective ι) (hιI : LinearMap.range ι = Submodule.restrictScalars T' I)
  {A Ak P Pk : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of T')) [Flat f] (qP : P ⟶ Spec (CommRingCat.of T'))
  (fk : Ak ⟶ Spec (CommRingCat.of (ResidueField T'))) (Lk : RelativeGroupLaw (ResidueField T') fk)
  (ak : Ak ⟶ A) (hak : IsPullback ak fk f (Spec.map (CommRingCat.ofHom (residue T'))))
  (Ue : Ak.Opens) (hUe : IsAffineOpen Ue)
  (e₁ : Spec (CommRingCat.of (ResidueField T')) ⟶ (Ue : Scheme.{u})) (he₁ : e₁ ≫ Ue.ι = (Lk.one (𝟙 _)).1)
  (𝒲 : P.OrderedAffineCover) (m : ∀ i : 𝒲.ι, (↑(𝒲.U i) : Scheme.{u}) ⟶ A)
  (hmf : ∀ i, m i ≫ f = (𝒲.U i).ι ≫ qP)
  (hWaff : ∀ t : 𝒲.Idx 1, IsAffineOpen (𝒲.inter t))
  (bk : Pk ⟶ P) [IsAffineHom bk] (yk : Pk ⟶ Spec (CommRingCat.of (ResidueField T')))
  (σ : ∀ t : 𝒲.Idx 1, letI := algebraOfHom qP (𝒲.inter t)
    (ResidueField T' ⊗[T'] Γ(P, 𝒲.inter t)) ≃+* Γ(Pk, (𝒲.comap bk).inter t))
  (hσ₁ : ∀ (t : 𝒲.Idx 1) (x : Γ(P, 𝒲.inter t)), letI := algebraOfHom qP (𝒲.inter t)
    σ t ((1 : ResidueField T') ⊗ₜ[T'] x) =
      (Pk.presheaf.map (homOfLE (𝒲.comap_inter_le bk t)).op).hom ((bk.app (𝒲.inter t)).hom x))
  (hσ₂ : ∀ (t : 𝒲.Idx 1) (a : ResidueField T'), letI := algebraOfHom qP (𝒲.inter t)
    letI := algebraOfHom yk ((𝒲.comap bk).inter t)
    σ t (a ⊗ₜ[T'] (1 : Γ(P, 𝒲.inter t))) = algebraMap (ResidueField T') Γ(Pk, (𝒲.comap bk).inter t) a)
  (s : A ⟶ P) (hsq : s ≫ qP = f) (hsaff : ∀ W : P.Opens, IsAffineOpen W → IsAffineOpen (s ⁻¹ᵁ W))
  (iS : Ak ⟶ Pk) [IsAffineHom iS] (hiP : iS ≫ bk = ak ≫ s) (hiSy : iS ≫ yk = fk)
  (c : Γ(Ak, Ue) → Module.Dual (ResidueField T') V → ∀ t : 𝒲.Idx 1, Γ(Pk, (𝒲.comap bk).inter t))
  (hc : ∀ t : 𝒲.Idx 1, letI := algebraOfHom qP (𝒲.inter t)
    ∃ cs : Γ(Ak, Ue) → (Module.Dual (ResidueField T') V →ₗ[ResidueField T'] (ResidueField T' ⊗[T'] Γ(P, 𝒲.inter t))),
      IsTangentCoordsOfPairAt I V ι Γ(P, 𝒲.inter t)
        ((hWaff t).isoSpec.inv ≫ P.homOfLE (𝒲.inter_le t 0) ≫ m (t.1 0))
        ((hWaff t).isoSpec.inv ≫ P.homOfLE (𝒲.inter_le t 1) ≫ m (t.1 1)) fk Lk ak Ue cs ∧
      ∀ (a : Γ(Ak, Ue)) (ξ : Module.Dual (ResidueField T') V), σ t (cs a ξ) = c a ξ t)
  (hb : ∀ (i : 𝒲.ι) (hU : IsAffineOpen (s ⁻¹ᵁ 𝒲.U i)), letI := algebraOfHom f (s ⁻¹ᵁ 𝒲.U i)
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap T' Γ(A, s ⁻¹ᵁ 𝒲.U i))))) ≫ hU.fromSpec =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap T' Γ(A, s ⁻¹ᵁ 𝒲.U i))))) ≫
        (hU.isoSpec.inv ≫ (s ∣_ 𝒲.U i) ≫ m i) ∧
    ∃ b : Γ(Ak, Ue) → (Module.Dual (ResidueField T') V →ₗ[ResidueField T'] (ResidueField T' ⊗[T'] Γ(A, s ⁻¹ᵁ 𝒲.U i))),
      IsTangentCoordsOfPairAt I V ι Γ(A, s ⁻¹ᵁ 𝒲.U i) hU.fromSpec (hU.isoSpec.inv ≫ (s ∣_ 𝒲.U i) ≫ m i) fk Lk ak Ue b)

include hI hsmall hι hιI hak hUe he₁ hmf hσ₁ hσ₂ hsq hsaff hiP hiSy hc hb

theorem slice_core (a : Γ(Ak, Ue)) (ξ : Module.Dual (ResidueField T') V) :
    ∃ b : (OModulePresheaf.unit fk).cochain ((𝒲.comap bk).comap iS) 0,
      (OModulePresheaf.unit fk).d ((𝒲.comap bk).comap iS) 0 b = fun t =>
        (Ak.presheaf.map (homOfLE ((𝒲.comap bk).comap_inter_le iS t)).op).hom
          ((iS.app ((𝒲.comap bk).inter t)).hom (c a ξ t)) := by
  classical
  have hU : ∀ i, IsAffineOpen (s ⁻¹ᵁ 𝒲.U i) := fun i => hsaff _ (𝒲.isAffineOpen i)
  let bf : ∀ i, letI := algebraOfHom f (s ⁻¹ᵁ 𝒲.U i)
      Γ(Ak, Ue) → (Module.Dual (ResidueField T') V →ₗ[ResidueField T'] (ResidueField T' ⊗[T'] Γ(A, s ⁻¹ᵁ 𝒲.U i))) :=
    fun i => (hb i (hU i)).2.choose
  have hbf : ∀ i, letI := algebraOfHom f (s ⁻¹ᵁ 𝒲.U i)
      IsTangentCoordsOfPairAt I V ι Γ(A, s ⁻¹ᵁ 𝒲.U i) (hU i).fromSpec ((hU i).isoSpec.inv ≫ (s ∣_ 𝒲.U i) ≫ m i)
        fk Lk ak Ue (bf i) := fun i => (hb i (hU i)).2.choose_spec
  have hmod := fun i => (hb i (hU i)).1
  have hakw : ak ≫ f = fk ≫ Spec.map (CommRingCat.ofHom (residue T')) := hak.w

  have hle : ∀ r : ((𝒲.comap bk).comap iS).Idx 0,
      ((𝒲.comap bk).comap iS).inter r ≤ ak ⁻¹ᵁ (s ⁻¹ᵁ 𝒲.U (r.1 0)) := fun r => by
    refine (((𝒲.comap bk).comap iS).inter_le r 0).trans ?_
    change iS ⁻¹ᵁ (bk ⁻¹ᵁ 𝒲.U (r.1 0)) ≤ ak ⁻¹ᵁ (s ⁻¹ᵁ 𝒲.U (r.1 0))
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, hiP]
  have hlet : ∀ t : 𝒲.Idx 1, ((𝒲.comap bk).comap iS).inter t ≤ ak ⁻¹ᵁ (s ⁻¹ᵁ 𝒲.inter t) := fun t => by
    have h1 : ((𝒲.comap bk).comap iS).inter t ≤ iS ⁻¹ᵁ (bk ⁻¹ᵁ 𝒲.inter t) :=
      (((𝒲.comap bk).comap_inter_le iS t)).trans (fun x hx => 𝒲.comap_inter_le bk t hx)
    rw [← Scheme.Hom.comp_preimage, hiP, Scheme.Hom.comp_preimage] at h1
    exact h1
  refine ⟨fun r => Phi f fk ak hakw (s ⁻¹ᵁ 𝒲.U (r.1 0)) (((𝒲.comap bk).comap iS).inter r) (hle r)
    (bf (r.1 0) a ξ), ?_⟩
  funext t
  letI i0 := algebraOfHom f (s ⁻¹ᵁ 𝒲.U (t.1 0))
  letI i1 := algebraOfHom f (s ⁻¹ᵁ 𝒲.U (t.1 1))
  letI it := algebraOfHom f (s ⁻¹ᵁ 𝒲.inter t)
  letI iq := algebraOfHom qP (𝒲.inter t)
  rw [OModulePresheaf.d_apply, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_zsmul]

  have le₀ : s ⁻¹ᵁ 𝒲.inter t ≤ s ⁻¹ᵁ 𝒲.U (t.1 0) := fun x hx => 𝒲.inter_le t 0 hx
  have le₁ : s ⁻¹ᵁ 𝒲.inter t ≤ s ⁻¹ᵁ 𝒲.U (t.1 1) := fun x hx => 𝒲.inter_le t 1 hx
  have e0 : (OModulePresheaf.unit fk).res (((𝒲.comap bk).comap iS).inter_le_inter_face t 0)
      (Phi f fk ak hakw (s ⁻¹ᵁ 𝒲.U ((((𝒲.comap bk).comap iS).face t 0).1 0))
        (((𝒲.comap bk).comap iS).inter (((𝒲.comap bk).comap iS).face t 0)) (hle _)
        (bf ((((𝒲.comap bk).comap iS).face t 0).1 0) a ξ)) =
      Phi f fk ak hakw (s ⁻¹ᵁ 𝒲.inter t) (((𝒲.comap bk).comap iS).inter t) (hlet t)
        ((Algebra.TensorProduct.map (AlgHom.id (ResidueField T') (ResidueField T'))
          (restrictAlgHom f le₁)).toLinearMap (bf (t.1 1) a ξ)) :=
    res_Phi f fk ak hakw _ _ le₁ _ _ _ _ _ _
  have e1 : (OModulePresheaf.unit fk).res (((𝒲.comap bk).comap iS).inter_le_inter_face t 1)
      (Phi f fk ak hakw (s ⁻¹ᵁ 𝒲.U ((((𝒲.comap bk).comap iS).face t 1).1 0))
        (((𝒲.comap bk).comap iS).inter (((𝒲.comap bk).comap iS).face t 1)) (hle _)
        (bf ((((𝒲.comap bk).comap iS).face t 1).1 0) a ξ)) =
      Phi f fk ak hakw (s ⁻¹ᵁ 𝒲.inter t) (((𝒲.comap bk).comap iS).inter t) (hlet t)
        ((Algebra.TensorProduct.map (AlgHom.id (ResidueField T') (ResidueField T'))
          (restrictAlgHom f le₀)).toLinearMap (bf (t.1 0) a ξ)) :=
    res_Phi f fk ak hakw _ _ le₀ _ _ _ _ _ _
  rw [e0, e1]

  obtain ⟨cs, hcs, hcsσ⟩ := hc t
  have hcoord := slice_coords_eq_sub I hI hsmall V ι hι hιI f qP fk Lk ak hak Ue hUe e₁ he₁ s hsq
    (𝒲.U (t.1 0)) (𝒲.U (t.1 1)) (𝒲.inter t) (𝒲.inter_le t 0) (𝒲.inter_le t 1)
    (hWaff t) (hU (t.1 0)) (hU (t.1 1)) (hsaff _ (hWaff t)) (m (t.1 0)) (m (t.1 1)) (hmf _) (hmf _)
    cs hcs (bf (t.1 0)) (bf (t.1 1)) (hmod (t.1 0)) (hmod (t.1 1)) (hbf (t.1 0)) (hbf (t.1 1)) a
  have hcoordξ := LinearMap.congr_fun hcoord ξ
  simp only [LinearMap.comp_apply, LinearMap.sub_apply] at hcoordξ
  rw [← sub_eq_add_neg]
  have key : Phi f fk ak hakw (s ⁻¹ᵁ 𝒲.inter t) (((𝒲.comap bk).comap iS).inter t) (hlet t)
        ((Algebra.TensorProduct.map (AlgHom.id (ResidueField T') (ResidueField T'))
          (restrictAlgHom f le₁)).toLinearMap (bf (t.1 1) a ξ)) -
      Phi f fk ak hakw (s ⁻¹ᵁ 𝒲.inter t) (((𝒲.comap bk).comap iS).inter t) (hlet t)
        ((Algebra.TensorProduct.map (AlgHom.id (ResidueField T') (ResidueField T'))
          (restrictAlgHom f le₀)).toLinearMap (bf (t.1 0) a ξ)) =
      Phi f fk ak hakw (s ⁻¹ᵁ 𝒲.inter t) (((𝒲.comap bk).comap iS).inter t) (hlet t)
        ((Algebra.TensorProduct.map (AlgHom.id (ResidueField T') (ResidueField T'))
          (sliceAlgHom f qP s hsq (𝒲.inter t))).toLinearMap (cs a ξ)) := by
    rw [hcoordξ, map_sub]
  refine key.trans ?_
  rw [← hcsσ]
  exact (sigma_push f fk ak hakw qP bk yk s iS hiP hiSy (𝒲.inter t) ((𝒲.comap bk).inter t)
    (𝒲.comap_inter_le bk t) (((𝒲.comap bk).comap iS).inter t) ((𝒲.comap bk).comap_inter_le iS t) (hlet t)
    (σ t) (hσ₁ t) (hσ₂ t) (sliceAlgHom f qP s hsq (𝒲.inter t)) (fun x => rfl) (cs a ξ)).symm

end Core

end SliceTangentCoordinates

end

theorem solution
    (T' T : Type u) [CommRing T'] [IsLocalRing T'] [IsArtinianRing T']
    [CommRing T] (π : T' →+* T) (hπ : Function.Surjective π) (hker : IsNilpotent (RingHom.ker π))
    (hsmall : RingHom.ker π * maximalIdeal T' = ⊥)
    {A₀ : Scheme.{u}} (f₀ : A₀ ⟶ Spec (CommRingCat.of T)) (L₀ : RelativeGroupLaw T f₀) (hc₀ : L₀.IsCommutative)
    (h₀ : AbelianSchemePropertyBundle T f₀)
    {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of T')) (hs : Smooth f) (hp : IsProper f)
    (g : A₀ ⟶ A) (hg : IsPullback g f₀ f (Spec.map (CommRingCat.ofHom π)))
    (e : SchemeHomOver (𝟙 (Spec (CommRingCat.of T'))) f)
    (he : Spec.map (CommRingCat.ofHom π) ≫ e.1 = (L₀.one (𝟙 (Spec (CommRingCat.of T)))).1 ≫ g)

    (hI : RingHom.ker π ≤ maximalIdeal T')
    (ρ : T →+* ResidueField T') (hρ : ρ.comp π = residue T')
    (V : Type u) [AddCommGroup V] [Module (ResidueField T') V] [Module.Finite (ResidueField T') V]
    [Module T' V] [IsScalarTower T' (ResidueField T') V]
    [Module (ResidueField T')ᵐᵒᵖ V] [IsCentralScalar (ResidueField T') V]
    (ι : V →ₗ[T'] T') (hι : Function.Injective ι)
    (hιI : LinearMap.range ι = Submodule.restrictScalars T' (RingHom.ker π))

    [IsSeparated (pullback.fst f f ≫ f)]
    (𝒲 : (pullback f f).OrderedAffineCover)
    (m : ∀ i : 𝒲.ι, (↑(𝒲.U i) : Scheme.{u}) ⟶ A)
    (hmf : ∀ i, m i ≫ f = (𝒲.U i).ι ≫ pullback.fst f f ≫ f)
    (hmμ : ∀ i, morphismRestrict (pullback.lift (pullback.fst f₀ f₀ ≫ g) (pullback.snd f₀ f₀ ≫ g)
              (by rw [Category.assoc, Category.assoc, hg.w, ← Category.assoc, ← Category.assoc, pullback.condition])) (𝒲.U i) ≫ m i
        = ((pullback.lift (pullback.fst f₀ f₀ ≫ g) (pullback.snd f₀ f₀ ≫ g)
              (by rw [Category.assoc, Category.assoc, hg.w, ← Category.assoc, ← Category.assoc, pullback.condition])) ⁻¹ᵁ (𝒲.U i)).ι ≫
          (L₀.mul (pullback.fst f₀ f₀ ≫ f₀) ⟨pullback.fst f₀ f₀, rfl⟩ ⟨pullback.snd f₀ f₀, pullback.condition.symm⟩).1 ≫ g)

    {Ak : Scheme.{u}} (fk : Ak ⟶ Spec (CommRingCat.of (ResidueField T'))) (Lk : RelativeGroupLaw (ResidueField T') fk)
    (i₀ : Ak ⟶ A₀) (hi₀ : IsPullback i₀ fk f₀ (Spec.map (CommRingCat.ofHom ρ)))
    (Ue : Ak.Opens) (hUe : IsAffineOpen Ue)
    (e₁ : Spec (CommRingCat.of (ResidueField T')) ⟶ (Ue : Scheme.{u})) (he₁ : e₁ ≫ Ue.ι = (Lk.one (𝟙 _)).1)

    {Pk : Scheme.{u}} (bk : Pk ⟶ pullback f f) [IsAffineHom bk] (yk : Pk ⟶ Spec (CommRingCat.of (ResidueField T')))
    (hbk : IsPullback bk yk (pullback.fst f f ≫ f) (Spec.map (CommRingCat.ofHom (residue T'))))
    (σ : ∀ {n : ℕ} (s : 𝒲.Idx n),
      letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter s)
      ((ResidueField T') ⊗[T'] Γ(pullback f f, 𝒲.inter s)) ≃+* Γ(Pk, (𝒲.comap bk).inter s))
    (hσ₁ : ∀ {n : ℕ} (s : 𝒲.Idx n) (x : Γ(pullback f f, 𝒲.inter s)),
      letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter s)
      σ s ((1 : ResidueField T') ⊗ₜ[T'] x) =
        (Pk.presheaf.map (homOfLE (𝒲.comap_inter_le bk s)).op).hom ((bk.app (𝒲.inter s)).hom x))
    (hσ₂ : ∀ {n : ℕ} (s : 𝒲.Idx n) (a : ResidueField T'),
      letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter s)
      letI := algebraOfHom yk ((𝒲.comap bk).inter s)
      σ s (a ⊗ₜ[T'] (1 : Γ(pullback f f, 𝒲.inter s))) = algebraMap (ResidueField T') Γ(Pk, (𝒲.comap bk).inter s) a)

    (p₁ p₂ : Pk ⟶ Ak)
    (hp₁ : p₁ ≫ i₀ ≫ g = bk ≫ pullback.fst f f) (hp₁k : p₁ ≫ fk = yk)
    (hp₂ : p₂ ≫ i₀ ≫ g = bk ≫ pullback.snd f f) (hp₂k : p₂ ≫ fk = yk)
    (hPk : IsPullback p₁ p₂ fk fk)
    (ek : Spec (CommRingCat.of (ResidueField T')) ⟶ Ak)
    (hek : ek ≫ i₀ ≫ g = Spec.map (CommRingCat.ofHom (residue T')) ≫ e.1) (hekk : ek ≫ fk = 𝟙 _)
    (iX : Ak ⟶ Pk) [IsClosedImmersion iX] (hiX₁ : iX ≫ p₁ = 𝟙 Ak) (hiX₂ : iX ≫ p₂ = fk ≫ ek)
    (hiXP : iX ≫ bk = (i₀ ≫ g) ≫ pullback.lift (𝟙 A) (f ≫ e.1) (by rw [Category.id_comp, Category.assoc, e.2, Category.comp_id]))
    (iY : Ak ⟶ Pk) [IsClosedImmersion iY] (hiY₁ : iY ≫ p₁ = fk ≫ ek) (hiY₂ : iY ≫ p₂ = 𝟙 Ak)
    (hiYP : iY ≫ bk = (i₀ ≫ g) ≫ pullback.lift (f ≫ e.1) (𝟙 A) (by rw [Category.id_comp, Category.assoc, e.2, Category.comp_id]))
    (c : letI := algebraOfHom fk Ue
      ↥(Algebra.PointDerivations (ResidueField T') Γ(Ak, Ue)
          ((Ue.topIso.inv ≫ e₁.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of (ResidueField T'))).hom).hom)
          (Module.Dual (ResidueField T') V →ₗ[ResidueField T'] (OModulePresheaf.unit (p₁ ≫ fk)).cochain (𝒲.comap bk) 1)))
    (hc : letI := algebraOfHom fk Ue
      (∀ s : 𝒲.Idx 1,
        letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter s)
        ∃ cs : Γ(Ak, Ue) → (Module.Dual (ResidueField T') V →ₗ[ResidueField T'] ((ResidueField T') ⊗[T'] Γ(pullback f f, 𝒲.inter s))),
          IsTangentCoordsOfPairAt (RingHom.ker π) V ι Γ(pullback f f, 𝒲.inter s)
            ((Scheme.OrderedAffineCover.isAffineOpen_inter (pullback.fst f f ≫ f) 𝒲 s).isoSpec.inv ≫
              (pullback f f).homOfLE (𝒲.inter_le s 0) ≫ m (s.1 0))
            ((Scheme.OrderedAffineCover.isAffineOpen_inter (pullback.fst f f ≫ f) 𝒲 s).isoSpec.inv ≫
              (pullback f f).homOfLE (𝒲.inter_le s 1) ≫ m (s.1 1))
            fk Lk (i₀ ≫ g) Ue cs ∧
          ∀ (a : Γ(Ak, Ue)) (ξ : Module.Dual (ResidueField T') V), σ s (cs a ξ) = c.1 a ξ s))

    (sX : A ⟶ pullback f f) (hsX : sX = pullback.lift (𝟙 A) (f ≫ e.1) (by rw [Category.id_comp, Category.assoc, e.2, Category.comp_id]))
    (sY : A ⟶ pullback f f) (hsY : sY = pullback.lift (f ≫ e.1) (𝟙 A) (by rw [Category.id_comp, Category.assoc, e.2, Category.comp_id]))

    (hbX : ∀ (i : 𝒲.ι) (hU : IsAffineOpen (sX ⁻¹ᵁ 𝒲.U i)),
      letI := algebraOfHom f (sX ⁻¹ᵁ 𝒲.U i)
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk ((RingHom.ker π).map (algebraMap T' Γ(A, sX ⁻¹ᵁ 𝒲.U i))))) ≫ hU.fromSpec
        = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk ((RingHom.ker π).map (algebraMap T' Γ(A, sX ⁻¹ᵁ 𝒲.U i))))) ≫
            (hU.isoSpec.inv ≫ (sX ∣_ 𝒲.U i) ≫ m i) ∧
      ∃ b : Γ(Ak, Ue) → (Module.Dual (ResidueField T') V →ₗ[ResidueField T'] ((ResidueField T') ⊗[T'] Γ(A, sX ⁻¹ᵁ 𝒲.U i))),
        IsTangentCoordsOfPairAt (RingHom.ker π) V ι Γ(A, sX ⁻¹ᵁ 𝒲.U i)
          hU.fromSpec (hU.isoSpec.inv ≫ (sX ∣_ 𝒲.U i) ≫ m i) fk Lk (i₀ ≫ g) Ue b)
    (hbY : ∀ (i : 𝒲.ι) (hU : IsAffineOpen (sY ⁻¹ᵁ 𝒲.U i)),
      letI := algebraOfHom f (sY ⁻¹ᵁ 𝒲.U i)
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk ((RingHom.ker π).map (algebraMap T' Γ(A, sY ⁻¹ᵁ 𝒲.U i))))) ≫ hU.fromSpec
        = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk ((RingHom.ker π).map (algebraMap T' Γ(A, sY ⁻¹ᵁ 𝒲.U i))))) ≫
            (hU.isoSpec.inv ≫ (sY ∣_ 𝒲.U i) ≫ m i) ∧
      ∃ b : Γ(Ak, Ue) → (Module.Dual (ResidueField T') V →ₗ[ResidueField T'] ((ResidueField T') ⊗[T'] Γ(A, sY ⁻¹ᵁ 𝒲.U i))),
        IsTangentCoordsOfPairAt (RingHom.ker π) V ι Γ(A, sY ⁻¹ᵁ 𝒲.U i)
          hU.fromSpec (hU.isoSpec.inv ≫ (sY ∣_ 𝒲.U i) ≫ m i) fk Lk (i₀ ≫ g) Ue b) :
    (∀ (a : Γ(Ak, Ue)) (ξ : Module.Dual (ResidueField T') V),
        ∃ b : (OModulePresheaf.unit fk).cochain ((𝒲.comap bk).comap iX) 0,
          (OModulePresheaf.unit fk).d ((𝒲.comap bk).comap iX) 0 b = fun t =>
            (Ak.presheaf.map (homOfLE ((𝒲.comap bk).comap_inter_le iX t)).op).hom
              ((iX.app ((𝒲.comap bk).inter t)).hom (c.1 a ξ t))) ∧
    (∀ (a : Γ(Ak, Ue)) (ξ : Module.Dual (ResidueField T') V),
        ∃ b : (OModulePresheaf.unit fk).cochain ((𝒲.comap bk).comap iY) 0,
          (OModulePresheaf.unit fk).d ((𝒲.comap bk).comap iY) 0 b = fun t =>
            (Ak.presheaf.map (homOfLE ((𝒲.comap bk).comap_inter_le iY t)).op).hom
              ((iY.app ((𝒲.comap bk).inter t)).hom (c.1 a ξ t))) := by
  classical

  haveI : Smooth f := hs
  haveI : Flat f := inferInstance
  haveI : IsProper f := hp
  haveI : IsSeparated f := inferInstance
  haveI : IsSeparated (pullback.fst f f) := MorphismProperty.pullback_fst _ _ inferInstance
  haveI : IsSeparated (pullback.snd f f) := MorphismProperty.pullback_snd _ _ inferInstance
  have hak : IsPullback (i₀ ≫ g) fk f (Spec.map (CommRingCat.ofHom (residue T'))) := by
    have h := IsPullback.paste_horiz hi₀ hg
    rwa [← Spec.map_comp, show CommRingCat.ofHom π ≫ CommRingCat.ofHom ρ = CommRingCat.ofHom (residue T') from by
      rw [← CommRingCat.ofHom_comp, hρ]] at h
  have hsXfst : sX ≫ pullback.fst f f = 𝟙 A := by rw [hsX, pullback.lift_fst]
  have hsYsnd : sY ≫ pullback.snd f f = 𝟙 A := by rw [hsY, pullback.lift_snd]
  have hsqX : sX ≫ pullback.fst f f ≫ f = f := by rw [← Category.assoc, hsXfst, Category.id_comp]
  have hsqY : sY ≫ pullback.fst f f ≫ f = f := by
    rw [← Category.assoc, hsY, pullback.lift_fst, Category.assoc, e.2, Category.comp_id]
  have hiSyX : iX ≫ yk = fk := by rw [← hp₁k, ← Category.assoc, hiX₁, Category.id_comp]
  have hiSyY : iY ≫ yk = fk := by rw [← hp₂k, ← Category.assoc, hiY₂, Category.id_comp]
  have hiPX : iX ≫ bk = (i₀ ≫ g) ≫ sX := by rw [hiXP, hsX]
  have hiPY : iY ≫ bk = (i₀ ≫ g) ≫ sY := by rw [hiYP, hsY]
  haveI : IsClosedImmersion sX := by
    have : IsClosedImmersion (sX ≫ pullback.fst f f) := by rw [hsXfst]; infer_instance
    exact IsClosedImmersion.of_comp sX (pullback.fst f f)
  haveI : IsClosedImmersion sY := by
    have : IsClosedImmersion (sY ≫ pullback.snd f f) := by rw [hsYsnd]; infer_instance
    exact IsClosedImmersion.of_comp sY (pullback.snd f f)
  have hsaffX : ∀ W : (pullback f f).Opens, IsAffineOpen W → IsAffineOpen (sX ⁻¹ᵁ W) := fun W hW => hW.preimage sX
  have hsaffY : ∀ W : (pullback f f).Opens, IsAffineOpen W → IsAffineOpen (sY ⁻¹ᵁ W) := fun W hW => hW.preimage sY
  have hWaff : ∀ {n : ℕ} (t : 𝒲.Idx n), IsAffineOpen (𝒲.inter t) := fun t =>
    Scheme.OrderedAffineCover.isAffineOpen_inter (pullback.fst f f ≫ f) 𝒲 t
  haveI : IsAffineHom iX := inferInstance
  haveI : IsAffineHom iY := inferInstance
  refine ⟨fun a ξ => ?_, fun a ξ => ?_⟩
  · exact SliceTangentCoordinates.slice_core (RingHom.ker π) hI hsmall V ι hι hιI f (pullback.fst f f ≫ f) fk Lk (i₀ ≫ g) hak
      Ue hUe e₁ he₁ 𝒲 m hmf (fun t => hWaff t) bk yk (fun t => σ t) (fun t x => hσ₁ t x) (fun t a => hσ₂ t a)
      sX hsqX hsaffX iX hiPX hiSyX (fun a ξ t => c.1 a ξ t) hc hbX a ξ
  · exact SliceTangentCoordinates.slice_core (RingHom.ker π) hI hsmall V ι hι hιI f (pullback.fst f f ≫ f) fk Lk (i₀ ≫ g) hak
      Ue hUe e₁ he₁ 𝒲 m hmf (fun t => hWaff t) bk yk (fun t => σ t) (fun t x => hσ₁ t x) (fun t a => hσ₂ t a)
      sY hsqY hsaffY iY hiPY hiSyY (fun a ξ t => c.1 a ξ t) hc hbY a ξ
end S_GoodReductionJacobian_RelativeGroupLaw_exists_d_comap_slice_eq_of_isTangentCoordsOfPairAt_slice_anyResidueField
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian IsLocalRing TensorProduct
  AlgebraicGeometry.SmallExtension Scheme.TwoAffineOpenCover

universe u

theorem GoodReductionJacobian.RelativeGroupLaw.exists_d_comap_slice_eq_of_isTangentCoordsOfPairAt_slice_anyResidueField
    (T' T : Type u) [CommRing T'] [IsLocalRing T'] [IsArtinianRing T']
    [CommRing T] (π : T' →+* T) (hπ : Function.Surjective π) (hker : IsNilpotent (RingHom.ker π))
    (hsmall : RingHom.ker π * maximalIdeal T' = ⊥)
    {A₀ : Scheme.{u}} (f₀ : A₀ ⟶ Spec (CommRingCat.of T)) (L₀ : RelativeGroupLaw T f₀) (hc₀ : L₀.IsCommutative)
    (h₀ : AbelianSchemePropertyBundle T f₀)
    {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of T')) (hs : Smooth f) (hp : IsProper f)
    (g : A₀ ⟶ A) (hg : IsPullback g f₀ f (Spec.map (CommRingCat.ofHom π)))
    (e : SchemeHomOver (𝟙 (Spec (CommRingCat.of T'))) f)
    (he : Spec.map (CommRingCat.ofHom π) ≫ e.1 = (L₀.one (𝟙 (Spec (CommRingCat.of T)))).1 ≫ g)

    (hI : RingHom.ker π ≤ maximalIdeal T')
    (ρ : T →+* ResidueField T') (hρ : ρ.comp π = residue T')
    (V : Type u) [AddCommGroup V] [Module (ResidueField T') V] [Module.Finite (ResidueField T') V]
    [Module T' V] [IsScalarTower T' (ResidueField T') V]
    [Module (ResidueField T')ᵐᵒᵖ V] [IsCentralScalar (ResidueField T') V]
    (ι : V →ₗ[T'] T') (hι : Function.Injective ι)
    (hιI : LinearMap.range ι = Submodule.restrictScalars T' (RingHom.ker π))

    [IsSeparated (pullback.fst f f ≫ f)]
    (𝒲 : (pullback f f).OrderedAffineCover)
    (m : ∀ i : 𝒲.ι, (↑(𝒲.U i) : Scheme.{u}) ⟶ A)
    (hmf : ∀ i, m i ≫ f = (𝒲.U i).ι ≫ pullback.fst f f ≫ f)
    (hmμ : ∀ i, morphismRestrict (pullback.lift (pullback.fst f₀ f₀ ≫ g) (pullback.snd f₀ f₀ ≫ g)
              (by rw [Category.assoc, Category.assoc, hg.w, ← Category.assoc, ← Category.assoc, pullback.condition])) (𝒲.U i) ≫ m i
        = ((pullback.lift (pullback.fst f₀ f₀ ≫ g) (pullback.snd f₀ f₀ ≫ g)
              (by rw [Category.assoc, Category.assoc, hg.w, ← Category.assoc, ← Category.assoc, pullback.condition])) ⁻¹ᵁ (𝒲.U i)).ι ≫
          (L₀.mul (pullback.fst f₀ f₀ ≫ f₀) ⟨pullback.fst f₀ f₀, rfl⟩ ⟨pullback.snd f₀ f₀, pullback.condition.symm⟩).1 ≫ g)

    {Ak : Scheme.{u}} (fk : Ak ⟶ Spec (CommRingCat.of (ResidueField T'))) (Lk : RelativeGroupLaw (ResidueField T') fk)
    (i₀ : Ak ⟶ A₀) (hi₀ : IsPullback i₀ fk f₀ (Spec.map (CommRingCat.ofHom ρ)))
    (Ue : Ak.Opens) (hUe : IsAffineOpen Ue)
    (e₁ : Spec (CommRingCat.of (ResidueField T')) ⟶ (Ue : Scheme.{u})) (he₁ : e₁ ≫ Ue.ι = (Lk.one (𝟙 _)).1)

    {Pk : Scheme.{u}} (bk : Pk ⟶ pullback f f) [IsAffineHom bk] (yk : Pk ⟶ Spec (CommRingCat.of (ResidueField T')))
    (hbk : IsPullback bk yk (pullback.fst f f ≫ f) (Spec.map (CommRingCat.ofHom (residue T'))))
    (σ : ∀ {n : ℕ} (s : 𝒲.Idx n),
      letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter s)
      ((ResidueField T') ⊗[T'] Γ(pullback f f, 𝒲.inter s)) ≃+* Γ(Pk, (𝒲.comap bk).inter s))
    (hσ₁ : ∀ {n : ℕ} (s : 𝒲.Idx n) (x : Γ(pullback f f, 𝒲.inter s)),
      letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter s)
      σ s ((1 : ResidueField T') ⊗ₜ[T'] x) =
        (Pk.presheaf.map (homOfLE (𝒲.comap_inter_le bk s)).op).hom ((bk.app (𝒲.inter s)).hom x))
    (hσ₂ : ∀ {n : ℕ} (s : 𝒲.Idx n) (a : ResidueField T'),
      letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter s)
      letI := algebraOfHom yk ((𝒲.comap bk).inter s)
      σ s (a ⊗ₜ[T'] (1 : Γ(pullback f f, 𝒲.inter s))) = algebraMap (ResidueField T') Γ(Pk, (𝒲.comap bk).inter s) a)

    (p₁ p₂ : Pk ⟶ Ak)
    (hp₁ : p₁ ≫ i₀ ≫ g = bk ≫ pullback.fst f f) (hp₁k : p₁ ≫ fk = yk)
    (hp₂ : p₂ ≫ i₀ ≫ g = bk ≫ pullback.snd f f) (hp₂k : p₂ ≫ fk = yk)
    (hPk : IsPullback p₁ p₂ fk fk)
    (ek : Spec (CommRingCat.of (ResidueField T')) ⟶ Ak)
    (hek : ek ≫ i₀ ≫ g = Spec.map (CommRingCat.ofHom (residue T')) ≫ e.1) (hekk : ek ≫ fk = 𝟙 _)
    (iX : Ak ⟶ Pk) [IsClosedImmersion iX] (hiX₁ : iX ≫ p₁ = 𝟙 Ak) (hiX₂ : iX ≫ p₂ = fk ≫ ek)
    (hiXP : iX ≫ bk = (i₀ ≫ g) ≫ pullback.lift (𝟙 A) (f ≫ e.1) (by rw [Category.id_comp, Category.assoc, e.2, Category.comp_id]))
    (iY : Ak ⟶ Pk) [IsClosedImmersion iY] (hiY₁ : iY ≫ p₁ = fk ≫ ek) (hiY₂ : iY ≫ p₂ = 𝟙 Ak)
    (hiYP : iY ≫ bk = (i₀ ≫ g) ≫ pullback.lift (f ≫ e.1) (𝟙 A) (by rw [Category.id_comp, Category.assoc, e.2, Category.comp_id]))
    (c : letI := algebraOfHom fk Ue
      ↥(Algebra.PointDerivations (ResidueField T') Γ(Ak, Ue)
          ((Ue.topIso.inv ≫ e₁.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of (ResidueField T'))).hom).hom)
          (Module.Dual (ResidueField T') V →ₗ[ResidueField T'] (OModulePresheaf.unit (p₁ ≫ fk)).cochain (𝒲.comap bk) 1)))
    (hc : letI := algebraOfHom fk Ue
      (∀ s : 𝒲.Idx 1,
        letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter s)
        ∃ cs : Γ(Ak, Ue) → (Module.Dual (ResidueField T') V →ₗ[ResidueField T'] ((ResidueField T') ⊗[T'] Γ(pullback f f, 𝒲.inter s))),
          IsTangentCoordsOfPairAt (RingHom.ker π) V ι Γ(pullback f f, 𝒲.inter s)
            ((Scheme.OrderedAffineCover.isAffineOpen_inter (pullback.fst f f ≫ f) 𝒲 s).isoSpec.inv ≫
              (pullback f f).homOfLE (𝒲.inter_le s 0) ≫ m (s.1 0))
            ((Scheme.OrderedAffineCover.isAffineOpen_inter (pullback.fst f f ≫ f) 𝒲 s).isoSpec.inv ≫
              (pullback f f).homOfLE (𝒲.inter_le s 1) ≫ m (s.1 1))
            fk Lk (i₀ ≫ g) Ue cs ∧
          ∀ (a : Γ(Ak, Ue)) (ξ : Module.Dual (ResidueField T') V), σ s (cs a ξ) = c.1 a ξ s))

    (sX : A ⟶ pullback f f) (hsX : sX = pullback.lift (𝟙 A) (f ≫ e.1) (by rw [Category.id_comp, Category.assoc, e.2, Category.comp_id]))
    (sY : A ⟶ pullback f f) (hsY : sY = pullback.lift (f ≫ e.1) (𝟙 A) (by rw [Category.id_comp, Category.assoc, e.2, Category.comp_id]))

    (hbX : ∀ (i : 𝒲.ι) (hU : IsAffineOpen (sX ⁻¹ᵁ 𝒲.U i)),
      letI := algebraOfHom f (sX ⁻¹ᵁ 𝒲.U i)
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk ((RingHom.ker π).map (algebraMap T' Γ(A, sX ⁻¹ᵁ 𝒲.U i))))) ≫ hU.fromSpec
        = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk ((RingHom.ker π).map (algebraMap T' Γ(A, sX ⁻¹ᵁ 𝒲.U i))))) ≫
            (hU.isoSpec.inv ≫ (sX ∣_ 𝒲.U i) ≫ m i) ∧
      ∃ b : Γ(Ak, Ue) → (Module.Dual (ResidueField T') V →ₗ[ResidueField T'] ((ResidueField T') ⊗[T'] Γ(A, sX ⁻¹ᵁ 𝒲.U i))),
        IsTangentCoordsOfPairAt (RingHom.ker π) V ι Γ(A, sX ⁻¹ᵁ 𝒲.U i)
          hU.fromSpec (hU.isoSpec.inv ≫ (sX ∣_ 𝒲.U i) ≫ m i) fk Lk (i₀ ≫ g) Ue b)
    (hbY : ∀ (i : 𝒲.ι) (hU : IsAffineOpen (sY ⁻¹ᵁ 𝒲.U i)),
      letI := algebraOfHom f (sY ⁻¹ᵁ 𝒲.U i)
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk ((RingHom.ker π).map (algebraMap T' Γ(A, sY ⁻¹ᵁ 𝒲.U i))))) ≫ hU.fromSpec
        = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk ((RingHom.ker π).map (algebraMap T' Γ(A, sY ⁻¹ᵁ 𝒲.U i))))) ≫
            (hU.isoSpec.inv ≫ (sY ∣_ 𝒲.U i) ≫ m i) ∧
      ∃ b : Γ(Ak, Ue) → (Module.Dual (ResidueField T') V →ₗ[ResidueField T'] ((ResidueField T') ⊗[T'] Γ(A, sY ⁻¹ᵁ 𝒲.U i))),
        IsTangentCoordsOfPairAt (RingHom.ker π) V ι Γ(A, sY ⁻¹ᵁ 𝒲.U i)
          hU.fromSpec (hU.isoSpec.inv ≫ (sY ∣_ 𝒲.U i) ≫ m i) fk Lk (i₀ ≫ g) Ue b) :
    (∀ (a : Γ(Ak, Ue)) (ξ : Module.Dual (ResidueField T') V),
        ∃ b : (OModulePresheaf.unit fk).cochain ((𝒲.comap bk).comap iX) 0,
          (OModulePresheaf.unit fk).d ((𝒲.comap bk).comap iX) 0 b = fun t =>
            (Ak.presheaf.map (homOfLE ((𝒲.comap bk).comap_inter_le iX t)).op).hom
              ((iX.app ((𝒲.comap bk).inter t)).hom (c.1 a ξ t))) ∧
    (∀ (a : Γ(Ak, Ue)) (ξ : Module.Dual (ResidueField T') V),
        ∃ b : (OModulePresheaf.unit fk).cochain ((𝒲.comap bk).comap iY) 0,
          (OModulePresheaf.unit fk).d ((𝒲.comap bk).comap iY) 0 b = fun t =>
            (Ak.presheaf.map (homOfLE ((𝒲.comap bk).comap_inter_le iY t)).op).hom
              ((iY.app ((𝒲.comap bk).inter t)).hom (c.1 a ξ t))) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_d_comap_slice_eq_of_isTangentCoordsOfPairAt_slice_anyResidueField.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_d_comap_slice_eq_of_obstruction_cocycle_anyResidueField

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian IsLocalRing TensorProduct AlgebraicGeometry.SmallExtension AlgebraicGeometry.Scheme.TwoAffineOpenCover"

universe u

namespace SliceObstructionCocycle

theorem fromSpec_comp_eq {R : Type u} [CommRing R] {X : Scheme.{u}} (q : X ⟶ Spec (CommRingCat.of R))
    {U : X.Opens} (hU : IsAffineOpen U) :
    letI := algebraOfHom q U
    hU.fromSpec ≫ q = Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, U))) := by
  letI := algebraOfHom q U
  have h1 : CommRingCat.ofHom (algebraMap R Γ(X, U)) = (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ q.appLE ⊤ U le_top := rfl
  rw [h1, Spec.map_comp, ← Scheme.isoSpec_Spec_inv, ← IsAffineOpen.fromSpec_top,
    IsAffineOpen.SpecMap_appLE_fromSpec q (isAffineOpen_top (Spec (CommRingCat.of R))) hU le_top]

theorem specMap_mk_comp_isoSpec_inv_comp_eq {T' T : Type u} [CommRing T'] [CommRing T]
    (π : T' →+* T) (hπ : Function.Surjective π) (hker : IsNilpotent (RingHom.ker π))
    {X X₀ Y : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of T')) (p₀ : X₀ ⟶ Spec (CommRingCat.of T))
    (G : X₀ ⟶ X) (hG : IsPullback G p₀ p (Spec.map (CommRingCat.ofHom π)))
    {U : X.Opens} (hU : IsAffineOpen U) (w w' : (↑U : Scheme.{u}) ⟶ Y) (h : (G ∣_ U) ≫ w = (G ∣_ U) ≫ w') :
    letI := algebraOfHom p U
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk ((RingHom.ker π).map (algebraMap T' Γ(X, U))))) ≫ hU.isoSpec.inv ≫ w
      = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk ((RingHom.ker π).map (algebraMap T' Γ(X, U))))) ≫
        hU.isoSpec.inv ≫ w' := by
  letI := algebraOfHom p U
  obtain ⟨-, ε, hε⟩ := AlgebraicGeometry.IsPullback.exists_iso_Spec_quotient_comp_morphismRestrict_eq π hπ hker p p₀ G hG U hU
  have hε' : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk ((RingHom.ker π).map (algebraMap T' Γ(X, U))))) ≫ hU.isoSpec.inv
      = ε.hom ≫ (G ∣_ U) := by
    rw [← hε, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← Category.assoc, hε', Category.assoc, h, ← Category.assoc, ← hε', Category.assoc]

theorem isPullback_specialFibre {T' T : Type u} [CommRing T'] [IsLocalRing T'] [CommRing T] (π : T' →+* T)
    {A₀ A : Scheme.{u}} (f₀ : A₀ ⟶ Spec (CommRingCat.of T)) (f : A ⟶ Spec (CommRingCat.of T')) (g : A₀ ⟶ A)
    (hg : IsPullback g f₀ f (Spec.map (CommRingCat.ofHom π)))
    (ρ : T →+* ResidueField T') (hρ : ρ.comp π = residue T')
    {Ak : Scheme.{u}} (fk : Ak ⟶ Spec (CommRingCat.of (ResidueField T'))) (i₀ : Ak ⟶ A₀)
    (hi₀ : IsPullback i₀ fk f₀ (Spec.map (CommRingCat.ofHom ρ))) :
    IsPullback (i₀ ≫ g) fk f (Spec.map (CommRingCat.ofHom (residue T'))) := by
  have h := IsPullback.paste_horiz hi₀ hg
  rwa [← Spec.map_comp, show CommRingCat.ofHom π ≫ CommRingCat.ofHom ρ = CommRingCat.ofHom (residue T') from by
    rw [← CommRingCat.ofHom_comp, hρ]] at h

theorem one_val_eq {R : Type u} [CommRing R] {X : Scheme.{u}} {q : X ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R q) {S : Scheme.{u}} (t : S ⟶ Spec (CommRingCat.of R)) :
    (L.one t).1 = t ≫ (L.one (𝟙 (Spec (CommRingCat.of R)))).1 :=
  (congrArg Subtype.val (L.one_natural (𝟙 _) t t (Category.comp_id t))).symm

theorem slice_chart
    {T' T : Type u} [CommRing T'] [IsLocalRing T'] [IsArtinianRing T'] [CommRing T]
    (π : T' →+* T) (hπ : Function.Surjective π) (hker : IsNilpotent (RingHom.ker π))
    (hI : RingHom.ker π ≤ maximalIdeal T') (hsmall : RingHom.ker π * maximalIdeal T' = ⊥)
    (V : Type u) [AddCommGroup V] [Module (ResidueField T') V] [Module (ResidueField T')ᵐᵒᵖ V]
    [IsCentralScalar (ResidueField T') V] [Module.Finite (ResidueField T') V]
    [Module T' V] [IsScalarTower T' (ResidueField T') V]
    (ι : V →ₗ[T'] T') (hι : Function.Injective ι) (hιI : LinearMap.range ι = Submodule.restrictScalars T' (RingHom.ker π))
    {A₀ A P P₀ : Scheme.{u}} (f₀ : A₀ ⟶ Spec (CommRingCat.of T)) (f : A ⟶ Spec (CommRingCat.of T')) [Flat f]
    (g : A₀ ⟶ A) (hg : IsPullback g f₀ f (Spec.map (CommRingCat.ofHom π)))
    {Ak : Scheme.{u}} (fk : Ak ⟶ Spec (CommRingCat.of (ResidueField T'))) (Lk : RelativeGroupLaw (ResidueField T') fk)
    (ak : Ak ⟶ A) (hak : IsPullback ak fk f (Spec.map (CommRingCat.ofHom (residue T'))))
    (Ue : Ak.Opens) (hUe : IsAffineOpen Ue)
    (e₁ : Spec (CommRingCat.of (ResidueField T')) ⟶ (Ue : Scheme.{u})) (he₁ : e₁ ≫ Ue.ι = (Lk.one (𝟙 _)).1)
    (G : P₀ ⟶ P) (r : P ⟶ Spec (CommRingCat.of T')) (W : P.Opens) (mW : (↑W : Scheme.{u}) ⟶ A) (μ : P₀ ⟶ A)
    (hm : G ∣_ W ≫ mW = (G ⁻¹ᵁ W).ι ≫ μ) (hmf : mW ≫ f = W.ι ≫ r)
    (s : A ⟶ P) (s₀ : A₀ ⟶ P₀) (hslice : g ≫ s = s₀ ≫ G) (hs₀ : s₀ ≫ μ = g) (hsr : s ≫ r = f)
    (hU : IsAffineOpen (s ⁻¹ᵁ W)) :
    letI := algebraOfHom f (s ⁻¹ᵁ W)
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk ((RingHom.ker π).map (algebraMap T' Γ(A, s ⁻¹ᵁ W))))) ≫ hU.fromSpec
        = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk ((RingHom.ker π).map (algebraMap T' Γ(A, s ⁻¹ᵁ W))))) ≫
            (hU.isoSpec.inv ≫ (s ∣_ W) ≫ mW) ∧
      ∃ b : Γ(Ak, Ue) → (Module.Dual (ResidueField T') V →ₗ[ResidueField T'] ((ResidueField T') ⊗[T'] Γ(A, s ⁻¹ᵁ W))),
        IsTangentCoordsOfPairAt (RingHom.ker π) V ι Γ(A, s ⁻¹ᵁ W) hU.fromSpec (hU.isoSpec.inv ≫ (s ∣_ W) ≫ mW)
          fk Lk ak Ue b := by
  letI inst := algebraOfHom f (s ⁻¹ᵁ W)
  haveI : Module.Flat T' Γ(A, s ⁻¹ᵁ W) :=
    AlgebraicGeometry.Scheme.TwoAffineOpenCover.flat_sections_of_flat f (s ⁻¹ᵁ W) hU

  have hle : g ⁻¹ᵁ (s ⁻¹ᵁ W) ≤ s₀ ⁻¹ᵁ (G ⁻¹ᵁ W) := by
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, hslice]
  have l1 : (g ∣_ (s ⁻¹ᵁ W) ≫ s ∣_ W) ≫ W.ι = (g ⁻¹ᵁ (s ⁻¹ᵁ W)).ι ≫ g ≫ s := by
    rw [Category.assoc, morphismRestrict_ι, morphismRestrict_ι_assoc]
  have l2 : (A₀.homOfLE hle ≫ s₀ ∣_ (G ⁻¹ᵁ W) ≫ G ∣_ W) ≫ W.ι = (g ⁻¹ᵁ (s ⁻¹ᵁ W)).ι ≫ s₀ ≫ G := by
    rw [Category.assoc, Category.assoc, morphismRestrict_ι, morphismRestrict_ι_assoc, Scheme.homOfLE_ι_assoc]
  have hA : g ∣_ (s ⁻¹ᵁ W) ≫ s ∣_ W = A₀.homOfLE hle ≫ s₀ ∣_ (G ⁻¹ᵁ W) ≫ G ∣_ W := by
    rw [← cancel_mono W.ι, l1, l2, hslice]
  have hsl : g ∣_ (s ⁻¹ᵁ W) ≫ (s ⁻¹ᵁ W).ι = g ∣_ (s ⁻¹ᵁ W) ≫ (s ∣_ W) ≫ mW := by
    rw [reassoc_of% hA, hm, morphismRestrict_ι_assoc, Scheme.homOfLE_ι_assoc, hs₀, morphismRestrict_ι]
  have huv := specMap_mk_comp_isoSpec_inv_comp_eq π hπ hker f f₀ g hg hU _ _ hsl
  rw [IsAffineOpen.isoSpec_inv_ι] at huv
  have hu := fromSpec_comp_eq f hU
  have hv : (hU.isoSpec.inv ≫ s ∣_ W ≫ mW) ≫ f = Spec.map (CommRingCat.ofHom (algebraMap T' Γ(A, s ⁻¹ᵁ W))) := by
    rw [Category.assoc, Category.assoc, hmf, morphismRestrict_ι_assoc, hsr, IsAffineOpen.isoSpec_inv_ι_assoc, hu]
  exact ⟨huv, AlgebraicGeometry.SmallExtension.exists_isTangentCoordsOfPairAt (RingHom.ker π) hI hsmall V ι hι hιI
    Γ(A, s ⁻¹ᵁ W) f hU.fromSpec hu fk Lk ak hak Ue hUe e₁ he₁ _ hv huv⟩

end SliceObstructionCocycle

theorem solution
    (T' T : Type u) [CommRing T'] [IsLocalRing T'] [IsArtinianRing T']
    [CommRing T] (π : T' →+* T) (hπ : Function.Surjective π) (hker : IsNilpotent (RingHom.ker π))
    (hsmall : RingHom.ker π * maximalIdeal T' = ⊥)
    {A₀ : Scheme.{u}} (f₀ : A₀ ⟶ Spec (CommRingCat.of T)) (L₀ : RelativeGroupLaw T f₀) (hc₀ : L₀.IsCommutative)
    (h₀ : AbelianSchemePropertyBundle T f₀)
    {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of T')) (hs : Smooth f) (hp : IsProper f)
    (g : A₀ ⟶ A) (hg : IsPullback g f₀ f (Spec.map (CommRingCat.ofHom π)))
    (e : SchemeHomOver (𝟙 (Spec (CommRingCat.of T'))) f)
    (he : Spec.map (CommRingCat.ofHom π) ≫ e.1 = (L₀.one (𝟙 (Spec (CommRingCat.of T)))).1 ≫ g)

    (hI : RingHom.ker π ≤ maximalIdeal T')
    (ρ : T →+* ResidueField T') (hρ : ρ.comp π = residue T')
    (V : Type u) [AddCommGroup V] [Module (ResidueField T') V] [Module.Finite (ResidueField T') V]
    [Module T' V] [IsScalarTower T' (ResidueField T') V]
    [Module (ResidueField T')ᵐᵒᵖ V] [IsCentralScalar (ResidueField T') V]
    (ι : V →ₗ[T'] T') (hι : Function.Injective ι)
    (hιI : LinearMap.range ι = Submodule.restrictScalars T' (RingHom.ker π))

    [IsSeparated (pullback.fst f f ≫ f)]
    (𝒲 : (pullback f f).OrderedAffineCover)
    (m : ∀ i : 𝒲.ι, (↑(𝒲.U i) : Scheme.{u}) ⟶ A)
    (hmf : ∀ i, m i ≫ f = (𝒲.U i).ι ≫ pullback.fst f f ≫ f)
    (hmμ : ∀ i, morphismRestrict (pullback.lift (pullback.fst f₀ f₀ ≫ g) (pullback.snd f₀ f₀ ≫ g)
              (by rw [Category.assoc, Category.assoc, hg.w, ← Category.assoc, ← Category.assoc, pullback.condition])) (𝒲.U i) ≫ m i
        = ((pullback.lift (pullback.fst f₀ f₀ ≫ g) (pullback.snd f₀ f₀ ≫ g)
              (by rw [Category.assoc, Category.assoc, hg.w, ← Category.assoc, ← Category.assoc, pullback.condition])) ⁻¹ᵁ (𝒲.U i)).ι ≫
          (L₀.mul (pullback.fst f₀ f₀ ≫ f₀) ⟨pullback.fst f₀ f₀, rfl⟩ ⟨pullback.snd f₀ f₀, pullback.condition.symm⟩).1 ≫ g)

    {Ak : Scheme.{u}} (fk : Ak ⟶ Spec (CommRingCat.of (ResidueField T'))) (Lk : RelativeGroupLaw (ResidueField T') fk)
    (i₀ : Ak ⟶ A₀) (hi₀ : IsPullback i₀ fk f₀ (Spec.map (CommRingCat.ofHom ρ)))
    (Ue : Ak.Opens) (hUe : IsAffineOpen Ue)
    (e₁ : Spec (CommRingCat.of (ResidueField T')) ⟶ (Ue : Scheme.{u})) (he₁ : e₁ ≫ Ue.ι = (Lk.one (𝟙 _)).1)

    {Pk : Scheme.{u}} (bk : Pk ⟶ pullback f f) [IsAffineHom bk] (yk : Pk ⟶ Spec (CommRingCat.of (ResidueField T')))
    (hbk : IsPullback bk yk (pullback.fst f f ≫ f) (Spec.map (CommRingCat.ofHom (residue T'))))
    (σ : ∀ {n : ℕ} (s : 𝒲.Idx n),
      letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter s)
      ((ResidueField T') ⊗[T'] Γ(pullback f f, 𝒲.inter s)) ≃+* Γ(Pk, (𝒲.comap bk).inter s))
    (hσ₁ : ∀ {n : ℕ} (s : 𝒲.Idx n) (x : Γ(pullback f f, 𝒲.inter s)),
      letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter s)
      σ s ((1 : ResidueField T') ⊗ₜ[T'] x) =
        (Pk.presheaf.map (homOfLE (𝒲.comap_inter_le bk s)).op).hom ((bk.app (𝒲.inter s)).hom x))
    (hσ₂ : ∀ {n : ℕ} (s : 𝒲.Idx n) (a : ResidueField T'),
      letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter s)
      letI := algebraOfHom yk ((𝒲.comap bk).inter s)
      σ s (a ⊗ₜ[T'] (1 : Γ(pullback f f, 𝒲.inter s))) = algebraMap (ResidueField T') Γ(Pk, (𝒲.comap bk).inter s) a)

    (p₁ p₂ : Pk ⟶ Ak)
    (hp₁ : p₁ ≫ i₀ ≫ g = bk ≫ pullback.fst f f) (hp₁k : p₁ ≫ fk = yk)
    (hp₂ : p₂ ≫ i₀ ≫ g = bk ≫ pullback.snd f f) (hp₂k : p₂ ≫ fk = yk)
    (hPk : IsPullback p₁ p₂ fk fk)
    (ek : Spec (CommRingCat.of (ResidueField T')) ⟶ Ak)
    (hek : ek ≫ i₀ ≫ g = Spec.map (CommRingCat.ofHom (residue T')) ≫ e.1) (hekk : ek ≫ fk = 𝟙 _)
    (iX : Ak ⟶ Pk) [IsClosedImmersion iX] (hiX₁ : iX ≫ p₁ = 𝟙 Ak) (hiX₂ : iX ≫ p₂ = fk ≫ ek)
    (hiXP : iX ≫ bk = (i₀ ≫ g) ≫ pullback.lift (𝟙 A) (f ≫ e.1) (by rw [Category.id_comp, Category.assoc, e.2, Category.comp_id]))
    (iY : Ak ⟶ Pk) [IsClosedImmersion iY] (hiY₁ : iY ≫ p₁ = fk ≫ ek) (hiY₂ : iY ≫ p₂ = 𝟙 Ak)
    (hiYP : iY ≫ bk = (i₀ ≫ g) ≫ pullback.lift (f ≫ e.1) (𝟙 A) (by rw [Category.id_comp, Category.assoc, e.2, Category.comp_id]))
    (c : letI := algebraOfHom fk Ue
      ↥(Algebra.PointDerivations (ResidueField T') Γ(Ak, Ue)
          ((Ue.topIso.inv ≫ e₁.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of (ResidueField T'))).hom).hom)
          (Module.Dual (ResidueField T') V →ₗ[ResidueField T'] (OModulePresheaf.unit (p₁ ≫ fk)).cochain (𝒲.comap bk) 1)))
    (hc : letI := algebraOfHom fk Ue
      (∀ s : 𝒲.Idx 1,
        letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter s)
        ∃ cs : Γ(Ak, Ue) → (Module.Dual (ResidueField T') V →ₗ[ResidueField T'] ((ResidueField T') ⊗[T'] Γ(pullback f f, 𝒲.inter s))),
          IsTangentCoordsOfPairAt (RingHom.ker π) V ι Γ(pullback f f, 𝒲.inter s)
            ((Scheme.OrderedAffineCover.isAffineOpen_inter (pullback.fst f f ≫ f) 𝒲 s).isoSpec.inv ≫
              (pullback f f).homOfLE (𝒲.inter_le s 0) ≫ m (s.1 0))
            ((Scheme.OrderedAffineCover.isAffineOpen_inter (pullback.fst f f ≫ f) 𝒲 s).isoSpec.inv ≫
              (pullback f f).homOfLE (𝒲.inter_le s 1) ≫ m (s.1 1))
            fk Lk (i₀ ≫ g) Ue cs ∧
          ∀ (a : Γ(Ak, Ue)) (ξ : Module.Dual (ResidueField T') V), σ s (cs a ξ) = c.1 a ξ s)) :
    (∀ (a : Γ(Ak, Ue)) (ξ : Module.Dual (ResidueField T') V),
        ∃ b : (OModulePresheaf.unit fk).cochain ((𝒲.comap bk).comap iX) 0,
          (OModulePresheaf.unit fk).d ((𝒲.comap bk).comap iX) 0 b = fun t =>
            (Ak.presheaf.map (homOfLE ((𝒲.comap bk).comap_inter_le iX t)).op).hom
              ((iX.app ((𝒲.comap bk).inter t)).hom (c.1 a ξ t))) ∧
    (∀ (a : Γ(Ak, Ue)) (ξ : Module.Dual (ResidueField T') V),
        ∃ b : (OModulePresheaf.unit fk).cochain ((𝒲.comap bk).comap iY) 0,
          (OModulePresheaf.unit fk).d ((𝒲.comap bk).comap iY) 0 b = fun t =>
            (Ak.presheaf.map (homOfLE ((𝒲.comap bk).comap_inter_le iY t)).op).hom
              ((iY.app ((𝒲.comap bk).inter t)).hom (c.1 a ξ t))) := by
  haveI := hs
  have hak := SliceObstructionCocycle.isPullback_specialFibre π f₀ f g hg ρ hρ fk i₀ hi₀
  have he1 : (L₀.one (𝟙 (Spec (CommRingCat.of T)))).1 ≫ f₀ = 𝟙 _ := (L₀.one (𝟙 _)).2

  let s₀X : A₀ ⟶ pullback f₀ f₀ := pullback.lift (𝟙 A₀) (f₀ ≫ (L₀.one (𝟙 (Spec (CommRingCat.of T)))).1)
    (by rw [Category.id_comp, Category.assoc, he1, Category.comp_id])
  let s₀Y : A₀ ⟶ pullback f₀ f₀ := pullback.lift (f₀ ≫ (L₀.one (𝟙 (Spec (CommRingCat.of T)))).1) (𝟙 A₀)
    (by rw [Category.id_comp, Category.assoc, he1, Category.comp_id])
  have hsX : g ≫ pullback.lift (𝟙 A) (f ≫ e.1) (by rw [Category.id_comp, Category.assoc, e.2, Category.comp_id]) =
      s₀X ≫ pullback.lift (pullback.fst f₀ f₀ ≫ g) (pullback.snd f₀ f₀ ≫ g)
        (by rw [Category.assoc, Category.assoc, hg.w, ← Category.assoc, ← Category.assoc, pullback.condition]) := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        Category.comp_id, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
        Category.assoc, ← he, reassoc_of% hg.w]
  have hsY : g ≫ pullback.lift (f ≫ e.1) (𝟙 A) (by rw [Category.id_comp, Category.assoc, e.2, Category.comp_id]) =
      s₀Y ≫ pullback.lift (pullback.fst f₀ f₀ ≫ g) (pullback.snd f₀ f₀ ≫ g)
        (by rw [Category.assoc, Category.assoc, hg.w, ← Category.assoc, ← Category.assoc, pullback.condition]) := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        Category.assoc, ← he, reassoc_of% hg.w]
    · rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
        Category.comp_id, Category.id_comp]

  have hμX : s₀X ≫ (L₀.mul (pullback.fst f₀ f₀ ≫ f₀) ⟨pullback.fst f₀ f₀, rfl⟩
      ⟨pullback.snd f₀ f₀, pullback.condition.symm⟩).1 = 𝟙 A₀ := by
    have hn := congrArg Subtype.val (L₀.mul_natural (pullback.fst f₀ f₀ ≫ f₀) (s₀X ≫ pullback.fst f₀ f₀ ≫ f₀) s₀X rfl
      ⟨pullback.fst f₀ f₀, rfl⟩ ⟨pullback.snd f₀ f₀, pullback.condition.symm⟩)
    have h2 : schemeHomOverComp s₀X rfl (⟨pullback.snd f₀ f₀, pullback.condition.symm⟩ :
        SchemeHomOver (pullback.fst f₀ f₀ ≫ f₀) f₀) = L₀.one (s₀X ≫ pullback.fst f₀ f₀ ≫ f₀) := by
      apply Subtype.ext
      rw [SliceObstructionCocycle.one_val_eq]
      show s₀X ≫ pullback.snd f₀ f₀ = (s₀X ≫ pullback.fst f₀ f₀ ≫ f₀) ≫ (L₀.one (𝟙 _)).1
      rw [pullback.lift_snd, pullback.lift_fst_assoc, Category.id_comp]
    rw [h2, L₀.mul_one] at hn
    exact hn.trans (pullback.lift_fst _ _ _)
  have hμY : s₀Y ≫ (L₀.mul (pullback.fst f₀ f₀ ≫ f₀) ⟨pullback.fst f₀ f₀, rfl⟩
      ⟨pullback.snd f₀ f₀, pullback.condition.symm⟩).1 = 𝟙 A₀ := by
    have hn := congrArg Subtype.val (L₀.mul_natural (pullback.fst f₀ f₀ ≫ f₀) (s₀Y ≫ pullback.fst f₀ f₀ ≫ f₀) s₀Y rfl
      ⟨pullback.fst f₀ f₀, rfl⟩ ⟨pullback.snd f₀ f₀, pullback.condition.symm⟩)
    have h2 : schemeHomOverComp s₀Y rfl (⟨pullback.fst f₀ f₀, rfl⟩ :
        SchemeHomOver (pullback.fst f₀ f₀ ≫ f₀) f₀) = L₀.one (s₀Y ≫ pullback.fst f₀ f₀ ≫ f₀) := by
      apply Subtype.ext
      rw [SliceObstructionCocycle.one_val_eq]
      show s₀Y ≫ pullback.fst f₀ f₀ = (s₀Y ≫ pullback.fst f₀ f₀ ≫ f₀) ≫ (L₀.one (𝟙 _)).1
      rw [pullback.lift_fst_assoc, pullback.lift_fst, Category.assoc, Category.assoc, reassoc_of% he1]
    rw [h2, L₀.one_mul] at hn
    exact hn.trans (pullback.lift_snd _ _ _)
  refine GoodReductionJacobian.RelativeGroupLaw.exists_d_comap_slice_eq_of_isTangentCoordsOfPairAt_slice_anyResidueField
    T' T π hπ hker hsmall f₀ L₀ hc₀ h₀ f hs hp g hg e he hI ρ hρ V ι hι hιI 𝒲 m hmf hmμ fk Lk i₀ hi₀ Ue hUe e₁ he₁
    bk yk hbk σ hσ₁ hσ₂ p₁ p₂ hp₁ hp₁k hp₂ hp₂k hPk ek hek hekk iX hiX₁ hiX₂ hiXP iY hiY₁ hiY₂ hiYP c hc
    _ rfl _ rfl ?_ ?_
  · intro i hU
    exact SliceObstructionCocycle.slice_chart π hπ hker hI hsmall V ι hι hιI f₀ f g hg fk Lk (i₀ ≫ g) hak Ue hUe e₁ he₁
        _ (pullback.fst f f ≫ f) (𝒲.U i) (m i) _ (hmμ i) (hmf i) _ s₀X hsX
        (by rw [← Category.assoc, hμX, Category.id_comp]) (by rw [pullback.lift_fst_assoc, Category.id_comp]) hU
  · intro i hU
    exact SliceObstructionCocycle.slice_chart π hπ hker hI hsmall V ι hι hιI f₀ f g hg fk Lk (i₀ ≫ g) hak Ue hUe e₁ he₁
        _ (pullback.fst f f ≫ f) (𝒲.U i) (m i) _ (hmμ i) (hmf i) _ s₀Y hsY
        (by rw [← Category.assoc, hμY, Category.id_comp]) (by rw [pullback.lift_fst_assoc, Category.assoc, e.2, Category.comp_id]) hU

end S_GoodReductionJacobian_RelativeGroupLaw_exists_d_comap_slice_eq_of_obstruction_cocycle_anyResidueField
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian IsLocalRing TensorProduct
  AlgebraicGeometry.SmallExtension Scheme.TwoAffineOpenCover

universe u

theorem GoodReductionJacobian.RelativeGroupLaw.exists_d_comap_slice_eq_of_obstruction_cocycle_anyResidueField
    (T' T : Type u) [CommRing T'] [IsLocalRing T'] [IsArtinianRing T']
    [CommRing T] (π : T' →+* T) (hπ : Function.Surjective π) (hker : IsNilpotent (RingHom.ker π))
    (hsmall : RingHom.ker π * maximalIdeal T' = ⊥)
    {A₀ : Scheme.{u}} (f₀ : A₀ ⟶ Spec (CommRingCat.of T)) (L₀ : RelativeGroupLaw T f₀) (hc₀ : L₀.IsCommutative)
    (h₀ : AbelianSchemePropertyBundle T f₀)
    {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of T')) (hs : Smooth f) (hp : IsProper f)
    (g : A₀ ⟶ A) (hg : IsPullback g f₀ f (Spec.map (CommRingCat.ofHom π)))
    (e : SchemeHomOver (𝟙 (Spec (CommRingCat.of T'))) f)
    (he : Spec.map (CommRingCat.ofHom π) ≫ e.1 = (L₀.one (𝟙 (Spec (CommRingCat.of T)))).1 ≫ g)

    (hI : RingHom.ker π ≤ maximalIdeal T')
    (ρ : T →+* ResidueField T') (hρ : ρ.comp π = residue T')
    (V : Type u) [AddCommGroup V] [Module (ResidueField T') V] [Module.Finite (ResidueField T') V]
    [Module T' V] [IsScalarTower T' (ResidueField T') V]
    [Module (ResidueField T')ᵐᵒᵖ V] [IsCentralScalar (ResidueField T') V]
    (ι : V →ₗ[T'] T') (hι : Function.Injective ι)
    (hιI : LinearMap.range ι = Submodule.restrictScalars T' (RingHom.ker π))

    [IsSeparated (pullback.fst f f ≫ f)]
    (𝒲 : (pullback f f).OrderedAffineCover)
    (m : ∀ i : 𝒲.ι, (↑(𝒲.U i) : Scheme.{u}) ⟶ A)
    (hmf : ∀ i, m i ≫ f = (𝒲.U i).ι ≫ pullback.fst f f ≫ f)
    (hmμ : ∀ i, morphismRestrict (pullback.lift (pullback.fst f₀ f₀ ≫ g) (pullback.snd f₀ f₀ ≫ g)
              (by rw [Category.assoc, Category.assoc, hg.w, ← Category.assoc, ← Category.assoc, pullback.condition])) (𝒲.U i) ≫ m i
        = ((pullback.lift (pullback.fst f₀ f₀ ≫ g) (pullback.snd f₀ f₀ ≫ g)
              (by rw [Category.assoc, Category.assoc, hg.w, ← Category.assoc, ← Category.assoc, pullback.condition])) ⁻¹ᵁ (𝒲.U i)).ι ≫
          (L₀.mul (pullback.fst f₀ f₀ ≫ f₀) ⟨pullback.fst f₀ f₀, rfl⟩ ⟨pullback.snd f₀ f₀, pullback.condition.symm⟩).1 ≫ g)

    {Ak : Scheme.{u}} (fk : Ak ⟶ Spec (CommRingCat.of (ResidueField T'))) (Lk : RelativeGroupLaw (ResidueField T') fk)
    (i₀ : Ak ⟶ A₀) (hi₀ : IsPullback i₀ fk f₀ (Spec.map (CommRingCat.ofHom ρ)))
    (Ue : Ak.Opens) (hUe : IsAffineOpen Ue)
    (e₁ : Spec (CommRingCat.of (ResidueField T')) ⟶ (Ue : Scheme.{u})) (he₁ : e₁ ≫ Ue.ι = (Lk.one (𝟙 _)).1)

    {Pk : Scheme.{u}} (bk : Pk ⟶ pullback f f) [IsAffineHom bk] (yk : Pk ⟶ Spec (CommRingCat.of (ResidueField T')))
    (hbk : IsPullback bk yk (pullback.fst f f ≫ f) (Spec.map (CommRingCat.ofHom (residue T'))))
    (σ : ∀ {n : ℕ} (s : 𝒲.Idx n),
      letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter s)
      ((ResidueField T') ⊗[T'] Γ(pullback f f, 𝒲.inter s)) ≃+* Γ(Pk, (𝒲.comap bk).inter s))
    (hσ₁ : ∀ {n : ℕ} (s : 𝒲.Idx n) (x : Γ(pullback f f, 𝒲.inter s)),
      letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter s)
      σ s ((1 : ResidueField T') ⊗ₜ[T'] x) =
        (Pk.presheaf.map (homOfLE (𝒲.comap_inter_le bk s)).op).hom ((bk.app (𝒲.inter s)).hom x))
    (hσ₂ : ∀ {n : ℕ} (s : 𝒲.Idx n) (a : ResidueField T'),
      letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter s)
      letI := algebraOfHom yk ((𝒲.comap bk).inter s)
      σ s (a ⊗ₜ[T'] (1 : Γ(pullback f f, 𝒲.inter s))) = algebraMap (ResidueField T') Γ(Pk, (𝒲.comap bk).inter s) a)

    (p₁ p₂ : Pk ⟶ Ak)
    (hp₁ : p₁ ≫ i₀ ≫ g = bk ≫ pullback.fst f f) (hp₁k : p₁ ≫ fk = yk)
    (hp₂ : p₂ ≫ i₀ ≫ g = bk ≫ pullback.snd f f) (hp₂k : p₂ ≫ fk = yk)
    (hPk : IsPullback p₁ p₂ fk fk)
    (ek : Spec (CommRingCat.of (ResidueField T')) ⟶ Ak)
    (hek : ek ≫ i₀ ≫ g = Spec.map (CommRingCat.ofHom (residue T')) ≫ e.1) (hekk : ek ≫ fk = 𝟙 _)
    (iX : Ak ⟶ Pk) [IsClosedImmersion iX] (hiX₁ : iX ≫ p₁ = 𝟙 Ak) (hiX₂ : iX ≫ p₂ = fk ≫ ek)
    (hiXP : iX ≫ bk = (i₀ ≫ g) ≫ pullback.lift (𝟙 A) (f ≫ e.1) (by rw [Category.id_comp, Category.assoc, e.2, Category.comp_id]))
    (iY : Ak ⟶ Pk) [IsClosedImmersion iY] (hiY₁ : iY ≫ p₁ = fk ≫ ek) (hiY₂ : iY ≫ p₂ = 𝟙 Ak)
    (hiYP : iY ≫ bk = (i₀ ≫ g) ≫ pullback.lift (f ≫ e.1) (𝟙 A) (by rw [Category.id_comp, Category.assoc, e.2, Category.comp_id]))
    (c : letI := algebraOfHom fk Ue
      ↥(Algebra.PointDerivations (ResidueField T') Γ(Ak, Ue)
          ((Ue.topIso.inv ≫ e₁.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of (ResidueField T'))).hom).hom)
          (Module.Dual (ResidueField T') V →ₗ[ResidueField T'] (OModulePresheaf.unit (p₁ ≫ fk)).cochain (𝒲.comap bk) 1)))
    (hc : letI := algebraOfHom fk Ue
      (∀ s : 𝒲.Idx 1,
        letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter s)
        ∃ cs : Γ(Ak, Ue) → (Module.Dual (ResidueField T') V →ₗ[ResidueField T'] ((ResidueField T') ⊗[T'] Γ(pullback f f, 𝒲.inter s))),
          IsTangentCoordsOfPairAt (RingHom.ker π) V ι Γ(pullback f f, 𝒲.inter s)
            ((Scheme.OrderedAffineCover.isAffineOpen_inter (pullback.fst f f ≫ f) 𝒲 s).isoSpec.inv ≫
              (pullback f f).homOfLE (𝒲.inter_le s 0) ≫ m (s.1 0))
            ((Scheme.OrderedAffineCover.isAffineOpen_inter (pullback.fst f f ≫ f) 𝒲 s).isoSpec.inv ≫
              (pullback f f).homOfLE (𝒲.inter_le s 1) ≫ m (s.1 1))
            fk Lk (i₀ ≫ g) Ue cs ∧
          ∀ (a : Γ(Ak, Ue)) (ξ : Module.Dual (ResidueField T') V), σ s (cs a ξ) = c.1 a ξ s)) :
    (∀ (a : Γ(Ak, Ue)) (ξ : Module.Dual (ResidueField T') V),
        ∃ b : (OModulePresheaf.unit fk).cochain ((𝒲.comap bk).comap iX) 0,
          (OModulePresheaf.unit fk).d ((𝒲.comap bk).comap iX) 0 b = fun t =>
            (Ak.presheaf.map (homOfLE ((𝒲.comap bk).comap_inter_le iX t)).op).hom
              ((iX.app ((𝒲.comap bk).inter t)).hom (c.1 a ξ t))) ∧
    (∀ (a : Γ(Ak, Ue)) (ξ : Module.Dual (ResidueField T') V),
        ∃ b : (OModulePresheaf.unit fk).cochain ((𝒲.comap bk).comap iY) 0,
          (OModulePresheaf.unit fk).d ((𝒲.comap bk).comap iY) 0 b = fun t =>
            (Ak.presheaf.map (homOfLE ((𝒲.comap bk).comap_inter_le iY t)).op).hom
              ((iY.app ((𝒲.comap bk).inter t)).hom (c.1 a ξ t))) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_d_comap_slice_eq_of_obstruction_cocycle_anyResidueField.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_pointDerivations_obstruction_cocycle_of_local_lifts_anyResidueField

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian IsLocalRing TensorProduct AlgebraicGeometry.SmallExtension AlgebraicGeometry.Scheme.TwoAffineOpenCover"

universe u v w x y z

namespace K2alphaO1

section Generic

theorem fromSpec_comp_eq {R : Type u} [CommRing R] {X : Scheme.{u}} (q : X ⟶ Spec (CommRingCat.of R))
    {U : X.Opens} (hU : IsAffineOpen U) :
    letI := algebraOfHom q U
    hU.fromSpec ≫ q = Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, U))) := by
  letI := algebraOfHom q U
  have h1 : CommRingCat.ofHom (algebraMap R Γ(X, U)) = (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ q.appLE ⊤ U le_top := rfl
  rw [h1, Spec.map_comp, ← Scheme.isoSpec_Spec_inv, ← IsAffineOpen.fromSpec_top,
    IsAffineOpen.SpecMap_appLE_fromSpec q (isAffineOpen_top (Spec (CommRingCat.of R))) hU le_top]

theorem specMap_mk_comp_isoSpec_inv_comp_eq {T' T : Type u} [CommRing T'] [CommRing T]
    (π : T' →+* T) (hπ : Function.Surjective π) (hker : IsNilpotent (RingHom.ker π))
    {X X₀ Y : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of T')) (p₀ : X₀ ⟶ Spec (CommRingCat.of T))
    (G : X₀ ⟶ X) (hG : IsPullback G p₀ p (Spec.map (CommRingCat.ofHom π)))
    {U : X.Opens} (hU : IsAffineOpen U) (w w' : (↑U : Scheme.{u}) ⟶ Y) (h : (G ∣_ U) ≫ w = (G ∣_ U) ≫ w') :
    letI := algebraOfHom p U
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk ((RingHom.ker π).map (algebraMap T' Γ(X, U))))) ≫ hU.isoSpec.inv ≫ w
      = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk ((RingHom.ker π).map (algebraMap T' Γ(X, U))))) ≫
        hU.isoSpec.inv ≫ w' := by
  letI := algebraOfHom p U
  obtain ⟨-, ε, hε⟩ := AlgebraicGeometry.IsPullback.exists_iso_Spec_quotient_comp_morphismRestrict_eq π hπ hker p p₀ G hG U hU
  have hε' : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk ((RingHom.ker π).map (algebraMap T' Γ(X, U))))) ≫ hU.isoSpec.inv
      = ε.hom ≫ (G ∣_ U) := by
    rw [← hε, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← Category.assoc, hε', Category.assoc, h, ← Category.assoc, ← hε', Category.assoc]

end Generic

section Charts

variable {T' : Type u} [CommRing T'] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of T'))
  [IsSeparated (pullback.fst f f ≫ f)] (𝒲 : (pullback f f).OrderedAffineCover)

theorem flat_sections (hs : Smooth f) {n : ℕ} (s : 𝒲.Idx n) :
    letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter s)
    Module.Flat T' Γ(pullback f f, 𝒲.inter s) := by
  haveI : Smooth f := hs
  haveI : Flat (pullback.fst f f) := MorphismProperty.pullback_fst _ _ inferInstance
  haveI : Flat (pullback.fst f f ≫ f) := inferInstance
  exact Scheme.TwoAffineOpenCover.flat_sections_of_flat (pullback.fst f f ≫ f) (𝒲.inter s)
    (Scheme.OrderedAffineCover.isAffineOpen_inter (pullback.fst f f ≫ f) 𝒲 s)

omit [IsSeparated (pullback.fst f f ≫ f)] in

theorem specMap_isoSpec_inv_homOfLE {X : Scheme.{u}} {U V W : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (h : V ≤ U) (hUW : U ≤ W) (hVW : V ≤ W) :
    Spec.map (X.presheaf.map (homOfLE h).op) ≫ hU.isoSpec.inv ≫ X.homOfLE hUW = hV.isoSpec.inv ≫ X.homOfLE hVW := by
  rw [← cancel_mono W.ι]
  simp only [Category.assoc, Scheme.homOfLE_ι, IsAffineOpen.isoSpec_inv_ι]
  exact IsAffineOpen.map_fromSpec _ _ _

theorem specMap_restrict_isoSpec_inv_homOfLE {n : ℕ} (t : 𝒲.Idx (n + 1)) (j : Fin (n + 2)) (i : Fin (n + 1)) :
    Spec.map (CommRingCat.ofHom
        (letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter t)
         letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter (𝒲.face t j))
         (restrictAlgHom (pullback.fst f f ≫ f) (𝒲.inter_le_inter_face t j)).toRingHom)) ≫
      (Scheme.OrderedAffineCover.isAffineOpen_inter (pullback.fst f f ≫ f) 𝒲 (𝒲.face t j)).isoSpec.inv ≫
        (pullback f f).homOfLE (𝒲.inter_le (𝒲.face t j) i)
    = (Scheme.OrderedAffineCover.isAffineOpen_inter (pullback.fst f f ≫ f) 𝒲 t).isoSpec.inv ≫
        (pullback f f).homOfLE (𝒲.inter_le t (j.succAbove i)) := by
  exact specMap_isoSpec_inv_homOfLE _ _ (𝒲.inter_le_inter_face t j) _ _

variable (m : ∀ i : 𝒲.ι, (↑(𝒲.U i) : Scheme.{u}) ⟶ A)

theorem chart_comp_eq (hmf : ∀ i, m i ≫ f = (𝒲.U i).ι ≫ pullback.fst f f ≫ f) {n : ℕ} (s : 𝒲.Idx n) (j : Fin (n + 1)) :
    letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter s)
    ((Scheme.OrderedAffineCover.isAffineOpen_inter (pullback.fst f f ≫ f) 𝒲 s).isoSpec.inv ≫
        (pullback f f).homOfLE (𝒲.inter_le s j) ≫ m (s.1 j)) ≫ f
      = Spec.map (CommRingCat.ofHom (algebraMap T' Γ(pullback f f, 𝒲.inter s))) := by
  rw [Category.assoc, Category.assoc, hmf, Scheme.homOfLE_ι_assoc,
    ← fromSpec_comp_eq (pullback.fst f f ≫ f) (Scheme.OrderedAffineCover.isAffineOpen_inter (pullback.fst f f ≫ f) 𝒲 s),
    IsAffineOpen.isoSpec_inv_ι_assoc]

variable {T : Type u} [CommRing T] (π : T' →+* T)
  {A₀ : Scheme.{u}} (f₀ : A₀ ⟶ Spec (CommRingCat.of T)) (L₀ : RelativeGroupLaw T f₀) (g : A₀ ⟶ A)

omit [IsSeparated (pullback.fst f f ≫ f)] in

theorem isPullback_productLift (hg : IsPullback g f₀ f (Spec.map (CommRingCat.ofHom π))) :
    IsPullback
      (pullback.lift (pullback.fst f₀ f₀ ≫ g) (pullback.snd f₀ f₀ ≫ g)
        (by rw [Category.assoc, Category.assoc, hg.w, ← Category.assoc, ← Category.assoc, pullback.condition]))
      (pullback.fst f₀ f₀ ≫ f₀) (pullback.fst f f ≫ f) (Spec.map (CommRingCat.ofHom π)) := by

  have hO : IsPullback (pullback.snd f₀ f₀ ≫ g) (pullback.fst f₀ f₀) f (g ≫ f) := by
    rw [hg.w]
    exact IsPullback.paste_horiz (IsPullback.of_hasPullback f₀ f₀).flip hg
  have hA : IsPullback
      (pullback.lift (pullback.fst f₀ f₀ ≫ g) (pullback.snd f₀ f₀ ≫ g)
        (by rw [Category.assoc, Category.assoc, hg.w, ← Category.assoc, ← Category.assoc, pullback.condition]))
      (pullback.fst f₀ f₀) (pullback.fst f f) g := by
    refine (IsPullback.paste_horiz_iff (IsPullback.of_hasPullback f f).flip (pullback.lift_fst _ _ _)).mp ?_
    rw [pullback.lift_snd]
    exact hO
  exact IsPullback.paste_vert hA hg

theorem chart_comp_eq_mod (hπ : Function.Surjective π) (hker : IsNilpotent (RingHom.ker π))
    (hg : IsPullback g f₀ f (Spec.map (CommRingCat.ofHom π)))
    (hmμ : ∀ i, morphismRestrict (pullback.lift (pullback.fst f₀ f₀ ≫ g) (pullback.snd f₀ f₀ ≫ g)
              (by rw [Category.assoc, Category.assoc, hg.w, ← Category.assoc, ← Category.assoc, pullback.condition])) (𝒲.U i) ≫ m i
        = ((pullback.lift (pullback.fst f₀ f₀ ≫ g) (pullback.snd f₀ f₀ ≫ g)
              (by rw [Category.assoc, Category.assoc, hg.w, ← Category.assoc, ← Category.assoc, pullback.condition])) ⁻¹ᵁ (𝒲.U i)).ι ≫
          (L₀.mul (pullback.fst f₀ f₀ ≫ f₀) ⟨pullback.fst f₀ f₀, rfl⟩ ⟨pullback.snd f₀ f₀, pullback.condition.symm⟩).1 ≫ g)
    {n : ℕ} (s : 𝒲.Idx n) (j j' : Fin (n + 1)) :
    letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter s)
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk ((RingHom.ker π).map (algebraMap T' Γ(pullback f f, 𝒲.inter s))))) ≫
        ((Scheme.OrderedAffineCover.isAffineOpen_inter (pullback.fst f f ≫ f) 𝒲 s).isoSpec.inv ≫
          (pullback f f).homOfLE (𝒲.inter_le s j) ≫ m (s.1 j))
      = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk ((RingHom.ker π).map (algebraMap T' Γ(pullback f f, 𝒲.inter s))))) ≫
        ((Scheme.OrderedAffineCover.isAffineOpen_inter (pullback.fst f f ≫ f) 𝒲 s).isoSpec.inv ≫
          (pullback f f).homOfLE (𝒲.inter_le s j') ≫ m (s.1 j')) := by
  set μ := pullback.lift (pullback.fst f₀ f₀ ≫ g) (pullback.snd f₀ f₀ ≫ g)
    (by rw [Category.assoc, Category.assoc, hg.w, ← Category.assoc, ← Category.assoc, pullback.condition]) with hμdef

  have key : ∀ j : Fin (n + 1), (μ ∣_ 𝒲.inter s) ≫ (pullback f f).homOfLE (𝒲.inter_le s j) ≫ m (s.1 j)
      = (μ ⁻¹ᵁ 𝒲.inter s).ι ≫
        (L₀.mul (pullback.fst f₀ f₀ ≫ f₀) ⟨pullback.fst f₀ f₀, rfl⟩ ⟨pullback.snd f₀ f₀, pullback.condition.symm⟩).1 ≫ g := by
    intro j
    have hres : (μ ∣_ 𝒲.inter s) ≫ (pullback f f).homOfLE (𝒲.inter_le s j)
        = (pullback f₀ f₀).homOfLE (μ.preimage_mono (𝒲.inter_le s j)) ≫ (μ ∣_ 𝒲.U (s.1 j)) := by
      rw [← cancel_mono (𝒲.U (s.1 j)).ι, Category.assoc, Scheme.homOfLE_ι, morphismRestrict_ι, Category.assoc,
        morphismRestrict_ι, Scheme.homOfLE_ι_assoc]
    rw [← Category.assoc, hres, Category.assoc, hmμ (s.1 j), Scheme.homOfLE_ι_assoc]
  exact specMap_mk_comp_isoSpec_inv_comp_eq π hπ hker (pullback.fst f f ≫ f) (pullback.fst f₀ f₀ ≫ f₀) μ
    (isPullback_productLift f π f₀ g hg) (Scheme.OrderedAffineCover.isAffineOpen_inter (pullback.fst f f ≫ f) 𝒲 s)
    _ _ ((key j).trans (key j').symm)

omit [IsSeparated (pullback.fst f f ≫ f)] in

theorem isPullback_specialFibre [IsLocalRing T'] (hg : IsPullback g f₀ f (Spec.map (CommRingCat.ofHom π)))
    (ρ : T →+* ResidueField T') (hρ : ρ.comp π = residue T')
    {Ak : Scheme.{u}} (fk : Ak ⟶ Spec (CommRingCat.of (ResidueField T'))) (i₀ : Ak ⟶ A₀)
    (hi₀ : IsPullback i₀ fk f₀ (Spec.map (CommRingCat.ofHom ρ))) :
    IsPullback (i₀ ≫ g) fk f (Spec.map (CommRingCat.ofHom (residue T'))) := by
  have h := IsPullback.paste_horiz hi₀ hg
  rwa [← Spec.map_comp, show CommRingCat.ofHom π ≫ CommRingCat.ofHom ρ = CommRingCat.ofHom (residue T') from by
    rw [← CommRingCat.ofHom_comp, hρ]] at h

end Charts
section Sigma

variable {T' : Type u} [CommRing T'] [IsLocalRing T'] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of T'))
  [IsSeparated (pullback.fst f f ≫ f)] (𝒲 : (pullback f f).OrderedAffineCover)
  {Pk : Scheme.{u}} (bk : Pk ⟶ pullback f f) [IsAffineHom bk]
  (σ : ∀ {n : ℕ} (s : 𝒲.Idx n),
    letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter s)
    ((ResidueField T') ⊗[T'] Γ(pullback f f, 𝒲.inter s)) ≃+* Γ(Pk, (𝒲.comap bk).inter s))

theorem sigma_restrict (yk : Pk ⟶ Spec (CommRingCat.of (ResidueField T')))
    (hσ₁ : ∀ {n : ℕ} (s : 𝒲.Idx n) (x : Γ(pullback f f, 𝒲.inter s)),
      letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter s)
      σ s ((1 : ResidueField T') ⊗ₜ[T'] x) =
        (Pk.presheaf.map (homOfLE (𝒲.comap_inter_le bk s)).op).hom ((bk.app (𝒲.inter s)).hom x))
    (hσ₂ : ∀ {n : ℕ} (s : 𝒲.Idx n) (a : ResidueField T'),
      letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter s)
      letI := algebraOfHom yk ((𝒲.comap bk).inter s)
      σ s (a ⊗ₜ[T'] (1 : Γ(pullback f f, 𝒲.inter s))) = algebraMap (ResidueField T') Γ(Pk, (𝒲.comap bk).inter s) a)
    {n : ℕ} (t : 𝒲.Idx (n + 1)) (j : Fin (n + 2))
    (x : letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter (𝒲.face t j))
         (ResidueField T') ⊗[T'] Γ(pullback f f, 𝒲.inter (𝒲.face t j))) :
    letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter t)
    letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter (𝒲.face t j))
    σ t (Algebra.TensorProduct.map (AlgHom.id (ResidueField T') (ResidueField T'))
          (restrictAlgHom (pullback.fst f f ≫ f) (𝒲.inter_le_inter_face t j)) x)
      = (Pk.presheaf.map (homOfLE ((𝒲.comap bk).inter_le_inter_face t j :
            (𝒲.comap bk).inter t ≤ (𝒲.comap bk).inter (𝒲.face t j))).op).hom (σ (𝒲.face t j) x) := by
  letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter t)
  letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter (𝒲.face t j))
  letI := algebraOfHom yk ((𝒲.comap bk).inter t)
  letI := algebraOfHom yk ((𝒲.comap bk).inter (𝒲.face t j))
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]; exact (map_zero _).symm
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]; exact (map_add _ _ _).symm
  | tmul a c =>
    have hsplit : ∀ (B : Type u) [CommRing B] [Algebra T' B] (a : ResidueField T') (b : B),
        a ⊗ₜ[T'] b = (a ⊗ₜ[T'] (1 : B)) * ((1 : ResidueField T') ⊗ₜ[T'] b) := by
      intro B _ _ a b
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hsplit, map_mul, hσ₂, hσ₁, hsplit, map_mul, hσ₂, hσ₁]
    refine Eq.trans ?_ (map_mul _ _ _).symm
    congr 1
    ·
      change (yk.appLE ⊤ ((𝒲.comap bk).inter t) le_top).hom _
        = (yk.appLE ⊤ ((𝒲.comap bk).inter (𝒲.face t j)) le_top ≫ Pk.presheaf.map (homOfLE _).op).hom _
      rw [Scheme.Hom.appLE_map]
    ·
      change (bk.app (𝒲.inter t) ≫ Pk.presheaf.map (homOfLE (𝒲.comap_inter_le bk t)).op).hom
          (((pullback f f).presheaf.map (homOfLE (𝒲.inter_le_inter_face t j)).op).hom c)
        = (Pk.presheaf.map (homOfLE (𝒲.comap_inter_le bk (𝒲.face t j))).op ≫
            Pk.presheaf.map (homOfLE ((𝒲.comap bk).inter_le_inter_face t j :
              (𝒲.comap bk).inter t ≤ (𝒲.comap bk).inter (𝒲.face t j))).op).hom ((bk.app (𝒲.inter (𝒲.face t j))).hom c)
      change ((pullback f f).presheaf.map (homOfLE (𝒲.inter_le_inter_face t j)).op ≫ bk.app (𝒲.inter t) ≫
          Pk.presheaf.map (homOfLE (𝒲.comap_inter_le bk t)).op).hom c = _
      rw [← Category.assoc, Scheme.Hom.naturality, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
      rfl

end Sigma

section ChartsGen

variable {T' : Type u} [CommRing T'] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of T'))
  [IsSeparated (pullback.fst f f ≫ f)] (𝒲 : (pullback f f).OrderedAffineCover)
  (m : ∀ i : 𝒲.ι, (↑(𝒲.U i) : Scheme.{u}) ⟶ A)

theorem chart_comp_eq' (hmf : ∀ i, m i ≫ f = (𝒲.U i).ι ≫ pullback.fst f f ≫ f) {n : ℕ} (s : 𝒲.Idx n)
    (x : 𝒲.ι) (hx : 𝒲.inter s ≤ 𝒲.U x) :
    letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter s)
    ((Scheme.OrderedAffineCover.isAffineOpen_inter (pullback.fst f f ≫ f) 𝒲 s).isoSpec.inv ≫
        (pullback f f).homOfLE hx ≫ m x) ≫ f
      = Spec.map (CommRingCat.ofHom (algebraMap T' Γ(pullback f f, 𝒲.inter s))) := by
  rw [Category.assoc, Category.assoc, hmf, Scheme.homOfLE_ι_assoc,
    ← fromSpec_comp_eq (pullback.fst f f ≫ f) (Scheme.OrderedAffineCover.isAffineOpen_inter (pullback.fst f f ≫ f) 𝒲 s),
    IsAffineOpen.isoSpec_inv_ι_assoc]

variable {T : Type u} [CommRing T] (π : T' →+* T)
  {A₀ : Scheme.{u}} (f₀ : A₀ ⟶ Spec (CommRingCat.of T)) (L₀ : RelativeGroupLaw T f₀) (g : A₀ ⟶ A)

theorem chart_comp_eq_mod' (hπ : Function.Surjective π) (hker : IsNilpotent (RingHom.ker π))
    (hg : IsPullback g f₀ f (Spec.map (CommRingCat.ofHom π)))
    (hmμ : ∀ i, morphismRestrict (pullback.lift (pullback.fst f₀ f₀ ≫ g) (pullback.snd f₀ f₀ ≫ g)
              (by rw [Category.assoc, Category.assoc, hg.w, ← Category.assoc, ← Category.assoc, pullback.condition])) (𝒲.U i) ≫ m i
        = ((pullback.lift (pullback.fst f₀ f₀ ≫ g) (pullback.snd f₀ f₀ ≫ g)
              (by rw [Category.assoc, Category.assoc, hg.w, ← Category.assoc, ← Category.assoc, pullback.condition])) ⁻¹ᵁ (𝒲.U i)).ι ≫
          (L₀.mul (pullback.fst f₀ f₀ ≫ f₀) ⟨pullback.fst f₀ f₀, rfl⟩ ⟨pullback.snd f₀ f₀, pullback.condition.symm⟩).1 ≫ g)
    {n : ℕ} (s : 𝒲.Idx n) (x y : 𝒲.ι) (hx : 𝒲.inter s ≤ 𝒲.U x) (hy : 𝒲.inter s ≤ 𝒲.U y) :
    letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter s)
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk ((RingHom.ker π).map (algebraMap T' Γ(pullback f f, 𝒲.inter s))))) ≫
        ((Scheme.OrderedAffineCover.isAffineOpen_inter (pullback.fst f f ≫ f) 𝒲 s).isoSpec.inv ≫ (pullback f f).homOfLE hx ≫ m x)
      = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk ((RingHom.ker π).map (algebraMap T' Γ(pullback f f, 𝒲.inter s))))) ≫
        ((Scheme.OrderedAffineCover.isAffineOpen_inter (pullback.fst f f ≫ f) 𝒲 s).isoSpec.inv ≫ (pullback f f).homOfLE hy ≫ m y) := by
  set μ := pullback.lift (pullback.fst f₀ f₀ ≫ g) (pullback.snd f₀ f₀ ≫ g)
    (by rw [Category.assoc, Category.assoc, hg.w, ← Category.assoc, ← Category.assoc, pullback.condition]) with hμdef
  have key : ∀ (x : 𝒲.ι) (hx : 𝒲.inter s ≤ 𝒲.U x), (μ ∣_ 𝒲.inter s) ≫ (pullback f f).homOfLE hx ≫ m x
      = (μ ⁻¹ᵁ 𝒲.inter s).ι ≫
        (L₀.mul (pullback.fst f₀ f₀ ≫ f₀) ⟨pullback.fst f₀ f₀, rfl⟩ ⟨pullback.snd f₀ f₀, pullback.condition.symm⟩).1 ≫ g := by
    intro x hx
    have hres : (μ ∣_ 𝒲.inter s) ≫ (pullback f f).homOfLE hx
        = (pullback f₀ f₀).homOfLE (μ.preimage_mono hx) ≫ (μ ∣_ 𝒲.U x) := by
      rw [← cancel_mono (𝒲.U x).ι, Category.assoc, Scheme.homOfLE_ι, morphismRestrict_ι, Category.assoc,
        morphismRestrict_ι, Scheme.homOfLE_ι_assoc]
    rw [← Category.assoc, hres, Category.assoc, hmμ x, Scheme.homOfLE_ι_assoc]
  exact specMap_mk_comp_isoSpec_inv_comp_eq π hπ hker (pullback.fst f f ≫ f) (pullback.fst f₀ f₀ ≫ f₀) μ
    (isPullback_productLift f π f₀ g hg) (Scheme.OrderedAffineCover.isAffineOpen_inter (pullback.fst f f ≫ f) 𝒲 s)
    _ _ ((key x hx).trans (key y hy).symm)

end ChartsGen

end K2alphaO1

namespace K2alphaBody

theorem exists_pointDerivations_pi {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R] (ev : R →+* k)
    {W : Type w} [AddCommGroup W] [Module k W]
    {S : Type x} (M : S → Type y) (N : S → Type z)
    [∀ s, AddCommGroup (M s)] [∀ s, Module k (M s)] [∀ s, AddCommGroup (N s)] [∀ s, Module k (N s)]
    (L : ∀ s, M s →ₗ[k] N s) (δ : ∀ s, ↥(Algebra.PointDerivations k R ev (W →ₗ[k] M s))) :
    ∃ c : ↥(Algebra.PointDerivations k R ev (W →ₗ[k] (∀ s, N s))),
      ∀ (a : R) (ω : W) (s : S), (c : R →ₗ[k] (W →ₗ[k] (∀ s, N s))) a ω s = L s ((δ s : R →ₗ[k] (W →ₗ[k] M s)) a ω) := by
  let cξ : R → (W →ₗ[k] (∀ s, N s)) := fun a => LinearMap.pi (fun s => (L s).comp ((δ s : R →ₗ[k] (W →ₗ[k] M s)) a))
  have cξ_apply : ∀ a ω s, cξ a ω s = L s ((δ s : R →ₗ[k] (W →ₗ[k] M s)) a ω) := fun a ω s => rfl
  let clin : R →ₗ[k] (W →ₗ[k] (∀ s, N s)) :=
    { toFun := cξ
      map_add' := fun a a' => by
        ext ω s
        rw [LinearMap.add_apply, Pi.add_apply, cξ_apply, cξ_apply, cξ_apply, map_add, LinearMap.add_apply, map_add]
      map_smul' := fun r a => by
        ext ω s
        rw [LinearMap.smul_apply, Pi.smul_apply, cξ_apply, cξ_apply, map_smul, LinearMap.smul_apply, RingHom.id_apply, map_smul] }
  have hcder : clin ∈ Algebra.PointDerivations k R ev (W →ₗ[k] (∀ s, N s)) := by
    intro a a'
    ext ω s
    show cξ (a * a') ω s = _
    rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply]
    show cξ (a * a') ω s = _ • cξ a' ω s + _ • cξ a ω s
    rw [cξ_apply, cξ_apply, cξ_apply, (δ s).2 a a', LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      map_add, map_smul, map_smul]
  exact ⟨⟨clin, hcder⟩, fun a ω s => cξ_apply a ω s⟩

theorem sum_three_coords_eq_zero
    {T' : Type u} [CommRing T'] [IsLocalRing T'] [IsArtinianRing T']
    (I : Ideal T') (hI : I ≤ maximalIdeal T') (hsmall : I * maximalIdeal T' = ⊥)
    (V : Type u) [AddCommGroup V] [Module (ResidueField T') V] [Module (ResidueField T')ᵐᵒᵖ V]
    [IsCentralScalar (ResidueField T') V] [Module.Finite (ResidueField T') V]
    [Module T' V] [IsScalarTower T' (ResidueField T') V]
    (ι : V →ₗ[T'] T') (hι : Function.Injective ι) (hιI : LinearMap.range ι = Submodule.restrictScalars T' I)
    (C : Type u) [CommRing C] [Algebra T' C] [Module.Flat T' C]
    {Y : Scheme.{u}} (qY : Y ⟶ Spec (CommRingCat.of T'))
    (w : Fin (1 + 2) → (Spec (CommRingCat.of C) ⟶ Y))
    (hw : ∀ i, w i ≫ qY = Spec.map (CommRingCat.ofHom (algebraMap T' C)))
    (hagree : ∀ i j, Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap T' C)))) ≫ w i
      = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap T' C)))) ≫ w j)
    {Ak : Scheme.{u}} (xk : Ak ⟶ Spec (CommRingCat.of (ResidueField T'))) (Lk : RelativeGroupLaw (ResidueField T') xk)
    (ak : Ak ⟶ Y) (hak : IsPullback ak xk qY (Spec.map (CommRingCat.ofHom (residue T'))))
    (Ue : Ak.Opens) (hUe : IsAffineOpen Ue)
    (e₁ : Spec (CommRingCat.of (ResidueField T')) ⟶ (Ue : Scheme.{u})) (he₁ : e₁ ≫ Ue.ι = (Lk.one (𝟙 _)).1)
    (D : Fin (1 + 2) → Γ(Ak, Ue) → (Module.Dual (ResidueField T') V →ₗ[ResidueField T'] (ResidueField T' ⊗[T'] C)))
    (hD : ∀ r : Fin (1 + 2), IsTangentCoordsOfPairAt I V ι C (w (r.succAbove 0)) (w (r.succAbove 1)) xk Lk ak Ue (D r))
    (a : Γ(Ak, Ue)) (ξ : Module.Dual (ResidueField T') V) :
    ∑ r : Fin (1 + 2), ((-1 : ℤ) ^ (r : ℕ)) • D r a ξ = 0 := by
  have hD0 : IsTangentCoordsOfPairAt I V ι C (w 1) (w 2) xk Lk ak Ue (D 0) := hD 0
  have hD1 : IsTangentCoordsOfPairAt I V ι C (w 0) (w 2) xk Lk ak Ue (D 1) := hD 1
  have hD2 : IsTangentCoordsOfPairAt I V ι C (w 0) (w 1) xk Lk ak Ue (D 2) := hD 2
  have hadd := AlgebraicGeometry.SmallExtension.isTangentCoordsOfPairAt_add I hI hsmall V ι hι hιI C qY (w 0) (w 1) (w 2)
    (hw 0) (hw 1) (hw 2) (hagree 0 1) (hagree 1 2) xk Lk ak hak Ue hUe e₁ he₁ (D 2) (D 0) (D 1) hD2 hD0 hD1
  have h3 : D 1 a ξ = D 2 a ξ + D 0 a ξ := by rw [hadd]; rfl
  show ∑ r : Fin 3, ((-1 : ℤ) ^ (r : ℕ)) • D r a ξ = 0
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_zsmul, neg_one_zsmul, h3]
  rw [show ((-1 : ℤ) ^ 2) = 1 by norm_num, one_zsmul]
  abel

theorem coords_restrict_face
    {T' : Type u} [CommRing T'] [IsLocalRing T'] [IsArtinianRing T']
    (I : Ideal T') (hI : I ≤ maximalIdeal T') (hsmall : I * maximalIdeal T' = ⊥)
    (V : Type u) [AddCommGroup V] [Module (ResidueField T') V] [Module (ResidueField T')ᵐᵒᵖ V]
    [IsCentralScalar (ResidueField T') V] [Module.Finite (ResidueField T') V]
    [Module T' V] [IsScalarTower T' (ResidueField T') V]
    (ι : V →ₗ[T'] T') (hι : Function.Injective ι) (hιI : LinearMap.range ι = Submodule.restrictScalars T' I)
    {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of T'))
    [IsSeparated (pullback.fst f f ≫ f)] (𝒲 : (pullback f f).OrderedAffineCover)
    (m : ∀ i : 𝒲.ι, (↑(𝒲.U i) : Scheme.{u}) ⟶ A)
    {Ak : Scheme.{u}} (fk : Ak ⟶ Spec (CommRingCat.of (ResidueField T'))) (Lk : RelativeGroupLaw (ResidueField T') fk)
    (ak : Ak ⟶ A) (Ue : Ak.Opens)
    (t : 𝒲.Idx (1 + 1)) (r : Fin (1 + 2))
    (hflat : letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter t); Module.Flat T' Γ(pullback f f, 𝒲.inter t))
    (δr : letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter (𝒲.face t r))
      Γ(Ak, Ue) → (Module.Dual (ResidueField T') V →ₗ[ResidueField T'] (ResidueField T' ⊗[T'] Γ(pullback f f, 𝒲.inter (𝒲.face t r)))))
    (hδr : letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter (𝒲.face t r))
      IsTangentCoordsOfPairAt I V ι Γ(pullback f f, 𝒲.inter (𝒲.face t r))
        ((Scheme.OrderedAffineCover.isAffineOpen_inter (pullback.fst f f ≫ f) 𝒲 (𝒲.face t r)).isoSpec.inv ≫
          (pullback f f).homOfLE (𝒲.inter_le (𝒲.face t r) 0) ≫ m ((𝒲.face t r).1 0))
        ((Scheme.OrderedAffineCover.isAffineOpen_inter (pullback.fst f f ≫ f) 𝒲 (𝒲.face t r)).isoSpec.inv ≫
          (pullback f f).homOfLE (𝒲.inter_le (𝒲.face t r) 1) ≫ m ((𝒲.face t r).1 1))
        fk Lk ak Ue δr) :
    letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter t)
    letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter (𝒲.face t r))
    IsTangentCoordsOfPairAt I V ι Γ(pullback f f, 𝒲.inter t)
      ((Scheme.OrderedAffineCover.isAffineOpen_inter (pullback.fst f f ≫ f) 𝒲 t).isoSpec.inv ≫
          (pullback f f).homOfLE (𝒲.inter_le t (r.succAbove 0)) ≫ m (t.1 (r.succAbove 0)))
      ((Scheme.OrderedAffineCover.isAffineOpen_inter (pullback.fst f f ≫ f) 𝒲 t).isoSpec.inv ≫
          (pullback f f).homOfLE (𝒲.inter_le t (r.succAbove 1)) ≫ m (t.1 (r.succAbove 1)))
      fk Lk ak Ue
      (fun a => (Algebra.TensorProduct.map (AlgHom.id (ResidueField T') (ResidueField T'))
          (restrictAlgHom (pullback.fst f f ≫ f) (𝒲.inter_le_inter_face t r))).toLinearMap ∘ₗ δr a) := by
  letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter t)
  letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter (𝒲.face t r))
  haveI := hflat
  have h := AlgebraicGeometry.SmallExtension.isTangentCoordsOfPairAt_comp_of_flat I hI hsmall V ι hι hιI
    Γ(pullback f f, 𝒲.inter (𝒲.face t r)) Γ(pullback f f, 𝒲.inter t)
    (restrictAlgHom (pullback.fst f f ≫ f) (𝒲.inter_le_inter_face t r)) _ _ fk Lk ak Ue _ hδr
  have hw : ∀ i : Fin (0 + 1 + 1),
      Spec.map (CommRingCat.ofHom (restrictAlgHom (pullback.fst f f ≫ f) (𝒲.inter_le_inter_face t r)).toRingHom) ≫
        ((Scheme.OrderedAffineCover.isAffineOpen_inter (pullback.fst f f ≫ f) 𝒲 (𝒲.face t r)).isoSpec.inv ≫
          (pullback f f).homOfLE (𝒲.inter_le (𝒲.face t r) i) ≫ m ((𝒲.face t r).1 i))
        = (Scheme.OrderedAffineCover.isAffineOpen_inter (pullback.fst f f ≫ f) 𝒲 t).isoSpec.inv ≫
          (pullback f f).homOfLE (𝒲.inter_le t (r.succAbove i)) ≫ m (t.1 (r.succAbove i)) := by
    intro i
    rw [← Category.assoc ((Scheme.OrderedAffineCover.isAffineOpen_inter (pullback.fst f f ≫ f) 𝒲 t).isoSpec.inv),
      ← K2alphaO1.specMap_restrict_isoSpec_inv_homOfLE f 𝒲 t r i]
    try simp only [Category.assoc]
    rfl
  rw [hw 0, hw 1] at h
  exact h

theorem main
    (T' T : Type u) [CommRing T'] [IsLocalRing T'] [IsArtinianRing T']
    [CommRing T] (π : T' →+* T) (hπ : Function.Surjective π) (hker : IsNilpotent (RingHom.ker π))
    (hsmall : RingHom.ker π * maximalIdeal T' = ⊥)
    {A₀ : Scheme.{u}} (f₀ : A₀ ⟶ Spec (CommRingCat.of T)) (L₀ : RelativeGroupLaw T f₀) (hc₀ : L₀.IsCommutative)
    (h₀ : AbelianSchemePropertyBundle T f₀)
    {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of T')) (hs : Smooth f) (hp : IsProper f)
    (g : A₀ ⟶ A) (hg : IsPullback g f₀ f (Spec.map (CommRingCat.ofHom π)))
    (e : SchemeHomOver (𝟙 (Spec (CommRingCat.of T'))) f)
    (he : Spec.map (CommRingCat.ofHom π) ≫ e.1 = (L₀.one (𝟙 (Spec (CommRingCat.of T)))).1 ≫ g)

    (hI : RingHom.ker π ≤ maximalIdeal T')
    (ρ : T →+* ResidueField T') (hρ : ρ.comp π = residue T')
    (V : Type u) [AddCommGroup V] [Module (ResidueField T') V] [Module.Finite (ResidueField T') V]
    [Module T' V] [IsScalarTower T' (ResidueField T') V]
    [Module (ResidueField T')ᵐᵒᵖ V] [IsCentralScalar (ResidueField T') V]
    (ι : V →ₗ[T'] T') (hι : Function.Injective ι)
    (hιI : LinearMap.range ι = Submodule.restrictScalars T' (RingHom.ker π))

    [IsSeparated (pullback.fst f f ≫ f)]
    (𝒲 : (pullback f f).OrderedAffineCover)
    (m : ∀ i : 𝒲.ι, (↑(𝒲.U i) : Scheme.{u}) ⟶ A)
    (hmf : ∀ i, m i ≫ f = (𝒲.U i).ι ≫ pullback.fst f f ≫ f)
    (hmμ : ∀ i, morphismRestrict (pullback.lift (pullback.fst f₀ f₀ ≫ g) (pullback.snd f₀ f₀ ≫ g)
              (by rw [Category.assoc, Category.assoc, hg.w, ← Category.assoc, ← Category.assoc, pullback.condition])) (𝒲.U i) ≫ m i
        = ((pullback.lift (pullback.fst f₀ f₀ ≫ g) (pullback.snd f₀ f₀ ≫ g)
              (by rw [Category.assoc, Category.assoc, hg.w, ← Category.assoc, ← Category.assoc, pullback.condition])) ⁻¹ᵁ (𝒲.U i)).ι ≫
          (L₀.mul (pullback.fst f₀ f₀ ≫ f₀) ⟨pullback.fst f₀ f₀, rfl⟩ ⟨pullback.snd f₀ f₀, pullback.condition.symm⟩).1 ≫ g)

    {Ak : Scheme.{u}} (fk : Ak ⟶ Spec (CommRingCat.of (ResidueField T'))) (Lk : RelativeGroupLaw (ResidueField T') fk)
    (i₀ : Ak ⟶ A₀) (hi₀ : IsPullback i₀ fk f₀ (Spec.map (CommRingCat.ofHom ρ)))
    (Ue : Ak.Opens) (hUe : IsAffineOpen Ue)
    (e₁ : Spec (CommRingCat.of (ResidueField T')) ⟶ (Ue : Scheme.{u})) (he₁ : e₁ ≫ Ue.ι = (Lk.one (𝟙 _)).1)

    {Pk : Scheme.{u}} (bk : Pk ⟶ pullback f f) [IsAffineHom bk] (yk : Pk ⟶ Spec (CommRingCat.of (ResidueField T')))
    (hbk : IsPullback bk yk (pullback.fst f f ≫ f) (Spec.map (CommRingCat.ofHom (residue T'))))
    (σ : ∀ {n : ℕ} (s : 𝒲.Idx n),
      letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter s)
      ((ResidueField T') ⊗[T'] Γ(pullback f f, 𝒲.inter s)) ≃+* Γ(Pk, (𝒲.comap bk).inter s))
    (hσ₁ : ∀ {n : ℕ} (s : 𝒲.Idx n) (x : Γ(pullback f f, 𝒲.inter s)),
      letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter s)
      σ s ((1 : ResidueField T') ⊗ₜ[T'] x) =
        (Pk.presheaf.map (homOfLE (𝒲.comap_inter_le bk s)).op).hom ((bk.app (𝒲.inter s)).hom x))
    (hσ₂ : ∀ {n : ℕ} (s : 𝒲.Idx n) (a : ResidueField T'),
      letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter s)
      letI := algebraOfHom yk ((𝒲.comap bk).inter s)
      σ s (a ⊗ₜ[T'] (1 : Γ(pullback f f, 𝒲.inter s))) = algebraMap (ResidueField T') Γ(Pk, (𝒲.comap bk).inter s) a)

    (p₁ p₂ : Pk ⟶ Ak)
    (hp₁ : p₁ ≫ i₀ ≫ g = bk ≫ pullback.fst f f) (hp₁k : p₁ ≫ fk = yk)
    (hp₂ : p₂ ≫ i₀ ≫ g = bk ≫ pullback.snd f f) (hp₂k : p₂ ≫ fk = yk)
    (hPk : IsPullback p₁ p₂ fk fk)
    (ek : Spec (CommRingCat.of (ResidueField T')) ⟶ Ak)
    (hek : ek ≫ i₀ ≫ g = Spec.map (CommRingCat.ofHom (residue T')) ≫ e.1) (hekk : ek ≫ fk = 𝟙 _)
    (iX : Ak ⟶ Pk) [IsClosedImmersion iX] (hiX₁ : iX ≫ p₁ = 𝟙 Ak) (hiX₂ : iX ≫ p₂ = fk ≫ ek)
    (hiXP : iX ≫ bk = (i₀ ≫ g) ≫ pullback.lift (𝟙 A) (f ≫ e.1) (by rw [Category.id_comp, Category.assoc, e.2, Category.comp_id]))
    (iY : Ak ⟶ Pk) [IsClosedImmersion iY] (hiY₁ : iY ≫ p₁ = fk ≫ ek) (hiY₂ : iY ≫ p₂ = 𝟙 Ak)
    (hiYP : iY ≫ bk = (i₀ ≫ g) ≫ pullback.lift (f ≫ e.1) (𝟙 A) (by rw [Category.id_comp, Category.assoc, e.2, Category.comp_id]))
 :
    letI := algebraOfHom fk Ue
    ∃ c : ↥(Algebra.PointDerivations (ResidueField T') Γ(Ak, Ue)
          ((Ue.topIso.inv ≫ e₁.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of (ResidueField T'))).hom).hom)
          (Module.Dual (ResidueField T') V →ₗ[ResidueField T'] (OModulePresheaf.unit (p₁ ≫ fk)).cochain (𝒲.comap bk) 1)),
      (∀ s : 𝒲.Idx 1,
        letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter s)
        ∃ cs : Γ(Ak, Ue) → (Module.Dual (ResidueField T') V →ₗ[ResidueField T'] ((ResidueField T') ⊗[T'] Γ(pullback f f, 𝒲.inter s))),
          IsTangentCoordsOfPairAt (RingHom.ker π) V ι Γ(pullback f f, 𝒲.inter s)
            ((Scheme.OrderedAffineCover.isAffineOpen_inter (pullback.fst f f ≫ f) 𝒲 s).isoSpec.inv ≫
              (pullback f f).homOfLE (𝒲.inter_le s 0) ≫ m (s.1 0))
            ((Scheme.OrderedAffineCover.isAffineOpen_inter (pullback.fst f f ≫ f) 𝒲 s).isoSpec.inv ≫
              (pullback f f).homOfLE (𝒲.inter_le s 1) ≫ m (s.1 1))
            fk Lk (i₀ ≫ g) Ue cs ∧
          ∀ (a : Γ(Ak, Ue)) (ξ : Module.Dual (ResidueField T') V), σ s (cs a ξ) = c.1 a ξ s) ∧
      (∀ (a : Γ(Ak, Ue)) (ξ : Module.Dual (ResidueField T') V),
        (OModulePresheaf.unit (p₁ ≫ fk)).d (𝒲.comap bk) 1 (c.1 a ξ) = 0) ∧
      (∀ (a : Γ(Ak, Ue)) (ξ : Module.Dual (ResidueField T') V),
        ∃ b : (OModulePresheaf.unit fk).cochain ((𝒲.comap bk).comap iX) 0,
          (OModulePresheaf.unit fk).d ((𝒲.comap bk).comap iX) 0 b = fun t =>
            (Ak.presheaf.map (homOfLE ((𝒲.comap bk).comap_inter_le iX t)).op).hom
              ((iX.app ((𝒲.comap bk).inter t)).hom (c.1 a ξ t))) ∧
      (∀ (a : Γ(Ak, Ue)) (ξ : Module.Dual (ResidueField T') V),
        ∃ b : (OModulePresheaf.unit fk).cochain ((𝒲.comap bk).comap iY) 0,
          (OModulePresheaf.unit fk).d ((𝒲.comap bk).comap iY) 0 b = fun t =>
            (Ak.presheaf.map (homOfLE ((𝒲.comap bk).comap_inter_le iY t)).op).hom
              ((iY.app ((𝒲.comap bk).inter t)).hom (c.1 a ξ t))) := by
  classical

  have slot_flat : ∀ {n : ℕ} (s : 𝒲.Idx n),
      letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter s)
      Module.Flat T' Γ(pullback f f, 𝒲.inter s) := fun s => K2alphaO1.flat_sections f 𝒲 hs s
  have slot_over : ∀ {n : ℕ} (s : 𝒲.Idx n) (x : 𝒲.ι) (hx : 𝒲.inter s ≤ 𝒲.U x),
      letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter s)
      ((Scheme.OrderedAffineCover.isAffineOpen_inter (pullback.fst f f ≫ f) 𝒲 s).isoSpec.inv ≫
          (pullback f f).homOfLE hx ≫ m x) ≫ f
        = Spec.map (CommRingCat.ofHom (algebraMap T' Γ(pullback f f, 𝒲.inter s))) :=
    fun s x hx => K2alphaO1.chart_comp_eq' f 𝒲 m hmf s x hx
  have slot_agree : ∀ {n : ℕ} (s : 𝒲.Idx n) (x y : 𝒲.ι) (hx : 𝒲.inter s ≤ 𝒲.U x) (hy : 𝒲.inter s ≤ 𝒲.U y),
      letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter s)
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk ((RingHom.ker π).map (algebraMap T' Γ(pullback f f, 𝒲.inter s))))) ≫
          ((Scheme.OrderedAffineCover.isAffineOpen_inter (pullback.fst f f ≫ f) 𝒲 s).isoSpec.inv ≫ (pullback f f).homOfLE hx ≫ m x)
        = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk ((RingHom.ker π).map (algebraMap T' Γ(pullback f f, 𝒲.inter s))))) ≫
          ((Scheme.OrderedAffineCover.isAffineOpen_inter (pullback.fst f f ≫ f) 𝒲 s).isoSpec.inv ≫ (pullback f f).homOfLE hy ≫ m y) :=
    fun s x y hx hy => K2alphaO1.chart_comp_eq_mod' f 𝒲 m π f₀ L₀ g hπ hker hg hmμ s x y hx hy

  have hak : IsPullback (i₀ ≫ g) fk f (Spec.map (CommRingCat.ofHom (residue T'))) := by
    have := hi₀.paste_horiz hg
    rwa [← Spec.map_comp, ← CommRingCat.ofHom_comp, hρ] at this

  have hδ : ∀ s : 𝒲.Idx 1,
      letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter s)
      letI := algebraOfHom fk Ue
      ∃ δ : ↥(Algebra.PointDerivations (ResidueField T') Γ(Ak, Ue)
          ((Ue.topIso.inv ≫ e₁.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of (ResidueField T'))).hom).hom)
          (Module.Dual (ResidueField T') V →ₗ[ResidueField T'] (ResidueField T' ⊗[T'] Γ(pullback f f, 𝒲.inter s)))),
        IsTangentCoordsOfPairAt (RingHom.ker π) V ι Γ(pullback f f, 𝒲.inter s)
          ((Scheme.OrderedAffineCover.isAffineOpen_inter (pullback.fst f f ≫ f) 𝒲 s).isoSpec.inv ≫
            (pullback f f).homOfLE (𝒲.inter_le s 0) ≫ m (s.1 0))
          ((Scheme.OrderedAffineCover.isAffineOpen_inter (pullback.fst f f ≫ f) 𝒲 s).isoSpec.inv ≫
            (pullback f f).homOfLE (𝒲.inter_le s 1) ≫ m (s.1 1))
          fk Lk (i₀ ≫ g) Ue (fun a => δ.1 a) := by
    intro s
    letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter s)
    haveI := slot_flat s
    exact AlgebraicGeometry.SmallExtension.exists_pointDerivations_isTangentCoordsOfPairAt_of_flat
      (RingHom.ker π) hI hsmall V ι hι hιI Γ(pullback f f, 𝒲.inter s) f
      _ (slot_over s (s.1 0) (𝒲.inter_le s 0)) _ (slot_over s (s.1 1) (𝒲.inter_le s 1))
      (slot_agree s (s.1 0) (s.1 1) (𝒲.inter_le s 0) (𝒲.inter_le s 1))
      fk Lk (i₀ ≫ g) hak Ue hUe e₁ he₁
  choose δ hδ using hδ

  subst hp₁k

  have σlin : ∀ (n : ℕ) (s : 𝒲.Idx n),
      letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter s)
      ∃ L : ((ResidueField T') ⊗[T'] Γ(pullback f f, 𝒲.inter s)) →ₗ[ResidueField T']
          (OModulePresheaf.unit (p₁ ≫ fk)).obj ((𝒲.comap bk).inter s), ∀ x, L x = σ s x := by
    intro n s
    letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter s)
    letI := algebraOfHom (p₁ ≫ fk) ((𝒲.comap bk).inter s)
    refine ⟨{ toFun := fun x => σ s x, map_add' := fun x y => map_add (σ s) x y, map_smul' := fun r x => ?_ }, fun x => rfl⟩
    show σ s (r • x) = r • σ s x
    rw [Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, map_mul,
      hσ₂ s r, ← Algebra.smul_def]
  choose σL hσL using σlin
  have hσsmul : ∀ (n : ℕ) (s : 𝒲.Idx n) (r : ResidueField T')
      (x : letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter s); (ResidueField T') ⊗[T'] Γ(pullback f f, 𝒲.inter s)),
      letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter s)
      σ s (r • x) = (r • (show (OModulePresheaf.unit (p₁ ≫ fk)).obj ((𝒲.comap bk).inter s) from σ s x)) := by
    intro n s r x
    rw [← hσL, ← hσL, map_smul]

  letI := algebraOfHom fk Ue
  obtain ⟨c, hc0⟩ := exists_pointDerivations_pi
    ((Ue.topIso.inv ≫ e₁.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of (ResidueField T'))).hom).hom)
    (fun s : 𝒲.Idx 1 => letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter s)
      (ResidueField T') ⊗[T'] Γ(pullback f f, 𝒲.inter s))
    (fun s : 𝒲.Idx 1 => (OModulePresheaf.unit (p₁ ≫ fk)).obj ((𝒲.comap bk).inter s))
    (fun s => σL 1 s) (fun s => δ s)
  have hc1 : ∀ a ξ s, c.1 a ξ s = σ s ((δ s).1 a ξ) := fun a ξ s => (hc0 a ξ s).trans (hσL 1 s _)

  have hO1 : (∀ s : 𝒲.Idx 1,
        letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter s)
        ∃ cs : Γ(Ak, Ue) → (Module.Dual (ResidueField T') V →ₗ[ResidueField T'] ((ResidueField T') ⊗[T'] Γ(pullback f f, 𝒲.inter s))),
          IsTangentCoordsOfPairAt (RingHom.ker π) V ι Γ(pullback f f, 𝒲.inter s)
            ((Scheme.OrderedAffineCover.isAffineOpen_inter (pullback.fst f f ≫ f) 𝒲 s).isoSpec.inv ≫
              (pullback f f).homOfLE (𝒲.inter_le s 0) ≫ m (s.1 0))
            ((Scheme.OrderedAffineCover.isAffineOpen_inter (pullback.fst f f ≫ f) 𝒲 s).isoSpec.inv ≫
              (pullback f f).homOfLE (𝒲.inter_le s 1) ≫ m (s.1 1))
            fk Lk (i₀ ≫ g) Ue cs ∧
          ∀ (a : Γ(Ak, Ue)) (ξ : Module.Dual (ResidueField T') V), σ s (cs a ξ) = c.1 a ξ s) := by
    intro s
    exact ⟨fun a => (δ s).1 a, hδ s, fun a ξ => (hc1 a ξ s).symm⟩

  have hO2 : ∀ (a : Γ(Ak, Ue)) (ξ : Module.Dual (ResidueField T') V),
      (OModulePresheaf.unit (p₁ ≫ fk)).d (𝒲.comap bk) 1 (c.1 a ξ) = 0 := by
    intro a ξ
    funext t
    rw [OModulePresheaf.d_apply, Pi.zero_apply]
    letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter t)

    let w : Fin (1 + 2) → (Spec (CommRingCat.of Γ(pullback f f, 𝒲.inter t)) ⟶ A) := fun x =>
      (Scheme.OrderedAffineCover.isAffineOpen_inter (pullback.fst f f ≫ f) 𝒲 t).isoSpec.inv ≫
        (pullback f f).homOfLE (𝒲.inter_le t x) ≫ m (t.1 x)

    let D : ∀ r : Fin (1 + 2), Γ(Ak, Ue) → (Module.Dual (ResidueField T') V →ₗ[ResidueField T']
        ((ResidueField T') ⊗[T'] Γ(pullback f f, 𝒲.inter t))) := fun r a' =>
      letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter (𝒲.face t r))
      (Algebra.TensorProduct.map (AlgHom.id (ResidueField T') (ResidueField T'))
          (restrictAlgHom (pullback.fst f f ≫ f) (𝒲.inter_le_inter_face t r))).toLinearMap ∘ₗ (δ (𝒲.face t r)).1 a'
    have hD : ∀ r : Fin (1 + 2), IsTangentCoordsOfPairAt (RingHom.ker π) V ι Γ(pullback f f, 𝒲.inter t)
        (w (r.succAbove 0)) (w (r.succAbove 1)) fk Lk (i₀ ≫ g) Ue (D r) := fun r =>
      coords_restrict_face (RingHom.ker π) hI hsmall V ι hι hιI f 𝒲 m fk Lk (i₀ ≫ g) Ue t r (slot_flat t)
        (fun a' => (δ (𝒲.face t r)).1 a') (hδ (𝒲.face t r))
    have hsum : ∑ r : Fin (1 + 2), ((-1 : ℤ) ^ (r : ℕ)) • D r a ξ = 0 :=
      sum_three_coords_eq_zero (RingHom.ker π) hI hsmall V ι hι hιI Γ(pullback f f, 𝒲.inter t) f w
        (fun i => slot_over t (t.1 i) (𝒲.inter_le t i)) (fun i j => slot_agree t (t.1 i) (t.1 j) (𝒲.inter_le t i) (𝒲.inter_le t j))
        fk Lk (i₀ ≫ g) hak Ue hUe e₁ he₁ D hD a ξ

    have hterm : ∀ r : Fin (1 + 2),
        (OModulePresheaf.unit (p₁ ≫ fk)).res ((𝒲.comap bk).inter_le_inter_face t r) (c.1 a ξ ((𝒲.comap bk).face t r))
          = σ t (D r a ξ) := by
      intro r
      show (Pk.presheaf.map (homOfLE ((𝒲.comap bk).inter_le_inter_face t r)).op).hom (c.1 a ξ (𝒲.face t r)) = _
      rw [hc1]
      exact (K2alphaO1.sigma_restrict f 𝒲 bk σ (p₁ ≫ fk) hσ₁ hσ₂ t r _).symm
    calc ∑ r : Fin (1 + 2), ((-1 : ℤ) ^ (r : ℕ)) •
            (OModulePresheaf.unit (p₁ ≫ fk)).res ((𝒲.comap bk).inter_le_inter_face t r) (c.1 a ξ ((𝒲.comap bk).face t r))
        = ∑ r : Fin (1 + 2), ((-1 : ℤ) ^ (r : ℕ)) • σ t (D r a ξ) := Finset.sum_congr rfl (fun r _ => by rw [hterm]; rfl)
      _ = σ t (∑ r : Fin (1 + 2), ((-1 : ℤ) ^ (r : ℕ)) • D r a ξ) := by
            rw [map_sum]; refine Finset.sum_congr rfl (fun r _ => ?_); rw [map_zsmul]
      _ = 0 := by rw [hsum, map_zero]

  have hO3 := GoodReductionJacobian.RelativeGroupLaw.exists_d_comap_slice_eq_of_obstruction_cocycle_anyResidueField
    T' T π hπ hker hsmall f₀ L₀ hc₀ h₀ f hs hp g hg e he hI ρ hρ V ι hι hιI 𝒲 m hmf hmμ fk Lk i₀ hi₀ Ue hUe e₁ he₁
    bk (p₁ ≫ fk) hbk σ hσ₁ hσ₂ p₁ p₂ hp₁ rfl hp₂ hp₂k hPk ek hek hekk iX hiX₁ hiX₂ hiXP iY hiY₁ hiY₂ hiYP c hO1
  exact ⟨c, hO1, hO2, hO3.1, hO3.2⟩

end K2alphaBody

theorem solution
    (T' T : Type u) [CommRing T'] [IsLocalRing T'] [IsArtinianRing T']
    [CommRing T] (π : T' →+* T) (hπ : Function.Surjective π) (hker : IsNilpotent (RingHom.ker π))
    (hsmall : RingHom.ker π * maximalIdeal T' = ⊥)
    {A₀ : Scheme.{u}} (f₀ : A₀ ⟶ Spec (CommRingCat.of T)) (L₀ : RelativeGroupLaw T f₀) (hc₀ : L₀.IsCommutative)
    (h₀ : AbelianSchemePropertyBundle T f₀)
    {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of T')) (hs : Smooth f) (hp : IsProper f)
    (g : A₀ ⟶ A) (hg : IsPullback g f₀ f (Spec.map (CommRingCat.ofHom π)))
    (e : SchemeHomOver (𝟙 (Spec (CommRingCat.of T'))) f)
    (he : Spec.map (CommRingCat.ofHom π) ≫ e.1 = (L₀.one (𝟙 (Spec (CommRingCat.of T)))).1 ≫ g)

    (hI : RingHom.ker π ≤ maximalIdeal T')
    (ρ : T →+* ResidueField T') (hρ : ρ.comp π = residue T')
    (V : Type u) [AddCommGroup V] [Module (ResidueField T') V] [Module.Finite (ResidueField T') V]
    [Module T' V] [IsScalarTower T' (ResidueField T') V]
    [Module (ResidueField T')ᵐᵒᵖ V] [IsCentralScalar (ResidueField T') V]
    (ι : V →ₗ[T'] T') (hι : Function.Injective ι)
    (hιI : LinearMap.range ι = Submodule.restrictScalars T' (RingHom.ker π))

    [IsSeparated (pullback.fst f f ≫ f)]
    (𝒲 : (pullback f f).OrderedAffineCover)
    (m : ∀ i : 𝒲.ι, (↑(𝒲.U i) : Scheme.{u}) ⟶ A)
    (hmf : ∀ i, m i ≫ f = (𝒲.U i).ι ≫ pullback.fst f f ≫ f)
    (hmμ : ∀ i, morphismRestrict (pullback.lift (pullback.fst f₀ f₀ ≫ g) (pullback.snd f₀ f₀ ≫ g)
              (by rw [Category.assoc, Category.assoc, hg.w, ← Category.assoc, ← Category.assoc, pullback.condition])) (𝒲.U i) ≫ m i
        = ((pullback.lift (pullback.fst f₀ f₀ ≫ g) (pullback.snd f₀ f₀ ≫ g)
              (by rw [Category.assoc, Category.assoc, hg.w, ← Category.assoc, ← Category.assoc, pullback.condition])) ⁻¹ᵁ (𝒲.U i)).ι ≫
          (L₀.mul (pullback.fst f₀ f₀ ≫ f₀) ⟨pullback.fst f₀ f₀, rfl⟩ ⟨pullback.snd f₀ f₀, pullback.condition.symm⟩).1 ≫ g)

    {Ak : Scheme.{u}} (fk : Ak ⟶ Spec (CommRingCat.of (ResidueField T'))) (Lk : RelativeGroupLaw (ResidueField T') fk)
    (i₀ : Ak ⟶ A₀) (hi₀ : IsPullback i₀ fk f₀ (Spec.map (CommRingCat.ofHom ρ)))
    (Ue : Ak.Opens) (hUe : IsAffineOpen Ue)
    (e₁ : Spec (CommRingCat.of (ResidueField T')) ⟶ (Ue : Scheme.{u})) (he₁ : e₁ ≫ Ue.ι = (Lk.one (𝟙 _)).1)

    {Pk : Scheme.{u}} (bk : Pk ⟶ pullback f f) [IsAffineHom bk] (yk : Pk ⟶ Spec (CommRingCat.of (ResidueField T')))
    (hbk : IsPullback bk yk (pullback.fst f f ≫ f) (Spec.map (CommRingCat.ofHom (residue T'))))
    (σ : ∀ {n : ℕ} (s : 𝒲.Idx n),
      letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter s)
      ((ResidueField T') ⊗[T'] Γ(pullback f f, 𝒲.inter s)) ≃+* Γ(Pk, (𝒲.comap bk).inter s))
    (hσ₁ : ∀ {n : ℕ} (s : 𝒲.Idx n) (x : Γ(pullback f f, 𝒲.inter s)),
      letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter s)
      σ s ((1 : ResidueField T') ⊗ₜ[T'] x) =
        (Pk.presheaf.map (homOfLE (𝒲.comap_inter_le bk s)).op).hom ((bk.app (𝒲.inter s)).hom x))
    (hσ₂ : ∀ {n : ℕ} (s : 𝒲.Idx n) (a : ResidueField T'),
      letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter s)
      letI := algebraOfHom yk ((𝒲.comap bk).inter s)
      σ s (a ⊗ₜ[T'] (1 : Γ(pullback f f, 𝒲.inter s))) = algebraMap (ResidueField T') Γ(Pk, (𝒲.comap bk).inter s) a)

    (p₁ p₂ : Pk ⟶ Ak)
    (hp₁ : p₁ ≫ i₀ ≫ g = bk ≫ pullback.fst f f) (hp₁k : p₁ ≫ fk = yk)
    (hp₂ : p₂ ≫ i₀ ≫ g = bk ≫ pullback.snd f f) (hp₂k : p₂ ≫ fk = yk)
    (hPk : IsPullback p₁ p₂ fk fk)
    (ek : Spec (CommRingCat.of (ResidueField T')) ⟶ Ak)
    (hek : ek ≫ i₀ ≫ g = Spec.map (CommRingCat.ofHom (residue T')) ≫ e.1) (hekk : ek ≫ fk = 𝟙 _)
    (iX : Ak ⟶ Pk) [IsClosedImmersion iX] (hiX₁ : iX ≫ p₁ = 𝟙 Ak) (hiX₂ : iX ≫ p₂ = fk ≫ ek)
    (hiXP : iX ≫ bk = (i₀ ≫ g) ≫ pullback.lift (𝟙 A) (f ≫ e.1) (by rw [Category.id_comp, Category.assoc, e.2, Category.comp_id]))
    (iY : Ak ⟶ Pk) [IsClosedImmersion iY] (hiY₁ : iY ≫ p₁ = fk ≫ ek) (hiY₂ : iY ≫ p₂ = 𝟙 Ak)
    (hiYP : iY ≫ bk = (i₀ ≫ g) ≫ pullback.lift (f ≫ e.1) (𝟙 A) (by rw [Category.id_comp, Category.assoc, e.2, Category.comp_id])) :
    letI := algebraOfHom fk Ue
    ∃ c : ↥(Algebra.PointDerivations (ResidueField T') Γ(Ak, Ue)
          ((Ue.topIso.inv ≫ e₁.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of (ResidueField T'))).hom).hom)
          (Module.Dual (ResidueField T') V →ₗ[ResidueField T'] (OModulePresheaf.unit (p₁ ≫ fk)).cochain (𝒲.comap bk) 1)),
      (∀ s : 𝒲.Idx 1,
        letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter s)
        ∃ cs : Γ(Ak, Ue) → (Module.Dual (ResidueField T') V →ₗ[ResidueField T'] ((ResidueField T') ⊗[T'] Γ(pullback f f, 𝒲.inter s))),
          IsTangentCoordsOfPairAt (RingHom.ker π) V ι Γ(pullback f f, 𝒲.inter s)
            ((Scheme.OrderedAffineCover.isAffineOpen_inter (pullback.fst f f ≫ f) 𝒲 s).isoSpec.inv ≫
              (pullback f f).homOfLE (𝒲.inter_le s 0) ≫ m (s.1 0))
            ((Scheme.OrderedAffineCover.isAffineOpen_inter (pullback.fst f f ≫ f) 𝒲 s).isoSpec.inv ≫
              (pullback f f).homOfLE (𝒲.inter_le s 1) ≫ m (s.1 1))
            fk Lk (i₀ ≫ g) Ue cs ∧
          ∀ (a : Γ(Ak, Ue)) (ξ : Module.Dual (ResidueField T') V), σ s (cs a ξ) = c.1 a ξ s) ∧
      (∀ (a : Γ(Ak, Ue)) (ξ : Module.Dual (ResidueField T') V),
        (OModulePresheaf.unit (p₁ ≫ fk)).d (𝒲.comap bk) 1 (c.1 a ξ) = 0) ∧
      (∀ (a : Γ(Ak, Ue)) (ξ : Module.Dual (ResidueField T') V),
        ∃ b : (OModulePresheaf.unit fk).cochain ((𝒲.comap bk).comap iX) 0,
          (OModulePresheaf.unit fk).d ((𝒲.comap bk).comap iX) 0 b = fun t =>
            (Ak.presheaf.map (homOfLE ((𝒲.comap bk).comap_inter_le iX t)).op).hom
              ((iX.app ((𝒲.comap bk).inter t)).hom (c.1 a ξ t))) ∧
      (∀ (a : Γ(Ak, Ue)) (ξ : Module.Dual (ResidueField T') V),
        ∃ b : (OModulePresheaf.unit fk).cochain ((𝒲.comap bk).comap iY) 0,
          (OModulePresheaf.unit fk).d ((𝒲.comap bk).comap iY) 0 b = fun t =>
            (Ak.presheaf.map (homOfLE ((𝒲.comap bk).comap_inter_le iY t)).op).hom
              ((iY.app ((𝒲.comap bk).inter t)).hom (c.1 a ξ t))) :=
  K2alphaBody.main T' T π hπ hker hsmall f₀ L₀ hc₀ h₀ f hs hp g hg e he hI ρ hρ V ι hι hιI 𝒲 m hmf hmμ fk Lk i₀ hi₀ Ue hUe e₁ he₁
    bk yk hbk σ hσ₁ hσ₂ p₁ p₂ hp₁ hp₁k hp₂ hp₂k hPk ek hek hekk iX hiX₁ hiX₂ hiXP iY hiY₁ hiY₂ hiYP
end S_GoodReductionJacobian_RelativeGroupLaw_exists_pointDerivations_obstruction_cocycle_of_local_lifts_anyResidueField
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian IsLocalRing TensorProduct
  AlgebraicGeometry.SmallExtension Scheme.TwoAffineOpenCover

universe u

theorem GoodReductionJacobian.RelativeGroupLaw.exists_pointDerivations_obstruction_cocycle_of_local_lifts_anyResidueField
    (T' T : Type u) [CommRing T'] [IsLocalRing T'] [IsArtinianRing T']
    [CommRing T] (π : T' →+* T) (hπ : Function.Surjective π) (hker : IsNilpotent (RingHom.ker π))
    (hsmall : RingHom.ker π * maximalIdeal T' = ⊥)
    {A₀ : Scheme.{u}} (f₀ : A₀ ⟶ Spec (CommRingCat.of T)) (L₀ : RelativeGroupLaw T f₀) (hc₀ : L₀.IsCommutative)
    (h₀ : AbelianSchemePropertyBundle T f₀)
    {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of T')) (hs : Smooth f) (hp : IsProper f)
    (g : A₀ ⟶ A) (hg : IsPullback g f₀ f (Spec.map (CommRingCat.ofHom π)))
    (e : SchemeHomOver (𝟙 (Spec (CommRingCat.of T'))) f)
    (he : Spec.map (CommRingCat.ofHom π) ≫ e.1 = (L₀.one (𝟙 (Spec (CommRingCat.of T)))).1 ≫ g)

    (hI : RingHom.ker π ≤ maximalIdeal T')
    (ρ : T →+* ResidueField T') (hρ : ρ.comp π = residue T')
    (V : Type u) [AddCommGroup V] [Module (ResidueField T') V] [Module.Finite (ResidueField T') V]
    [Module T' V] [IsScalarTower T' (ResidueField T') V]
    [Module (ResidueField T')ᵐᵒᵖ V] [IsCentralScalar (ResidueField T') V]
    (ι : V →ₗ[T'] T') (hι : Function.Injective ι)
    (hιI : LinearMap.range ι = Submodule.restrictScalars T' (RingHom.ker π))

    [IsSeparated (pullback.fst f f ≫ f)]
    (𝒲 : (pullback f f).OrderedAffineCover)
    (m : ∀ i : 𝒲.ι, (↑(𝒲.U i) : Scheme.{u}) ⟶ A)
    (hmf : ∀ i, m i ≫ f = (𝒲.U i).ι ≫ pullback.fst f f ≫ f)
    (hmμ : ∀ i, morphismRestrict (pullback.lift (pullback.fst f₀ f₀ ≫ g) (pullback.snd f₀ f₀ ≫ g)
              (by rw [Category.assoc, Category.assoc, hg.w, ← Category.assoc, ← Category.assoc, pullback.condition])) (𝒲.U i) ≫ m i
        = ((pullback.lift (pullback.fst f₀ f₀ ≫ g) (pullback.snd f₀ f₀ ≫ g)
              (by rw [Category.assoc, Category.assoc, hg.w, ← Category.assoc, ← Category.assoc, pullback.condition])) ⁻¹ᵁ (𝒲.U i)).ι ≫
          (L₀.mul (pullback.fst f₀ f₀ ≫ f₀) ⟨pullback.fst f₀ f₀, rfl⟩ ⟨pullback.snd f₀ f₀, pullback.condition.symm⟩).1 ≫ g)

    {Ak : Scheme.{u}} (fk : Ak ⟶ Spec (CommRingCat.of (ResidueField T'))) (Lk : RelativeGroupLaw (ResidueField T') fk)
    (i₀ : Ak ⟶ A₀) (hi₀ : IsPullback i₀ fk f₀ (Spec.map (CommRingCat.ofHom ρ)))
    (Ue : Ak.Opens) (hUe : IsAffineOpen Ue)
    (e₁ : Spec (CommRingCat.of (ResidueField T')) ⟶ (Ue : Scheme.{u})) (he₁ : e₁ ≫ Ue.ι = (Lk.one (𝟙 _)).1)

    {Pk : Scheme.{u}} (bk : Pk ⟶ pullback f f) [IsAffineHom bk] (yk : Pk ⟶ Spec (CommRingCat.of (ResidueField T')))
    (hbk : IsPullback bk yk (pullback.fst f f ≫ f) (Spec.map (CommRingCat.ofHom (residue T'))))
    (σ : ∀ {n : ℕ} (s : 𝒲.Idx n),
      letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter s)
      ((ResidueField T') ⊗[T'] Γ(pullback f f, 𝒲.inter s)) ≃+* Γ(Pk, (𝒲.comap bk).inter s))
    (hσ₁ : ∀ {n : ℕ} (s : 𝒲.Idx n) (x : Γ(pullback f f, 𝒲.inter s)),
      letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter s)
      σ s ((1 : ResidueField T') ⊗ₜ[T'] x) =
        (Pk.presheaf.map (homOfLE (𝒲.comap_inter_le bk s)).op).hom ((bk.app (𝒲.inter s)).hom x))
    (hσ₂ : ∀ {n : ℕ} (s : 𝒲.Idx n) (a : ResidueField T'),
      letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter s)
      letI := algebraOfHom yk ((𝒲.comap bk).inter s)
      σ s (a ⊗ₜ[T'] (1 : Γ(pullback f f, 𝒲.inter s))) = algebraMap (ResidueField T') Γ(Pk, (𝒲.comap bk).inter s) a)

    (p₁ p₂ : Pk ⟶ Ak)
    (hp₁ : p₁ ≫ i₀ ≫ g = bk ≫ pullback.fst f f) (hp₁k : p₁ ≫ fk = yk)
    (hp₂ : p₂ ≫ i₀ ≫ g = bk ≫ pullback.snd f f) (hp₂k : p₂ ≫ fk = yk)
    (hPk : IsPullback p₁ p₂ fk fk)
    (ek : Spec (CommRingCat.of (ResidueField T')) ⟶ Ak)
    (hek : ek ≫ i₀ ≫ g = Spec.map (CommRingCat.ofHom (residue T')) ≫ e.1) (hekk : ek ≫ fk = 𝟙 _)
    (iX : Ak ⟶ Pk) [IsClosedImmersion iX] (hiX₁ : iX ≫ p₁ = 𝟙 Ak) (hiX₂ : iX ≫ p₂ = fk ≫ ek)
    (hiXP : iX ≫ bk = (i₀ ≫ g) ≫ pullback.lift (𝟙 A) (f ≫ e.1) (by rw [Category.id_comp, Category.assoc, e.2, Category.comp_id]))
    (iY : Ak ⟶ Pk) [IsClosedImmersion iY] (hiY₁ : iY ≫ p₁ = fk ≫ ek) (hiY₂ : iY ≫ p₂ = 𝟙 Ak)
    (hiYP : iY ≫ bk = (i₀ ≫ g) ≫ pullback.lift (f ≫ e.1) (𝟙 A) (by rw [Category.id_comp, Category.assoc, e.2, Category.comp_id])) :
    letI := algebraOfHom fk Ue
    ∃ c : ↥(Algebra.PointDerivations (ResidueField T') Γ(Ak, Ue)
          ((Ue.topIso.inv ≫ e₁.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of (ResidueField T'))).hom).hom)
          (Module.Dual (ResidueField T') V →ₗ[ResidueField T'] (OModulePresheaf.unit (p₁ ≫ fk)).cochain (𝒲.comap bk) 1)),
      (∀ s : 𝒲.Idx 1,
        letI := algebraOfHom (pullback.fst f f ≫ f) (𝒲.inter s)
        ∃ cs : Γ(Ak, Ue) → (Module.Dual (ResidueField T') V →ₗ[ResidueField T'] ((ResidueField T') ⊗[T'] Γ(pullback f f, 𝒲.inter s))),
          IsTangentCoordsOfPairAt (RingHom.ker π) V ι Γ(pullback f f, 𝒲.inter s)
            ((Scheme.OrderedAffineCover.isAffineOpen_inter (pullback.fst f f ≫ f) 𝒲 s).isoSpec.inv ≫
              (pullback f f).homOfLE (𝒲.inter_le s 0) ≫ m (s.1 0))
            ((Scheme.OrderedAffineCover.isAffineOpen_inter (pullback.fst f f ≫ f) 𝒲 s).isoSpec.inv ≫
              (pullback f f).homOfLE (𝒲.inter_le s 1) ≫ m (s.1 1))
            fk Lk (i₀ ≫ g) Ue cs ∧
          ∀ (a : Γ(Ak, Ue)) (ξ : Module.Dual (ResidueField T') V), σ s (cs a ξ) = c.1 a ξ s) ∧
      (∀ (a : Γ(Ak, Ue)) (ξ : Module.Dual (ResidueField T') V),
        (OModulePresheaf.unit (p₁ ≫ fk)).d (𝒲.comap bk) 1 (c.1 a ξ) = 0) ∧
      (∀ (a : Γ(Ak, Ue)) (ξ : Module.Dual (ResidueField T') V),
        ∃ b : (OModulePresheaf.unit fk).cochain ((𝒲.comap bk).comap iX) 0,
          (OModulePresheaf.unit fk).d ((𝒲.comap bk).comap iX) 0 b = fun t =>
            (Ak.presheaf.map (homOfLE ((𝒲.comap bk).comap_inter_le iX t)).op).hom
              ((iX.app ((𝒲.comap bk).inter t)).hom (c.1 a ξ t))) ∧
      (∀ (a : Γ(Ak, Ue)) (ξ : Module.Dual (ResidueField T') V),
        ∃ b : (OModulePresheaf.unit fk).cochain ((𝒲.comap bk).comap iY) 0,
          (OModulePresheaf.unit fk).d ((𝒲.comap bk).comap iY) 0 b = fun t =>
            (Ak.presheaf.map (homOfLE ((𝒲.comap bk).comap_inter_le iY t)).op).hom
              ((iY.app ((𝒲.comap bk).inter t)).hom (c.1 a ξ t))) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_pointDerivations_obstruction_cocycle_of_local_lifts_anyResidueField.solution
end
