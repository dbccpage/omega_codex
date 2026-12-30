import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.SectionsTensorBasic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.PullbackLocalSection
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.Functor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.FrameOfPullbackFrame
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.FrameOfLinearCombination
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.FramedPolarisedAbelianScheme
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.ClosedImmersionOfSpan
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CerednikDrinfeld.FakeEllipticCanonicalPolarization
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CoherentCohomology.SpanningSectionsBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.ExistsFrame
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveEmbeddings.MorphismFromSections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.BaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.UnionMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.BaseChange
section
namespace FermatProofs.S_AlgebraicGeometry_isClosedImmersion_of_universallyClosed_of_universallyInjective_of_formallyUnramified

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem solution
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    [UniversallyClosed f] [UniversallyInjective f] [LocallyOfFiniteType f] [FormallyUnramified f] :
    IsClosedImmersion f := by
  have hsurj : Surjective (pullback.diagonal f) := (UniversallyInjective.iff_diagonal f).mp inferInstance
  have hdiag : IsIso (pullback.diagonal f) :=
    (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance, hsurj⟩
  have hmono : Mono f := (pullback.isIso_diagonal_iff f).mp hdiag
  have : IsProper f := {}
  have : LocallyQuasiFinite f := inferInstance
  have : IsFinite f := IsFinite.of_isProper_of_locallyQuasiFinite f
  exact (IsClosedImmersion.iff_isFinite_and_mono f).mpr ⟨this, hmono⟩
end S_AlgebraicGeometry_isClosedImmersion_of_universallyClosed_of_universallyInjective_of_formallyUnramified
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.isClosedImmersion_of_universallyClosed_of_universallyInjective_of_formallyUnramified
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    [UniversallyClosed f] [UniversallyInjective f] [LocallyOfFiniteType f] [FormallyUnramified f] :
    IsClosedImmersion f := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_isClosedImmersion_of_universallyClosed_of_universallyInjective_of_formallyUnramified.solution
end
section
namespace FermatProofs.S_Algebra_FormallyUnramified_of_forall_isAlgClosed_formallyUnramified_tensorProduct_map

set_option autoImplicit false

universe u

open TensorProduct

namespace Alpha1rSol

theorem subsingleton_baseChange_kaehler
    {S : Type u} [CommRing S] {A B : Type u} [CommRing A] [CommRing B]
    [Algebra S A] [Algebra S B] [Algebra A B] [IsScalarTower S A B]
    (k : Type u) [Field k] [Algebra S k]
    (h : (Algebra.TensorProduct.map (IsScalarTower.toAlgHom S A B) (AlgHom.id S k)).toRingHom.FormallyUnramified) :
    Subsingleton ((B ⊗[S] k) ⊗[B] Ω[B⁄A]) := by
  let f := Algebra.TensorProduct.map (IsScalarTower.toAlgHom S A B) (AlgHom.id S k)
  letI : Algebra (A ⊗[S] k) (B ⊗[S] k) := f.toRingHom.toAlgebra
  haveI : IsScalarTower A (A ⊗[S] k) (B ⊗[S] k) :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := A ⊗[S] k) (A := B ⊗[S] k) (fun a => by
    rw [RingHom.algebraMap_toAlgebra]
    show algebraMap A (B ⊗[S] k) a = f (algebraMap A (A ⊗[S] k) a)
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply]
    show algebraMap A B a ⊗ₜ[S] (1 : k) = f (a ⊗ₜ 1)
    rw [Algebra.TensorProduct.map_tmul]
    rfl)
  haveI : Algebra.IsPushout A (A ⊗[S] k) B (B ⊗[S] k) := by
    refine (Algebra.IsPushout.tensorProduct_tensorProduct S k A B ?_).symm
    ext x
    show f ((1 : A) ⊗ₜ[S] x) = (1 : B) ⊗ₜ[S] x
    rw [Algebra.TensorProduct.map_tmul, map_one]
    rfl
  haveI : Algebra.FormallyUnramified (A ⊗[S] k) (B ⊗[S] k) := h
  haveI : Subsingleton Ω[(B ⊗[S] k)⁄(A ⊗[S] k)] := Algebra.FormallyUnramified.subsingleton_kaehlerDifferential
  exact (KaehlerDifferential.tensorKaehlerEquiv A (A ⊗[S] k) B (B ⊗[S] k)).toEquiv.subsingleton

theorem subsingleton_tensor_of_subsingleton_baseChange
    {S : Type u} [CommRing S] {B : Type u} [CommRing B] [Algebra S B]
    (k : Type u) [Field k] [Algebra S k] [Algebra B k] [IsScalarTower S B k]
    (M : Type*) [AddCommGroup M] [Module B M] [h : Subsingleton ((B ⊗[S] k) ⊗[B] M)] :
    Subsingleton (k ⊗[B] M) := by
  let ψ : B ⊗[S] k →ₐ[S] k := Algebra.TensorProduct.lift (IsScalarTower.toAlgHom S B k) (AlgHom.id S k)
    (fun _ _ => Commute.all _ _)
  letI : Algebra (B ⊗[S] k) k := ψ.toRingHom.toAlgebra
  haveI : IsScalarTower B (B ⊗[S] k) k :=
    IsScalarTower.of_algebraMap_eq (R := B) (S := B ⊗[S] k) (A := k) (fun b => by
    rw [RingHom.algebraMap_toAlgebra]
    show algebraMap B k b = ψ (b ⊗ₜ 1)
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    rfl)
  exact (TensorProduct.AlgebraTensorModule.cancelBaseChange B (B ⊗[S] k) k k M).symm.toEquiv.subsingleton

theorem subsingleton_tensor_of_field_ext
    {B : Type u} [CommRing B] (κ : Type u) [Field κ] [Algebra B κ] (k : Type u) [Field k] [Algebra κ k] [Algebra B k]
    [IsScalarTower B κ k] (M : Type*) [AddCommGroup M] [Module B M] [h : Subsingleton (k ⊗[B] M)] :
    Subsingleton (κ ⊗[B] M) := by
  haveI : Subsingleton (k ⊗[κ] (κ ⊗[B] M)) :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange B κ k k M).toEquiv.subsingleton
  exact (Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right κ k).mp this

theorem not_mem_support_of_subsingleton_quotient_tensor
    {B : Type u} [CommRing B] (M : Type*) [AddCommGroup M] [Module B M] [Module.Finite B M]
    (m : Ideal B) [hm : m.IsMaximal] [h : Subsingleton ((B ⧸ m) ⊗[B] M)] :
    (⟨m, hm.isPrime⟩ : PrimeSpectrum B) ∉ Module.support B M := by
  have hsub : Subsingleton (M ⧸ (m • (⊤ : Submodule B M))) :=
    (TensorProduct.quotTensorEquivQuotSMul M m).symm.toEquiv.subsingleton
  have htop : m • (⊤ : Submodule B M) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    exact (Submodule.Quotient.mk_eq_zero _).mp (Subsingleton.elim _ _)
  obtain ⟨r, hr1, hr⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul m (⊤ : Submodule B M)
    Module.Finite.fg_top (by rw [htop])
  rw [Module.mem_support_iff_of_finite]
  intro hle
  have hrann : r ∈ Module.annihilator B M := by
    rw [Module.mem_annihilator]
    intro x; exact hr x trivial
  have hrm : r ∈ m := hle hrann
  have : (1 : B) ∈ m := by
    have := m.sub_mem hrm hr1
    rwa [sub_sub_cancel] at this
  exact hm.ne_top ((Ideal.eq_top_iff_one _).mpr this)

end Alpha1rSol

open Alpha1rSol in
theorem solution
    {S : Type u} [CommRing S] {A B : Type u} [CommRing A] [CommRing B]
    [Algebra S A] [Algebra S B] [Algebra A B] [IsScalarTower S A B] [Algebra.FiniteType S B]
    (h : ∀ (k : Type u) [Field k] [IsAlgClosed k] [Algebra S k],
      (Algebra.TensorProduct.map (IsScalarTower.toAlgHom S A B) (AlgHom.id S k)).toRingHom.FormallyUnramified) :
    Algebra.FormallyUnramified A B := by
  classical
  haveI : Algebra.FiniteType A B := Algebra.FiniteType.of_restrictScalars_finiteType S A B
  haveI : Module.Finite B Ω[B⁄A] := inferInstance
  suffices hs : Subsingleton Ω[B⁄A] from ⟨hs⟩
  rw [← Module.support_eq_empty_iff (R := B), Set.eq_empty_iff_forall_notMem]
  intro p hp
  obtain ⟨m, hm, hpm⟩ := Ideal.exists_le_maximal p.asIdeal p.isPrime.ne_top
  haveI := hm
  have hmsupp : (⟨m, hm.isPrime⟩ : PrimeSpectrum B) ∈ Module.support B Ω[B⁄A] := Module.mem_support_mono hpm hp

  letI : Field (B ⧸ m) := Ideal.Quotient.field m
  haveI : Subsingleton ((B ⊗[S] AlgebraicClosure (B ⧸ m)) ⊗[B] Ω[B⁄A]) :=
    subsingleton_baseChange_kaehler (AlgebraicClosure (B ⧸ m)) (h (AlgebraicClosure (B ⧸ m)))
  haveI : Subsingleton (AlgebraicClosure (B ⧸ m) ⊗[B] Ω[B⁄A]) :=
    subsingleton_tensor_of_subsingleton_baseChange (S := S) (AlgebraicClosure (B ⧸ m)) Ω[B⁄A]
  haveI : Subsingleton ((B ⧸ m) ⊗[B] Ω[B⁄A]) := subsingleton_tensor_of_field_ext (B ⧸ m) (AlgebraicClosure (B ⧸ m)) Ω[B⁄A]
  exact not_mem_support_of_subsingleton_quotient_tensor Ω[B⁄A] m hmsupp
end S_Algebra_FormallyUnramified_of_forall_isAlgClosed_formallyUnramified_tensorProduct_map
end FermatProofs
end
section

set_option autoImplicit false

universe u

open TensorProduct

theorem Algebra.FormallyUnramified.of_forall_isAlgClosed_formallyUnramified_tensorProduct_map
    {S : Type u} [CommRing S] {A B : Type u} [CommRing A] [CommRing B]
    [Algebra S A] [Algebra S B] [Algebra A B] [IsScalarTower S A B] [Algebra.FiniteType S B]
    (h : ∀ (k : Type u) [Field k] [IsAlgClosed k] [Algebra S k],
      (Algebra.TensorProduct.map (IsScalarTower.toAlgHom S A B) (AlgHom.id S k)).toRingHom.FormallyUnramified) :
    Algebra.FormallyUnramified A B := by p2m_exact_reverting @_root_.FermatProofs.S_Algebra_FormallyUnramified_of_forall_isAlgClosed_formallyUnramified_tensorProduct_map.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_formallyUnramified_of_forall_geometricFibre_formallyUnramified

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

namespace Alpha1Sol

lemma appLE_congr_hom {X₁ X₂ : Scheme.{u}} {f g : X₁ ⟶ X₂} (hfg : f = g) (U : X₂.Opens) (V : X₁.Opens)
    (e : V ≤ f ⁻¹ᵁ U) : f.appLE U V e = g.appLE U V (hfg ▸ e) := by
  subst hfg; rfl

lemma ringHom_ext_tmul {R A B C : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing C] [Algebra R A] [Algebra R B]
    {f g : A ⊗[R] B →+* C} (h : ∀ a b, f (a ⊗ₜ b) = g (a ⊗ₜ b)) : f = g := by
  refine RingHom.ext fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul a b => exact h a b
  | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem fibre_step
    {S : Type u} [CommRing S] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of S)) (q : Y ⟶ Spec (CommRingCat.of S)) (φ : X ⟶ Y) (hφ : φ ≫ q = p)
    (U : Y.affineOpens) (V : X.affineOpens) (e : (V : X.Opens) ≤ φ ⁻¹ᵁ (U : Y.Opens))
    (k : Type u) [Field k] [Algebra S k]
    (X' Y' : Scheme.{u}) (p' : X' ⟶ Spec (CommRingCat.of k)) (q' : Y' ⟶ Spec (CommRingCat.of k))
    (φ' : X' ⟶ Y') (iX : X' ⟶ X) (iY : Y' ⟶ Y)
    (hX : IsPullback iX p' p (Spec.map (CommRingCat.ofHom (algebraMap S k))))
    (hY : IsPullback iY q' q (Spec.map (CommRingCat.ofHom (algebraMap S k))))
    (hq' : φ' ≫ q' = p') (hcomm : iX ≫ φ = φ' ≫ iY) [FormallyUnramified φ'] :
    letI : Algebra S (Y.presheaf.obj (Opposite.op U.1)) :=
      ((q.appLE ⊤ U.1 le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom).toAlgebra
    letI : Algebra S (X.presheaf.obj (Opposite.op V.1)) :=
      ((p.appLE ⊤ V.1 le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom).toAlgebra
    letI : Algebra (Y.presheaf.obj (Opposite.op U.1)) (X.presheaf.obj (Opposite.op V.1)) := (φ.appLE U V e).hom.toAlgebra
    ∀ [IsScalarTower S (Y.presheaf.obj (Opposite.op U.1)) (X.presheaf.obj (Opposite.op V.1))],
    (Algebra.TensorProduct.map (IsScalarTower.toAlgHom S (Y.presheaf.obj (Opposite.op U.1)) (X.presheaf.obj (Opposite.op V.1))) (AlgHom.id S k)).toRingHom.FormallyUnramified := by
  letI : Algebra S (Y.presheaf.obj (Opposite.op U.1)) :=
    ((q.appLE ⊤ U.1 le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom).toAlgebra
  letI : Algebra S (X.presheaf.obj (Opposite.op V.1)) :=
    ((p.appLE ⊤ V.1 le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom).toAlgebra
  letI : Algebra (Y.presheaf.obj (Opposite.op U.1)) (X.presheaf.obj (Opposite.op V.1)) := (φ.appLE U V e).hom.toAlgebra
  intro _
  let sk : CommRingCat.of S ⟶ CommRingCat.of k := CommRingCat.ofHom (algebraMap S k)

  haveI : IsAffineHom iX := MorphismProperty.IsStableUnderBaseChange.of_isPullback hX.flip inferInstance
  haveI : IsAffineHom iY := MorphismProperty.IsStableUnderBaseChange.of_isPullback hY.flip inferInstance
  have hV' : IsAffineOpen (iX ⁻¹ᵁ V.1) := V.2.preimage iX
  have hU' : IsAffineOpen (iY ⁻¹ᵁ U.1) := U.2.preimage iY
  have hV'eq : iX ⁻¹ᵁ V.1 = iX ⁻¹ᵁ V.1 ⊓ p' ⁻¹ᵁ ⊤ := by simp
  have hU'eq : iY ⁻¹ᵁ U.1 = iY ⁻¹ᵁ U.1 ⊓ q' ⁻¹ᵁ ⊤ := by simp
  have e' : iX ⁻¹ᵁ V.1 ≤ φ' ⁻¹ᵁ (iY ⁻¹ᵁ U.1) := by
    intro x hx
    show (φ' ≫ iY).base x ∈ (U.1 : Set Y)
    rw [← hcomm]
    exact e hx

  have hfu : (φ'.appLE (iY ⁻¹ᵁ U.1) (iX ⁻¹ᵁ V.1) e').hom.FormallyUnramified :=
    HasRingHomProperty.appLE (P := @FormallyUnramified) φ' inferInstance ⟨_, hU'⟩ ⟨_, hV'⟩ e'

  have sqX := (isIso_pushoutSection_iff hX (US := ⊤) (UT := ⊤) le_top (le_top : V.1 ≤ p ⁻¹ᵁ ⊤) hV'eq).mp
    (isIso_pushoutSection_of_isAffineOpen hX le_top le_top hV'eq (isAffineOpen_top _) (isAffineOpen_top _) V.2)
  have sqY := (isIso_pushoutSection_iff hY (US := ⊤) (UT := ⊤) le_top (le_top : U.1 ≤ q ⁻¹ᵁ ⊤) hU'eq).mp
    (isIso_pushoutSection_of_isAffineOpen hY le_top le_top hU'eq (isAffineOpen_top _) (isAffineOpen_top _) U.2)

  letI : Algebra (X.presheaf.obj (Opposite.op V.1)) (X'.presheaf.obj (Opposite.op (iX ⁻¹ᵁ V.1))) := (iX.appLE V.1 (iX ⁻¹ᵁ V.1) le_rfl).hom.toAlgebra
  letI : Algebra (Y.presheaf.obj (Opposite.op U.1)) (Y'.presheaf.obj (Opposite.op (iY ⁻¹ᵁ U.1))) := (iY.appLE U.1 (iY ⁻¹ᵁ U.1) le_rfl).hom.toAlgebra
  letI : Algebra k (X'.presheaf.obj (Opposite.op (iX ⁻¹ᵁ V.1))) :=
    ((p'.appLE ⊤ (iX ⁻¹ᵁ V.1) le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom).toAlgebra
  letI : Algebra k (Y'.presheaf.obj (Opposite.op (iY ⁻¹ᵁ U.1))) :=
    ((q'.appLE ⊤ (iY ⁻¹ᵁ U.1) le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom).toAlgebra

  have hsk : (Spec.map sk).appLE ⊤ ⊤ le_top ≫ (Scheme.ΓSpecIso (CommRingCat.of k)).hom =
      (Scheme.ΓSpecIso (CommRingCat.of S)).hom ≫ sk := by
    rw [show (Spec.map sk).appLE ⊤ ⊤ le_top = (Spec.map sk).app ⊤ from (Scheme.Hom.app_eq_appLE (Spec.map sk)).symm]
    exact Scheme.ΓSpecIso_naturality sk

  have sqX' : IsPushout (CommRingCat.ofHom (algebraMap S (X.presheaf.obj (Opposite.op V.1)))) (CommRingCat.ofHom (algebraMap S k))
      (CommRingCat.ofHom (algebraMap (X.presheaf.obj (Opposite.op V.1)) (X'.presheaf.obj (Opposite.op (iX ⁻¹ᵁ V.1))))) (CommRingCat.ofHom (algebraMap k (X'.presheaf.obj (Opposite.op (iX ⁻¹ᵁ V.1))))) := by
    refine sqX.of_iso (Scheme.ΓSpecIso (CommRingCat.of S)) (Iso.refl _) (Scheme.ΓSpecIso (CommRingCat.of k)) (Iso.refl _)
      ?_ hsk ?_ ?_ <;>
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp, RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_comp,
      CommRingCat.ofHom_hom, Iso.hom_inv_id_assoc]
  have sqY' : IsPushout (CommRingCat.ofHom (algebraMap S (Y.presheaf.obj (Opposite.op U.1)))) (CommRingCat.ofHom (algebraMap S k))
      (CommRingCat.ofHom (algebraMap (Y.presheaf.obj (Opposite.op U.1)) (Y'.presheaf.obj (Opposite.op (iY ⁻¹ᵁ U.1))))) (CommRingCat.ofHom (algebraMap k (Y'.presheaf.obj (Opposite.op (iY ⁻¹ᵁ U.1))))) := by
    refine sqY.of_iso (Scheme.ΓSpecIso (CommRingCat.of S)) (Iso.refl _) (Scheme.ΓSpecIso (CommRingCat.of k)) (Iso.refl _)
      ?_ hsk ?_ ?_ <;>
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp, RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_comp,
      CommRingCat.ofHom_hom, Iso.hom_inv_id_assoc]

  letI : Algebra S (X'.presheaf.obj (Opposite.op (iX ⁻¹ᵁ V.1))) := ((algebraMap (X.presheaf.obj (Opposite.op V.1)) (X'.presheaf.obj (Opposite.op (iX ⁻¹ᵁ V.1)))).comp (algebraMap S (X.presheaf.obj (Opposite.op V.1)))).toAlgebra
  letI : Algebra S (Y'.presheaf.obj (Opposite.op (iY ⁻¹ᵁ U.1))) := ((algebraMap (Y.presheaf.obj (Opposite.op U.1)) (Y'.presheaf.obj (Opposite.op (iY ⁻¹ᵁ U.1)))).comp (algebraMap S (Y.presheaf.obj (Opposite.op U.1)))).toAlgebra
  haveI : IsScalarTower S (X.presheaf.obj (Opposite.op V.1)) (X'.presheaf.obj (Opposite.op (iX ⁻¹ᵁ V.1))) := IsScalarTower.of_algebraMap_eq (R := S) (S := (X.presheaf.obj (Opposite.op V.1))) (A := (X'.presheaf.obj (Opposite.op (iX ⁻¹ᵁ V.1)))) (fun _ => rfl)
  haveI : IsScalarTower S (Y.presheaf.obj (Opposite.op U.1)) (Y'.presheaf.obj (Opposite.op (iY ⁻¹ᵁ U.1))) := IsScalarTower.of_algebraMap_eq (R := S) (S := (Y.presheaf.obj (Opposite.op U.1))) (A := (Y'.presheaf.obj (Opposite.op (iY ⁻¹ᵁ U.1)))) (fun _ => rfl)
  haveI : IsScalarTower S k (X'.presheaf.obj (Opposite.op (iX ⁻¹ᵁ V.1))) := IsScalarTower.of_algebraMap_eq (R := S) (S := k) (A := (X'.presheaf.obj (Opposite.op (iX ⁻¹ᵁ V.1)))) (fun s => by
    have := congrArg (fun t => CommRingCat.Hom.hom t s) sqX'.w
    simp at this
    exact this)
  haveI : IsScalarTower S k (Y'.presheaf.obj (Opposite.op (iY ⁻¹ᵁ U.1))) := IsScalarTower.of_algebraMap_eq (R := S) (S := k) (A := (Y'.presheaf.obj (Opposite.op (iY ⁻¹ᵁ U.1)))) (fun s => by
    have := congrArg (fun t => CommRingCat.Hom.hom t s) sqY'.w
    simp at this
    exact this)
  haveI hPB : Algebra.IsPushout S (X.presheaf.obj (Opposite.op V.1)) k (X'.presheaf.obj (Opposite.op (iX ⁻¹ᵁ V.1))) := CommRingCat.isPushout_iff_isPushout.mp sqX'
  haveI hPA : Algebra.IsPushout S (Y.presheaf.obj (Opposite.op U.1)) k (Y'.presheaf.obj (Opposite.op (iY ⁻¹ᵁ U.1))) := CommRingCat.isPushout_iff_isPushout.mp sqY'
  let eB := Algebra.IsPushout.equiv S (X.presheaf.obj (Opposite.op V.1)) k (X'.presheaf.obj (Opposite.op (iX ⁻¹ᵁ V.1)))
  let eA := Algebra.IsPushout.equiv S (Y.presheaf.obj (Opposite.op U.1)) k (Y'.presheaf.obj (Opposite.op (iY ⁻¹ᵁ U.1)))

  have F1 : ∀ a : (Y.presheaf.obj (Opposite.op U.1)), (φ'.appLE (iY ⁻¹ᵁ U.1) (iX ⁻¹ᵁ V.1) e').hom ((iY.appLE U.1 (iY ⁻¹ᵁ U.1) le_rfl).hom a) =
      (iX.appLE V.1 (iX ⁻¹ᵁ V.1) le_rfl).hom ((φ.appLE U V e).hom a) := by
    intro a
    have h1 := Scheme.Hom.appLE_comp_appLE φ' iY U.1 (iY ⁻¹ᵁ U.1) (iX ⁻¹ᵁ V.1) le_rfl e'
    have h2 := Scheme.Hom.appLE_comp_appLE iX φ U.1 V.1 (iX ⁻¹ᵁ V.1) e le_rfl
    rw [appLE_congr_hom hcomm] at h2
    have := congrArg (fun t => CommRingCat.Hom.hom t a) (h1.trans h2.symm)
    simpa using this
  have F2 : ∀ y, (φ'.appLE (iY ⁻¹ᵁ U.1) (iX ⁻¹ᵁ V.1) e').hom ((q'.appLE ⊤ (iY ⁻¹ᵁ U.1) le_top).hom y) =
      (p'.appLE ⊤ (iX ⁻¹ᵁ V.1) le_top).hom y := by
    intro y
    have h1 := Scheme.Hom.appLE_comp_appLE φ' q' ⊤ (iY ⁻¹ᵁ U.1) (iX ⁻¹ᵁ V.1) le_top e'
    rw [appLE_congr_hom hq'] at h1
    have := congrArg (fun t => CommRingCat.Hom.hom t y) h1
    simpa using this

  have key : (Algebra.TensorProduct.map (IsScalarTower.toAlgHom S (Y.presheaf.obj (Opposite.op U.1)) (X.presheaf.obj (Opposite.op V.1))) (AlgHom.id S k)).toRingHom =
      eB.symm.toRingEquiv.toRingHom.comp ((φ'.appLE (iY ⁻¹ᵁ U.1) (iX ⁻¹ᵁ V.1) e').hom.comp eA.toRingEquiv.toRingHom) := by
    apply ringHom_ext_tmul
    intro a x
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, AlgEquiv.coe_ringEquiv]
    rw [eq_comm, AlgEquiv.symm_apply_eq]
    rw [Algebra.IsPushout.equiv_tmul, Algebra.IsPushout.equiv_tmul, map_mul]
    show _ = (iX.appLE V.1 (iX ⁻¹ᵁ V.1) le_rfl).hom ((φ.appLE U V e).hom a) *
      ((p'.appLE ⊤ (iX ⁻¹ᵁ V.1) le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom x))
    rw [← F1, ← F2]
    rfl
  rw [key]
  exact RingHom.FormallyUnramified.respectsIso.1 _ eB.symm.toRingEquiv
    (RingHom.FormallyUnramified.respectsIso.2 _ eA.toRingEquiv hfu)

end Alpha1Sol

theorem solution
    {S : Type u} [CommRing S] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of S)) [LocallyOfFiniteType p]
    (q : Y ⟶ Spec (CommRingCat.of S))
    (φ : X ⟶ Y) (hφ : φ ≫ q = p)
    (exists_place_above₆ : ∀ (k : Type u) [Field k] [IsAlgClosed k] (sk : S →+* k),
      ∃ (X' Y' : Scheme.{u}) (p' : X' ⟶ Spec (CommRingCat.of k)) (q' : Y' ⟶ Spec (CommRingCat.of k))
        (φ' : X' ⟶ Y') (iX : X' ⟶ X) (iY : Y' ⟶ Y),
        IsPullback iX p' p (Spec.map (CommRingCat.ofHom sk)) ∧
        IsPullback iY q' q (Spec.map (CommRingCat.ofHom sk)) ∧
        φ' ≫ q' = p' ∧ iX ≫ φ = φ' ≫ iY ∧ FormallyUnramified φ') :
    FormallyUnramified φ := by
  rw [HasRingHomProperty.iff_appLE (P := @FormallyUnramified)]
  intro U V e
  letI iA : Algebra S (Y.presheaf.obj (Opposite.op U.1)) :=
    ((q.appLE ⊤ U.1 le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom).toAlgebra
  letI iB : Algebra S (X.presheaf.obj (Opposite.op V.1)) :=
    ((p.appLE ⊤ V.1 le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom).toAlgebra
  letI iAB : Algebra (Y.presheaf.obj (Opposite.op U.1)) (X.presheaf.obj (Opposite.op V.1)) := (φ.appLE U V e).hom.toAlgebra
  haveI : IsScalarTower S (Y.presheaf.obj (Opposite.op U.1)) (X.presheaf.obj (Opposite.op V.1)) :=
    IsScalarTower.of_algebraMap_eq (R := S) (S := Y.presheaf.obj (Opposite.op U.1)) (A := X.presheaf.obj (Opposite.op V.1))
      (fun s => by
        simp only [RingHom.algebraMap_toAlgebra, RingHom.comp_apply]
        show (p.appLE ⊤ V.1 le_top).hom _ = (q.appLE ⊤ U.1 le_top ≫ φ.appLE U V e).hom _
        rw [Scheme.Hom.appLE_comp_appLE, Alpha1Sol.appLE_congr_hom hφ])
  haveI : Algebra.FiniteType S (X.presheaf.obj (Opposite.op V.1)) := by
    have h1 : (p.appLE ⊤ V.1 le_top).hom.FiniteType :=
      HasRingHomProperty.appLE (P := @LocallyOfFiniteType) p inferInstance ⟨⊤, isAffineOpen_top _⟩ V le_top
    have h2 : (Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom.FiniteType :=
      RingHom.FiniteType.of_surjective _ (Scheme.ΓSpecIso (CommRingCat.of S)).symm.commRingCatIsoToRingEquiv.surjective
    exact h1.comp h2
  refine @Algebra.FormallyUnramified.of_forall_isAlgClosed_formallyUnramified_tensorProduct_map S _ _ _ _ _ iA iB iAB _ _ ?_
  intro k _ _ _
  obtain ⟨X', Y', p', q', φ', iX, iY, hX, hY, hq', hcomm, hfu⟩ := exists_place_above₆ k (algebraMap S k)
  exact Alpha1Sol.fibre_step p q φ hφ U V e k X' Y' p' q' φ' iX iY hX hY hq' hcomm
end S_AlgebraicGeometry_formallyUnramified_of_forall_geometricFibre_formallyUnramified
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.formallyUnramified_of_forall_geometricFibre_formallyUnramified
    {S : Type u} [CommRing S] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of S)) [LocallyOfFiniteType p]
    (q : Y ⟶ Spec (CommRingCat.of S))
    (φ : X ⟶ Y) (hφ : φ ≫ q = p)
    (exists_place_above₆ : ∀ (k : Type u) [Field k] [IsAlgClosed k] (sk : S →+* k),
      ∃ (X' Y' : Scheme.{u}) (p' : X' ⟶ Spec (CommRingCat.of k)) (q' : Y' ⟶ Spec (CommRingCat.of k))
        (φ' : X' ⟶ Y') (iX : X' ⟶ X) (iY : Y' ⟶ Y),
        IsPullback iX p' p (Spec.map (CommRingCat.ofHom sk)) ∧
        IsPullback iY q' q (Spec.map (CommRingCat.ofHom sk)) ∧
        φ' ≫ q' = p' ∧ iX ≫ φ = φ' ≫ iY ∧ FormallyUnramified φ') :
    FormallyUnramified φ := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_formallyUnramified_of_forall_geometricFibre_formallyUnramified.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_universallyInjective_of_forall_geometricFibre_universallyInjective

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem solution
    {S : Type u} [CommRing S] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of S)) (q : Y ⟶ Spec (CommRingCat.of S))
    (φ : X ⟶ Y) (hφ : φ ≫ q = p)
    (exists_place_above₆ : ∀ (k : Type u) [Field k] [IsAlgClosed k] (sk : S →+* k),
      ∃ (X' Y' : Scheme.{u}) (p' : X' ⟶ Spec (CommRingCat.of k)) (q' : Y' ⟶ Spec (CommRingCat.of k))
        (φ' : X' ⟶ Y') (iX : X' ⟶ X) (iY : Y' ⟶ Y),
        IsPullback iX p' p (Spec.map (CommRingCat.ofHom sk)) ∧
        IsPullback iY q' q (Spec.map (CommRingCat.ofHom sk)) ∧
        φ' ≫ q' = p' ∧ iX ≫ φ = φ' ≫ iY ∧ UniversallyInjective φ') :
    UniversallyInjective φ := by
  classical
  rw [UniversallyInjective.iff_diagonal]
  refine ⟨fun z => ?_⟩

  let K : Type u := AlgebraicClosure ((pullback φ φ).residueField z)
  obtain ⟨zk, hzk⟩ : ∃ zk : Spec (CommRingCat.of K) ⟶ pullback φ φ, ∀ t : ↥(Spec (CommRingCat.of K)), zk t = z :=
    ⟨Spec.map (CommRingCat.ofHom (algebraMap ((pullback φ φ).residueField z) K)) ≫ (pullback φ φ).fromSpecResidueField z,
      fun t => by
        simp only [Scheme.Hom.comp_apply]
        exact Scheme.fromSpecResidueField_apply z _⟩
  let sk : S →+* K := (Spec.preimage (zk ≫ pullback.fst φ φ ≫ p)).hom
  have hsk : Spec.map (CommRingCat.ofHom sk) = zk ≫ pullback.fst φ φ ≫ p := by
    simp only [sk, CommRingCat.ofHom_hom, Spec.map_preimage]
  obtain ⟨X', Y', p', q', φ', iX, iY, hX, hY, hφ', hcomm, hinj⟩ := exists_place_above₆ K sk

  have h1 : (zk ≫ pullback.fst φ φ) ≫ p = 𝟙 _ ≫ Spec.map (CommRingCat.ofHom sk) := by rw [Category.id_comp, hsk, Category.assoc]
  have hpp : pullback.snd φ φ ≫ p = pullback.fst φ φ ≫ p := by
    rw [← hφ, ← Category.assoc, ← Category.assoc, pullback.condition]
  have h2 : (zk ≫ pullback.snd φ φ) ≫ p = 𝟙 _ ≫ Spec.map (CommRingCat.ofHom sk) := by
    rw [Category.id_comp, hsk, Category.assoc, hpp]
  let x₁ : Spec (CommRingCat.of K) ⟶ X' := hX.lift (zk ≫ pullback.fst φ φ) (𝟙 _) h1
  let x₂ : Spec (CommRingCat.of K) ⟶ X' := hX.lift (zk ≫ pullback.snd φ φ) (𝟙 _) h2
  have hx₁ : x₁ ≫ iX = zk ≫ pullback.fst φ φ := hX.lift_fst _ _ _
  have hx₂ : x₂ ≫ iX = zk ≫ pullback.snd φ φ := hX.lift_fst _ _ _
  have hx₁' : x₁ ≫ p' = 𝟙 _ := hX.lift_snd _ _ _
  have hx₂' : x₂ ≫ p' = 𝟙 _ := hX.lift_snd _ _ _

  have heq : x₁ ≫ φ' = x₂ ≫ φ' := by
    apply hY.hom_ext
    · have h12 : x₁ ≫ φ' ≫ iY = x₂ ≫ φ' ≫ iY := by
        rw [← hcomm, ← Category.assoc, hx₁, ← Category.assoc, hx₂, Category.assoc, Category.assoc, pullback.condition]
      simpa only [Category.assoc] using h12
    · rw [Category.assoc, Category.assoc, hφ', hx₁', hx₂']

  let z' : Spec (CommRingCat.of K) ⟶ pullback φ' φ' := pullback.lift x₁ x₂ heq
  let c : pullback φ' φ' ⟶ pullback φ φ :=
    pullback.lift (pullback.fst φ' φ' ≫ iX) (pullback.snd φ' φ' ≫ iX)
      (by rw [Category.assoc, Category.assoc, hcomm, ← Category.assoc, pullback.condition, Category.assoc])
  have hcz : z' ≫ c = zk := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst, hx₁]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd, hx₂]
  have hcΔ : pullback.diagonal φ' ≫ c = iX ≫ pullback.diagonal φ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.diagonal_fst, Category.id_comp, Category.assoc,
        pullback.diagonal_fst, Category.comp_id]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.diagonal_snd, Category.id_comp, Category.assoc,
        pullback.diagonal_snd, Category.comp_id]

  haveI := hinj
  have hsurj' : Function.Surjective (pullback.diagonal φ') := ((UniversallyInjective.iff_diagonal φ').mp hinj).1
  let t : ↥(Spec (CommRingCat.of K)) := default
  obtain ⟨x', hx'⟩ := hsurj' (z' t)
  refine ⟨iX x', ?_⟩
  have := congrArg (fun ψ => (ψ : pullback φ' φ' ⟶ pullback φ φ) (pullback.diagonal φ' x')) (rfl : c = c)
  calc pullback.diagonal φ (iX x') = (iX ≫ pullback.diagonal φ) x' := by rw [Scheme.Hom.comp_apply]
    _ = (pullback.diagonal φ' ≫ c) x' := by rw [hcΔ]
    _ = c (z' t) := by rw [Scheme.Hom.comp_apply, hx']
    _ = zk t := by rw [← Scheme.Hom.comp_apply, hcz]
    _ = z := hzk t
end S_AlgebraicGeometry_universallyInjective_of_forall_geometricFibre_universallyInjective
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.universallyInjective_of_forall_geometricFibre_universallyInjective
    {S : Type u} [CommRing S] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of S)) (q : Y ⟶ Spec (CommRingCat.of S))
    (φ : X ⟶ Y) (hφ : φ ≫ q = p)
    (exists_place_above₆ : ∀ (k : Type u) [Field k] [IsAlgClosed k] (sk : S →+* k),
      ∃ (X' Y' : Scheme.{u}) (p' : X' ⟶ Spec (CommRingCat.of k)) (q' : Y' ⟶ Spec (CommRingCat.of k))
        (φ' : X' ⟶ Y') (iX : X' ⟶ X) (iY : Y' ⟶ Y),
        IsPullback iX p' p (Spec.map (CommRingCat.ofHom sk)) ∧
        IsPullback iY q' q (Spec.map (CommRingCat.ofHom sk)) ∧
        φ' ≫ q' = p' ∧ iX ≫ φ = φ' ≫ iY ∧ UniversallyInjective φ') :
    UniversallyInjective φ := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_universallyInjective_of_forall_geometricFibre_universallyInjective.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_isClosedImmersion_of_isProper_of_forall_geometricFibre_isClosedImmersion

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem solution
    {S : Type u} [CommRing S] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of S)) [IsProper p]
    (q : Y ⟶ Spec (CommRingCat.of S)) [IsSeparated q]
    (φ : X ⟶ Y) (hφ : φ ≫ q = p)
    (exists_place_above₆ : ∀ (k : Type u) [Field k] [IsAlgClosed k] (sk : S →+* k),
      ∃ (X' Y' : Scheme.{u}) (p' : X' ⟶ Spec (CommRingCat.of k)) (q' : Y' ⟶ Spec (CommRingCat.of k))
        (φ' : X' ⟶ Y') (iX : X' ⟶ X) (iY : Y' ⟶ Y),
        IsPullback iX p' p (Spec.map (CommRingCat.ofHom sk)) ∧
        IsPullback iY q' q (Spec.map (CommRingCat.ofHom sk)) ∧
        φ' ≫ q' = p' ∧ iX ≫ φ = φ' ≫ iY ∧ IsClosedImmersion φ') :
    IsClosedImmersion φ := by
  have hα1 : FormallyUnramified φ :=
    AlgebraicGeometry.formallyUnramified_of_forall_geometricFibre_formallyUnramified p q φ hφ fun k _ _ sk => by
      obtain ⟨X', Y', p', q', φ', iX, iY, h1, h2, h3, h4, h5⟩ := exists_place_above₆ k sk
      exact ⟨X', Y', p', q', φ', iX, iY, h1, h2, h3, h4, inferInstance⟩
  have hα2 : UniversallyInjective φ :=
    AlgebraicGeometry.universallyInjective_of_forall_geometricFibre_universallyInjective p q φ hφ fun k _ _ sk => by
      obtain ⟨X', Y', p', q', φ', iX, iY, h1, h2, h3, h4, h5⟩ := exists_place_above₆ k sk
      exact ⟨X', Y', p', q', φ', iX, iY, h1, h2, h3, h4, inferInstance⟩
  have : UniversallyClosed (φ ≫ q) := by rw [hφ]; infer_instance
  have hUC : UniversallyClosed φ := .of_comp_of_isSeparated φ q
  have : LocallyOfFiniteType (φ ≫ q) := by rw [hφ]; infer_instance
  have hLFT : LocallyOfFiniteType φ := locallyOfFiniteType_of_comp φ q
  exact AlgebraicGeometry.isClosedImmersion_of_universallyClosed_of_universallyInjective_of_formallyUnramified φ
end S_AlgebraicGeometry_isClosedImmersion_of_isProper_of_forall_geometricFibre_isClosedImmersion
end FermatProofs
end
section

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry~isClosedImmersion_of_universallyClosed_of_universallyInjective_of_formallyUnramified"

theorem AlgebraicGeometry.isClosedImmersion_of_isProper_of_forall_geometricFibre_isClosedImmersion
    {S : Type u} [CommRing S] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of S)) [IsProper p]
    (q : Y ⟶ Spec (CommRingCat.of S)) [IsSeparated q]
    (φ : X ⟶ Y) (hφ : φ ≫ q = p)
    (exists_place_above₆ : ∀ (k : Type u) [Field k] [IsAlgClosed k] (sk : S →+* k),
      ∃ (X' Y' : Scheme.{u}) (p' : X' ⟶ Spec (CommRingCat.of k)) (q' : Y' ⟶ Spec (CommRingCat.of k))
        (φ' : X' ⟶ Y') (iX : X' ⟶ X) (iY : Y' ⟶ Y),
        IsPullback iX p' p (Spec.map (CommRingCat.ofHom sk)) ∧
        IsPullback iY q' q (Spec.map (CommRingCat.ofHom sk)) ∧
        φ' ≫ q' = p' ∧ iX ≫ φ = φ' ≫ iY ∧ IsClosedImmersion φ') :
    IsClosedImmersion φ := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_isClosedImmersion_of_isProper_of_forall_geometricFibre_isClosedImmersion.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_isFrameOn_of_forall_geometricFibre_exists_isFrameOn_of_forall_eq_sum_smul_pullbackLocalSection

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace ResidueFieldAlgClosureKernel

lemma ker_algebraMap_algebraicClosure_residueField {S : Type u} [CommRing S] (p : PrimeSpectrum S) :
    RingHom.ker (algebraMap S (AlgebraicClosure p.asIdeal.ResidueField)) = p.asIdeal := by
  rw [IsScalarTower.algebraMap_eq S p.asIdeal.ResidueField (AlgebraicClosure p.asIdeal.ResidueField),
    RingHom.ker_comp_of_injective _ (algebraMap p.asIdeal.ResidueField _).injective]
  exact Ideal.ker_algebraMap_residueField _

end ResidueFieldAlgClosureKernel

theorem solution
    {S : Type u} [CommRing S] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of S))
    (M : X.Modules) (hM : Scheme.Modules.IsInvertible M) {n : ℕ} (σ : Fin n → Γ(M, ⊤))
    (hgen : ∀ (k : Type u) [Field k] [IsAlgClosed k] (sk : S →+* k)
        (x' : ↥(Limits.pullback f (Spec.map (CommRingCat.ofHom sk)))),
        ∃ (t : Γ((Scheme.Modules.pullback (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom sk)))).obj M, ⊤))
          (U' : (Limits.pullback f (Spec.map (CommRingCat.ofHom sk))).Opens), x' ∈ U' ∧ Scheme.Modules.IsFrameOn t U')
    (hspan : ∀ (k : Type u) [Field k] [IsAlgClosed k] (sk : S →+* k)
        (t : Γ((Scheme.Modules.pullback (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom sk)))).obj M, ⊤)),
        letI : Module k Γ((Scheme.Modules.pullback (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom sk)))).obj M,
            (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom sk))) ⁻¹ᵁ ⊤) :=
          Module.compHom _ ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
            (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom sk))).appLE ⊤
              ((Limits.pullback.fst f (Spec.map (CommRingCat.ofHom sk))) ⁻¹ᵁ ⊤) le_top).hom
        ∃ c : Fin n → k, t = ∑ i, c i • Scheme.Modules.pullbackLocalSection (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom sk))) (σ i))
    (x : ↥X) :
    ∃ (i : Fin n) (U : X.Opens), x ∈ U ∧ Scheme.Modules.IsFrameOn (σ i) U := by
  classical

  let K : Type u := AlgebraicClosure (f.base x).asIdeal.ResidueField
  have hker : RingHom.ker (algebraMap S K) = (f.base x).asIdeal :=
    ResidueFieldAlgClosureKernel.ker_algebraMap_algebraicClosure_residueField (f.base x)

  have hpt : f x = (Spec.map (CommRingCat.ofHom (algebraMap S K))) (⊥ : PrimeSpectrum K) := by
    apply PrimeSpectrum.ext
    rw [Spec.map_apply, PrimeSpectrum.comap_asIdeal]
    change (f.base x).asIdeal = Ideal.comap (algebraMap S K) ⊥
    rw [← RingHom.ker_eq_comap_bot, hker]
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := f) (g := Spec.map (CommRingCat.ofHom (algebraMap S K))) x _ hpt

  obtain ⟨t, U', hzU', ht⟩ := hgen K (algebraMap S K) z
  obtain ⟨c, hc⟩ := hspan K (algebraMap S K) t
  subst hc

  obtain ⟨j, U'', hzU'', hU''⟩ := Scheme.Modules.exists_frame_of_frame_sum_smul
    ((Scheme.Modules.pullback (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap S K))))).obj M)
    (fun i => ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
      (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap S K)))).appLE ⊤
        ((Limits.pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap S K)))) ⁻¹ᵁ ⊤) le_top).hom (c i))
    (fun i => Scheme.Modules.pullbackLocalSection
      (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap S K)))) (σ i))
    z ⟨U', hzU', fun V' hV' => ht le_top hV'⟩

  obtain ⟨U, hxU, hU⟩ := Scheme.Modules.exists_frame_of_frame_pullback
    (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap S K)))) M hM (σ j) z ⟨U'', hzU'', hU''⟩
  exact ⟨j, U, hz ▸ hxU, fun W hWU hWV => hU W hWV⟩
end S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_isFrameOn_of_forall_geometricFibre_exists_isFrameOn_of_forall_eq_sum_smul_pullbackLocalSection
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.IsInvertible.exists_isFrameOn_of_forall_geometricFibre_exists_isFrameOn_of_forall_eq_sum_smul_pullbackLocalSection
    {S : Type u} [CommRing S] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of S))
    (M : X.Modules) (hM : Scheme.Modules.IsInvertible M) {n : ℕ} (σ : Fin n → Γ(M, ⊤))
    (hgen : ∀ (k : Type u) [Field k] [IsAlgClosed k] (sk : S →+* k)
        (x' : ↥(Limits.pullback f (Spec.map (CommRingCat.ofHom sk)))),
        ∃ (t : Γ((Scheme.Modules.pullback (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom sk)))).obj M, ⊤))
          (U' : (Limits.pullback f (Spec.map (CommRingCat.ofHom sk))).Opens), x' ∈ U' ∧ Scheme.Modules.IsFrameOn t U')
    (hspan : ∀ (k : Type u) [Field k] [IsAlgClosed k] (sk : S →+* k)
        (t : Γ((Scheme.Modules.pullback (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom sk)))).obj M, ⊤)),
        letI : Module k Γ((Scheme.Modules.pullback (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom sk)))).obj M,
            (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom sk))) ⁻¹ᵁ ⊤) :=
          Module.compHom _ ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
            (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom sk))).appLE ⊤
              ((Limits.pullback.fst f (Spec.map (CommRingCat.ofHom sk))) ⁻¹ᵁ ⊤) le_top).hom
        ∃ c : Fin n → k, t = ∑ i, c i • Scheme.Modules.pullbackLocalSection (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom sk))) (σ i))
    (x : ↥X) :
    ∃ (i : Fin n) (U : X.Opens), x ∈ U ∧ Scheme.Modules.IsFrameOn (σ i) U := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_isFrameOn_of_forall_geometricFibre_exists_isFrameOn_of_forall_eq_sum_smul_pullbackLocalSection.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_isClosedImmersion_toProj_of_closedImmersionBySections_of_forall_eq_sum_smul_pullbackLocalSection

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

theorem solution
    {S : Type u} [CommRing S] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of S)) (M : X.Modules)
    {N : ℕ} (σ : Fin (N + 1) → Γ(M, ⊤))
    (k : Type u) [Field k] (sk : S →+* k)
    (exists_place_above₆ : Scheme.Modules.ClosedImmersionBySections
      ((Scheme.Modules.pullback (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom sk)))).obj M) (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom sk))))
    (hspan : ∀ t : Γ((Scheme.Modules.pullback (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom sk)))).obj M, ⊤),
      letI : Module k Γ((Scheme.Modules.pullback (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom sk)))).obj M, (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom sk))) ⁻¹ᵁ ⊤) :=
        Module.compHom _ ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
          (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom sk))).appLE ⊤ ((Limits.pullback.fst f (Spec.map (CommRingCat.ofHom sk))) ⁻¹ᵁ ⊤) le_top).hom
      ∃ c : Fin (N + 1) → k, t = ∑ i, c i • Scheme.Modules.pullbackLocalSection (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom sk))) (σ i))
    (𝔓' : Scheme.Modules.ProjPresentation ((Scheme.Modules.pullback (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom sk)))).obj M) (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom sk))) N)
    (h𝔓' : ∀ i, 𝔓'.σ i =
      (((Scheme.Modules.pullbackPushforwardAdjunction (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom sk)))).unit.app M).app ⊤) (σ i)) :
    IsClosedImmersion 𝔓'.toProj := by
  obtain ⟨N', 𝔔, hQ⟩ := exists_place_above₆
  refine AlgebraicGeometry.Scheme.Modules.ProjPresentation.isClosedImmersion_toProj_of_forall_exists_eq_sum_smul 𝔔 𝔓' (fun j => ?_) hQ
  obtain ⟨c, hc⟩ := hspan (𝔔.σ j)
  refine ⟨c, hc.trans (Finset.sum_congr rfl fun i _ => ?_)⟩
  rw [h𝔓' i]
  rfl
end S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_isClosedImmersion_toProj_of_closedImmersionBySections_of_forall_eq_sum_smul_pullbackLocalSection
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.Scheme.Modules.ProjPresentation.isClosedImmersion_toProj_of_closedImmersionBySections_of_forall_eq_sum_smul_pullbackLocalSection
    {S : Type u} [CommRing S] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of S)) (M : X.Modules)
    {N : ℕ} (σ : Fin (N + 1) → Γ(M, ⊤))
    (k : Type u) [Field k] (sk : S →+* k)
    (exists_place_above₆ : Scheme.Modules.ClosedImmersionBySections
      ((Scheme.Modules.pullback (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom sk)))).obj M) (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom sk))))
    (hspan : ∀ t : Γ((Scheme.Modules.pullback (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom sk)))).obj M, ⊤),
      letI : Module k Γ((Scheme.Modules.pullback (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom sk)))).obj M, (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom sk))) ⁻¹ᵁ ⊤) :=
        Module.compHom _ ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
          (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom sk))).appLE ⊤ ((Limits.pullback.fst f (Spec.map (CommRingCat.ofHom sk))) ⁻¹ᵁ ⊤) le_top).hom
      ∃ c : Fin (N + 1) → k, t = ∑ i, c i • Scheme.Modules.pullbackLocalSection (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom sk))) (σ i))
    (𝔓' : Scheme.Modules.ProjPresentation ((Scheme.Modules.pullback (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom sk)))).obj M) (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom sk))) N)
    (h𝔓' : ∀ i, 𝔓'.σ i =
      (((Scheme.Modules.pullbackPushforwardAdjunction (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom sk)))).unit.app M).app ⊤) (σ i)) :
    IsClosedImmersion 𝔓'.toProj := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_isClosedImmersion_toProj_of_closedImmersionBySections_of_forall_eq_sum_smul_pullbackLocalSection.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_closedImmersionBySections_of_forall_geometricFibre_of_finite_of_forall_isPullback

set_option autoImplicit false

open scoped TensorProduct Quaternion
p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry QuaternionAlgebra CerednikDrinfeld CerednikDrinfeld.QM NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

attribute [local instance] MvPolynomial.gradedAlgebra

theorem solution
    {S : Type} [CommRing S] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)}
    (hA : AbelianSchemePropertyBundle S f) (M : A.Modules) (hM : Scheme.Modules.IsInvertible M)
    (exists_place_above₆ : ∀ (k : Type) [Field k] [IsAlgClosed k] (sk : S →+* k),
      Scheme.Modules.ClosedImmersionBySections
        ((Scheme.Modules.pullback (pullback.fst f (Spec.map (CommRingCat.ofHom sk)))).obj M)
        (pullback.snd f (Spec.map (CommRingCat.ofHom sk))))
    (hfg : letI : Module S Γ(M, ⊤) := Module.compHom _ ((Scheme.ΓSpecIso (CommRingCat.of S)).inv ≫ f.appTop).hom
      Module.Finite S Γ(M, ⊤) ∧ Module.Projective S Γ(M, ⊤))
    (hbc : ∀ (S' : Type) [CommRing S'] (φ : S →+* S')
        (A' : Scheme.{0}) (f' : A' ⟶ Spec (CommRingCat.of S')) (gA : A' ⟶ A)
        (hg : CategoryTheory.IsPullback gA f' f (Spec.map (CommRingCat.ofHom φ))),
        letI : Module S Γ(M, ⊤) := Module.compHom _ ((Scheme.ΓSpecIso (CommRingCat.of S)).inv ≫ f.appTop).hom
        letI : Module S' Γ((Scheme.Modules.pullback gA).obj M, gA ⁻¹ᵁ ⊤) :=
          Module.compHom _ ((Scheme.ΓSpecIso (CommRingCat.of S')).inv ≫ f'.appLE ⊤ (gA ⁻¹ᵁ ⊤) le_top).hom
        letI : Algebra S S' := φ.toAlgebra
        ∃ e : S' ⊗[S] Γ(M, ⊤) ≃ₗ[S'] Γ((Scheme.Modules.pullback gA).obj M, gA ⁻¹ᵁ ⊤),
          ∀ (s' : S') (τ : Γ(M, ⊤)), e (s' ⊗ₜ[S] τ) = s' • Scheme.Modules.pullbackLocalSection gA τ) :
    Scheme.Modules.ClosedImmersionBySections M f := by
  classical
  letI modS : Module S Γ(M, ⊤) := Module.compHom _ ((Scheme.ΓSpecIso (CommRingCat.of S)).inv ≫ f.appTop).hom
  haveI : IsProper f := hA.proper

  haveI : Module.Finite S Γ(M, ⊤) := hfg.1
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := S) (M := Γ(M, ⊤))
  let σ : Fin (n + 1) → Γ(M, ⊤) := Fin.cons 0 s
  have hσ : Submodule.span S (Set.range σ) = ⊤ := by
    refine eq_top_iff.mpr (hs ▸ Submodule.span_mono ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨i.succ, by simp [σ]⟩

  have hspanK : ∀ (k : Type) [Field k] [IsAlgClosed k] (sk : S →+* k)
      (t : Γ((Scheme.Modules.pullback (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom sk)))).obj M, ⊤)),
      letI : Module k Γ((Scheme.Modules.pullback (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom sk)))).obj M,
          (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom sk))) ⁻¹ᵁ ⊤) :=
        Module.compHom _ ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
          (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom sk))).appLE ⊤
            ((Limits.pullback.fst f (Spec.map (CommRingCat.ofHom sk))) ⁻¹ᵁ ⊤) le_top).hom
      ∃ c : Fin (n + 1) → k, t = ∑ i, c i •
        Scheme.Modules.pullbackLocalSection (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom sk))) (σ i) := by
    intro k _ _ sk t
    exact AlgebraicGeometry.Scheme.Modules.forall_exists_eq_sum_smul_pullbackLocalSection_of_span_eq_top_of_linearEquiv_tensorProduct
      f M σ hσ k sk (Limits.pullback f (Spec.map (CommRingCat.ofHom sk)))
      (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom sk))) (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom sk)))
      (IsPullback.of_hasPullback _ _) (hbc k sk _ _ _ (IsPullback.of_hasPullback _ _)) t
  have hgenK : ∀ (k : Type) [Field k] [IsAlgClosed k] (sk : S →+* k)
      (x' : ↥(Limits.pullback f (Spec.map (CommRingCat.ofHom sk)))),
      ∃ (t : Γ((Scheme.Modules.pullback (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom sk)))).obj M, ⊤))
        (U' : (Limits.pullback f (Spec.map (CommRingCat.ofHom sk))).Opens), x' ∈ U' ∧ Scheme.Modules.IsFrameOn t U' := by
    intro k _ _ sk x'
    obtain ⟨N', 𝔔, -⟩ := exists_place_above₆ k sk
    obtain ⟨j, U', hx', hfr⟩ := 𝔔.exists_mem_isFrameOn x'
    exact ⟨𝔔.σ j, U', hx', hfr⟩

  have hfr : ∀ x : ↥A, ∃ (i : Fin (n + 1)) (U : A.Opens), x ∈ U ∧ Scheme.Modules.IsFrameOn (σ i) U :=
    AlgebraicGeometry.Scheme.Modules.IsInvertible.exists_isFrameOn_of_forall_geometricFibre_exists_isFrameOn_of_forall_eq_sum_smul_pullbackLocalSection
      f M hM σ hgenK hspanK
  let U : Fin (n + 1) → A.Opens := fun i => ⨆ V : {V : A.Opens // Scheme.Modules.IsFrameOn (σ i) V}, V.1
  have hUframe : ∀ i, Scheme.Modules.IsFrameOn (σ i) (U i) := fun i =>
    AlgebraicGeometry.Scheme.Modules.IsFrameOn.of_iSup_monoidalV2 (fun V : {V : A.Opens // Scheme.Modules.IsFrameOn (σ i) V} => V.1)
      fun V => V.2
  have hUtop : iSup U = ⊤ := by
    refine top_le_iff.mp fun x _ => ?_
    obtain ⟨i, V, hxV, hV⟩ := hfr x
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨V, hV⟩, hxV⟩⟩
  obtain ⟨𝔓, h𝔓σ, -⟩ := AlgebraicGeometry.Scheme.Modules.exists_projPresentation_of_iSup_eq_top f M n σ U hUtop
    (fun i V hV => (hUframe i) le_top hV)
  refine ⟨n, 𝔓, ?_⟩

  refine AlgebraicGeometry.isClosedImmersion_of_isProper_of_forall_geometricFibre_isClosedImmersion f (ProjSpace.π S n)
    𝔓.toProj 𝔓.toProj_π fun k _ _ sk => ?_
  letI : Algebra S k := sk.toAlgebra
  obtain ⟨𝔓', h𝔓'σ, h𝔓'map, -⟩ := AlgebraicGeometry.Scheme.Modules.ProjPresentation.exists_baseChange_of_isPullback
    (IsPullback.of_hasPullback f (Spec.map (CommRingCat.ofHom (algebraMap S k)))) 𝔓
  refine ⟨Limits.pullback f (Spec.map (CommRingCat.ofHom sk)), _, Limits.pullback.snd f (Spec.map (CommRingCat.ofHom sk)),
    ProjSpace.π k n, 𝔓'.toProj, Limits.pullback.fst f (Spec.map (CommRingCat.ofHom sk)), ProjSpace.map S k n,
    IsPullback.of_hasPullback _ _, ProjSpace.isPullback_map S k n, 𝔓'.toProj_π, h𝔓'map.symm, ?_⟩
  refine AlgebraicGeometry.Scheme.Modules.ProjPresentation.isClosedImmersion_toProj_of_closedImmersionBySections_of_forall_eq_sum_smul_pullbackLocalSection
    f M σ k sk (exists_place_above₆ k sk) (hspanK k sk) 𝔓' fun i => ?_
  rw [h𝔓'σ i, h𝔓σ]
end S_GoodReductionJacobian_AbelianSchemePropertyBundle_closedImmersionBySections_of_forall_geometricFibre_of_finite_of_forall_isPullback
end FermatProofs
end
section
attribute [-simp] AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left

set_option autoImplicit false

open scoped TensorProduct Quaternion
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory QuaternionAlgebra CerednikDrinfeld CerednikDrinfeld.QM NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation open AlgebraicGeometry hiding isClosedImmersion_of_universallyClosed_of_universallyInjective_of_formallyUnramified

theorem GoodReductionJacobian.AbelianSchemePropertyBundle.closedImmersionBySections_of_forall_geometricFibre_of_finite_of_forall_isPullback
    {S : Type} [CommRing S] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)}
    (hA : AbelianSchemePropertyBundle S f) (M : A.Modules) (hM : Scheme.Modules.IsInvertible M)
    (exists_place_above₆ : ∀ (k : Type) [Field k] [IsAlgClosed k] (sk : S →+* k),
      Scheme.Modules.ClosedImmersionBySections
        ((Scheme.Modules.pullback (pullback.fst f (Spec.map (CommRingCat.ofHom sk)))).obj M)
        (pullback.snd f (Spec.map (CommRingCat.ofHom sk))))
    (hfg : letI : Module S Γ(M, ⊤) := Module.compHom _ ((Scheme.ΓSpecIso (CommRingCat.of S)).inv ≫ f.appTop).hom
      Module.Finite S Γ(M, ⊤) ∧ Module.Projective S Γ(M, ⊤))
    (hbc : ∀ (S' : Type) [CommRing S'] (φ : S →+* S')
        (A' : Scheme.{0}) (f' : A' ⟶ Spec (CommRingCat.of S')) (gA : A' ⟶ A)
        (hg : CategoryTheory.IsPullback gA f' f (Spec.map (CommRingCat.ofHom φ))),
        letI : Module S Γ(M, ⊤) := Module.compHom _ ((Scheme.ΓSpecIso (CommRingCat.of S)).inv ≫ f.appTop).hom
        letI : Module S' Γ((Scheme.Modules.pullback gA).obj M, gA ⁻¹ᵁ ⊤) :=
          Module.compHom _ ((Scheme.ΓSpecIso (CommRingCat.of S')).inv ≫ f'.appLE ⊤ (gA ⁻¹ᵁ ⊤) le_top).hom
        letI : Algebra S S' := φ.toAlgebra
        ∃ e : S' ⊗[S] Γ(M, ⊤) ≃ₗ[S'] Γ((Scheme.Modules.pullback gA).obj M, gA ⁻¹ᵁ ⊤),
          ∀ (s' : S') (τ : Γ(M, ⊤)), e (s' ⊗ₜ[S] τ) = s' • Scheme.Modules.pullbackLocalSection gA τ) :
    Scheme.Modules.ClosedImmersionBySections M f := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_closedImmersionBySections_of_forall_geometricFibre_of_finite_of_forall_isPullback.solution
end
