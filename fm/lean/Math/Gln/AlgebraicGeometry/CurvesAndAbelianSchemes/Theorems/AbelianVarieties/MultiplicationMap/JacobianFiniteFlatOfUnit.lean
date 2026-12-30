import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativePicardZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawKernel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.Schemes.FibreEndomorphism
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawFibre
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CommutativeAlgebra.FiberLocalizationQuotient
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.Schemes.FibreStalk
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MultiplicationMap.JacobianFibreCompatibility
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianFibre
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MultiplicationMap.JacobianFlatOfFinite
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.QuasiFinite.FibrewiseCriterion
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RelativeGroupLaw.JacobianFibreCommutative
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MultiplicationMap.JacobianQuasiFiniteOfUnit
section
namespace FermatProofs.S_Module_flat_of_isLocalHom_of_isNoetherianRing_of_finite_of_tor_one_residueField_isZero_univ

universe u

set_option autoImplicit false
set_option maxHeartbeats 3200000

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory TensorProduct

noncomputable section

namespace LocalFlatnessCriterion₂

abbrev Tor1ResVanishing (R : Type u) [CommRing R] [IsLocalRing R]
    (M : Type u) [AddCommGroup M] [Module R M] : Prop :=
  IsZero (((Tor (ModuleCat.{u} R) 1).obj
    (ModuleCat.of R (IsLocalRing.ResidueField R))).obj (ModuleCat.of R M))

section TorLES
variable {R : Type u} [CommRing R]

theorem torLES_tensorRight_shortExact {S : ShortComplex (ModuleCat.{u} R)}
    (hS : S.ShortExact) (M : ModuleCat.{u} R) [Module.Flat R M] :
    (S.map (tensorRight M)).ShortExact :=
  ShortComplex.shortExact_of_iso (S.mapNatIso (BraidedCategory.tensorLeftIsoTensorRight M))
    (hS.map_of_exact (tensorLeft M))

@[reducible, simps]
noncomputable def torLES_resolutionTensorSES (S : ShortComplex (ModuleCat.{u} R))
    {Y : ModuleCat.{u} R} (P : ProjectiveResolution Y) :
    ShortComplex (HomologicalComplex (ModuleCat.{u} R) (ComplexShape.down ℕ)) :=
  ShortComplex.mk
    ((NatTrans.mapHomologicalComplex ((curriedTensor (ModuleCat.{u} R)).map S.f)
      (ComplexShape.down ℕ)).app P.complex)
    ((NatTrans.mapHomologicalComplex ((curriedTensor (ModuleCat.{u} R)).map S.g)
      (ComplexShape.down ℕ)).app P.complex)
    (by
      ext i : 1
      change S.f ▷ (P.complex.X i) ≫ S.g ▷ (P.complex.X i) = 0
      rw [← comp_whiskerRight, S.zero, MonoidalPreadditive.zero_whiskerRight])

theorem torLES_resolutionTensorSES_shortExact (S : ShortComplex (ModuleCat.{u} R))
    (hS : S.ShortExact) {Y : ModuleCat.{u} R} (P : ProjectiveResolution Y) :
    (torLES_resolutionTensorSES S P).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  exact torLES_tensorRight_shortExact hS (P.complex.X i)

variable {Y : ModuleCat.{u} R} (P : ProjectiveResolution Y)

noncomputable def torLES_torIso (X : ModuleCat.{u} R) (n : ℕ) :
    ((Tor (ModuleCat.{u} R) n).obj X).obj Y ≅
      ((((curriedTensor (ModuleCat.{u} R)).obj X).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj P.complex).homology n :=
  P.isoLeftDerivedObj ((curriedTensor (ModuleCat.{u} R)).obj X) n

theorem torLES_torMap_app_eq {X X' : ModuleCat.{u} R} (f : X ⟶ X') (n : ℕ) :
    ((Tor (ModuleCat.{u} R) n).map f).app Y =
      (torLES_torIso P X n).hom ≫
        HomologicalComplex.homologyMap
          ((NatTrans.mapHomologicalComplex ((curriedTensor (ModuleCat.{u} R)).map f)
            (ComplexShape.down ℕ)).app P.complex) n ≫
        (torLES_torIso P X' n).inv :=
  P.leftDerived_app_eq ((curriedTensor (ModuleCat.{u} R)).map f) n

noncomputable def torLES_torDelta (S : ShortComplex (ModuleCat.{u} R))
    (hS : S.ShortExact) (n : ℕ) :
    ((Tor (ModuleCat.{u} R) (n + 1)).obj S.X₃).obj Y ⟶
      ((Tor (ModuleCat.{u} R) n).obj S.X₁).obj Y :=
  (torLES_torIso P S.X₃ (n + 1)).hom ≫
    (torLES_resolutionTensorSES_shortExact S hS P).δ (n + 1) n (by simp) ≫
    (torLES_torIso P S.X₁ n).inv

include P in

theorem torLES_torMap_comp_eq_zero (S : ShortComplex (ModuleCat.{u} R)) (n : ℕ) :
    ((Tor (ModuleCat.{u} R) n).map S.f).app Y ≫
      ((Tor (ModuleCat.{u} R) n).map S.g).app Y = 0 := by
  have hz : HomologicalComplex.homologyMap (torLES_resolutionTensorSES S P).f n ≫
      HomologicalComplex.homologyMap (torLES_resolutionTensorSES S P).g n = 0 := by
    rw [← HomologicalComplex.homologyMap_comp, (torLES_resolutionTensorSES S P).zero,
      HomologicalComplex.homologyMap_zero]
  simp only [torLES_resolutionTensorSES_X₁, torLES_resolutionTensorSES_X₂,
    torLES_resolutionTensorSES_X₃] at hz
  rw [torLES_torMap_app_eq P S.f n, torLES_torMap_app_eq P S.g n]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  slice_lhs 2 3 => rw [hz]
  simp

theorem torLES_torMap_comp_torDelta_eq_zero (S : ShortComplex (ModuleCat.{u} R))
    (hS : S.ShortExact) (n : ℕ) :
    ((Tor (ModuleCat.{u} R) (n + 1)).map S.g).app Y ≫ torLES_torDelta P S hS n = 0 := by
  have hz := (torLES_resolutionTensorSES_shortExact S hS P).comp_δ (n + 1) n (by simp)
  simp only [torLES_resolutionTensorSES_X₁, torLES_resolutionTensorSES_X₂,
    torLES_resolutionTensorSES_X₃] at hz
  dsimp only [torLES_torDelta]
  rw [torLES_torMap_app_eq P S.g (n + 1)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  slice_lhs 2 3 => rw [hz]
  simp

theorem torLES_torDelta_comp_eq_zero (S : ShortComplex (ModuleCat.{u} R))
    (hS : S.ShortExact) (n : ℕ) :
    torLES_torDelta P S hS n ≫ ((Tor (ModuleCat.{u} R) n).map S.f).app Y = 0 := by
  have hz := (torLES_resolutionTensorSES_shortExact S hS P).δ_comp (n + 1) n (by simp)
  simp only [torLES_resolutionTensorSES_X₁, torLES_resolutionTensorSES_X₂,
    torLES_resolutionTensorSES_X₃] at hz
  dsimp only [torLES_torDelta]
  rw [torLES_torMap_app_eq P S.f n]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  slice_lhs 2 3 => rw [hz]
  simp

theorem torLES_tor_exact₂ (S : ShortComplex (ModuleCat.{u} R)) (hS : S.ShortExact)
    (n : ℕ) :
    (ShortComplex.mk (((Tor (ModuleCat.{u} R) n).map S.f).app Y)
      (((Tor (ModuleCat.{u} R) n).map S.g).app Y)
      (torLES_torMap_comp_eq_zero P S n)).Exact := by
  refine ShortComplex.exact_of_iso
    (ShortComplex.isoMk (torLES_torIso P S.X₁ n).symm (torLES_torIso P S.X₂ n).symm
      (torLES_torIso P S.X₃ n).symm ?_ ?_)
    ((torLES_resolutionTensorSES_shortExact S hS P).homology_exact₂ n)
  · dsimp only
    rw [torLES_torMap_app_eq P S.f n]
    simp
  · dsimp only
    rw [torLES_torMap_app_eq P S.g n]
    simp

theorem torLES_tor_exact₃ (S : ShortComplex (ModuleCat.{u} R)) (hS : S.ShortExact)
    (n : ℕ) :
    (ShortComplex.mk (((Tor (ModuleCat.{u} R) (n + 1)).map S.g).app Y)
      (torLES_torDelta P S hS n)
      (torLES_torMap_comp_torDelta_eq_zero P S hS n)).Exact := by
  refine ShortComplex.exact_of_iso
    (ShortComplex.isoMk (torLES_torIso P S.X₂ (n + 1)).symm
      (torLES_torIso P S.X₃ (n + 1)).symm (torLES_torIso P S.X₁ n).symm ?_ ?_)
    ((torLES_resolutionTensorSES_shortExact S hS P).homology_exact₃ (n + 1) n (by simp))
  · dsimp only
    rw [torLES_torMap_app_eq P S.g (n + 1)]
    simp
  · dsimp only [torLES_torDelta]
    simp

theorem torLES_tor_exact₁ (S : ShortComplex (ModuleCat.{u} R)) (hS : S.ShortExact)
    (n : ℕ) :
    (ShortComplex.mk (torLES_torDelta P S hS n)
      (((Tor (ModuleCat.{u} R) n).map S.f).app Y)
      (torLES_torDelta_comp_eq_zero P S hS n)).Exact := by
  refine ShortComplex.exact_of_iso
    (ShortComplex.isoMk (torLES_torIso P S.X₃ (n + 1)).symm
      (torLES_torIso P S.X₁ n).symm (torLES_torIso P S.X₂ n).symm ?_ ?_)
    ((torLES_resolutionTensorSES_shortExact S hS P).homology_exact₁ (n + 1) n (by simp))
  · dsimp only [torLES_torDelta]
    simp
  · dsimp only
    rw [torLES_torMap_app_eq P S.f n]
    simp

include P in

theorem torLES_tor_isZero_X₂ (S : ShortComplex (ModuleCat.{u} R)) (hS : S.ShortExact)
    (n : ℕ) (h₁ : IsZero (((Tor (ModuleCat.{u} R) (n + 1)).obj S.X₁).obj Y))
    (h₃ : IsZero (((Tor (ModuleCat.{u} R) (n + 1)).obj S.X₃).obj Y)) :
    IsZero (((Tor (ModuleCat.{u} R) (n + 1)).obj S.X₂).obj Y) :=
  (torLES_tor_exact₂ P S hS (n + 1)).isZero_X₂
    (h₁.eq_of_src _ _) (h₃.eq_of_tgt _ _)

end TorLES

section TorFV
variable {R : Type u} [CommRing R]

theorem resolutionTensor_exactAt (M : ModuleCat.{u} R) [Module.Flat R M]
    {Y : ModuleCat.{u} R} (P : ProjectiveResolution Y) (n : ℕ) :
    ((((curriedTensor (ModuleCat.{u} R)).obj M).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj P.complex).ExactAt (n + 1) :=
  Module.Flat.lTensor_shortComplex_exact M (P.complex.sc (n + 1))
    (P.complex_exactAt_succ n)

theorem tor_succ_isZero_of_flat_res (M : ModuleCat.{u} R) [Module.Flat R M]
    {Y : ModuleCat.{u} R} (P : ProjectiveResolution Y) (n : ℕ) :
    IsZero (((Tor (ModuleCat.{u} R) (n + 1)).obj M).obj Y) := by
  refine IsZero.of_iso ?_ (torLES_torIso P M (n + 1))
  rw [← HomologicalComplex.exactAt_iff_isZero_homology]
  exact resolutionTensor_exactAt M P n

theorem tor_succ_isZero_of_flat (M : ModuleCat.{u} R) [Module.Flat R M]
    (Y : ModuleCat.{u} R) (n : ℕ) :
    IsZero (((Tor (ModuleCat.{u} R) (n + 1)).obj M).obj Y) := by
  obtain ⟨P⟩ : Nonempty (ProjectiveResolution Y) := HasProjectiveResolution.out
  exact tor_succ_isZero_of_flat_res M P n

theorem tor_one_isZero_of_flat (M : ModuleCat.{u} R) [Module.Flat R M]
    (Y : ModuleCat.{u} R) :
    IsZero (((Tor (ModuleCat.{u} R) 1).obj M).obj Y) :=
  tor_succ_isZero_of_flat M Y 0

theorem tor_succ_isZero_of_isZero (X : ModuleCat.{u} R) (hX : IsZero X)
    (Y : ModuleCat.{u} R) (n : ℕ) :
    IsZero (((Tor (ModuleCat.{u} R) (n + 1)).obj X).obj Y) := by
  obtain ⟨P⟩ : Nonempty (ProjectiveResolution Y) := HasProjectiveResolution.out
  refine IsZero.of_iso ?_ (torLES_torIso P X (n + 1))
  rw [← HomologicalComplex.exactAt_iff_isZero_homology]
  exact HomologicalComplex.ExactAt.of_isZero
    ((tensorRight (P.complex.X (n + 1))).map_isZero hX)

theorem tor_one_isZero_of_isZero (X : ModuleCat.{u} R) (hX : IsZero X)
    (Y : ModuleCat.{u} R) :
    IsZero (((Tor (ModuleCat.{u} R) 1).obj X).obj Y) :=
  tor_succ_isZero_of_isZero X hX Y 0

end TorFV

section TorZeroBridge
variable {R : Type u} [CommRing R]

theorem opcyclesMap_fromLeftDerivedZero_naturality
    {Y : ModuleCat.{u} R} (P : ProjectiveResolution Y) {X X' : ModuleCat.{u} R}
    (f : X ⟶ X') :
    HomologicalComplex.opcyclesMap
        ((NatTrans.mapHomologicalComplex ((curriedTensor (ModuleCat.{u} R)).map f)
          (ComplexShape.down ℕ)).app P.complex) 0 ≫
        P.fromLeftDerivedZero' ((curriedTensor (ModuleCat.{u} R)).obj X') =
      P.fromLeftDerivedZero' ((curriedTensor (ModuleCat.{u} R)).obj X) ≫
        ((curriedTensor (ModuleCat.{u} R)).map f).app Y := by
  rw [← cancel_epi (HomologicalComplex.pOpcycles
    ((((curriedTensor (ModuleCat.{u} R)).obj X).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj P.complex) 0)]
  rw [HomologicalComplex.p_opcyclesMap_assoc,
    ProjectiveResolution.pOpcycles_comp_fromLeftDerivedZero', ← Category.assoc,
    ProjectiveResolution.pOpcycles_comp_fromLeftDerivedZero']
  exact (((curriedTensor (ModuleCat.{u} R)).map f).naturality (P.π.f 0)).symm

theorem torZero_map_fromLeftDerivedZero_naturality
    {Y : ModuleCat.{u} R} (P : ProjectiveResolution Y) {X X' : ModuleCat.{u} R}
    (f : X ⟶ X') :
    ((Tor (ModuleCat.{u} R) 0).map f).app Y ≫
        ((curriedTensor (ModuleCat.{u} R)).obj X').fromLeftDerivedZero.app Y =
      ((curriedTensor (ModuleCat.{u} R)).obj X).fromLeftDerivedZero.app Y ≫
        ((curriedTensor (ModuleCat.{u} R)).map f).app Y := by
  have hM : ((Tor (ModuleCat.{u} R) 0).map f).app Y =
      (torLES_torIso P X 0).hom ≫
        HomologicalComplex.homologyMap
          ((NatTrans.mapHomologicalComplex ((curriedTensor (ModuleCat.{u} R)).map f)
            (ComplexShape.down ℕ)).app P.complex) 0 ≫
        (torLES_torIso P X' 0).inv :=
    torLES_torMap_app_eq P f 0
  have hF : ((curriedTensor (ModuleCat.{u} R)).obj X).fromLeftDerivedZero.app Y =
      (P.isoLeftDerivedObj ((curriedTensor (ModuleCat.{u} R)).obj X) 0).hom ≫
        HomologicalComplex.homologyι
          ((((curriedTensor (ModuleCat.{u} R)).obj X).mapHomologicalComplex
            (ComplexShape.down ℕ)).obj P.complex) 0 ≫
        P.fromLeftDerivedZero' ((curriedTensor (ModuleCat.{u} R)).obj X) :=
    ProjectiveResolution.fromLeftDerivedZero_eq P
      ((curriedTensor (ModuleCat.{u} R)).obj X)
  have hG : ((curriedTensor (ModuleCat.{u} R)).obj X').fromLeftDerivedZero.app Y =
      (P.isoLeftDerivedObj ((curriedTensor (ModuleCat.{u} R)).obj X') 0).hom ≫
        HomologicalComplex.homologyι
          ((((curriedTensor (ModuleCat.{u} R)).obj X').mapHomologicalComplex
            (ComplexShape.down ℕ)).obj P.complex) 0 ≫
        P.fromLeftDerivedZero' ((curriedTensor (ModuleCat.{u} R)).obj X') :=
    ProjectiveResolution.fromLeftDerivedZero_eq P
      ((curriedTensor (ModuleCat.{u} R)).obj X')
  have hι : HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex ((curriedTensor (ModuleCat.{u} R)).map f)
          (ComplexShape.down ℕ)).app P.complex) 0 ≫
        HomologicalComplex.homologyι
          ((((curriedTensor (ModuleCat.{u} R)).obj X').mapHomologicalComplex
            (ComplexShape.down ℕ)).obj P.complex) 0 =
      HomologicalComplex.homologyι
          ((((curriedTensor (ModuleCat.{u} R)).obj X).mapHomologicalComplex
            (ComplexShape.down ℕ)).obj P.complex) 0 ≫
        HomologicalComplex.opcyclesMap
          ((NatTrans.mapHomologicalComplex ((curriedTensor (ModuleCat.{u} R)).map f)
            (ComplexShape.down ℕ)).app P.complex) 0 := by
    apply HomologicalComplex.homologyι_naturality
  have hO := opcyclesMap_fromLeftDerivedZero_naturality P f
  have hbr : ∀ {Z : ModuleCat.{u} R}
      (h : ((((curriedTensor (ModuleCat.{u} R)).obj X').mapHomologicalComplex
        (ComplexShape.down ℕ)).obj P.complex).homology 0 ⟶ Z),
      (torLES_torIso P X' 0).inv ≫
        (P.isoLeftDerivedObj ((curriedTensor (ModuleCat.{u} R)).obj X') 0).hom ≫ h = h :=
    fun {Z} h => (torLES_torIso P X' 0).inv_hom_id_assoc h
  have hbr2 : (torLES_torIso P X 0).hom =
      (P.isoLeftDerivedObj ((curriedTensor (ModuleCat.{u} R)).obj X) 0).hom := rfl
  rw [hM, hF, hG]
  simp only [Category.assoc]

  refine Eq.trans (whisker_eq _ (whisker_eq _ (hbr _))) ?_
  refine Eq.trans (whisker_eq _ ((Category.assoc _ _ _).symm)) ?_
  refine Eq.trans (whisker_eq _ (eq_whisker hι _)) ?_
  refine Eq.trans (whisker_eq _ (Category.assoc _ _ _)) ?_
  refine Eq.trans (whisker_eq _ (whisker_eq _ hO)) ?_
  exact eq_whisker hbr2 _

theorem rTensor_injective_of_torOne_isZero
    {A B M : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup M] [Module R M] (e : A →ₗ[R] B) (he : Function.Injective e)
    (h1 : IsZero (((Tor (ModuleCat.{u} R) 1).obj
      (ModuleCat.of R (B ⧸ LinearMap.range e))).obj (ModuleCat.of R M))) :
    Function.Injective (LinearMap.rTensor M e) := by
  classical
  set S₀ : ShortComplex (ModuleCat.{u} R) := ShortComplex.mk (ModuleCat.ofHom e)
    (ModuleCat.ofHom (LinearMap.range e).mkQ)
    (by
      have hz : (LinearMap.range e).mkQ ∘ₗ e = 0 := LinearMap.ext fun a => by
        simpa [Submodule.Quotient.mk_eq_zero] using LinearMap.mem_range_self e a
      rw [← ModuleCat.ofHom_comp, hz]
      rfl) with hS₀def
  have hS : S₀.ShortExact := by
    refine ModuleCat.shortComplex_shortExact S₀ ?_ ?_ ?_
    · exact LinearMap.exact_map_mkQ_range e
    · exact he
    · exact Submodule.mkQ_surjective _
  obtain ⟨P⟩ : Nonempty (ProjectiveResolution (ModuleCat.of R M)) :=
    HasProjectiveResolution.out
  have hδ : torLES_torDelta P S₀ hS 0 = 0 := h1.eq_of_src _ _
  haveI hmono : Mono (((Tor (ModuleCat.{u} R) 0).map S₀.f).app (ModuleCat.of R M)) :=
    (torLES_tor_exact₁ P S₀ hS 0).mono_g hδ
  haveI : PreservesFiniteColimits ((curriedTensor (ModuleCat.{u} R)).obj S₀.X₁) :=
    PreservesColimitsOfSize.preservesFiniteColimits _
  haveI : PreservesFiniteColimits ((curriedTensor (ModuleCat.{u} R)).obj S₀.X₂) :=
    PreservesColimitsOfSize.preservesFiniteColimits _
  have hsq := torZero_map_fromLeftDerivedZero_naturality P S₀.f
  have hfac : ((curriedTensor (ModuleCat.{u} R)).map S₀.f).app (ModuleCat.of R M) =
      inv (((curriedTensor (ModuleCat.{u} R)).obj S₀.X₁).fromLeftDerivedZero.app
        (ModuleCat.of R M)) ≫
      (((Tor (ModuleCat.{u} R) 0).map S₀.f).app (ModuleCat.of R M) ≫
      ((curriedTensor (ModuleCat.{u} R)).obj S₀.X₂).fromLeftDerivedZero.app
        (ModuleCat.of R M)) :=
    (IsIso.eq_inv_comp (((curriedTensor (ModuleCat.{u} R)).obj
      S₀.X₁).fromLeftDerivedZero.app (ModuleCat.of R M))).mpr hsq.symm
  haveI hmono₂ : Mono (((curriedTensor (ModuleCat.{u} R)).obj S₀.X₂).fromLeftDerivedZero.app
      (ModuleCat.of R M)) := IsIso.mono_of_iso _
  haveI hmono₁ : Mono (inv (((curriedTensor (ModuleCat.{u} R)).obj
      S₀.X₁).fromLeftDerivedZero.app (ModuleCat.of R M))) := IsIso.mono_of_iso _
  have hm2 : Mono (((curriedTensor (ModuleCat.{u} R)).map S₀.f).app (ModuleCat.of R M)) := by
    rw [hfac]
    exact mono_comp' hmono₁ (mono_comp' hmono hmono₂)
  exact (ModuleCat.mono_iff_injective
    (((curriedTensor (ModuleCat.{u} R)).map S₀.f).app (ModuleCat.of R M))).mp hm2

end TorZeroBridge

section FiniteLengthDevissage₂
variable {R : Type u} [CommRing R]

theorem isSemisimpleModule_of_isTorsionBySet_isMaximal
    (I : Ideal R) [I.IsMaximal] (M : Type u) [AddCommGroup M] [Module R M]
    (htor : Module.IsTorsionBySet R M (I : Set R)) :
    IsSemisimpleModule R M := by
  letI := htor.module
  letI : Field (R ⧸ I) := Ideal.Quotient.field I
  exact htor.isSemisimpleModule_iff.mp inferInstance

theorem isFiniteLength_of_finite_of_torsionBySet_pow
    [IsLocalRing R] [IsNoetherianRing R] (n : ℕ) (M : Type u) [AddCommGroup M]
    [Module R M] [Module.Finite R M]
    (htor : Module.IsTorsionBySet R M ((IsLocalRing.maximalIdeal R ^ n : Ideal R) : Set R)) :
    IsFiniteLength R M := by
  revert M
  induction n with
  | zero =>
    intro M _ _ _ htor
    haveI : Subsingleton M := by
      refine ⟨fun a b => ?_⟩
      have h1 : (1 : R) ∈ ((IsLocalRing.maximalIdeal R ^ 0 : Ideal R) : Set R) := by
        rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
      have ha : (1 : R) • a = 0 := htor (a := ⟨(1 : R), h1⟩)
      have hb : (1 : R) • b = 0 := htor (a := ⟨(1 : R), h1⟩)
      rw [one_smul] at ha hb
      rw [ha, hb]
    exact IsFiniteLength.of_subsingleton
  | succ n ih =>
    intro M _ _ _ htor

    have htorN : Module.IsTorsionBySet R
        (↥((IsLocalRing.maximalIdeal R ^ n : Ideal R) • ⊤ : Submodule R M))
        ((IsLocalRing.maximalIdeal R : Ideal R) : Set R) := by
      rintro ⟨v, hv⟩ ⟨a, ha⟩
      have hav : a • v = 0 := by
        refine Submodule.smul_induction_on hv (fun r hr m _ => ?_)
          (fun u w hu hw => by rw [smul_add, hu, hw, add_zero])
        rw [smul_smul]
        have hmem : a * r ∈ ((IsLocalRing.maximalIdeal R ^ (n + 1) : Ideal R) : Set R) := by
          rw [mul_comm, pow_succ]
          exact Ideal.mul_mem_mul hr ha
        exact htor (a := ⟨a * r, hmem⟩)
      exact Subtype.ext hav
    haveI hssN : IsSemisimpleModule R
        ↥((IsLocalRing.maximalIdeal R ^ n : Ideal R) • ⊤ : Submodule R M) :=
      isSemisimpleModule_of_isTorsionBySet_isMaximal
        (IsLocalRing.maximalIdeal R) _ htorN
    haveI : Module.Finite R
        ↥((IsLocalRing.maximalIdeal R ^ n : Ideal R) • ⊤ : Submodule R M) :=
      Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
    haveI hartN : IsArtinian R
        ↥((IsLocalRing.maximalIdeal R ^ n : Ideal R) • ⊤ : Submodule R M) := inferInstance

    have hquot : IsFiniteLength R
        (M ⧸ ((IsLocalRing.maximalIdeal R ^ n : Ideal R) • ⊤ : Submodule R M)) := by
      refine ih _ ?_
      intro x a
      obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective
        ((IsLocalRing.maximalIdeal R ^ n : Ideal R) • ⊤ : Submodule R M) x
      have hsm : Submodule.mkQ ((IsLocalRing.maximalIdeal R ^ n : Ideal R) • ⊤ :
            Submodule R M) ((a : R) • m) =
          (a : R) • Submodule.mkQ ((IsLocalRing.maximalIdeal R ^ n : Ideal R) • ⊤ :
            Submodule R M) m :=
        map_smul (Submodule.mkQ ((IsLocalRing.maximalIdeal R ^ n : Ideal R) • ⊤ :
          Submodule R M)) (a : R) m
      rw [← hsm, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul a.2 Submodule.mem_top
    rw [isFiniteLength_iff_isNoetherian_isArtinian] at hquot ⊢
    exact ⟨(isNoetherian_iff_submodule_quotient _).mpr ⟨inferInstance, hquot.1⟩,
      (isArtinian_iff_submodule_quotient _).mpr ⟨hartN, hquot.2⟩⟩

theorem isFiniteLength_quotient_pow_smul [IsLocalRing R] [IsNoetherianRing R]
    (n : ℕ) :
    IsFiniteLength R
      (R ⧸ ((IsLocalRing.maximalIdeal R ^ n : Ideal R) • ⊤ : Submodule R R)) := by
  refine isFiniteLength_of_finite_of_torsionBySet_pow n _ ?_
  intro x a
  obtain ⟨r, rfl⟩ :=
    Submodule.mkQ_surjective ((IsLocalRing.maximalIdeal R ^ n : Ideal R) • ⊤ : Submodule R R) x
  have hsm : Submodule.mkQ ((IsLocalRing.maximalIdeal R ^ n : Ideal R) • ⊤ :
        Submodule R R) ((a : R) • r) =
      (a : R) • Submodule.mkQ ((IsLocalRing.maximalIdeal R ^ n : Ideal R) • ⊤ :
        Submodule R R) r :=
    map_smul (Submodule.mkQ ((IsLocalRing.maximalIdeal R ^ n : Ideal R) • ⊤ :
      Submodule R R)) (a : R) r
  rw [← hsm, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.smul_mem_smul a.2 Submodule.mem_top

end FiniteLengthDevissage₂

section DepthBookkeeping
variable {R : Type u} [CommRing R]

theorem tmul_mem_smul_top {B M : Type u} [AddCommGroup B] [Module R B]
    [AddCommGroup M] [Module R M] (a : Ideal R) (P : Submodule R B) {v : B}
    (hv : v ∈ a • P) (m : M) (hvP : v ∈ P) :
    ((⟨v, hvP⟩ : ↥P) ⊗ₜ[R] m) ∈ a • (⊤ : Submodule R (↥P ⊗[R] M)) := by
  have H : v ∈ P ∧ ∀ (h' : v ∈ P),
      ((⟨v, h'⟩ : ↥P) ⊗ₜ[R] m) ∈ a • (⊤ : Submodule R (↥P ⊗[R] M)) := by
    refine Submodule.smul_induction_on hv (fun r hr u hu => ?_) (fun x y hx hy => ?_)
    · refine ⟨P.smul_mem r hu, fun h' => ?_⟩
      have hmk : (⟨r • u, h'⟩ : ↥P) = r • (⟨u, hu⟩ : ↥P) := rfl
      rw [hmk, ← TensorProduct.smul_tmul']
      exact Submodule.smul_mem_smul hr Submodule.mem_top
    · refine ⟨P.add_mem hx.1 hy.1, fun h' => ?_⟩
      have hmk : (⟨x + y, h'⟩ : ↥P) = (⟨x, hx.1⟩ : ↥P) + (⟨y, hy.1⟩ : ↥P) := rfl
      rw [hmk, TensorProduct.add_tmul]
      exact Submodule.add_mem _ (hx.2 hx.1) (hy.2 hy.1)
  exact H.2 hvP

theorem rTensor_inclusion_apply_mem_smul {B M : Type u} [AddCommGroup B]
    [Module R B] [AddCommGroup M] [Module R M] (a : Ideal R) {N P : Submodule R B}
    (hNP : N ≤ P) (hNa : N ≤ a • P) (y : ↥N ⊗[R] M) :
    LinearMap.rTensor M (Submodule.inclusion hNP) y ∈
      a • (⊤ : Submodule R (↥P ⊗[R] M)) := by
  induction y using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | tmul w m =>
    rw [LinearMap.rTensor_tmul]
    exact tmul_mem_smul_top a P (hNa w.2) m (hNP w.2)
  | add y₁ y₂ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂

theorem mem_maximalIdeal_pow_smul_extend {S : Type u} [CommRing S] [Algebra R S]
    [IsLocalRing R] [IsLocalRing S] [IsLocalHom (algebraMap R S)] {W : Type u}
    [AddCommGroup W] [Module R W] [Module S W] [IsScalarTower R S W] (k : ℕ) {z : W}
    (hz : z ∈ ((IsLocalRing.maximalIdeal R ^ k : Ideal R) • ⊤ : Submodule R W)) :
    z ∈ ((IsLocalRing.maximalIdeal S ^ k : Ideal S) • ⊤ : Submodule S W) := by
  refine Submodule.smul_induction_on hz (fun r hr w _ => ?_)
    (fun u v hu hv => Submodule.add_mem _ hu hv)
  rw [← algebraMap_smul S r w]
  refine Submodule.smul_mem_smul ?_ Submodule.mem_top
  have h1 : algebraMap R S r ∈ (IsLocalRing.maximalIdeal R ^ k).map (algebraMap R S) :=
    Ideal.mem_map_of_mem _ hr
  rw [Ideal.map_pow] at h1
  exact Ideal.pow_right_mono (IsLocalRing.map_maximalIdeal_le (algebraMap R S)) k h1

theorem finite_tensorProduct_left (S : Type u) [CommRing S] [Algebra R S]
    (M N : Type u) [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [AddCommGroup N] [Module R N] [Module.Finite S M] [Module.Finite R N] :
    Module.Finite S (M ⊗[R] N) := by
  classical
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' (R := R) (M := N)
  have hsurj : Function.Surjective
      (TensorProduct.AlgebraTensorModule.map (LinearMap.id : M →ₗ[S] M) π) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | tmul m y =>
      obtain ⟨v, rfl⟩ := hπ y
      exact ⟨m ⊗ₜ v, by simp⟩
    | add z₁ z₂ h₁ h₂ =>
      obtain ⟨w₁, rfl⟩ := h₁
      obtain ⟨w₂, rfl⟩ := h₂
      exact ⟨w₁ + w₂, map_add _ _ _⟩
  haveI : Module.Finite S (M ⊗[R] (Fin n → R)) :=
    Module.Finite.equiv (TensorProduct.piScalarRight R S M (Fin n)).symm
  exact Module.Finite.of_surjective _ hsurj

end DepthBookkeeping

section ArtinReesTail
variable {R : Type u} [CommRing R]

theorem mem_range_rTensor_inf_of_ker {M : Type u} [AddCommGroup M]
    [Module R M] (I : Ideal R) (J : Submodule R R)
    (htor1 : ∀ W : Submodule R (R ⧸ J),
      IsZero (((Tor (ModuleCat.{u} R) 1).obj (ModuleCat.of R ((R ⧸ J) ⧸ W))).obj
        (ModuleCat.of R M)))
    {x : ↥I ⊗[R] M} (hx : LinearMap.rTensor M (Submodule.subtype I) x = 0) :
    x ∈ Set.range (LinearMap.rTensor M
      (Submodule.inclusion (inf_le_right : J ⊓ (I : Submodule R R) ≤ I))) := by
  classical
  set g : ↥I →ₗ[R] R ⧸ J := J.mkQ ∘ₗ Submodule.subtype I with hg
  have hker : LinearMap.ker g.rangeRestrict =
      LinearMap.range (Submodule.inclusion
        (inf_le_right : J ⊓ (I : Submodule R R) ≤ I)) := by
    rw [LinearMap.ker_rangeRestrict, hg, LinearMap.ker_comp, Submodule.ker_mkQ,
      Submodule.range_inclusion, Submodule.comap_inf, Submodule.comap_subtype_self,
      inf_top_eq]
  have hexact : Function.Exact
      (Submodule.inclusion (inf_le_right : J ⊓ (I : Submodule R R) ≤ I))
      g.rangeRestrict := LinearMap.exact_iff.mpr hker
  have htex := rTensor_exact M hexact
    (LinearMap.surjective_rangeRestrict (f := g))
  have hinj : Function.Injective
      (LinearMap.rTensor M (Submodule.subtype (LinearMap.range g))) :=
    rTensor_injective_of_torOne_isZero (Submodule.subtype (LinearMap.range g))
      (Submodule.injective_subtype _)
      (htor1 (LinearMap.range (Submodule.subtype (LinearMap.range g))))
  have hfac : (LinearMap.range g).subtype ∘ₗ g.rangeRestrict = g := rfl
  have h0 : LinearMap.rTensor M g.rangeRestrict x = 0 := by
    apply hinj
    rw [← LinearMap.rTensor_comp_apply, hfac, hg, LinearMap.rTensor_comp_apply, hx,
      map_zero, map_zero]
  exact (htex x).mp h0

theorem flat_of_finiteLength_torOne_isZero (R' S M : Type u) [CommRing R']
    [CommRing S] [Algebra R' S] [IsLocalRing R'] [IsLocalRing S] [AddCommGroup M]
    [Module R' M] [Module S M] [IsScalarTower R' S M] (hR : IsNoetherianRing R')
    (hS : IsNoetherianRing S) (hloc : IsLocalHom (algebraMap R' S))
    (hfin : Module.Finite S M)
    (htor : ∀ (N : Type u) [AddCommGroup N] [Module R' N], IsFiniteLength R' N →
      IsZero (((Tor (ModuleCat.{u} R') 1).obj (ModuleCat.of R' N)).obj
        (ModuleCat.of R' M))) :
    Module.Flat R' M := by
  haveI := hR
  haveI := hS
  haveI := hloc
  haveI := hfin
  rw [Module.Flat.iff_rTensor_injective']
  intro I
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  haveI : Module.Finite R' (↥I) := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian I)
  haveI : Module.Finite S (M ⊗[R'] ↥I) :=
    finite_tensorProduct_left S M ↥I
  obtain ⟨c, hc⟩ :=
    Ideal.exists_pow_inf_eq_pow_smul (IsLocalRing.maximalIdeal R') (I : Submodule R' R')

  have hxk : ∀ k : ℕ,
      x ∈ ((IsLocalRing.maximalIdeal R' ^ k : Ideal R') • ⊤ :
        Submodule R' (↥I ⊗[R'] M)) := by
    intro k
    have htor1 : ∀ W : Submodule R'
        (R' ⧸ ((IsLocalRing.maximalIdeal R' ^ (c + k) : Ideal R') • ⊤ : Submodule R' R')),
        IsZero (((Tor (ModuleCat.{u} R') 1).obj
          (ModuleCat.of R'
            ((R' ⧸ ((IsLocalRing.maximalIdeal R' ^ (c + k) : Ideal R') • ⊤ :
              Submodule R' R')) ⧸ W))).obj (ModuleCat.of R' M)) := by
      intro W
      refine htor _ ?_
      exact (isFiniteLength_quotient_pow_smul (c + k)).of_surjective
        (Submodule.mkQ_surjective W)
    obtain ⟨y, hy⟩ := mem_range_rTensor_inf_of_ker I
      ((IsLocalRing.maximalIdeal R' ^ (c + k) : Ideal R') • ⊤) htor1 hx
    have hAR : ((IsLocalRing.maximalIdeal R' ^ (c + k) : Ideal R') • ⊤ : Submodule R' R')
        ⊓ (I : Submodule R' R') ≤
        (IsLocalRing.maximalIdeal R' ^ k : Ideal R') • (I : Submodule R' R') := by
      have h1 := hc (c + k) (Nat.le_add_right c k)
      have h2 : c + k - c = k := by omega
      rw [h1, h2]
      exact Submodule.smul_mono le_rfl inf_le_right
    rw [← hy]
    exact rTensor_inclusion_apply_mem_smul _ inf_le_right hAR y

  set y := TensorProduct.comm R' (↥I) M x with hydef
  have hyk : ∀ k : ℕ,
      y ∈ ((IsLocalRing.maximalIdeal S ^ k : Ideal S) • ⊤ :
        Submodule S (M ⊗[R'] ↥I)) := by
    intro k
    refine mem_maximalIdeal_pow_smul_extend (R := R') k ?_
    have hmap := Submodule.mem_map_of_mem
      (f := (TensorProduct.comm R' (↥I) M).toLinearMap) (hxk k)
    rw [Submodule.map_smul''] at hmap
    exact Submodule.smul_mono le_rfl le_top hmap
  have hy0 : y = 0 := by
    have hbot := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing
      (M := M ⊗[R'] ↥I) (IsLocalRing.maximalIdeal S)
      (Ideal.IsMaximal.ne_top inferInstance)
    have hmem : y ∈ (⨅ k : ℕ, (IsLocalRing.maximalIdeal S ^ k : Ideal S) • ⊤ :
        Submodule S (M ⊗[R'] ↥I)) := Submodule.mem_iInf _ |>.mpr hyk
    rw [hbot] at hmem
    simpa using hmem
  have := (LinearEquiv.map_eq_zero_iff (TensorProduct.comm R' (↥I) M)).mp
    (by rw [← hydef]; exact hy0)
  exact this

theorem flat_of_finiteLength_torOne_isZero_restated (R' S M : Type u) [CommRing R']
    [CommRing S] [Algebra R' S] [IsLocalRing R'] [IsLocalRing S] [AddCommGroup M]
    [Module R' M] [Module S M] [IsScalarTower R' S M] (hR : IsNoetherianRing R')
    (hS : IsNoetherianRing S) (hloc : IsLocalHom (algebraMap R' S))
    (hfin : Module.Finite S M)
    (htor : ∀ (N : Type u) [AddCommGroup N] [Module R' N], IsFiniteLength R' N →
      IsZero (((Tor (ModuleCat R') 1).obj (ModuleCat.of R' N)).obj
        (ModuleCat.of R' M))) :
    Module.Flat R' M :=
  flat_of_finiteLength_torOne_isZero R' S M hR hS hloc hfin htor

end ArtinReesTail

section Devissage
variable {R : Type u} [CommRing R]

theorem tor_isZero_of_iso {X X' Y : ModuleCat.{u} R} (e : X ≅ X') (n : ℕ)
    (h : IsZero (((Tor (ModuleCat.{u} R) n).obj X').obj Y)) :
    IsZero (((Tor (ModuleCat.{u} R) n).obj X).obj Y) :=
  h.of_iso (((Tor (ModuleCat.{u} R) n).mapIso e).app Y)

theorem simple_equiv_residueField (R : Type u) [CommRing R] [IsLocalRing R]
    (S : Type u) [AddCommGroup S] [Module R S] [IsSimpleModule R S] :
    Nonempty (S ≃ₗ[R] IsLocalRing.ResidueField R) := by
  obtain ⟨I, hI, ⟨e⟩⟩ := (isSimpleModule_iff_quot_maximal (R := R) (M := S)).mp ‹_›
  rw [IsLocalRing.eq_maximalIdeal hI] at e
  exact ⟨e⟩

theorem torOne_simple_isZero (R : Type u) [CommRing R] [IsLocalRing R]
    {M : Type u} [AddCommGroup M] [Module R M]
    (hκ : IsZero (((Tor (ModuleCat.{u} R) 1).obj
      (ModuleCat.of R (IsLocalRing.ResidueField R))).obj (ModuleCat.of R M)))
    (S : Type u) [AddCommGroup S] [Module R S] [IsSimpleModule R S] :
    IsZero (((Tor (ModuleCat.{u} R) 1).obj (ModuleCat.of R S)).obj (ModuleCat.of R M)) := by
  obtain ⟨e⟩ := simple_equiv_residueField R S
  exact tor_isZero_of_iso e.toModuleIso 1 hκ

theorem torOne_isZero_of_isFiniteLength {R : Type u} [CommRing R] [IsLocalRing R]
    {M : Type u} [AddCommGroup M] [Module R M]
    (hκ : IsZero (((Tor (ModuleCat.{u} R) 1).obj
      (ModuleCat.of R (IsLocalRing.ResidueField R))).obj (ModuleCat.of R M)))
    (N : Type u) [AddCommGroup N] [Module R N] (hN : IsFiniteLength R N) :
    IsZero (((Tor (ModuleCat.{u} R) 1).obj (ModuleCat.of R N)).obj (ModuleCat.of R M)) := by
  induction hN with
  | @of_subsingleton N _ _ _ =>
    exact tor_one_isZero_of_isZero (ModuleCat.of R N)
      (ModuleCat.isZero_of_subsingleton _) (ModuleCat.of R M)
  | @of_simple_quotient N _ _ N' _ _ ih =>
    obtain ⟨P⟩ : Nonempty (ProjectiveResolution (ModuleCat.of R M)) :=
      HasProjectiveResolution.out
    refine torLES_tor_isZero_X₂ P (LinearMap.shortComplexKer (N'.mkQ))
      (LinearMap.shortExact_shortComplexKer (Submodule.mkQ_surjective N')) 0 ?_ ?_
    · exact tor_isZero_of_iso
        (LinearEquiv.ofEq _ _ (Submodule.ker_mkQ N')).toModuleIso 1 ih
    · exact torOne_simple_isZero R hκ (N ⧸ N')

theorem torOne_isZero_of_isFiniteLength_restated (R M : Type u) [CommRing R]
    [IsLocalRing R] [AddCommGroup M] [Module R M]
    (hκ : Tor1ResVanishing R M)
    (N : Type u) [AddCommGroup N] [Module R N] (hN : IsFiniteLength R N) :
    IsZero (((Tor (ModuleCat R) 1).obj (ModuleCat.of R N)).obj (ModuleCat.of R M)) :=
  torOne_isZero_of_isFiniteLength hκ N hN

end Devissage

end LocalFlatnessCriterion₂
end

open CategoryTheory CategoryTheory.Limits LocalFlatnessCriterion₂ in

theorem solution
    {R : Type u} [CommRing R] {S : Type u} [CommRing S] [Algebra R S]
    [IsLocalRing R] [IsLocalRing S] [IsLocalHom (algebraMap R S)]
    [IsNoetherianRing R] [IsNoetherianRing S]
    {M : Type u} [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [Module.Finite S M]
    (hκ : IsZero (((Tor (ModuleCat.{u} R) 1).obj
      (ModuleCat.of R (IsLocalRing.ResidueField R))).obj (ModuleCat.of R M))) :
    Module.Flat R M := by
  exact flat_of_finiteLength_torOne_isZero_restated R S M ‹_› ‹_› ‹_› ‹_›
    (fun N _ _ hN => torOne_isZero_of_isFiniteLength_restated R M hκ N hN)
end S_Module_flat_of_isLocalHom_of_isNoetherianRing_of_finite_of_tor_one_residueField_isZero_univ
end FermatProofs
end
section

universe u

open CategoryTheory CategoryTheory.Limits

theorem Module.flat_of_isLocalHom_of_isNoetherianRing_of_finite_of_tor_one_residueField_isZero_univ
    {R : Type u} [CommRing R] {S : Type u} [CommRing S] [Algebra R S]
    [IsLocalRing R] [IsLocalRing S] [IsLocalHom (algebraMap R S)]
    [IsNoetherianRing R] [IsNoetherianRing S]
    {M : Type u} [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [Module.Finite S M]
    (hκ : IsZero (((Tor (ModuleCat.{u} R) 1).obj
      (ModuleCat.of R (IsLocalRing.ResidueField R))).obj (ModuleCat.of R M))) :
    Module.Flat R M := by p2m_exact_reverting @_root_.FermatProofs.S_Module_flat_of_isLocalHom_of_isNoetherianRing_of_finite_of_tor_one_residueField_isZero_univ.solution
end
section
namespace FermatProofs.S_IsLocalRing_flat_of_isScalarTower_of_flat_of_flat_quotient_maximalIdeal_map_univ

universe u

set_option autoImplicit false
set_option maxHeartbeats 3200000

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory TensorProduct

noncomputable section

namespace LocalFlatnessCriterionViaTor

abbrev TorOneResidueFieldVanishing (R : Type u) [CommRing R] [IsLocalRing R]
    (M : Type u) [AddCommGroup M] [Module R M] : Prop :=
  IsZero (((Tor (ModuleCat.{u} R) 1).obj
    (ModuleCat.of R (IsLocalRing.ResidueField R))).obj (ModuleCat.of R M))

section TorLES
variable {R : Type u} [CommRing R]

theorem torLES_tensorRight_shortExact {S : ShortComplex (ModuleCat.{u} R)}
    (hS : S.ShortExact) (M : ModuleCat.{u} R) [Module.Flat R M] :
    (S.map (tensorRight M)).ShortExact :=
  ShortComplex.shortExact_of_iso (S.mapNatIso (BraidedCategory.tensorLeftIsoTensorRight M))
    (hS.map_of_exact (tensorLeft M))

@[reducible, simps]
noncomputable def torLES_resolutionTensorSES (S : ShortComplex (ModuleCat.{u} R))
    {Y : ModuleCat.{u} R} (P : ProjectiveResolution Y) :
    ShortComplex (HomologicalComplex (ModuleCat.{u} R) (ComplexShape.down ℕ)) :=
  ShortComplex.mk
    ((NatTrans.mapHomologicalComplex ((curriedTensor (ModuleCat.{u} R)).map S.f)
      (ComplexShape.down ℕ)).app P.complex)
    ((NatTrans.mapHomologicalComplex ((curriedTensor (ModuleCat.{u} R)).map S.g)
      (ComplexShape.down ℕ)).app P.complex)
    (by
      ext i : 1
      change S.f ▷ (P.complex.X i) ≫ S.g ▷ (P.complex.X i) = 0
      rw [← comp_whiskerRight, S.zero, MonoidalPreadditive.zero_whiskerRight])

theorem torLES_resolutionTensorSES_shortExact (S : ShortComplex (ModuleCat.{u} R))
    (hS : S.ShortExact) {Y : ModuleCat.{u} R} (P : ProjectiveResolution Y) :
    (torLES_resolutionTensorSES S P).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  exact torLES_tensorRight_shortExact hS (P.complex.X i)

variable {Y : ModuleCat.{u} R} (P : ProjectiveResolution Y)

noncomputable def torLES_torIso (X : ModuleCat.{u} R) (n : ℕ) :
    ((Tor (ModuleCat.{u} R) n).obj X).obj Y ≅
      ((((curriedTensor (ModuleCat.{u} R)).obj X).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj P.complex).homology n :=
  P.isoLeftDerivedObj ((curriedTensor (ModuleCat.{u} R)).obj X) n

theorem torLES_torMap_app_eq {X X' : ModuleCat.{u} R} (f : X ⟶ X') (n : ℕ) :
    ((Tor (ModuleCat.{u} R) n).map f).app Y =
      (torLES_torIso P X n).hom ≫
        HomologicalComplex.homologyMap
          ((NatTrans.mapHomologicalComplex ((curriedTensor (ModuleCat.{u} R)).map f)
            (ComplexShape.down ℕ)).app P.complex) n ≫
        (torLES_torIso P X' n).inv :=
  P.leftDerived_app_eq ((curriedTensor (ModuleCat.{u} R)).map f) n

noncomputable def torLES_torDelta (S : ShortComplex (ModuleCat.{u} R))
    (hS : S.ShortExact) (n : ℕ) :
    ((Tor (ModuleCat.{u} R) (n + 1)).obj S.X₃).obj Y ⟶
      ((Tor (ModuleCat.{u} R) n).obj S.X₁).obj Y :=
  (torLES_torIso P S.X₃ (n + 1)).hom ≫
    (torLES_resolutionTensorSES_shortExact S hS P).δ (n + 1) n (by simp) ≫
    (torLES_torIso P S.X₁ n).inv

include P in

theorem torLES_torMap_comp_eq_zero (S : ShortComplex (ModuleCat.{u} R)) (n : ℕ) :
    ((Tor (ModuleCat.{u} R) n).map S.f).app Y ≫
      ((Tor (ModuleCat.{u} R) n).map S.g).app Y = 0 := by
  have hz : HomologicalComplex.homologyMap (torLES_resolutionTensorSES S P).f n ≫
      HomologicalComplex.homologyMap (torLES_resolutionTensorSES S P).g n = 0 := by
    rw [← HomologicalComplex.homologyMap_comp, (torLES_resolutionTensorSES S P).zero,
      HomologicalComplex.homologyMap_zero]
  simp only [torLES_resolutionTensorSES_X₁, torLES_resolutionTensorSES_X₂,
    torLES_resolutionTensorSES_X₃] at hz
  rw [torLES_torMap_app_eq P S.f n, torLES_torMap_app_eq P S.g n]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  slice_lhs 2 3 => rw [hz]
  simp

theorem torLES_torMap_comp_torDelta_eq_zero (S : ShortComplex (ModuleCat.{u} R))
    (hS : S.ShortExact) (n : ℕ) :
    ((Tor (ModuleCat.{u} R) (n + 1)).map S.g).app Y ≫ torLES_torDelta P S hS n = 0 := by
  have hz := (torLES_resolutionTensorSES_shortExact S hS P).comp_δ (n + 1) n (by simp)
  simp only [torLES_resolutionTensorSES_X₁, torLES_resolutionTensorSES_X₂,
    torLES_resolutionTensorSES_X₃] at hz
  dsimp only [torLES_torDelta]
  rw [torLES_torMap_app_eq P S.g (n + 1)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  slice_lhs 2 3 => rw [hz]
  simp

theorem torLES_torDelta_comp_eq_zero (S : ShortComplex (ModuleCat.{u} R))
    (hS : S.ShortExact) (n : ℕ) :
    torLES_torDelta P S hS n ≫ ((Tor (ModuleCat.{u} R) n).map S.f).app Y = 0 := by
  have hz := (torLES_resolutionTensorSES_shortExact S hS P).δ_comp (n + 1) n (by simp)
  simp only [torLES_resolutionTensorSES_X₁, torLES_resolutionTensorSES_X₂,
    torLES_resolutionTensorSES_X₃] at hz
  dsimp only [torLES_torDelta]
  rw [torLES_torMap_app_eq P S.f n]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  slice_lhs 2 3 => rw [hz]
  simp

theorem torLES_tor_exact₂ (S : ShortComplex (ModuleCat.{u} R)) (hS : S.ShortExact)
    (n : ℕ) :
    (ShortComplex.mk (((Tor (ModuleCat.{u} R) n).map S.f).app Y)
      (((Tor (ModuleCat.{u} R) n).map S.g).app Y)
      (torLES_torMap_comp_eq_zero P S n)).Exact := by
  refine ShortComplex.exact_of_iso
    (ShortComplex.isoMk (torLES_torIso P S.X₁ n).symm (torLES_torIso P S.X₂ n).symm
      (torLES_torIso P S.X₃ n).symm ?_ ?_)
    ((torLES_resolutionTensorSES_shortExact S hS P).homology_exact₂ n)
  · dsimp only
    rw [torLES_torMap_app_eq P S.f n]
    simp
  · dsimp only
    rw [torLES_torMap_app_eq P S.g n]
    simp

theorem torLES_tor_exact₃ (S : ShortComplex (ModuleCat.{u} R)) (hS : S.ShortExact)
    (n : ℕ) :
    (ShortComplex.mk (((Tor (ModuleCat.{u} R) (n + 1)).map S.g).app Y)
      (torLES_torDelta P S hS n)
      (torLES_torMap_comp_torDelta_eq_zero P S hS n)).Exact := by
  refine ShortComplex.exact_of_iso
    (ShortComplex.isoMk (torLES_torIso P S.X₂ (n + 1)).symm
      (torLES_torIso P S.X₃ (n + 1)).symm (torLES_torIso P S.X₁ n).symm ?_ ?_)
    ((torLES_resolutionTensorSES_shortExact S hS P).homology_exact₃ (n + 1) n (by simp))
  · dsimp only
    rw [torLES_torMap_app_eq P S.g (n + 1)]
    simp
  · dsimp only [torLES_torDelta]
    simp

theorem torLES_tor_exact₁ (S : ShortComplex (ModuleCat.{u} R)) (hS : S.ShortExact)
    (n : ℕ) :
    (ShortComplex.mk (torLES_torDelta P S hS n)
      (((Tor (ModuleCat.{u} R) n).map S.f).app Y)
      (torLES_torDelta_comp_eq_zero P S hS n)).Exact := by
  refine ShortComplex.exact_of_iso
    (ShortComplex.isoMk (torLES_torIso P S.X₃ (n + 1)).symm
      (torLES_torIso P S.X₁ n).symm (torLES_torIso P S.X₂ n).symm ?_ ?_)
    ((torLES_resolutionTensorSES_shortExact S hS P).homology_exact₁ (n + 1) n (by simp))
  · dsimp only [torLES_torDelta]
    simp
  · dsimp only
    rw [torLES_torMap_app_eq P S.f n]
    simp

end TorLES

section TorFV
variable {R : Type u} [CommRing R]

theorem resolutionTensor_exactAt (M : ModuleCat.{u} R) [Module.Flat R M]
    {Y : ModuleCat.{u} R} (P : ProjectiveResolution Y) (n : ℕ) :
    ((((curriedTensor (ModuleCat.{u} R)).obj M).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj P.complex).ExactAt (n + 1) :=
  Module.Flat.lTensor_shortComplex_exact M (P.complex.sc (n + 1))
    (P.complex_exactAt_succ n)

theorem tor_succ_isZero_of_flat_res (M : ModuleCat.{u} R) [Module.Flat R M]
    {Y : ModuleCat.{u} R} (P : ProjectiveResolution Y) (n : ℕ) :
    IsZero (((Tor (ModuleCat.{u} R) (n + 1)).obj M).obj Y) := by
  refine IsZero.of_iso ?_ (torLES_torIso P M (n + 1))
  rw [← HomologicalComplex.exactAt_iff_isZero_homology]
  exact resolutionTensor_exactAt M P n

theorem tor_succ_isZero_of_flat (M : ModuleCat.{u} R) [Module.Flat R M]
    (Y : ModuleCat.{u} R) (n : ℕ) :
    IsZero (((Tor (ModuleCat.{u} R) (n + 1)).obj M).obj Y) := by
  obtain ⟨P⟩ : Nonempty (ProjectiveResolution Y) := HasProjectiveResolution.out
  exact tor_succ_isZero_of_flat_res M P n

theorem tor_one_isZero_of_flat (M : ModuleCat.{u} R) [Module.Flat R M]
    (Y : ModuleCat.{u} R) :
    IsZero (((Tor (ModuleCat.{u} R) 1).obj M).obj Y) :=
  tor_succ_isZero_of_flat M Y 0

end TorFV

section Tor0Nat
variable {R : Type u} [CommRing R]

theorem tor0_opcyclesMap_fromLeftDerivedZero'_naturality
    {Y : ModuleCat.{u} R} (P : ProjectiveResolution Y) {X X' : ModuleCat.{u} R}
    (f : X ⟶ X') :
    HomologicalComplex.opcyclesMap
        ((NatTrans.mapHomologicalComplex ((curriedTensor (ModuleCat.{u} R)).map f)
          (ComplexShape.down ℕ)).app P.complex) 0 ≫
        P.fromLeftDerivedZero' ((curriedTensor (ModuleCat.{u} R)).obj X') =
      P.fromLeftDerivedZero' ((curriedTensor (ModuleCat.{u} R)).obj X) ≫
        ((curriedTensor (ModuleCat.{u} R)).map f).app Y := by
  rw [← cancel_epi (HomologicalComplex.pOpcycles
    ((((curriedTensor (ModuleCat.{u} R)).obj X).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj P.complex) 0)]
  rw [HomologicalComplex.p_opcyclesMap_assoc,
    ProjectiveResolution.pOpcycles_comp_fromLeftDerivedZero', ← Category.assoc,
    ProjectiveResolution.pOpcycles_comp_fromLeftDerivedZero']
  exact (((curriedTensor (ModuleCat.{u} R)).map f).naturality (P.π.f 0)).symm

theorem tor0_tor0_map_fromLeftDerivedZero_naturality
    {Y : ModuleCat.{u} R} (P : ProjectiveResolution Y) {X X' : ModuleCat.{u} R}
    (f : X ⟶ X') :
    ((Tor (ModuleCat.{u} R) 0).map f).app Y ≫
        ((curriedTensor (ModuleCat.{u} R)).obj X').fromLeftDerivedZero.app Y =
      ((curriedTensor (ModuleCat.{u} R)).obj X).fromLeftDerivedZero.app Y ≫
        ((curriedTensor (ModuleCat.{u} R)).map f).app Y := by
  have hM : ((Tor (ModuleCat.{u} R) 0).map f).app Y =
      (torLES_torIso P X 0).hom ≫
        HomologicalComplex.homologyMap
          ((NatTrans.mapHomologicalComplex ((curriedTensor (ModuleCat.{u} R)).map f)
            (ComplexShape.down ℕ)).app P.complex) 0 ≫
        (torLES_torIso P X' 0).inv :=
    torLES_torMap_app_eq P f 0
  have hF : ((curriedTensor (ModuleCat.{u} R)).obj X).fromLeftDerivedZero.app Y =
      (P.isoLeftDerivedObj ((curriedTensor (ModuleCat.{u} R)).obj X) 0).hom ≫
        HomologicalComplex.homologyι
          ((((curriedTensor (ModuleCat.{u} R)).obj X).mapHomologicalComplex
            (ComplexShape.down ℕ)).obj P.complex) 0 ≫
        P.fromLeftDerivedZero' ((curriedTensor (ModuleCat.{u} R)).obj X) :=
    ProjectiveResolution.fromLeftDerivedZero_eq P
      ((curriedTensor (ModuleCat.{u} R)).obj X)
  have hG : ((curriedTensor (ModuleCat.{u} R)).obj X').fromLeftDerivedZero.app Y =
      (P.isoLeftDerivedObj ((curriedTensor (ModuleCat.{u} R)).obj X') 0).hom ≫
        HomologicalComplex.homologyι
          ((((curriedTensor (ModuleCat.{u} R)).obj X').mapHomologicalComplex
            (ComplexShape.down ℕ)).obj P.complex) 0 ≫
        P.fromLeftDerivedZero' ((curriedTensor (ModuleCat.{u} R)).obj X') :=
    ProjectiveResolution.fromLeftDerivedZero_eq P
      ((curriedTensor (ModuleCat.{u} R)).obj X')
  have hι : HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex ((curriedTensor (ModuleCat.{u} R)).map f)
          (ComplexShape.down ℕ)).app P.complex) 0 ≫
        HomologicalComplex.homologyι
          ((((curriedTensor (ModuleCat.{u} R)).obj X').mapHomologicalComplex
            (ComplexShape.down ℕ)).obj P.complex) 0 =
      HomologicalComplex.homologyι
          ((((curriedTensor (ModuleCat.{u} R)).obj X).mapHomologicalComplex
            (ComplexShape.down ℕ)).obj P.complex) 0 ≫
        HomologicalComplex.opcyclesMap
          ((NatTrans.mapHomologicalComplex ((curriedTensor (ModuleCat.{u} R)).map f)
            (ComplexShape.down ℕ)).app P.complex) 0 := by
    apply HomologicalComplex.homologyι_naturality
  have hO := tor0_opcyclesMap_fromLeftDerivedZero'_naturality P f
  have hbr : ∀ {Z : ModuleCat.{u} R}
      (h : ((((curriedTensor (ModuleCat.{u} R)).obj X').mapHomologicalComplex
        (ComplexShape.down ℕ)).obj P.complex).homology 0 ⟶ Z),
      (torLES_torIso P X' 0).inv ≫
        (P.isoLeftDerivedObj ((curriedTensor (ModuleCat.{u} R)).obj X') 0).hom ≫ h = h :=
    fun {Z} h => (torLES_torIso P X' 0).inv_hom_id_assoc h
  have hbr2 : (torLES_torIso P X 0).hom =
      (P.isoLeftDerivedObj ((curriedTensor (ModuleCat.{u} R)).obj X) 0).hom := rfl
  rw [hM, hF, hG]
  simp only [Category.assoc]

  refine Eq.trans (whisker_eq _ (whisker_eq _ (hbr _))) ?_
  refine Eq.trans (whisker_eq _ ((Category.assoc _ _ _).symm)) ?_
  refine Eq.trans (whisker_eq _ (eq_whisker hι _)) ?_
  refine Eq.trans (whisker_eq _ (Category.assoc _ _ _)) ?_
  refine Eq.trans (whisker_eq _ (whisker_eq _ hO)) ?_
  exact eq_whisker hbr2 _

end Tor0Nat

section TorVanishingOfIdealTensor
variable {R : Type u} [CommRing R]

theorem tor0_map_mono_of_rTensor_injective {X X' : ModuleCat.{u} R}
    (f : X ⟶ X') (Y : ModuleCat.{u} R)
    (hinj : Function.Injective (LinearMap.rTensor Y f.hom)) :
    Mono (((Tor (ModuleCat.{u} R) 0).map f).app Y) := by
  obtain ⟨P⟩ : Nonempty (ProjectiveResolution Y) := HasProjectiveResolution.out
  haveI : PreservesFiniteColimits ((curriedTensor (ModuleCat.{u} R)).obj X) :=
    PreservesColimitsOfSize.preservesFiniteColimits _
  haveI : PreservesFiniteColimits ((curriedTensor (ModuleCat.{u} R)).obj X') :=
    PreservesColimitsOfSize.preservesFiniteColimits _
  have hsq := tor0_tor0_map_fromLeftDerivedZero_naturality P f
  rw [ModuleCat.mono_iff_injective]
  intro a b hab
  have hpt : ∀ z,
      ((((curriedTensor (ModuleCat.{u} R)).obj X').fromLeftDerivedZero.app Y).hom)
        (((((Tor (ModuleCat.{u} R) 0).map f).app Y).hom) z) =
      ((((curriedTensor (ModuleCat.{u} R)).map f).app Y).hom)
        (((((curriedTensor (ModuleCat.{u} R)).obj X).fromLeftDerivedZero.app Y).hom) z) :=
    fun z => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hsq) z
  have hinj' : Function.Injective
      ((((curriedTensor (ModuleCat.{u} R)).map f).app Y).hom) := hinj
  have hiso : Function.Injective
      ((((curriedTensor (ModuleCat.{u} R)).obj X).fromLeftDerivedZero.app Y).hom) :=
    (ModuleCat.mono_iff_injective _).mp (IsIso.mono_of_iso _)
  apply hiso; apply hinj'; rw [← hpt a, ← hpt b, hab]

theorem tor1_isZero_of_flat_of_rTensor_inj
    (S : ShortComplex (ModuleCat.{u} R)) (hS : S.ShortExact) [Module.Flat R S.X₂]
    (Y : ModuleCat.{u} R)
    (hinj : Function.Injective (LinearMap.rTensor Y S.f.hom)) :
    IsZero (((Tor (ModuleCat.{u} R) 1).obj S.X₃).obj Y) := by
  obtain ⟨P⟩ : Nonempty (ProjectiveResolution Y) := HasProjectiveResolution.out
  haveI : Mono (((Tor (ModuleCat.{u} R) 0).map S.f).app Y) :=
    tor0_map_mono_of_rTensor_injective S.f Y hinj
  have hδ : torLES_torDelta P S hS 0 = 0 := by
    rw [← cancel_mono (((Tor (ModuleCat.{u} R) 0).map S.f).app Y),
      torLES_torDelta_comp_eq_zero P S hS 0, zero_comp]
  have h2 : IsZero (((Tor (ModuleCat.{u} R) 1).obj S.X₂).obj Y) :=
    tor_one_isZero_of_flat S.X₂ Y
  exact (torLES_tor_exact₃ P S hS 0).isZero_X₂ (h2.eq_of_src _ _) hδ

theorem idealSES_shortExact {S : Type u} [CommRing S] (I : Ideal S) :
    (ShortComplex.mk (ModuleCat.ofHom I.subtype) (ModuleCat.ofHom (Submodule.mkQ I))
      (by rw [← ModuleCat.ofHom_comp]; exact congrArg _ (LinearMap.ext fun a =>
        (Submodule.Quotient.mk_eq_zero _).mpr a.2))).ShortExact := by
  refine ModuleCat.shortComplex_shortExact _ ?_ ?_ ?_
  · exact (LinearMap.exact_subtype_mkQ I)
  · exact Submodule.injective_subtype I
  · exact Submodule.mkQ_surjective I

theorem tor1_isZero_of_tor1_of_rTensor_inj
    (S : ShortComplex (ModuleCat.{u} R)) (hS : S.ShortExact) (Y : ModuleCat.{u} R)
    (h2 : IsZero (((Tor (ModuleCat.{u} R) 1).obj S.X₂).obj Y))
    (hinj : Function.Injective (LinearMap.rTensor Y S.f.hom)) :
    IsZero (((Tor (ModuleCat.{u} R) 1).obj S.X₃).obj Y) := by
  obtain ⟨P⟩ : Nonempty (ProjectiveResolution Y) := HasProjectiveResolution.out
  haveI : Mono (((Tor (ModuleCat.{u} R) 0).map S.f).app Y) :=
    tor0_map_mono_of_rTensor_injective S.f Y hinj
  have hδ : torLES_torDelta P S hS 0 = 0 := by
    rw [← cancel_mono (((Tor (ModuleCat.{u} R) 0).map S.f).app Y),
      torLES_torDelta_comp_eq_zero P S hS 0, zero_comp]
  exact (torLES_tor_exact₃ P S hS 0).isZero_X₂ (h2.eq_of_src _ _) hδ

end TorVanishingOfIdealTensor

abbrev TorOneIdealQuotientVanishing (R : Type u) [CommRing R] (I : Ideal R)
    (M : Type u) [AddCommGroup M] [Module R M] : Prop :=
  Limits.IsZero
    (((Tor (ModuleCat R) 1).obj (ModuleCat.of R (R ⧸ I))).obj (ModuleCat.of R M))

abbrev FibrewiseFlatTorOneVanishing : Prop :=
  ∀ (R S S' : Type u) [CommRing R] [CommRing S] [CommRing S']
    [Algebra R S] [Algebra S S'] [Algebra R S'] [IsScalarTower R S S']
    [IsLocalRing R] [IsLocalRing S] [IsLocalRing S']
    [IsLocalHom (algebraMap R S)] [IsLocalHom (algebraMap S S')],
    Module.Flat R S' →
    TorOneIdealQuotientVanishing S ((IsLocalRing.maximalIdeal R).map (algebraMap R S)) S'

abbrev IdealRTensorInjective : Prop :=
  ∀ (R S S' : Type u) [CommRing R] [CommRing S] [CommRing S']
    [Algebra R S] [Algebra S S'] [Algebra R S'] [IsScalarTower R S S']
    [IsLocalRing R] [IsLocalRing S] [IsLocalRing S']
    [IsLocalHom (algebraMap R S)] [IsLocalHom (algebraMap S S')],
    Module.Flat R S' →
    Function.Injective
      (((IsLocalRing.maximalIdeal R).map (algebraMap R S)).subtype.rTensor S')

theorem torVanish_of_idealRTensorInj (hInj : IdealRTensorInjective.{u}) :
    FibrewiseFlatTorOneVanishing.{u} := by
  intro R S S' _ _ _ _ _ _ _ _ _ _ _ _ hflat
  haveI : Module.Flat S (ModuleCat.of S S) := inferInstanceAs (Module.Flat S S)
  exact tor1_isZero_of_flat_of_rTensor_inj _
    (idealSES_shortExact ((IsLocalRing.maximalIdeal R).map (algebraMap R S)))
    (ModuleCat.of S S') (hInj R S S' hflat)

abbrev IdealTowerTensorFactorization : Prop :=
  ∀ (R S S' : Type u) [CommRing R] [CommRing S] [CommRing S']
    [Algebra R S] [Algebra S S'] [Algebra R S'] [IsScalarTower R S S']
    [IsLocalRing R] [IsLocalRing S] [IsLocalRing S']
    [IsLocalHom (algebraMap R S)] [IsLocalHom (algebraMap S S')],
    let I := (IsLocalRing.maximalIdeal R).map (algebraMap R S)
    ∃ γ : (IsLocalRing.maximalIdeal R) ⊗[R] S' → I ⊗[S] S',
      Function.Surjective γ ∧
      ∀ z, (TensorProduct.lid S S') (I.subtype.rTensor S' (γ z))
        = (TensorProduct.lid R S') ((IsLocalRing.maximalIdeal R).subtype.rTensor S' z)

theorem idealRTensorInj_of_towerFactor (hFactor : IdealTowerTensorFactorization.{u}) :
    IdealRTensorInjective.{u} := by
  intro R S S' _ _ _ _ _ _ _ _ _ _ _ _ hflat
  obtain ⟨γ, hγ, hcomm⟩ := hFactor R S S'
  have hRinj : Function.Injective ((IsLocalRing.maximalIdeal R).subtype.rTensor S') :=
    Module.Flat.iff_rTensor_injective'.mp hflat (IsLocalRing.maximalIdeal R)
  intro a b hab
  obtain ⟨x, rfl⟩ := hγ a; obtain ⟨y, rfl⟩ := hγ b
  refine congrArg γ (((TensorProduct.lid R S').injective.comp hRinj) ?_)
  exact (hcomm x).symm.trans
    ((congrArg (⇑(TensorProduct.lid S S')) hab).trans (hcomm y))

theorem idealTowerTensorFactor_proved : IdealTowerTensorFactorization.{u} := by
  intro R S S' _ _ _ _ _ _ _ _ _ _ _ _

  set mR := IsLocalRing.maximalIdeal R
  set I := mR.map (algebraMap R S) with hI_def

  let toI : mR → I := fun m => ⟨algebraMap R S m.1, Ideal.mem_map_of_mem _ m.2⟩

  let γbil : mR →ₗ[R] S' →ₗ[R] I ⊗[S] S' :=
    { toFun := fun m =>
        { toFun := fun s' => toI m ⊗ₜ[S] s'
          map_add' := fun _ _ => TensorProduct.tmul_add _ _ _
          map_smul' := fun r s' =>
            show toI m ⊗ₜ[S] (r • s') = r • toI m ⊗ₜ[S] s' from
              TensorProduct.tmul_smul r (toI m) s' }
      map_add' := fun m₁ m₂ => LinearMap.ext fun s' => by
        show toI (m₁ + m₂) ⊗ₜ[S] s' = toI m₁ ⊗ₜ[S] s' + toI m₂ ⊗ₜ[S] s'
        rw [← TensorProduct.add_tmul]; congr 1; exact Subtype.ext (by simp [toI])
      map_smul' := fun r m => LinearMap.ext fun s' => by
        show toI (r • m) ⊗ₜ[S] s' = r • toI m ⊗ₜ[S] s'
        rw [TensorProduct.smul_tmul']; congr 1
        exact Subtype.ext (by simp [toI, Algebra.smul_def]) }
  refine ⟨TensorProduct.lift γbil, ?_, ?_⟩
  ·
    intro w
    induction w using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | add w₁ w₂ h₁ h₂ =>
        obtain ⟨z₁, hz₁⟩ := h₁; obtain ⟨z₂, hz₂⟩ := h₂
        exact ⟨z₁ + z₂, by rw [map_add, hz₁, hz₂]⟩
    | tmul i s' =>

        suffices h : ∀ (x : S) (hx : x ∈ I) (t : S'),
            ∃ z, TensorProduct.lift γbil z = (⟨x, hx⟩ : I) ⊗ₜ[S] t from h i.1 i.2 s'
        intro x hx
        refine Submodule.span_induction
          (p := fun x hx => ∀ t : S',
            ∃ z, TensorProduct.lift γbil z = (⟨x, hx⟩ : I) ⊗ₜ[S] t)
          ?_ ?_ ?_ ?_ hx
        ·
          rintro _ ⟨r, hr, rfl⟩ t
          exact ⟨(⟨r, hr⟩ : mR) ⊗ₜ[R] t, by
            simp only [lift.tmul, γbil, LinearMap.coe_mk, AddHom.coe_mk]; rfl⟩
        ·
          intro t; exact ⟨0, (map_zero _).trans (TensorProduct.zero_tmul _ t).symm⟩
        ·
          intro x y hx hy hpx hpy t
          obtain ⟨z₁, hz₁⟩ := hpx t; obtain ⟨z₂, hz₂⟩ := hpy t
          exact ⟨z₁ + z₂, by rw [map_add, hz₁, hz₂, ← TensorProduct.add_tmul]; rfl⟩
        ·
          intro a x hx hpx t
          obtain ⟨z, hz⟩ := hpx (a • t)
          exact ⟨z, by rw [hz, ← TensorProduct.smul_tmul]; rfl⟩
  ·
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul m s' =>
        simp only [lift.tmul, γbil, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.rTensor_tmul, Submodule.coe_subtype, TensorProduct.lid_tmul]
        exact IsScalarTower.algebraMap_smul S (m : R) s'

theorem residueQuotSES_shortExact {S : Type u} [CommRing S] [IsLocalRing S]
    (I : Ideal S) (hI_le : I ≤ IsLocalRing.maximalIdeal S) :
    (ShortComplex.mk
      (ModuleCat.ofHom
        (Submodule.map (Submodule.mkQ I) (IsLocalRing.maximalIdeal S)).subtype)
      (ModuleCat.ofHom (Submodule.liftQ I
        (Submodule.mkQ (IsLocalRing.maximalIdeal S)) (by rwa [Submodule.ker_mkQ])))
      (by rw [← ModuleCat.ofHom_comp]; exact congrArg _ (LinearMap.ext fun a => by
        obtain ⟨x, hx, hxa⟩ := Submodule.mem_map.mp a.2
        simp only [LinearMap.comp_apply, Submodule.coe_subtype, ← hxa]
        exact (Submodule.Quotient.mk_eq_zero _).mpr hx))).ShortExact := by
  refine ModuleCat.shortComplex_shortExact _ ?_ ?_ ?_
  ·
    exact LinearMap.exact_iff.mpr ((Submodule.ker_liftQ _ _ _).trans
      (by simp only [Submodule.ker_mkQ]; exact (Submodule.range_subtype _).symm))
  · exact Submodule.injective_subtype _
  ·
    exact LinearMap.range_eq_top.mp
      ((Submodule.range_liftQ _ _ _).trans (Submodule.range_mkQ _))

abbrev TorOneResidueChangeOfRings : Prop :=
  ∀ (R S S' : Type u) [CommRing R] [CommRing S] [CommRing S']
    [Algebra R S] [Algebra S S'] [Algebra R S'] [IsScalarTower R S S']
    [IsLocalRing R] [IsLocalRing S] [IsLocalRing S']
    [IsLocalHom (algebraMap R S)] [IsLocalHom (algebraMap S S')],
    letI : Algebra (S ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S))
        (S' ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S')) :=
      Ideal.Quotient.algebraQuotientOfLEComap (Ideal.map_le_iff_le_comap.mp (le_of_eq
        (by rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq R S S'])))
    TorOneIdealQuotientVanishing S ((IsLocalRing.maximalIdeal R).map (algebraMap R S)) S' →
    Module.Flat (S ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S))
      (S' ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S')) →
    TorOneResidueFieldVanishing S S'

abbrev ResidueQuotKerTensorInjective : Prop :=
  ∀ (R S S' : Type u) [CommRing R] [CommRing S] [CommRing S']
    [Algebra R S] [Algebra S S'] [Algebra R S'] [IsScalarTower R S S']
    [IsLocalRing R] [IsLocalRing S] [IsLocalRing S']
    [IsLocalHom (algebraMap R S)] [IsLocalHom (algebraMap S S')],
    letI : Algebra (S ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S))
        (S' ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S')) :=
      Ideal.Quotient.algebraQuotientOfLEComap (Ideal.map_le_iff_le_comap.mp (le_of_eq
        (by rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq R S S'])))
    let I := (IsLocalRing.maximalIdeal R).map (algebraMap R S)
    let K : Submodule S (S ⧸ I) :=
      Submodule.map (Submodule.mkQ I) (IsLocalRing.maximalIdeal S)
    Module.Flat (S ⧸ I) (S' ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S')) →
    Function.Injective (K.subtype.rTensor S')

section BaseChange
set_option synthInstance.maxHeartbeats 240000
variable {S S' : Type u} [CommRing S] [CommRing S'] [Algebra S S']
variable (I : Ideal S)

theorem idealMap_restrictScalars_eq_submoduleMap (J : Ideal S) :
    ((J.map (Ideal.Quotient.mk I) : Ideal (S ⧸ I)) : Submodule (S ⧸ I) (S ⧸ I)).restrictScalars S
      = Submodule.map (Submodule.mkQ I) (J : Submodule S S) := by
  ext z
  simp only [Submodule.restrictScalars_mem, Submodule.mem_map, Submodule.mkQ_apply]
  exact ⟨fun h => (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp h,
    fun ⟨x, hx, hxz⟩ => hxz ▸ Ideal.mem_map_of_mem _ hx⟩

theorem restrictScalars_subtype_rTensor_inj_of_flat
    (K' : Ideal (S ⧸ I)) [Module.Flat (S ⧸ I) ((S ⧸ I) ⊗[S] S')] :
    Function.Injective
      ((Submodule.subtype ((K' : Submodule (S ⧸ I) (S ⧸ I)).restrictScalars S)).rTensor S') := by

  have hinjQ : Function.Injective (K'.subtype.rTensor ((S ⧸ I) ⊗[S] S')) :=
    Module.Flat.rTensor_preserves_injective_linearMap K'.subtype
      (Submodule.injective_subtype K')

  let eK : ↥K' ⊗[S ⧸ I] ((S ⧸ I) ⊗[S] S') →ₗ[S ⧸ I] ↥K' ⊗[S] S' :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange S (S ⧸ I) (S ⧸ I) K' S').toLinearMap
  let eQ : (S ⧸ I) ⊗[S ⧸ I] ((S ⧸ I) ⊗[S] S') →ₗ[S ⧸ I] (S ⧸ I) ⊗[S] S' :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange S (S ⧸ I) (S ⧸ I) (S ⧸ I) S').toLinearMap
  have hnat : ∀ w, (Submodule.subtype
        ((K' : Submodule (S ⧸ I) (S ⧸ I)).restrictScalars S)).rTensor S' (eK w)
      = eQ (K'.subtype.rTensor ((S ⧸ I) ⊗[S] S') w) := fun w => by
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero]; exact map_zero _
    | tmul k ab =>
      induction ab using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.tmul_zero, map_zero]; exact map_zero _
      | tmul a n => rfl
      | add x y hx hy =>
        simp only [TensorProduct.tmul_add, map_add]
        exact (map_add _ _ _).trans (congrArg₂ HAdd.hAdd hx hy)
    | add x y hx hy =>
      simp only [map_add]; exact (map_add _ _ _).trans (congrArg₂ HAdd.hAdd hx hy)

  intro z₁ z₂ hz
  obtain ⟨w₁, rfl⟩ :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange S (S ⧸ I) (S ⧸ I) K' S').surjective z₁
  obtain ⟨w₂, rfl⟩ :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange S (S ⧸ I) (S ⧸ I) K' S').surjective z₂
  exact congrArg eK (hinjQ
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange S (S ⧸ I) (S ⧸ I)
      (S ⧸ I) S').injective ((hnat w₁).symm.trans (hz.trans (hnat w₂)))))

end BaseChange

theorem residueQuotKerTensorInjPinned_proved :
    ResidueQuotKerTensorInjective.{u} := by
  intro R S S' _ _ _ _ _ _ _ _ _ _ _ _ I K hflat

  letI : Algebra (S ⧸ I) (S' ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S')) :=
    Ideal.Quotient.algebraQuotientOfLEComap (Ideal.map_le_iff_le_comap.mp (le_of_eq
      (by rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq R S S'])))

  have heq : I.map (algebraMap S S') = (IsLocalRing.maximalIdeal R).map (algebraMap R S') := by
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq R S S']

  haveI : Module.Flat (S ⧸ I) ((S ⧸ I) ⊗[S] S') := by
    refine (Module.Flat.equiv_iff ?_).mpr hflat
    exact (Algebra.TensorProduct.quotIdealMapEquivQuotTensor S' I).symm.toLinearEquiv.trans
      { __ := Submodule.quotEquivOfEq _ _ heq
        map_smul' := fun c x => by
          induction c using Quotient.inductionOn'
          induction x using Quotient.inductionOn'
          rfl }

  show Function.Injective ((Submodule.map (Submodule.mkQ I)
    (IsLocalRing.maximalIdeal S)).subtype.rTensor S')
  rw [← idealMap_restrictScalars_eq_submoduleMap I (IsLocalRing.maximalIdeal S)]
  exact restrictScalars_subtype_rTensor_inj_of_flat I
    ((IsLocalRing.maximalIdeal S).map (Ideal.Quotient.mk I))

theorem stacks10_99_8Pinned_of_KPinned
    (hKp : ResidueQuotKerTensorInjective.{u}) : TorOneResidueChangeOfRings.{u} := by
  intro R S S' _ _ _ _ _ _ _ _ _ _ _ _ htor hflat
  have hI_le : (IsLocalRing.maximalIdeal R).map (algebraMap R S) ≤
      IsLocalRing.maximalIdeal S :=
    IsLocalRing.le_maximalIdeal (ne_of_lt
      (IsLocalRing.map_maximalIdeal_lt_top (algebraMap R S)))
  exact tor1_isZero_of_tor1_of_rTensor_inj _
    (residueQuotSES_shortExact
      ((IsLocalRing.maximalIdeal R).map (algebraMap R S)) hI_le)
    (ModuleCat.of S S') htor (hKp R S S' hflat)

private theorem localFlatnessCriterion_trunkStump {R S M : Type u} [CommRing R] [CommRing S]
    [Algebra R S] [IsLocalRing R] [IsLocalRing S] [AddCommGroup M]
    [Module R M] [Module S M] [IsScalarTower R S M]
    (hR : IsNoetherianRing R) (hS : IsNoetherianRing S)
    (hloc : IsLocalHom (algebraMap R S)) (hfin : Module.Finite S M)
    (hκ : TorOneResidueFieldVanishing R M) : Module.Flat R M := by
  haveI := hR; haveI := hS; haveI := hloc; haveI := hfin
  exact Module.flat_of_isLocalHom_of_isNoetherianRing_of_finite_of_tor_one_residueField_isZero_univ
    (S := S) hκ

end LocalFlatnessCriterionViaTor

end

open LocalFlatnessCriterionViaTor in

theorem solution
    {R S S' : Type u} [CommRing R] [CommRing S] [CommRing S']
    [Algebra R S] [Algebra S S'] [Algebra R S'] [IsScalarTower R S S']
    [IsLocalRing R] [IsLocalRing S] [IsLocalRing S']
    [IsLocalHom (algebraMap R S)] [IsLocalHom (algebraMap S S')]
    [IsNoetherianRing S] [IsNoetherianRing S'] :
    letI : Algebra (S ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S))
        (S' ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S')) :=
      Ideal.Quotient.algebraQuotientOfLEComap (Ideal.map_le_iff_le_comap.mp (le_of_eq
        (by rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq R S S'])))
    Module.Flat R S' →
    Module.Flat (S ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S))
        (S' ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S')) →
    Module.Flat S S' := by
  intro hflat exists_place_above₆
  exact localFlatnessCriterion_trunkStump (R := S) (S := S') (M := S') ‹_› ‹_› inferInstance inferInstance
    ((stacks10_99_8Pinned_of_KPinned residueQuotKerTensorInjPinned_proved)
      R S S'
      ((torVanish_of_idealRTensorInj
        (idealRTensorInj_of_towerFactor idealTowerTensorFactor_proved))
        R S S' hflat)
      exists_place_above₆)
end S_IsLocalRing_flat_of_isScalarTower_of_flat_of_flat_quotient_maximalIdeal_map_univ
end FermatProofs
end
section

universe u

theorem IsLocalRing.flat_of_isScalarTower_of_flat_of_flat_quotient_maximalIdeal_map_univ
    {R S S' : Type u} [CommRing R] [CommRing S] [CommRing S']
    [Algebra R S] [Algebra S S'] [Algebra R S'] [IsScalarTower R S S']
    [IsLocalRing R] [IsLocalRing S] [IsLocalRing S']
    [IsLocalHom (algebraMap R S)] [IsLocalHom (algebraMap S S')]
    [IsNoetherianRing S] [IsNoetherianRing S'] :
    letI : Algebra (S ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S))
        (S' ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S')) :=
      Ideal.Quotient.algebraQuotientOfLEComap (Ideal.map_le_iff_le_comap.mp (le_of_eq
        (by rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq R S S'])))
    Module.Flat R S' →
    Module.Flat (S ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S))
        (S' ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S')) →
    Module.Flat S S' := by p2m_exact_reverting @_root_.FermatProofs.S_IsLocalRing_flat_of_isScalarTower_of_flat_of_flat_quotient_maximalIdeal_map_univ.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_flat_schemeNsmul_of_isFinite_of_abelianSchemePropertyBundle
attribute [-instance] instTopologicallyFGOfFiniteType
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false
set_option maxHeartbeats 6400000

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

noncomputable section

namespace FiberInclusionStalkKernel

abbrev FiberInclusionStalkMapKer : Prop :=
  ∀ (R : Type u) [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    (s : Spec (CommRingCat.of R)) (q : f.fiber s),
    RingHom.ker ((f.fiberι s).stalkMap q).hom =
      (IsLocalRing.maximalIdeal
        ((Spec (CommRingCat.of R)).presheaf.stalk (f.base ((f.fiberι s).base q)))).map
        (f.stalkMap ((f.fiberι s).base q)).hom

theorem map_stalkMap_congr_point {S X : Scheme.{u}} (f : X ⟶ S) (y y' : X)
    (hyy' : y = y') :
    ((IsLocalRing.maximalIdeal (S.presheaf.stalk (f.base y))).map (f.stalkMap y).hom).map
        (X.presheaf.stalkCongr (.of_eq hyy')).hom.hom =
      (IsLocalRing.maximalIdeal (S.presheaf.stalk (f.base y'))).map (f.stalkMap y').hom := by
  subst hyy'
  simp [TopCat.Presheaf.stalkCongr, TopCat.Presheaf.stalkSpecializes_refl, Ideal.map_id]

abbrev FiberInclusionStalkMapKerAffine : Prop :=
  ∀ (R : Type u) (S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (s : Spec (CommRingCat.of R))
    (q : (Spec.map (CommRingCat.ofHom (algebraMap R S))).fiber s),
    RingHom.ker (((Spec.map (CommRingCat.ofHom (algebraMap R S))).fiberι s).stalkMap q).hom =
      (IsLocalRing.maximalIdeal
        ((Spec (CommRingCat.of R)).presheaf.stalk
          ((Spec.map (CommRingCat.ofHom (algebraMap R S))).base
            (((Spec.map (CommRingCat.ofHom (algebraMap R S))).fiberι s).base q)))).map
        ((Spec.map (CommRingCat.ofHom (algebraMap R S))).stalkMap
          (((Spec.map (CommRingCat.ofHom (algebraMap R S))).fiberι s).base q)).hom

theorem kerEq_of_congr_hom {S X : Scheme.{u}} (f f' : X ⟶ S) (hff' : f = f')
    (s : S) (q : f.fiber s)
    (hall : ∀ q' : f'.fiber s, RingHom.ker ((f'.fiberι s).stalkMap q').hom =
      (IsLocalRing.maximalIdeal (S.presheaf.stalk (f'.base ((f'.fiberι s).base q')))).map
        (f'.stalkMap ((f'.fiberι s).base q')).hom) :
    RingHom.ker ((f.fiberι s).stalkMap q).hom =
      (IsLocalRing.maximalIdeal (S.presheaf.stalk (f.base ((f.fiberι s).base q)))).map
        (f.stalkMap ((f.fiberι s).base q)).hom := by
  subst hff'; exact hall q

theorem kerEq_congr_point {S X : Scheme.{u}} (f : X ⟶ S) (s : S)
    (q q' : f.fiber s) (hqq' : q = q')
    (h : RingHom.ker ((f.fiberι s).stalkMap q).hom =
      (IsLocalRing.maximalIdeal (S.presheaf.stalk (f.base ((f.fiberι s).base q)))).map
        (f.stalkMap ((f.fiberι s).base q)).hom) :
    RingHom.ker ((f.fiberι s).stalkMap q').hom =
      (IsLocalRing.maximalIdeal (S.presheaf.stalk (f.base ((f.fiberι s).base q')))).map
        (f.stalkMap ((f.fiberι s).base q')).hom := by
  subst hqq'; exact h

theorem ker_hom_comp_of_isIso {A B C : CommRingCat.{u}} (f : A ⟶ B) (g : B ⟶ C)
    [IsIso g] : RingHom.ker (f ≫ g).hom = RingHom.ker f.hom := by
  rw [CommRingCat.hom_comp]
  exact RingHom.ker_comp_of_injective _ (ConcreteCategory.bijective_of_isIso g).1

theorem ker_hom_comp_comap {A B C : CommRingCat.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    RingHom.ker (f ≫ g).hom = (RingHom.ker g.hom).comap f.hom := by
  rw [CommRingCat.hom_comp, ← RingHom.comap_ker]

theorem comap_map_of_isIso {A B : CommRingCat.{u}} (f : A ⟶ B) [IsIso f]
    (I : Ideal A) : (I.map f.hom).comap f.hom = I :=
  Ideal.comap_map_of_bijective _ (ConcreteCategory.bijective_of_isIso f)

theorem ker_stalkMap_comp_strip {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : X) [IsIso (f.stalkMap x)] :
    RingHom.ker ((f ≫ g).stalkMap x).hom = RingHom.ker (g.stalkMap (f x)).hom := by
  rw [Scheme.Hom.stalkMap_comp]
  exact RingHom.ker_comp_of_injective _ (ConcreteCategory.bijective_of_isIso (f.stalkMap x)).1

theorem ker_stalkMap_comp_peel {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : X) :
    RingHom.ker ((f ≫ g).stalkMap x).hom =
      (RingHom.ker (f.stalkMap x).hom).comap (g.stalkMap (f x)).hom := by
  rw [Scheme.Hom.stalkMap_comp]
  exact (RingHom.comap_ker (f.stalkMap x).hom (g.stalkMap (f x)).hom).symm

theorem kerEq_of_openImmersion {S X Z : Scheme.{u}} (f : X ⟶ S) (m : Z ⟶ X)
    [IsOpenImmersion m] (s : S) (q : f.fiber s)
    (hq : (f.fiberι s) q ∈ Set.range m)
    (hall : ∀ w : (m ≫ f).fiber s,
      RingHom.ker (((m ≫ f).fiberι s).stalkMap w).hom =
        (IsLocalRing.maximalIdeal
          (S.presheaf.stalk ((m ≫ f) (((m ≫ f).fiberι s) w)))).map
          ((m ≫ f).stalkMap (((m ≫ f).fiberι s) w)).hom) :
    RingHom.ker ((f.fiberι s).stalkMap q).hom =
      (IsLocalRing.maximalIdeal (S.presheaf.stalk (f ((f.fiberι s) q)))).map
        (f.stalkMap ((f.fiberι s) q)).hom := by
  haveI : IsOpenImmersion (pullback.snd m (f.fiberι s)) :=
    MorphismProperty.pullback_snd _ _ inferInstance
  haveI : IsOpenImmersion
      (pullbackRightPullbackFstIso f (S.fromSpecResidueField s) m).hom :=
    inferInstance

  obtain ⟨w', hw'⟩ : q ∈ Set.range (pullback.snd m (f.fiberι s)) := by
    rw [Scheme.Pullback.range_snd]; exact hq
  subst hw'
  haveI : IsIso ((pullbackRightPullbackFstIso f (S.fromSpecResidueField s)
      m).hom.stalkMap w') :=
    inferInstance

  have hcomm : pullback.snd m (f.fiberι s) ≫ f.fiberι s =
      (pullbackRightPullbackFstIso f (S.fromSpecResidueField s) m).hom ≫
        ((m ≫ f).fiberι s ≫ m) :=
    (Iso.inv_comp_eq _).mp
      (pullbackRightPullbackFstIso_inv_snd_fst f (S.fromSpecResidueField s) m)

  have hpt : (f.fiberι s) ((pullback.snd m (f.fiberι s)) w') =
      m (((m ≫ f).fiberι s)
        ((pullbackRightPullbackFstIso f (S.fromSpecResidueField s) m).hom w')) := by
    have h1 := congrArg (· w') hcomm
    simp only [Scheme.Hom.comp_apply] at h1; exact h1

  have hker := congrArg (fun φ => RingHom.ker (CommRingCat.Hom.hom φ))
    (Scheme.Hom.stalkMap_congr_hom _ _ hcomm w')
  dsimp only at hker

  rw [ker_stalkMap_comp_strip (pullback.snd m (f.fiberι s)) (f.fiberι s) w',
    ker_hom_comp_comap] at hker

  have hinner : RingHom.ker (((pullbackRightPullbackFstIso f (S.fromSpecResidueField s)
        m).hom ≫ ((m ≫ f).fiberι s ≫ m)).stalkMap w').hom =
      ((IsLocalRing.maximalIdeal
          (S.presheaf.stalk (f ((f.fiberι s) ((pullback.snd m (f.fiberι s)) w'))))).map
        (f.stalkMap ((f.fiberι s) ((pullback.snd m (f.fiberι s)) w'))).hom).map
        (X.presheaf.stalkCongr (.of_eq hpt)).hom.hom := by
    rw [ker_stalkMap_comp_strip
        (pullbackRightPullbackFstIso f (S.fromSpecResidueField s) m).hom
        ((m ≫ f).fiberι s ≫ m) w']
    rw [ker_stalkMap_comp_peel]

    erw [hall ((pullbackRightPullbackFstIso f (S.fromSpecResidueField s) m).hom w')]
    rw [Scheme.Hom.stalkMap_comp]
    erw [← Ideal.map_map, comap_map_of_isIso (m.stalkMap _),
      ← map_stalkMap_congr_point f _ _ hpt]

  exact hker.trans ((congrArg _ hinner).trans
    (comap_map_of_isIso (X.presheaf.stalkCongr (.of_eq hpt)).hom _))

theorem ker_of_affine (hAff : FiberInclusionStalkMapKerAffine.{u}) :
    FiberInclusionStalkMapKer.{u} := by
  intro R _ X f s q

  obtain ⟨V, hV, hxV, -⟩ :=
    exists_isAffineOpen_mem_and_subset (x := (f.fiberι s).base q) (U := ⊤) trivial
  have eVU : V ≤ f ⁻¹ᵁ ⊤ := by simp
  letI : Algebra R ↑Γ(X, V) :=
    ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f.appLE ⊤ V eVU).hom.toAlgebra
  have halg : algebraMap R ↑Γ(X, V) =
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f.appLE ⊤ V eVU).hom := rfl

  have hm : Spec.map (CommRingCat.ofHom (algebraMap R ↑Γ(X, V))) = hV.fromSpec ≫ f := by
    rw [halg, CommRingCat.ofHom_hom, Spec.map_comp, ← Scheme.isoSpec_Spec_inv,
      ← IsAffineOpen.fromSpec_top,
      IsAffineOpen.SpecMap_appLE_fromSpec f
        (isAffineOpen_top (Spec (CommRingCat.of R))) hV eVU]

  have hq : (f.fiberι s) q ∈ Set.range hV.fromSpec :=
    ⟨hV.primeIdealOf ⟨(f.fiberι s) q, hxV⟩,
      hV.fromSpec_primeIdealOf ⟨(f.fiberι s) q, hxV⟩⟩

  refine kerEq_of_openImmersion f hV.fromSpec s q hq ?_

  intro w
  exact kerEq_of_congr_hom (hV.fromSpec ≫ f)
    (Spec.map (CommRingCat.ofHom (algebraMap R ↑Γ(X, V)))) hm.symm s w
    (fun w' => hAff R ↑Γ(X, V) s w')

theorem specStalkMap_toStalk {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (p : Spec (CommRingCat.of S)) :
    StructureSheaf.toStalk R ((Spec.map (CommRingCat.ofHom φ)).base p) ≫
        (Spec.map (CommRingCat.ofHom φ)).stalkMap p =
      CommRingCat.ofHom φ ≫ StructureSheaf.toStalk S p :=
  stalkMap_toStalk (CommRingCat.ofHom φ) p

theorem wire_fibreIdeal_eq_pBq {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (x : Spec (CommRingCat.of S)) :
    (IsLocalRing.maximalIdeal (↑((Spec (CommRingCat.of R)).presheaf.stalk
        ((Spec.map (CommRingCat.ofHom (algebraMap R S))).base x)))).map
      ((Spec.map (CommRingCat.ofHom (algebraMap R S))).stalkMap x).hom =
    (((Spec.map (CommRingCat.ofHom (algebraMap R S))).base x).asIdeal.map (algebraMap R S)).map
      (StructureSheaf.toStalk S x).hom := by
  letI : Algebra R
      (↑((Spec (CommRingCat.of R)).presheaf.stalk
        ((Spec.map (CommRingCat.ofHom (algebraMap R S))).base x))) :=
    (StructureSheaf.toStalk R ((Spec.map (CommRingCat.ofHom (algebraMap R S))).base x)).hom.toAlgebra
  letI : Algebra S (↑((Spec (CommRingCat.of S)).presheaf.stalk x)) :=
    (StructureSheaf.toStalk S x).hom.toAlgebra
  haveI : IsLocalization.AtPrime
      (↑((Spec (CommRingCat.of R)).presheaf.stalk
        ((Spec.map (CommRingCat.ofHom (algebraMap R S))).base x)))
      ((Spec.map (CommRingCat.ofHom (algebraMap R S))).base x).asIdeal :=
    StructureSheaf.IsLocalization.to_stalk R
      ((Spec.map (CommRingCat.ofHom (algebraMap R S))).base x)
  exact maximalIdeal_map_eq (B := S)
    ((Spec.map (CommRingCat.ofHom (algebraMap R S))).base x).asIdeal
    (↑((Spec (CommRingCat.of S)).presheaf.stalk x))
    (↑((Spec (CommRingCat.of R)).presheaf.stalk
      ((Spec.map (CommRingCat.ofHom (algebraMap R S))).base x)))
    ((Spec.map (CommRingCat.ofHom (algebraMap R S))).stalkMap x).hom
    (congrArg CommRingCat.Hom.hom (specStalkMap_toStalk (algebraMap R S) x))

theorem ker_specIncludeRight_stalkMap {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] (s : PrimeSpectrum R) (Q : Spec (CommRingCat.of (s.asIdeal.Fiber S)))
    [hLO : ((Spec.map (CommRingCat.ofHom (RingHomClass.toRingHom
      (Algebra.TensorProduct.includeRight
        (R := R) (A := s.asIdeal.ResidueField) (B := S))))).base Q).asIdeal.LiesOver
      s.asIdeal] :
    RingHom.ker ((Spec.map (CommRingCat.ofHom (RingHomClass.toRingHom
        (Algebra.TensorProduct.includeRight
          (R := R) (A := s.asIdeal.ResidueField) (B := S))))).stalkMap Q).hom =
      (s.asIdeal.map (algebraMap R S)).map
        (StructureSheaf.toStalk S ((Spec.map (CommRingCat.ofHom (RingHomClass.toRingHom
          (Algebra.TensorProduct.includeRight
            (R := R) (A := s.asIdeal.ResidueField) (B := S))))).base Q)).hom := by

  let g := Spec.map (CommRingCat.ofHom (RingHomClass.toRingHom
    (Algebra.TensorProduct.includeRight
      (R := R) (A := s.asIdeal.ResidueField) (B := S))))
  let q : Ideal S := (g.base Q).asIdeal
  haveI : q.IsPrime := (g.base Q).isPrime
  let Bq := ↑((Spec (CommRingCat.of S)).presheaf.stalk (g.base Q))
  let Fq := ↑((Spec (CommRingCat.of (s.asIdeal.Fiber S))).presheaf.stalk Q)

  letI : Algebra S Bq := (StructureSheaf.toStalk S (g.base Q)).hom.toAlgebra
  letI : Algebra (s.asIdeal.Fiber S) Fq :=
    (StructureSheaf.toStalk (s.asIdeal.Fiber S) Q).hom.toAlgebra
  haveI : IsLocalization.AtPrime Bq q := StructureSheaf.IsLocalization.to_stalk S (g.base Q)
  haveI : IsLocalization.AtPrime Fq Q.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk (s.asIdeal.Fiber S) Q

  let pBq : Ideal Bq := (s.asIdeal.map (algebraMap R S)).map (algebraMap S Bq)
  letI : Algebra (s.asIdeal.Fiber S) (Bq ⧸ pBq) :=
    (fiberToLocalizedFiber s.asIdeal q Bq).toAlgebra

  have hQq : Q.asIdeal.comap (Algebra.TensorProduct.includeRight
      (R := R) (A := s.asIdeal.ResidueField) (B := S)).toRingHom = q := by
    rw [← PrimeSpectrum.comap_asIdeal]; rfl
  haveI : IsLocalization Q.asIdeal.primeCompl (Bq ⧸ pBq) :=
    isLocalization_fiberEval s.asIdeal q Q.asIdeal Bq hQq

  let e : Fq ≃ₐ[s.asIdeal.Fiber S] Bq ⧸ pBq :=
    IsLocalization.algEquiv Q.asIdeal.primeCompl Fq (Bq ⧸ pBq)

  have hkey : e.toAlgHom.toRingHom.comp (g.stalkMap Q).hom = Ideal.Quotient.mk pBq := by
    refine IsLocalization.ringHom_ext (M := q.primeCompl) (R := S) (S := Bq) ?_

    rw [RingHom.comp_assoc]
    have hyp113 : (g.stalkMap Q).hom.comp (algebraMap S Bq) =
        (algebraMap (s.asIdeal.Fiber S) Fq).comp
          (Algebra.TensorProduct.includeRight
            (R := R) (A := s.asIdeal.ResidueField) (B := S)).toRingHom :=
      congrArg CommRingCat.Hom.hom (specStalkMap_toStalk
        (RingHomClass.toRingHom (Algebra.TensorProduct.includeRight
          (R := R) (A := s.asIdeal.ResidueField) (B := S))) Q)
    rw [hyp113, ← RingHom.comp_assoc]

    have hecomm : e.toAlgHom.toRingHom.comp (algebraMap (s.asIdeal.Fiber S) Fq) =
        fiberToLocalizedFiber s.asIdeal q Bq :=
      RingHom.ext fun y => e.commutes y
    rw [hecomm]
    ext b
    exact kmfloorsGlue_fiberEval_one_tmul s.asIdeal q Bq b

  show RingHom.ker (g.stalkMap Q).hom = pBq
  calc RingHom.ker (g.stalkMap Q).hom
      = RingHom.ker (e.toAlgHom.toRingHom.comp (g.stalkMap Q).hom) :=
        (RingHom.ker_comp_of_injective _
          (EquivLike.injective e.toRingEquiv)).symm
    _ = RingHom.ker (Ideal.Quotient.mk pBq) := by rw [hkey]
    _ = pBq := Ideal.mk_ker

theorem kerEq_congr_ι {S X W : Scheme.{u}} (f : X ⟶ S) (ι ι' : W ⟶ X)
    (hι : ι = ι') (q : W)
    (h : RingHom.ker (ι'.stalkMap q).hom =
      (IsLocalRing.maximalIdeal (S.presheaf.stalk (f.base (ι'.base q)))).map
        (f.stalkMap (ι'.base q)).hom) :
    RingHom.ker (ι.stalkMap q).hom =
      (IsLocalRing.maximalIdeal (S.presheaf.stalk (f.base (ι.base q)))).map
        (f.stalkMap (ι.base q)).hom := by
  subst hι; exact h

theorem affineKer_discharge : FiberInclusionStalkMapKerAffine.{u} := by
  intro R S _ _ _ s q

  refine kerEq_congr_ι (Spec.map (CommRingCat.ofHom (algebraMap R S)))
    ((Spec.map (CommRingCat.ofHom (algebraMap R S))).fiberι s)
    ((fiberSpecTensorIso R S s).hom ≫
      Spec.map (CommRingCat.ofHom (RingHomClass.toRingHom
        (Algebra.TensorProduct.includeRight
          (R := R) (A := s.asIdeal.ResidueField) (B := S)))))
    (fiberSpecTensorIso_hom_includeRight R S s).symm q ?_

  rw [ker_stalkMap_comp_strip (fiberSpecTensorIso R S s).hom
    (Spec.map (CommRingCat.ofHom (RingHomClass.toRingHom
      (Algebra.TensorProduct.includeRight
        (R := R) (A := s.asIdeal.ResidueField) (B := S))))) q]

  have hfx : (Spec.map (CommRingCat.ofHom (algebraMap R S))).base
      (((fiberSpecTensorIso R S s).hom ≫
        Spec.map (CommRingCat.ofHom (RingHomClass.toRingHom
          (Algebra.TensorProduct.includeRight
            (R := R) (A := s.asIdeal.ResidueField) (B := S))))).base q) = s := by
    have hmem : ((Spec.map (CommRingCat.ofHom (algebraMap R S))).fiberι s) q ∈
        Set.range ((Spec.map (CommRingCat.ofHom (algebraMap R S))).fiberι s) := ⟨q, rfl⟩
    rw [Scheme.Hom.range_fiberι] at hmem
    exact fiberSpecTensorIso_hom_includeRight R S s ▸ hmem

  erw [wire_fibreIdeal_eq_pBq (R := R) (S := S)
    (((fiberSpecTensorIso R S s).hom ≫
      Spec.map (CommRingCat.ofHom (RingHomClass.toRingHom
        (Algebra.TensorProduct.includeRight
          (R := R) (A := s.asIdeal.ResidueField) (B := S))))).base q)]
  rw [congrArg PrimeSpectrum.asIdeal hfx]

  haveI : ((Spec.map (CommRingCat.ofHom (RingHomClass.toRingHom
      (Algebra.TensorProduct.includeRight
        (R := R) (A := s.asIdeal.ResidueField) (B := S))))).base
      ((fiberSpecTensorIso R S s).hom q)).asIdeal.LiesOver s.asIdeal :=
    ⟨(congrArg PrimeSpectrum.asIdeal hfx).symm⟩
  exact ker_specIncludeRight_stalkMap (R := R) (S := S) s
    ((fiberSpecTensorIso R S s).hom q)

end FiberInclusionStalkKernel

end

open CategoryTheory AlgebraicGeometry FiberInclusionStalkKernel in

theorem NsmulFlatOfFibrewiseFlat.ker_fiberIota_stalkMap_eq_maximalIdeal_map
    {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    (s : Spec (CommRingCat.of R)) (q : f.fiber s) :
    RingHom.ker ((f.fiberι s).stalkMap q).hom =
      (IsLocalRing.maximalIdeal
        ((Spec (CommRingCat.of R)).presheaf.stalk (f.base ((f.fiberι s).base q)))).map
        (f.stalkMap ((f.fiberι s).base q)).hom := by
  exact (FiberInclusionStalkKernel.ker_of_affine FiberInclusionStalkKernel.affineKer_discharge) R f s q

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace StalkFibreFlatness

abbrev SchemeEndoFibrewiseFlat {S X : Scheme.{u}} (f : X ⟶ S) (h : X ⟶ X)
    (hcomm : h ≫ f = f) : Prop :=
  ∀ s : S, Flat (schemeFibreEndo f h hcomm s)

abbrev StalkQuotientFlatOfFibrewiseFlat : Prop :=
  ∀ (R : Type u) [CommRing R] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of R))
    (h : A ⟶ A) (hcomm : h ≫ f = f) [Smooth f] [IsSeparated f] (x : A),
    SchemeEndoFibrewiseFlat f h hcomm →
    letI := (f.stalkMap (h.base x)).hom.toAlgebra
    letI := (h.stalkMap x).hom.toAlgebra
    letI := ((h.stalkMap x).hom.comp (f.stalkMap (h.base x)).hom).toAlgebra
    haveI : IsScalarTower ((Spec (CommRingCat.of R)).presheaf.stalk (f.base (h.base x)))
        (A.presheaf.stalk (h.base x)) (A.presheaf.stalk x) := .of_algebraMap_eq' rfl
    letI := Ideal.Quotient.algebraQuotientOfLEComap
      (p := (IsLocalRing.maximalIdeal
        ((Spec (CommRingCat.of R)).presheaf.stalk (f.base (h.base x)))).map
        (f.stalkMap (h.base x)).hom)
      (P := (IsLocalRing.maximalIdeal
        ((Spec (CommRingCat.of R)).presheaf.stalk (f.base (h.base x)))).map
        ((h.stalkMap x).hom.comp (f.stalkMap (h.base x)).hom))
      (by rw [← Ideal.map_le_iff_le_comap, Ideal.map_map]; exact le_rfl)
    Module.Flat ((A.presheaf.stalk (h.base x)) ⧸
        (IsLocalRing.maximalIdeal
          ((Spec (CommRingCat.of R)).presheaf.stalk (f.base (h.base x)))).map
          (f.stalkMap (h.base x)).hom)
      ((A.presheaf.stalk x) ⧸
        (IsLocalRing.maximalIdeal
          ((Spec (CommRingCat.of R)).presheaf.stalk (f.base (h.base x)))).map
          ((h.stalkMap x).hom.comp (f.stalkMap (h.base x)).hom))

@[scoped simp] theorem fibreEndo_fst {S X : Scheme.{u}} (f : X ⟶ S) (h : X ⟶ X)
    (hcomm : h ≫ f = f) (s : S) :
    schemeFibreEndo f h hcomm s ≫ Limits.pullback.fst _ _
      = Limits.pullback.fst _ _ ≫ h :=
  Limits.pullback.lift_fst _ _ _

theorem fiberι_fibreEndo {S X : Scheme.{u}} (f : X ⟶ S) (h : X ⟶ X)
    (hcomm : h ≫ f = f) (s : S) (p : f.fiber s) :
    f.fiberι s (schemeFibreEndo f h hcomm s p) = h (f.fiberι s p) := by
  have h1 : (schemeFibreEndo f h hcomm s ≫ f.fiberι s) p = (f.fiberι s ≫ h) p :=
    congrArg (fun g : f.fiber s ⟶ X => g p) (fibreEndo_fst f h hcomm s)
  rwa [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h1

def asFiberOfImage {S X : Scheme.{u}} (f : X ⟶ S) (h : X ⟶ X) (hcomm : h ≫ f = f)
    (x : X) : f.fiber (f.base (h.base x)) :=
  (f.fiberHomeo (f.base (h.base x))).symm
    ⟨x, show f x = f.base (h.base x) by rw [← Scheme.Hom.comp_apply, hcomm]⟩

@[scoped simp] theorem fiberι_asFiberOf {S X : Scheme.{u}} (f : X ⟶ S) (h : X ⟶ X)
    (hcomm : h ≫ f = f) (x : X) :
    f.fiberι (f.base (h.base x)) (asFiberOfImage f h hcomm x) = x :=
  f.fiberι_fiberHomeo_symm _ _

theorem fibreEndo_asFiberOf {S X : Scheme.{u}} (f : X ⟶ S) (h : X ⟶ X)
    (hcomm : h ≫ f = f) (x : X) :
    (schemeFibreEndo f h hcomm (f.base (h.base x))).base (asFiberOfImage f h hcomm x)
      = f.asFiber (h.base x) := by
  apply (f.fiberι (f.base (h.base x))).isEmbedding.injective
  rw [fiberι_fibreEndo, fiberι_asFiberOf, Scheme.Hom.fiberι_asFiber]

abbrev FibreStalkEquivNaturality : Prop :=
  ∀ (R : Type u) [CommRing R] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of R))
    (h : A ⟶ A) (hcomm : h ≫ f = f) [Smooth f] [IsSeparated f] (x : A),
    letI := (f.stalkMap (h.base x)).hom.toAlgebra
    letI := (h.stalkMap x).hom.toAlgebra
    letI := ((h.stalkMap x).hom.comp (f.stalkMap (h.base x)).hom).toAlgebra
    haveI : IsScalarTower ((Spec (CommRingCat.of R)).presheaf.stalk (f.base (h.base x)))
        (A.presheaf.stalk (h.base x)) (A.presheaf.stalk x) := .of_algebraMap_eq' rfl
    letI := Ideal.Quotient.algebraQuotientOfLEComap
      (p := (IsLocalRing.maximalIdeal
        ((Spec (CommRingCat.of R)).presheaf.stalk (f.base (h.base x)))).map
        (f.stalkMap (h.base x)).hom)
      (P := (IsLocalRing.maximalIdeal
        ((Spec (CommRingCat.of R)).presheaf.stalk (f.base (h.base x)))).map
        ((h.stalkMap x).hom.comp (f.stalkMap (h.base x)).hom))
      (by rw [← Ideal.map_le_iff_le_comap, Ideal.map_map]; exact le_rfl)
    let p := asFiberOfImage f h hcomm x
    ∃ (e_hx : (f.fiber (f.base (h.base x))).presheaf.stalk
          ((schemeFibreEndo f h hcomm (f.base (h.base x))).base p)
        ≃+* ((A.presheaf.stalk (h.base x)) ⧸
          (IsLocalRing.maximalIdeal
            ((Spec (CommRingCat.of R)).presheaf.stalk (f.base (h.base x)))).map
            (f.stalkMap (h.base x)).hom))
      (e_p : (f.fiber (f.base (h.base x))).presheaf.stalk p
        ≃+* ((A.presheaf.stalk x) ⧸
          (IsLocalRing.maximalIdeal
            ((Spec (CommRingCat.of R)).presheaf.stalk (f.base (h.base x)))).map
            ((h.stalkMap x).hom.comp (f.stalkMap (h.base x)).hom))),
      (algebraMap ((A.presheaf.stalk (h.base x)) ⧸ _) ((A.presheaf.stalk x) ⧸ _)).comp
          e_hx.toRingHom
        = e_p.toRingHom.comp
          ((schemeFibreEndo f h hcomm (f.base (h.base x))).stalkMap p).hom

theorem stalkQuotientFlat_of_fibreStalkEquivNaturality (hNat : FibreStalkEquivNaturality.{u}) :
    StalkQuotientFlatOfFibrewiseFlat.{u} := by
  intro R _ A f h hcomm _ _ x hFib
  letI := (f.stalkMap (h.base x)).hom.toAlgebra
  letI := (h.stalkMap x).hom.toAlgebra
  letI := ((h.stalkMap x).hom.comp (f.stalkMap (h.base x)).hom).toAlgebra
  haveI : IsScalarTower ((Spec (CommRingCat.of R)).presheaf.stalk (f.base (h.base x)))
      (A.presheaf.stalk (h.base x)) (A.presheaf.stalk x) := .of_algebraMap_eq' rfl
  letI := Ideal.Quotient.algebraQuotientOfLEComap
    (p := (IsLocalRing.maximalIdeal
      ((Spec (CommRingCat.of R)).presheaf.stalk (f.base (h.base x)))).map
      (f.stalkMap (h.base x)).hom)
    (P := (IsLocalRing.maximalIdeal
      ((Spec (CommRingCat.of R)).presheaf.stalk (f.base (h.base x)))).map
      ((h.stalkMap x).hom.comp (f.stalkMap (h.base x)).hom))
    (by rw [← Ideal.map_le_iff_le_comap, Ideal.map_map]; exact le_rfl)

  obtain ⟨e_hx, e_p, hsq⟩ := hNat R f h hcomm x

  haveI := hFib (f.base (h.base x))
  have hφ : ((schemeFibreEndo f h hcomm (f.base (h.base x))).stalkMap
      (asFiberOfImage f h hcomm x)).hom.Flat :=
    Flat.stalkMap (schemeFibreEndo f h hcomm (f.base (h.base x))) _

  refine RingHom.flat_algebraMap_iff.mp ?_
  have hfact : (algebraMap _ _)
      = (e_p.toRingHom.comp ((schemeFibreEndo f h hcomm (f.base (h.base x))).stalkMap
          (asFiberOfImage f h hcomm x)).hom).comp e_hx.symm.toRingHom := by
    conv_lhs => rw [← RingHom.comp_id (algebraMap _ _),
      ← RingEquiv.toRingHom_comp_symm_toRingHom e_hx, ← RingHom.comp_assoc, hsq]
    rfl
  rw [hfact]
  exact (RingHom.Flat.of_bijective e_hx.symm.bijective).comp
    (hφ.comp (RingHom.Flat.of_bijective e_p.bijective))

abbrev FiberInclusionStalkMapKer : Prop :=
  ∀ (R : Type u) [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    (s : Spec (CommRingCat.of R)) (q : f.fiber s),
    RingHom.ker ((f.fiberι s).stalkMap q).hom =
      (IsLocalRing.maximalIdeal
        ((Spec (CommRingCat.of R)).presheaf.stalk (f.base ((f.fiberι s).base q)))).map
        (f.stalkMap ((f.fiberι s).base q)).hom

private theorem fiberιKer_trunkStump : FiberInclusionStalkMapKer.{u} := by
  intro R _ X f s q
  exact NsmulFlatOfFibrewiseFlat.ker_fiberIota_stalkMap_eq_maximalIdeal_map f s q

theorem fiberιStalkMap_surjective {X Y : Scheme.{u}} (f : X ⟶ Y) (s : Y)
    (q : f.fiber s) : Function.Surjective ((f.fiberι s).stalkMap q).hom :=
  (f.fiberι s).stalkMap_surjective q

theorem map_stalkMap_congr_point {S X : Scheme.{u}} (f : X ⟶ S) (y y' : X)
    (hyy' : y = y') :
    ((IsLocalRing.maximalIdeal (S.presheaf.stalk (f.base y))).map (f.stalkMap y).hom).map
        (X.presheaf.stalkCongr (.of_eq hyy')).hom.hom =
      (IsLocalRing.maximalIdeal (S.presheaf.stalk (f.base y'))).map (f.stalkMap y').hom := by
  subst hyy'
  simp [TopCat.Presheaf.stalkCongr, TopCat.Presheaf.stalkSpecializes_refl, Ideal.map_id]

theorem stalkMap_stalkCongr_nat {X : Scheme.{u}} (h : X ⟶ X) (y y' z : X)
    (hyy' : y = y') (hzy : z = h.base y) (hzy' : z = h.base y') (a : X.presheaf.stalk z) :
    (h.stalkMap y').hom ((X.presheaf.stalkCongr (.of_eq hzy')).hom a) =
      (X.presheaf.stalkCongr (.of_eq hyy')).hom
        ((h.stalkMap y).hom ((X.presheaf.stalkCongr (.of_eq hzy)).hom a)) := by
  subst hyy'; subst hzy
  simp only [TopCat.Presheaf.stalkCongr_hom, ← CommRingCat.comp_apply,
    TopCat.Presheaf.stalkSpecializes_refl, Category.comp_id]

theorem wire_fibreIdeal_congr_hom {S X : Scheme.{u}} (g g' : X ⟶ S) (hgg' : g = g')
    (y : X) :
    (IsLocalRing.maximalIdeal (S.presheaf.stalk (g.base y))).map (g.stalkMap y).hom =
      (IsLocalRing.maximalIdeal (S.presheaf.stalk (g'.base y))).map (g'.stalkMap y).hom := by
  subst hgg'; rfl

theorem exists_fibreStalk_equiv_quotient {X Y : Scheme.{u}} (f : X ⟶ Y) (s : Y) (q : f.fiber s)
    {I : Ideal (X.presheaf.stalk ((f.fiberι s).base q))}
    (hI : RingHom.ker ((f.fiberι s).stalkMap q).hom = I) :
    ∃ (e : (f.fiber s).presheaf.stalk q ≃+* (X.presheaf.stalk ((f.fiberι s).base q)) ⧸ I),
      ∀ a, e (((f.fiberι s).stalkMap q).hom a) = Ideal.Quotient.mk I a := by
  refine ⟨(((f.fiberι s).stalkMap q).hom.quotientKerEquivOfSurjective
    (fiberιStalkMap_surjective f s q)).symm.trans (Ideal.quotEquivOfEq hI), ?_⟩
  intro a
  simp only [RingEquiv.coe_trans, Function.comp_apply]
  rw [← Ideal.quotEquivOfEq_mk hI]
  congr 1
  exact (RingEquiv.symm_apply_eq _).mpr
    (RingHom.quotientKerEquivOfSurjective_apply_mk _ a).symm

theorem fibreStalkEquiv_transport {X Y : Scheme.{u}} (f : X ⟶ Y) (s : Y)
    (q : f.fiber s) (y' : X) (hyy' : (f.fiberι s).base q = y')
    {I' : Ideal (X.presheaf.stalk y')}
    (hI' : (RingHom.ker ((f.fiberι s).stalkMap q).hom).map
        (X.presheaf.stalkCongr (.of_eq hyy')).hom.hom = I') :
    ∃ (e : (f.fiber s).presheaf.stalk q ≃+* (X.presheaf.stalk y') ⧸ I'),
      e.toRingHom.comp ((f.fiberι s).stalkMap q).hom =
        (Ideal.Quotient.mk I').comp (X.presheaf.stalkCongr (.of_eq hyy')).hom.hom := by
  obtain ⟨e₀, he₀⟩ := exists_fibreStalk_equiv_quotient f s q
    (I := RingHom.ker ((f.fiberι s).stalkMap q).hom) rfl
  refine ⟨e₀.trans (Ideal.quotientEquiv _ I'
    (X.presheaf.stalkCongr (.of_eq hyy')).commRingCatIsoToRingEquiv hI'.symm),
    RingHom.ext fun a => ?_⟩
  simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe,
    RingEquiv.coe_trans, Function.comp_apply, he₀ a]
  exact Ideal.quotientEquiv_mk _ _ _ _ a

theorem fibreStalkNaturality_of_ker (hKer : FiberInclusionStalkMapKer.{u}) :
    FibreStalkEquivNaturality.{u} := by
  intro R _ A f h hcomm _ _ x

  letI := (f.stalkMap (h.base x)).hom.toAlgebra
  letI := (h.stalkMap x).hom.toAlgebra
  letI := ((h.stalkMap x).hom.comp (f.stalkMap (h.base x)).hom).toAlgebra
  haveI : IsScalarTower ((Spec (CommRingCat.of R)).presheaf.stalk (f.base (h.base x)))
      (A.presheaf.stalk (h.base x)) (A.presheaf.stalk x) := .of_algebraMap_eq' rfl
  letI := Ideal.Quotient.algebraQuotientOfLEComap
    (p := (IsLocalRing.maximalIdeal
      ((Spec (CommRingCat.of R)).presheaf.stalk (f.base (h.base x)))).map
      (f.stalkMap (h.base x)).hom)
    (P := (IsLocalRing.maximalIdeal
      ((Spec (CommRingCat.of R)).presheaf.stalk (f.base (h.base x)))).map
      ((h.stalkMap x).hom.comp (f.stalkMap (h.base x)).hom))
    (by rw [← Ideal.map_le_iff_le_comap, Ideal.map_map]; exact le_rfl)

  intro p

  have hpt_p : (f.fiberι (f.base (h.base x))).base p = x :=
    fiberι_asFiberOf f h hcomm x
  have hpt_hx : (f.fiberι (f.base (h.base x))).base
      ((schemeFibreEndo f h hcomm (f.base (h.base x))).base p) = h.base x := by
    have h1 := fiberι_fibreEndo f h hcomm (f.base (h.base x)) p
    rw [hpt_p] at h1; exact h1

  have hI_hx :
      (RingHom.ker ((f.fiberι (f.base (h.base x))).stalkMap
        ((schemeFibreEndo f h hcomm (f.base (h.base x))).base p)).hom).map
          (A.presheaf.stalkCongr (.of_eq hpt_hx)).hom.hom =
        (IsLocalRing.maximalIdeal
          ((Spec (CommRingCat.of R)).presheaf.stalk (f.base (h.base x)))).map
          (f.stalkMap (h.base x)).hom := by
    rw [hKer R f (f.base (h.base x))
      ((schemeFibreEndo f h hcomm (f.base (h.base x))).base p)]
    exact map_stalkMap_congr_point f _ _ hpt_hx
  have hI_p :
      (RingHom.ker ((f.fiberι (f.base (h.base x))).stalkMap p).hom).map
          (A.presheaf.stalkCongr (.of_eq hpt_p)).hom.hom =
        (IsLocalRing.maximalIdeal
          ((Spec (CommRingCat.of R)).presheaf.stalk (f.base (h.base x)))).map
          ((h.stalkMap x).hom.comp (f.stalkMap (h.base x)).hom) := by
    rw [hKer R f (f.base (h.base x)) p, map_stalkMap_congr_point f _ _ hpt_p]

    have hcomp : (h.stalkMap x).hom.comp (f.stalkMap (h.base x)).hom
        = ((h ≫ f).stalkMap x).hom := by rw [Scheme.Hom.stalkMap_comp]; rfl
    rw [hcomp]
    exact (wire_fibreIdeal_congr_hom (h ≫ f) f hcomm x).symm

  obtain ⟨e_hx, hcomp_hx⟩ := fibreStalkEquiv_transport f (f.base (h.base x))
    ((schemeFibreEndo f h hcomm (f.base (h.base x))).base p) (h.base x) hpt_hx hI_hx
  obtain ⟨e_p, hcomp_p⟩ := fibreStalkEquiv_transport f (f.base (h.base x))
    p x hpt_p hI_p

  have hcomp_hx' := fun a => RingHom.congr_fun hcomp_hx a
  have hcomp_p' := fun a => RingHom.congr_fun hcomp_p a
  simp only [RingHom.comp_apply] at hcomp_hx' hcomp_p'
  refine ⟨e_hx, e_p, ?_⟩

  have hsurj := fiberιStalkMap_surjective f (f.base (h.base x))
    ((schemeFibreEndo f h hcomm (f.base (h.base x))).base p)
  rw [← RingHom.cancel_right hsurj]
  refine RingHom.ext fun a => ?_

  have hnat : ((schemeFibreEndo f h hcomm (f.base (h.base x))).stalkMap p).hom
      (((f.fiberι (f.base (h.base x))).stalkMap
        ((schemeFibreEndo f h hcomm (f.base (h.base x))).base p)).hom a) =
      ((f.fiberι (f.base (h.base x))).stalkMap p).hom
        ((h.stalkMap ((f.fiberι (f.base (h.base x))).base p)).hom
          ((A.presheaf.stalkCongr (.of_eq
            (fiberι_fibreEndo f h hcomm (f.base (h.base x)) p))).hom a)) := by
    have h1 := Scheme.Hom.stalkMap_congr_hom
      (schemeFibreEndo f h hcomm (f.base (h.base x)) ≫ f.fiberι (f.base (h.base x)))
      (f.fiberι (f.base (h.base x)) ≫ h)
      (fibreEndo_fst f h hcomm (f.base (h.base x))) p
    rw [Scheme.Hom.stalkMap_comp, Scheme.Hom.stalkMap_comp] at h1
    have h2 := congrArg (CommRingCat.Hom.hom · a) h1
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h2
    exact h2

  calc ((algebraMap _ _).comp e_hx.toRingHom).comp
          ((f.fiberι (f.base (h.base x))).stalkMap
            ((schemeFibreEndo f h hcomm (f.base (h.base x))).base p)).hom a
      = (algebraMap _ _) (e_hx.toRingHom
          (((f.fiberι (f.base (h.base x))).stalkMap
            ((schemeFibreEndo f h hcomm (f.base (h.base x))).base p)).hom a)) := by
        rw [RingHom.comp_apply, RingHom.comp_apply]
    _ = Ideal.Quotient.mk _ ((h.stalkMap x).hom
          ((A.presheaf.stalkCongr (.of_eq hpt_hx)).hom a)) := by
        rw [hcomp_hx' a]; exact Ideal.quotientMap_mk
    _ = Ideal.Quotient.mk _ ((A.presheaf.stalkCongr (.of_eq hpt_p)).hom
          ((h.stalkMap ((f.fiberι (f.base (h.base x))).base p)).hom
            ((A.presheaf.stalkCongr (.of_eq
              (fiberι_fibreEndo f h hcomm (f.base (h.base x)) p))).hom a))) :=
        congrArg _ (stalkMap_stalkCongr_nat h
          ((f.fiberι (f.base (h.base x))).base p) x _ hpt_p
          (fiberι_fibreEndo f h hcomm (f.base (h.base x)) p) hpt_hx a)
    _ = e_p.toRingHom (((f.fiberι (f.base (h.base x))).stalkMap p).hom
          ((h.stalkMap ((f.fiberι (f.base (h.base x))).base p)).hom
            ((A.presheaf.stalkCongr (.of_eq
              (fiberι_fibreEndo f h hcomm (f.base (h.base x)) p))).hom a))) :=
        (hcomp_p' _).symm
    _ = (e_p.toRingHom.comp
          ((schemeFibreEndo f h hcomm (f.base (h.base x))).stalkMap p).hom).comp
          ((f.fiberι (f.base (h.base x))).stalkMap
            ((schemeFibreEndo f h hcomm (f.base (h.base x))).base p)).hom a :=
        congrArg e_p.toRingHom hnat.symm

end StalkFibreFlatness
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_flat_schemeNsmul_of_isFinite_of_abelianSchemePropertyBundle.StalkFibreFlatness"

end
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_flat_schemeNsmul_of_isFinite_of_abelianSchemePropertyBundle.StalkFibreFlatness"

open CategoryTheory AlgebraicGeometry StalkFibreFlatness in
open CategoryTheory AlgebraicGeometry

theorem NsmulFlatOfFibrewiseFlat.flat_stalkQuotient_of_forall_flat_schemeFibreEndo
    {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    (h : X ⟶ X) (hcomm : h ≫ f = f) [Smooth f] [IsSeparated f] (x : X)
    (exists_place_above₆ : ∀ s, Flat (schemeFibreEndo f h hcomm s)) :
    letI := (f.stalkMap (h.base x)).hom.toAlgebra
    letI := (h.stalkMap x).hom.toAlgebra
    letI := ((h.stalkMap x).hom.comp (f.stalkMap (h.base x)).hom).toAlgebra
    haveI : IsScalarTower ((Spec (CommRingCat.of R)).presheaf.stalk (f.base (h.base x)))
        (X.presheaf.stalk (h.base x)) (X.presheaf.stalk x) := .of_algebraMap_eq' rfl
    letI := Ideal.Quotient.algebraQuotientOfLEComap
      (p := (IsLocalRing.maximalIdeal
        ((Spec (CommRingCat.of R)).presheaf.stalk (f.base (h.base x)))).map
        (f.stalkMap (h.base x)).hom)
      (P := (IsLocalRing.maximalIdeal
        ((Spec (CommRingCat.of R)).presheaf.stalk (f.base (h.base x)))).map
        ((h.stalkMap x).hom.comp (f.stalkMap (h.base x)).hom))
      (by rw [← Ideal.map_le_iff_le_comap, Ideal.map_map]; exact le_rfl)
    Module.Flat ((X.presheaf.stalk (h.base x)) ⧸
        (IsLocalRing.maximalIdeal
          ((Spec (CommRingCat.of R)).presheaf.stalk (f.base (h.base x)))).map
          (f.stalkMap (h.base x)).hom)
      ((X.presheaf.stalk x) ⧸
        (IsLocalRing.maximalIdeal
          ((Spec (CommRingCat.of R)).presheaf.stalk (f.base (h.base x)))).map
          ((h.stalkMap x).hom.comp (f.stalkMap (h.base x)).hom)) := by
  exact (StalkFibreFlatness.stalkQuotientFlat_of_fibreStalkEquivNaturality (StalkFibreFlatness.fibreStalkNaturality_of_ker StalkFibreFlatness.fiberιKer_trunkStump))
    R f h hcomm x (fun s => exists_place_above₆ s)

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

namespace FibreEndoPullback

theorem isPullback_schemeFibreEndo {S X : Scheme.{u}} (f : X ⟶ S) (h : X ⟶ X)
    (hcomm : h ≫ f = f) (s : S) :
    IsPullback (schemeFibreEndo f h hcomm s)
      (pullback.fst f (S.fromSpecResidueField s))
      (pullback.fst f (S.fromSpecResidueField s)) h := by
  have hright : IsPullback (pullback.snd f (S.fromSpecResidueField s))
      (pullback.fst f (S.fromSpecResidueField s)) (S.fromSpecResidueField s) f :=
    (IsPullback.of_hasPullback f (S.fromSpecResidueField s)).flip
  have norms_le_uniformBound : IsPullback (schemeFibreEndo f h hcomm s ≫ pullback.snd f (S.fromSpecResidueField s))
      (pullback.fst f (S.fromSpecResidueField s)) (S.fromSpecResidueField s) (h ≫ f) := by
    rw [schemeFibreEndo_snd, hcomm]
    exact hright
  exact IsPullback.of_right norms_le_uniformBound (schemeFibreEndo_fst f h hcomm s) hright

end FibreEndoPullback
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_flat_schemeNsmul_of_isFinite_of_abelianSchemePropertyBundle.StalkFibreFlatness"

theorem NsmulFlatOfFibrewiseFlat.flat_schemeFibreEndo_schemeNsmul
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {J : Scheme.{u}} {f : J ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)
    (hJ : AbelianSchemePropertyBundle R f) (n : ℕ) (hn : 0 < n)
    (hfin : IsFinite (L.schemeNsmul n)) (s : Spec (CommRingCat.of R)) :
    Flat (schemeFibreEndo f (L.schemeNsmul n) (L.schemeNsmul_over n) s) := by
  rw [← RelativeGroupLaw.fibre_schemeNsmul_eq_schemeFibreEndo L s n]
  have hJs : AbelianSchemePropertyBundle (RelativeGroupLaw.baseResidueField s)
      (RelativeGroupLaw.fibreStr f s) :=
    GoodReductionJacobian.abelianSchemePropertyBundle_fibreStr hJ s
  have hfin_s : IsFinite ((L.fibre s).schemeNsmul n) := by
    rw [RelativeGroupLaw.fibre_schemeNsmul_eq_schemeFibreEndo L s n]
    exact MorphismProperty.of_isPullback
      (FibreEndoPullback.isPullback_schemeFibreEndo f (L.schemeNsmul n) (L.schemeNsmul_over n) s).flip hfin
  exact RelativeGroupLaw.flat_schemeNsmul_of_isFinite_of_field (L.fibre s) hJs n hn hfin_s

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits NeronModelInfra GoodReductionJacobian

set_option maxHeartbeats 6400000 in
theorem NsmulFlatOfFibrewiseFlat.flat_schemeNsmul_of_fibrewiseFlat
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {J : Scheme.{u}} {f : J ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)
    (hJ : AbelianSchemePropertyBundle R f) (n : ℕ) (hn : 0 < n)
    (exists_place_above₆ : ∀ s, Flat (schemeFibreEndo f (L.schemeNsmul n) (L.schemeNsmul_over n) s)) :
    Flat (L.schemeNsmul n) := by
  haveI : Smooth f := hJ.smooth
  haveI : IsProper f := hJ.proper
  haveI : IsSeparated f := inferInstance
  haveI : IsLocallyNoetherian J := LocallyOfFiniteType.isLocallyNoetherian f
  haveI : Flat (L.schemeNsmul n ≫ f) := by rw [L.schemeNsmul_over n]; infer_instance
  refine Flat.of_stalkMap (L.schemeNsmul n) (fun x => ?_)
  letI := (f.stalkMap ((L.schemeNsmul n).base x)).hom.toAlgebra
  letI := ((L.schemeNsmul n).stalkMap x).hom.toAlgebra
  letI := (((L.schemeNsmul n).stalkMap x).hom.comp
    (f.stalkMap ((L.schemeNsmul n).base x)).hom).toAlgebra
  haveI : IsScalarTower ((Spec (CommRingCat.of R)).presheaf.stalk
        (f.base ((L.schemeNsmul n).base x)))
      (J.presheaf.stalk ((L.schemeNsmul n).base x)) (J.presheaf.stalk x) :=
    .of_algebraMap_eq' rfl
  haveI : IsLocalHom (algebraMap ((Spec (CommRingCat.of R)).presheaf.stalk
      (f.base ((L.schemeNsmul n).base x))) (J.presheaf.stalk ((L.schemeNsmul n).base x))) :=
    inferInstanceAs (IsLocalHom (f.stalkMap ((L.schemeNsmul n).base x)).hom)
  haveI : IsLocalHom (algebraMap (J.presheaf.stalk ((L.schemeNsmul n).base x))
      (J.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom ((L.schemeNsmul n).stalkMap x).hom)
  letI := Ideal.Quotient.algebraQuotientOfLEComap
    (p := (IsLocalRing.maximalIdeal ((Spec (CommRingCat.of R)).presheaf.stalk
      (f.base ((L.schemeNsmul n).base x)))).map
      (f.stalkMap ((L.schemeNsmul n).base x)).hom)
    (P := (IsLocalRing.maximalIdeal ((Spec (CommRingCat.of R)).presheaf.stalk
      (f.base ((L.schemeNsmul n).base x)))).map
      (((L.schemeNsmul n).stalkMap x).hom.comp (f.stalkMap ((L.schemeNsmul n).base x)).hom))
    (by rw [← Ideal.map_le_iff_le_comap, Ideal.map_map]; exact le_rfl)
  have heq : ((L.schemeNsmul n).stalkMap x).hom.comp
        (f.stalkMap ((L.schemeNsmul n).base x)).hom
      = ((L.schemeNsmul n ≫ f).stalkMap x).hom := by rw [Scheme.Hom.stalkMap_comp]; rfl
  have hflat : (((L.schemeNsmul n).stalkMap x).hom.comp
      (f.stalkMap ((L.schemeNsmul n).base x)).hom).Flat :=
    heq ▸ Flat.stalkMap (L.schemeNsmul n ≫ f) x
  exact RingHom.flat_algebraMap_iff.mpr
    (IsLocalRing.flat_of_isScalarTower_of_flat_of_flat_quotient_maximalIdeal_map_univ
      (RingHom.flat_algebraMap_iff.mp hflat)
      (NsmulFlatOfFibrewiseFlat.flat_stalkQuotient_of_forall_flat_schemeFibreEndo
        f (L.schemeNsmul n) (L.schemeNsmul_over n) x exists_place_above₆))

open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian in
theorem solution
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {J : Scheme.{u}} {f : J ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)
    (hJ : AbelianSchemePropertyBundle R f)
    (hcomm : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
      L.mul t x y = L.mul t y x)
    (n : ℕ) (hn : 0 < n) (hfin : IsFinite (L.schemeNsmul n)) :
    Flat (L.schemeNsmul n) :=
  NsmulFlatOfFibrewiseFlat.flat_schemeNsmul_of_fibrewiseFlat L hJ n hn
    (fun s => NsmulFlatOfFibrewiseFlat.flat_schemeFibreEndo_schemeNsmul L hJ n hn hfin s)
end S_GoodReductionJacobian_RelativeGroupLaw_flat_schemeNsmul_of_isFinite_of_abelianSchemePropertyBundle
end FermatProofs
end
section
attribute [-instance] int_three_isPrime int_bot_isPrime instTopologicallyFGOfFiniteType
attribute [-simp] AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe RegularLocalRingQuotientAscent.dualNumberFst_apply

universe u

open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
set_option maxHeartbeats 800000 in

theorem GoodReductionJacobian.RelativeGroupLaw.flat_schemeNsmul_of_isFinite_of_abelianSchemePropertyBundle
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {J : Scheme.{u}} {f : J ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)
    (hJ : AbelianSchemePropertyBundle R f)
    (hcomm : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
      L.mul t x y = L.mul t y x)
    (n : ℕ) (hn : 0 < n) (hfin : IsFinite (L.schemeNsmul n)) :
    Flat (L.schemeNsmul n) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_flat_schemeNsmul_of_isFinite_of_abelianSchemePropertyBundle.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isFinite_and_flat_schemeNsmul_of_isUnit
attribute [-instance] int_three_isPrime int_bot_isPrime instTopologicallyFGOfFiniteType
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

set_option maxHeartbeats 6400000 in
set_option synthInstance.maxHeartbeats 1600000 in
theorem solution
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {J : Scheme.{u}} {f : J ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)
    (hJ : AbelianSchemePropertyBundle R f)
    (hcomm : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
      L.mul t x y = L.mul t y x)
    (n : ℕ) (hn : IsUnit (n : R)) :
    IsFinite (L.schemeNsmul n) ∧ Flat (L.schemeNsmul n) := by
  haveI : IsProper f := hJ.proper

  have hlqf : LocallyQuasiFinite (L.schemeNsmul n) := by
    refine AlgebraicGeometry.locallyQuasiFinite_of_forall_locallyQuasiFinite_schemeFibreEndo f
      (L.schemeNsmul n) (L.schemeNsmul_over n) ?_
    intro s
    rw [← RelativeGroupLaw.fibre_schemeNsmul_eq_schemeFibreEndo L s n]
    have exists_place_above₆ := GoodReductionJacobian.abelianSchemePropertyBundle_fibreStr hJ s
    haveI : Smooth (RelativeGroupLaw.fibreStr f s) := exists_place_above₆.smooth
    haveI : LocallyOfFiniteType (RelativeGroupLaw.fibreStr f s) := inferInstance
    have hu : IsUnit ((n : ℕ) : RelativeGroupLaw.baseResidueField s) := by
      have h := hn.map (((Spec (CommRingCat.of R)).Γevaluation s).hom.comp
        (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)
      simpa only [map_natCast] using h
    exact RelativeGroupLaw.locallyQuasiFinite_schemeNsmul_of_isUnit (L.fibre s)
      (fun t' x y => RelativeGroupLaw.fibre_mul_comm L hcomm s t' x y) n hu
  haveI := hlqf
  haveI : IsProper (L.schemeNsmul n) := by
    have : IsProper (L.schemeNsmul n ≫ f) := by rw [L.schemeNsmul_over]; infer_instance
    exact IsProper.of_comp _ f
  have hfin : IsFinite (L.schemeNsmul n) := IsFinite.of_isProper_of_locallyQuasiFinite _
  refine ⟨hfin, ?_⟩

  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · have h01 : (0 : R) = 1 := isUnit_zero_iff.mp (by simpa using hn)
    haveI : Subsingleton R := subsingleton_of_zero_eq_one h01
    haveI : IsEmpty (Spec (CommRingCat.of R) : Scheme.{u}) :=
      inferInstanceAs (IsEmpty (PrimeSpectrum R))
    haveI : IsEmpty J := Function.isEmpty f.base
    infer_instance
  · exact RelativeGroupLaw.flat_schemeNsmul_of_isFinite_of_abelianSchemePropertyBundle L hJ
      (fun t x y => hcomm t x y) n hpos hfin
end S_GoodReductionJacobian_RelativeGroupLaw_isFinite_and_flat_schemeNsmul_of_isUnit
end FermatProofs
end
section
attribute [-instance] int_three_isPrime int_bot_isPrime instTopologicallyFGOfFiniteType
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst RegularLocalRingQuotientAscent.dualNumberFst_apply

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.RelativeGroupLaw.isFinite_and_flat_schemeNsmul_of_isUnit
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {J : Scheme.{u}} {f : J ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)
    (hJ : AbelianSchemePropertyBundle R f)
    (hcomm : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
      L.mul t x y = L.mul t y x)
    (n : ℕ) (hn : IsUnit (n : R)) :
    IsFinite (L.schemeNsmul n) ∧ Flat (L.schemeNsmul n) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isFinite_and_flat_schemeNsmul_of_isUnit.solution
end
