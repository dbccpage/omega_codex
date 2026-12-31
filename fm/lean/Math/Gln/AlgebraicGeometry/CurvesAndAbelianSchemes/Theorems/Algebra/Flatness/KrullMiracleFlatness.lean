import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CommutativeAlgebra.PatchingSystem
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CommutativeAlgebra.RegularFlatLocalAscent
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.RegularRings.KrullDepthEqDimension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Depth.SystemOfParametersRegular
section
namespace FermatProofs.S_Module_flat_of_isLocalHom_of_finite_of_isZero_tor_one_residueField

set_option autoImplicit false

universe u v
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

theorem mem_maximalIdeal_pow_smul_extend {S : Type v} [CommRing S] [Algebra R S]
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

theorem finite_tensorProduct_left (S : Type v) [CommRing S] [Algebra R S]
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

theorem flat_of_finiteLength_torOne_isZero (R' : Type u) (S : Type v) (M : Type u) [CommRing R']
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

theorem flat_of_finiteLength_torOne_isZero_restated (R' : Type u) (S : Type v) (M : Type u) [CommRing R']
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

open CategoryTheory CategoryTheory.Limits LocalFlatnessCriterion₂ IsLocalRing in

theorem solution
    {R : Type u} [CommRing R] {S : Type v} [CommRing S] [Algebra R S]
    [IsLocalRing R] [IsLocalRing S] [IsLocalHom (algebraMap R S)]
    [IsNoetherianRing R] [IsNoetherianRing S]
    {M : Type u} [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [Module.Finite S M]
    (hκ : IsZero (((Tor (ModuleCat.{u} R) 1).obj
      (ModuleCat.of R (ResidueField R))).obj (ModuleCat.of R M))) :
    Module.Flat R M := by
  exact flat_of_finiteLength_torOne_isZero_restated R S M ‹_› ‹_› ‹_› ‹_›
    (fun N _ _ hN => torOne_isZero_of_isFiniteLength_restated R M hκ N hN)
end S_Module_flat_of_isLocalHom_of_finite_of_isZero_tor_one_residueField
end FermatProofs
end
section

universe u v

open CategoryTheory CategoryTheory.Limits IsLocalRing

theorem Module.flat_of_isLocalHom_of_finite_of_isZero_tor_one_residueField
    {R : Type u} [CommRing R] {S : Type v} [CommRing S] [Algebra R S]
    [IsLocalRing R] [IsLocalRing S] [IsLocalHom (algebraMap R S)]
    [IsNoetherianRing R] [IsNoetherianRing S]
    {M : Type u} [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [Module.Finite S M]
    (hκ : IsZero (((Tor (ModuleCat.{u} R) 1).obj
      (ModuleCat.of R (ResidueField R))).obj (ModuleCat.of R M))) :
    Module.Flat R M := by p2m_exact_reverting @_root_.FermatProofs.S_Module_flat_of_isLocalHom_of_finite_of_isZero_tor_one_residueField.solution
end
section
namespace FermatProofs.S_RingTheory_Sequence_IsWeaklyRegular_isZero_tor_one_quotient_ofList

set_option autoImplicit false
set_option maxHeartbeats 3200000

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory TensorProduct

noncomputable section

namespace TorRegSeq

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
      change S.f ▷ P.complex.X i ≫ S.g ▷ P.complex.X i = 0
      rw [← MonoidalCategory.comp_whiskerRight, S.zero, MonoidalPreadditive.zero_whiskerRight])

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

end TorZeroBridge

section Main
variable {R : Type u} [CommRing R]

theorem tor_isZero_of_iso {X X' Y : ModuleCat.{u} R} (e : X ≅ X') (n : ℕ)
    (h : IsZero (((Tor (ModuleCat.{u} R) n).obj X').obj Y)) :
    IsZero (((Tor (ModuleCat.{u} R) n).obj X).obj Y) :=
  h.of_iso (((Tor (ModuleCat.{u} R) n).mapIso e).app Y)

theorem tor_one_isZero_of_rTensor_injective
    {A N M : Type u} [AddCommGroup A] [Module R A] [AddCommGroup N] [Module R N]
    [AddCommGroup M] [Module R M] (e : N →ₗ[R] A) (he : Function.Injective e)
    (hA : IsZero (((Tor (ModuleCat.{u} R) 1).obj (ModuleCat.of R A)).obj (ModuleCat.of R M)))
    (hinj : Function.Injective (LinearMap.rTensor M e)) :
    IsZero (((Tor (ModuleCat.{u} R) 1).obj (ModuleCat.of R (A ⧸ LinearMap.range e))).obj (ModuleCat.of R M)) := by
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

  have hzero : ((Tor (ModuleCat.{u} R) 1).map S₀.g).app (ModuleCat.of R M) = 0 := hA.eq_of_src _ _
  haveI hδmono : Mono (torLES_torDelta P S₀ hS 0) := (torLES_tor_exact₃ P S₀ hS 0).mono_g hzero

  haveI : PreservesFiniteColimits ((curriedTensor (ModuleCat.{u} R)).obj S₀.X₁) :=
    PreservesColimitsOfSize.preservesFiniteColimits _
  haveI : PreservesFiniteColimits ((curriedTensor (ModuleCat.{u} R)).obj S₀.X₂) :=
    PreservesColimitsOfSize.preservesFiniteColimits _
  have hm2 : Mono (((curriedTensor (ModuleCat.{u} R)).map S₀.f).app (ModuleCat.of R M)) :=
    (ModuleCat.mono_iff_injective
      (((curriedTensor (ModuleCat.{u} R)).map S₀.f).app (ModuleCat.of R M))).mpr hinj
  have hsq := torZero_map_fromLeftDerivedZero_naturality P S₀.f
  have hfac : ((Tor (ModuleCat.{u} R) 0).map S₀.f).app (ModuleCat.of R M) =
      (((curriedTensor (ModuleCat.{u} R)).obj S₀.X₁).fromLeftDerivedZero.app (ModuleCat.of R M) ≫
        ((curriedTensor (ModuleCat.{u} R)).map S₀.f).app (ModuleCat.of R M)) ≫
      inv (((curriedTensor (ModuleCat.{u} R)).obj S₀.X₂).fromLeftDerivedZero.app (ModuleCat.of R M)) :=
    (IsIso.eq_comp_inv (((curriedTensor (ModuleCat.{u} R)).obj S₀.X₂).fromLeftDerivedZero.app (ModuleCat.of R M))).mpr hsq
  haveI hmonoF : Mono (((curriedTensor (ModuleCat.{u} R)).obj S₀.X₁).fromLeftDerivedZero.app
      (ModuleCat.of R M)) := IsIso.mono_of_iso _
  haveI hmonoG : Mono (inv (((curriedTensor (ModuleCat.{u} R)).obj
      S₀.X₂).fromLeftDerivedZero.app (ModuleCat.of R M))) := IsIso.mono_of_iso _
  haveI torsionHyp310 : Mono (((Tor (ModuleCat.{u} R) 0).map S₀.f).app (ModuleCat.of R M)) := by
    rw [hfac]
    exact mono_comp' (mono_comp' hmonoF hm2) hmonoG

  have hδ0 : torLES_torDelta P S₀ hS 0 = 0 :=
    zero_of_comp_mono _ (torLES_torDelta_comp_eq_zero P S₀ hS 0)
  have : Mono (0 : ((Tor (ModuleCat.{u} R) 1).obj S₀.X₃).obj (ModuleCat.of R M) ⟶
      ((Tor (ModuleCat.{u} R) 0).obj S₀.X₁).obj (ModuleCat.of R M)) := by rw [← hδ0]; exact hδmono
  exact IsZero.of_mono_zero _ (((Tor (ModuleCat.{u} R) 0).obj S₀.X₁).obj (ModuleCat.of R M))

theorem step {M : Type u} [AddCommGroup M] [Module R M] (I : Ideal R) (x : R)
    (hI : IsZero (((Tor (ModuleCat.{u} R) 1).obj (ModuleCat.of R (R ⧸ I))).obj (ModuleCat.of R M)))
    (hx : IsSMulRegular (M ⧸ (I • ⊤ : Submodule R M)) x) :
    IsZero (((Tor (ModuleCat.{u} R) 1).obj (ModuleCat.of R (R ⧸ (I ⊔ Ideal.span {x})))).obj (ModuleCat.of R M)) := by
  classical

  let φ : (R ⧸ I) →ₗ[R] (R ⧸ I) := x • LinearMap.id
  have hφapp : ∀ a : R ⧸ I, φ a = x • a := fun a => rfl
  let N : Submodule R (R ⧸ I) := LinearMap.range φ
  have hxA : IsSMulRegular ((R ⧸ I) ⊗[R] M) x :=
    ((TensorProduct.quotTensorEquivQuotSMul M I).isSMulRegular_congr x).mpr hx
  have hφinj : Function.Injective (LinearMap.rTensor M φ) := by
    intro a b hab
    apply hxA
    have e1 : LinearMap.rTensor M φ = x • LinearMap.id := by
      show LinearMap.rTensor M (x • LinearMap.id) = x • LinearMap.id
      rw [LinearMap.rTensor_smul, LinearMap.rTensor_id]
    have ha : LinearMap.rTensor M φ a = x • a := by rw [e1]; rfl
    have hb : LinearMap.rTensor M φ b = x • b := by rw [e1]; rfl
    show x • a = x • b
    rw [← ha, ← hb, hab]
  have hcomp : LinearMap.rTensor M φ = LinearMap.rTensor M N.subtype ∘ₗ LinearMap.rTensor M φ.rangeRestrict := by
    rw [← LinearMap.rTensor_comp]
    rfl
  have hinj : Function.Injective (LinearMap.rTensor M N.subtype) := by
    have h1 : Function.Injective (LinearMap.rTensor M N.subtype ∘ LinearMap.rTensor M φ.rangeRestrict) := by
      have h2 := hφinj
      rw [hcomp] at h2
      exact h2
    exact h1.of_comp_right (LinearMap.rTensor_surjective M (LinearMap.surjective_rangeRestrict φ))
  have hB := tor_one_isZero_of_rTensor_injective N.subtype N.injective_subtype hI hinj

  have hNeq : Submodule.map (Submodule.mkQ I) (I ⊔ Ideal.span {x}) = LinearMap.range N.subtype := by
    rw [Submodule.range_subtype]
    apply le_antisymm
    · rintro y ⟨t, ht, rfl⟩
      obtain ⟨i, hi, s, hs, rfl⟩ := Submodule.mem_sup.mp ht
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hs
      refine ⟨Submodule.mkQ I r, ?_⟩
      rw [hφapp, map_add]
      simp only [Submodule.mkQ_apply]
      rw [(Submodule.Quotient.mk_eq_zero I).mpr hi, zero_add, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_comm]
    · rintro y ⟨a, rfl⟩
      obtain ⟨r, rfl⟩ := Submodule.mkQ_surjective I a
      refine ⟨x * r, Submodule.mem_sup_right (Ideal.mem_span_singleton'.mpr ⟨r, mul_comm r x⟩), ?_⟩
      rw [hφapp]
      simp only [Submodule.mkQ_apply]
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul]
  let e₁ : ((R ⧸ I) ⧸ LinearMap.range N.subtype) ≃ₗ[R] ((R ⧸ I) ⧸ Submodule.map (Submodule.mkQ I) (I ⊔ Ideal.span {x})) :=
    Submodule.quotEquivOfEq _ _ hNeq.symm
  let e₂ : ((R ⧸ I) ⧸ Submodule.map (Submodule.mkQ I) (I ⊔ Ideal.span {x})) ≃ₗ[R] (R ⧸ (I ⊔ Ideal.span {x})) :=
    Submodule.quotientQuotientEquivQuotient I (I ⊔ Ideal.span {x}) le_sup_left
  exact tor_isZero_of_iso ((e₁ ≪≫ₗ e₂).symm.toModuleIso) 1 hB

theorem main {M : Type u} [AddCommGroup M] [Module R M] {rs : List R}
    (hM : RingTheory.Sequence.IsWeaklyRegular M rs) :
    ∀ n, n ≤ rs.length →
      IsZero (((Tor (ModuleCat.{u} R) 1).obj (ModuleCat.of R (R ⧸ Ideal.ofList (rs.take n)))).obj (ModuleCat.of R M)) := by
  intro n
  induction n with
  | zero =>
    intro _
    have h0 : Ideal.ofList (rs.take 0) = (⊥ : Ideal R) := by rw [List.take_zero, Ideal.ofList_nil]
    let e : (R ⧸ Ideal.ofList (rs.take 0)) ≃ₗ[R] R :=
      Submodule.quotEquivOfEq _ _ h0 ≪≫ₗ Submodule.quotEquivOfEqBot _ rfl
    exact tor_isZero_of_iso e.toModuleIso 1 (tor_one_isZero_of_flat (ModuleCat.of R R) (ModuleCat.of R M))
  | succ n ih =>
    intro hn
    have hlt : n < rs.length := Nat.lt_of_succ_le hn
    have hI := ih hlt.le
    have hx := hM.regular_mod_prev n hlt
    have hstep := step (Ideal.ofList (rs.take n)) (rs[n]) hI hx
    have heq : Ideal.ofList (rs.take (n + 1)) = Ideal.ofList (rs.take n) ⊔ Ideal.span {rs[n]} := by
      rw [List.take_succ_eq_append_getElem hlt, Ideal.ofList_append, Ideal.ofList_singleton]
    exact tor_isZero_of_iso (Submodule.quotEquivOfEq _ _ heq).toModuleIso 1 hstep

end Main

end TorRegSeq

end

theorem solution
    {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]
    {rs : List R} (hM : RingTheory.Sequence.IsWeaklyRegular M rs) :
    IsZero (((Tor (ModuleCat.{u} R) 1).obj (ModuleCat.of R (R ⧸ Ideal.ofList rs))).obj
      (ModuleCat.of R M)) := by
  have h := TorRegSeq.main hM rs.length le_rfl
  have heq : Ideal.ofList (rs.take rs.length) = Ideal.ofList rs := by rw [List.take_length]
  exact TorRegSeq.tor_isZero_of_iso (Submodule.quotEquivOfEq _ _ heq.symm).toModuleIso 1 h
end S_RingTheory_Sequence_IsWeaklyRegular_isZero_tor_one_quotient_ofList
end FermatProofs
end
section

universe u

open CategoryTheory CategoryTheory.Limits

theorem RingTheory.Sequence.IsWeaklyRegular.isZero_tor_one_quotient_ofList
    {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]
    {rs : List R} (hM : RingTheory.Sequence.IsWeaklyRegular M rs) :
    IsZero (((Tor (ModuleCat.{u} R) 1).obj (ModuleCat.of R (R ⧸ Ideal.ofList rs))).obj
      (ModuleCat.of R M)) := by p2m_exact_reverting @_root_.FermatProofs.S_RingTheory_Sequence_IsWeaklyRegular_isZero_tor_one_quotient_ofList.solution
end
section
namespace FermatProofs.S_Module_Flat_of_isLocalHom_of_isRegularLocalRing_of_ringKrullDim_quotient_eq_zero

set_option autoImplicit false

open IsLocalRing CategoryTheory CategoryTheory.Limits

namespace MiracleFlatness

universe u

theorem core (R S : Type u) [CommRing R] [CommRing S]
    [IsRegularLocalRing R] [IsRegularLocalRing S] [Algebra R S]
    [IsLocalHom (algebraMap R S)]
    (exists_place_above₆ : ringKrullDim (S ⧸ (maximalIdeal R).map (algebraMap R S)) = 0)
    (hdim : ringKrullDim S = ringKrullDim R) :
    Module.Flat R S := by
  classical

  obtain ⟨rs, hof, hlen, hreg⟩ :=
    RegularFlatLocalAscent.exists_isRegular_ofList_eq_maximalIdeal R
  set d : ℕ := (maximalIdeal R).spanFinrank with hd
  have hdimR : ringKrullDim R = d := (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).symm

  have hCM : (Module.depth S S : WithBot ℕ∞) = ringKrullDim S :=
    IsRegularLocalRing.depth_self_eq_ringKrullDim S

  set ss : List S := rs.map (algebraMap R S) with hss
  have hlenS : ss.length = d := by simp [hss, hlen]
  have hmem : ∀ y ∈ ss, y ∈ maximalIdeal S := by
    intro y hy
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
    have hrm : r ∈ maximalIdeal R := by
      rw [← hof]
      exact Ideal.subset_span hr
    exact map_nonunit (algebraMap R S) r hrm
  have hofS : Ideal.ofList ss = (maximalIdeal R).map (algebraMap R S) := by
    rw [hss, ← Ideal.map_ofList, hof]
  have hsop : ringKrullDim (S ⧸ Ideal.ofList ss) = 0 := by
    rw [hofS]; exact exists_place_above₆
  have hregS : RingTheory.Sequence.IsRegular S ss :=
    IsLocalRing.isRegular_of_systemOfParameters hCM (hdim.trans hdimR) ss hlenS hmem hsop

  have hwS : RingTheory.Sequence.IsWeaklyRegular S rs :=
    (RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff (R := R) (S := S) (M := S) rs).mp
      hregS.toIsWeaklyRegular

  have htor := hwS.isZero_tor_one_quotient_ofList
  let e : (R ⧸ Ideal.ofList rs) ≃ₗ[R] ResidueField R :=
    (Ideal.quotientEquivAlgOfEq R hof).toLinearEquiv
  have hκ : IsZero (((Tor (ModuleCat.{u} R) 1).obj
      (ModuleCat.of R (ResidueField R))).obj (ModuleCat.of R S)) :=
    htor.of_iso (((Tor (ModuleCat.{u} R) 1).mapIso e.toModuleIso).app (ModuleCat.of R S)).symm

  exact Module.flat_of_isLocalHom_of_finite_of_isZero_tor_one_residueField (S := S) hκ

universe v

theorem main (R : Type u) (S : Type v) [CommRing R] [CommRing S]
    [IsRegularLocalRing R] [IsRegularLocalRing S] [Algebra R S]
    [IsLocalHom (algebraMap R S)]
    (exists_place_above₆ : ringKrullDim (S ⧸ (maximalIdeal R).map (algebraMap R S)) = 0)
    (hdim : ringKrullDim S = ringKrullDim R) :
    Module.Flat R S := by
  classical

  let R' : Type (max u v) := ULift.{v} R
  let S' : Type (max u v) := ULift.{u} S
  let eR : R' ≃+* R := ULift.ringEquiv
  let eS : S' ≃+* S := ULift.ringEquiv
  haveI hR' : IsRegularLocalRing R' := IsRegularLocalRing.of_ringEquiv eR.symm
  haveI hS' : IsRegularLocalRing S' := IsRegularLocalRing.of_ringEquiv eS.symm
  letI algR'S : Algebra R' S := ULift.algebra' R S
  letI algR'S' : Algebra R' S' := ULift.algebra
  have halg : ∀ r : R', algebraMap R' S' r = ULift.up (algebraMap R S r.down) := fun r => rfl

  have hup : ∀ a : R', IsUnit a.down → IsUnit a := fun a h => h.map eR.symm
  haveI : IsLocalHom (eR : R' →+* R) := ⟨fun a ha => hup a ha⟩
  haveI : IsLocalHom (algebraMap R' S') := by
    refine ⟨fun r hr => hup r ?_⟩
    rw [halg] at hr
    have h1 : IsUnit (algebraMap R S r.down) := hr.map eS
    exact (isUnit_map_iff (algebraMap R S) _).mp h1

  have hJ : (maximalIdeal R).map (algebraMap R S)
      = ((maximalIdeal R').map (algebraMap R' S')).map (eS : S' →+* S) := by
    have hcomp : (eS : S' →+* S).comp (algebraMap R' S') = (algebraMap R S).comp (eR : R' →+* R) := by
      ext r
      change eS (algebraMap R' S' r) = algebraMap R S (eR r)
      rw [halg]
      rfl
    have hmR : Ideal.map (eR : R' →+* R) (maximalIdeal R') = maximalIdeal R := by
      rw [← IsLocalRing.maximalIdeal_comap (eR : R' →+* R)]
      exact Ideal.map_comap_of_surjective _ eR.surjective _
    rw [Ideal.map_map, hcomp, ← Ideal.map_map, hmR]
  have hfib' : ringKrullDim (S' ⧸ (maximalIdeal R').map (algebraMap R' S')) = 0 := by
    rw [ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv _ _ eS hJ)]
    exact exists_place_above₆
  have hdim' : ringKrullDim S' = ringKrullDim R' := by
    rw [ringKrullDim_eq_of_ringEquiv eS, ringKrullDim_eq_of_ringEquiv eR]
    exact hdim

  have hflat' : Module.Flat R' S' := core R' S' hfib' hdim'

  haveI : Module.Flat R R' := Module.Flat.of_linearEquiv (ULift.moduleEquiv : R' ≃ₗ[R] R)
  haveI : IsScalarTower R R' S' := IsScalarTower.of_algebraMap_eq (fun r => by
    rw [halg]
    rfl)
  haveI : Module.Flat R S' := Module.Flat.trans R R' S'
  exact Module.Flat.of_linearEquiv (ULift.moduleEquiv : S' ≃ₗ[R] S).symm

end MiracleFlatness

open IsLocalRing in
theorem solution
    (R S : Type*) [CommRing R] [CommRing S] [IsNoetherianRing S]
    [IsRegularLocalRing R] [IsRegularLocalRing S] [Algebra R S]
    [IsLocalHom (algebraMap R S)]
    (exists_place_above₆ : ringKrullDim (S ⧸ (maximalIdeal R).map (algebraMap R S)) = 0)
    (hdim : ringKrullDim S = ringKrullDim R) :
    Module.Flat R S :=
  MiracleFlatness.main R S exists_place_above₆ hdim
end S_Module_Flat_of_isLocalHom_of_isRegularLocalRing_of_ringKrullDim_quotient_eq_zero
end FermatProofs
end
section
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

open IsLocalRing

theorem Module.Flat.of_isLocalHom_of_isRegularLocalRing_of_ringKrullDim_quotient_eq_zero
    (R S : Type*) [CommRing R] [CommRing S] [IsNoetherianRing S]
    [IsRegularLocalRing R] [IsRegularLocalRing S] [Algebra R S]
    [IsLocalHom (algebraMap R S)]
    (exists_place_above₆ : ringKrullDim (S ⧸ (maximalIdeal R).map (algebraMap R S)) = 0)
    (hdim : ringKrullDim S = ringKrullDim R) :
    Module.Flat R S := by p2m_exact_reverting @_root_.FermatProofs.S_Module_Flat_of_isLocalHom_of_isRegularLocalRing_of_ringKrullDim_quotient_eq_zero.solution
end
