import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.DualMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.PullbackMonoidalBasic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisationPicZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisationRosati
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.OrderedAffineCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.CoverComap
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.OfModules
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.Functor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.CochainBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CohomologyBaseChange.FlatCochains
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.DifferentialSquareZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.CechBicomplex
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CoherentSheaves.RestrictQuasicoherent
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.IndependenceOfCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.DoubleComplex
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.DoubleComplexProductCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.HomologicalAlgebra.DoubleComplex.VanishingOfExactColumns
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.Hom
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.HomologicalAlgebra.ModuleComplexes.ExactnessBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheafOfModules.MonoidalLocalization
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Quotient
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.EulerCharacteristic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PicZero.CohomologyVanishing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PicZero.TranslateTensorDual
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.MumfordBundleSlice
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PicZero.Tensor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PicZero.Dual
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisationKernel.MemIffTranslateIso
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.VanishingOnOpenOfCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.VanishingUnderIsomorphism
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Morphisms.FibreOverRationalPoint
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.GlobalFunctions.JacobianCechRankOfStructureSheaf
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.TensorUnitEquiv
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.TensorMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechFiniteness.LocallyTrivial
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.EquivOfIso
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CoherentSheaves.LocallyTrivialQuasicoherent
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.OrderedAffineCover.IntersectionSectionsBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.TwoAffineOpenCover.AffineOpenPullbackSquare
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.TwoAffineOpenCover.SectionsFiniteGeneration
section
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_nonempty_pullback_leftSlice_mumfordBundle_iso_pullback_translate_tensor_dual

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

namespace SliceLink

p2m_open "GoodReductionJacobian AlgebraicGeometry.Polarisation CategoryTheory.MonoidalCategory"

variable {k : Type} [Field k] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of k)} (L : RelativeGroupLaw k f)

theorem triv_of_isInvertible_field (N : (Spec (CommRingCat.of k)).Modules) (hN : Scheme.Modules.IsInvertible N) :
    Nonempty (N ≅ 𝟙_ (Spec (CommRingCat.of k)).Modules) := by
  obtain ⟨U, hU, ⟨e⟩⟩ := hN.1 default
  have hall : ∀ p : ↥(Spec (CommRingCat.of k)), p ∈ U := fun p => by rw [Subsingleton.elim p default]; exact hU
  let s : Spec (CommRingCat.of k) ⟶ (U : Scheme.{0}) :=
    IsOpenImmersion.lift U.ι (𝟙 _) (by rintro p ⟨q, rfl⟩; rw [Scheme.Opens.range_ι]; exact hall _)
  have hs : s ≫ U.ι = 𝟙 _ := IsOpenImmersion.lift_fac _ _ _
  exact ⟨((Scheme.Modules.pullbackId _).app N).symm ≪≫ ((Scheme.Modules.pullbackCongr hs).app N).symm ≪≫
    ((Scheme.Modules.pullbackComp s U.ι).app N).symm ≪≫ (Scheme.Modules.pullback s).mapIso e ≪≫
    Scheme.Modules.pullbackUnitIso s⟩

theorem mulRight_eq (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) :
    L.mulRight (𝟙 (Spec (CommRingCat.of k))) x = pullback.fst f (𝟙 _) ≫ L.translate x := by
  have hψ : pullback.fst f (𝟙 (Spec (CommRingCat.of k))) ≫ f = pullback.snd f (𝟙 _) ≫ 𝟙 _ := pullback.condition
  have h := congrArg Subtype.val (L.mul_natural f _ (pullback.fst f (𝟙 _)) hψ RelativeGroupLaw.idPoint
    ⟨f ≫ x.1, by rw [Category.assoc, x.2, Category.comp_id]⟩)
  have h1 : schemeHomOverComp (pullback.fst f (𝟙 _)) hψ (RelativeGroupLaw.idPoint (f := f)) = L.fstPoint (𝟙 _) :=
    Subtype.ext (Category.comp_id _)
  have h2 : schemeHomOverComp (pullback.fst f (𝟙 _)) hψ
      (⟨f ≫ x.1, by rw [Category.assoc, x.2, Category.comp_id]⟩ : SchemeHomOver f f) = L.sndPoint (𝟙 _) x := by
    apply Subtype.ext
    change pullback.fst f (𝟙 _) ≫ f ≫ x.1 = pullback.snd f (𝟙 _) ≫ x.1
    rw [← Category.assoc, hψ, Category.assoc, Category.id_comp]
  rw [h1, h2] at h
  exact h.symm

theorem leftMul_eq_translate (hc : L.IsCommutative) (y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) :
    (L.mul f (⟨f ≫ y.1, by rw [Category.assoc, y.2, Category.comp_id]⟩ : SchemeHomOver f f) RelativeGroupLaw.idPoint).1 =
      L.translate y := by
  rw [hc.mul_comm]; rfl

set_option maxHeartbeats 6400000 in
theorem mainLeft [IsAlgClosed k] (hc : L.IsCommutative) (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    (y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) :
    Nonempty ((Scheme.Modules.pullback
        (pullback.lift (f ≫ y.1) (𝟙 A) (by rw [Category.assoc, y.2, Category.comp_id, Category.id_comp]))).obj (mumfordBundle f L 𝓛) ≅
      (Scheme.Modules.pullback (L.translate y)).obj 𝓛 ⊗ Scheme.Modules.dual 𝓛) := by
  let σ : A ⟶ pullback f f := pullback.lift (f ≫ y.1) (𝟙 A) (by rw [Category.assoc, y.2, Category.comp_id, Category.id_comp])
  let Lv := Scheme.Modules.dual 𝓛
  have hLv : Scheme.Modules.IsInvertible Lv := (AlgebraicGeometry.Scheme.Modules.IsInvertible.dual_monoidalV2 h𝓛).1
  have hσ1 : σ ≫ pullback.fst f f = f ≫ y.1 := pullback.lift_fst _ _ _
  have hσ2 : σ ≫ pullback.snd f f = 𝟙 A := pullback.lift_snd _ _ _

  have hσbase : σ ≫ (pullback.fst f f ≫ f) = f := by
    rw [← Category.assoc, hσ1, Category.assoc, y.2, Category.comp_id]
  have hσadd : σ ≫ addMor f L = L.translate y := by
    have h := congrArg Subtype.val (L.mul_natural (pullback.fst f f ≫ f) f σ hσbase
      ⟨pullback.fst f f, rfl⟩ ⟨pullback.snd f f, pullback.condition.symm⟩)
    have h1 : schemeHomOverComp σ hσbase (⟨pullback.fst f f, rfl⟩ : SchemeHomOver (pullback.fst f f ≫ f) f) =
        (⟨f ≫ y.1, by rw [Category.assoc, y.2, Category.comp_id]⟩ : SchemeHomOver f f) := Subtype.ext hσ1
    have h2 : schemeHomOverComp σ hσbase (⟨pullback.snd f f, pullback.condition.symm⟩ :
        SchemeHomOver (pullback.fst f f ≫ f) f) = RelativeGroupLaw.idPoint := Subtype.ext hσ2
    rw [h1, h2] at h
    rw [← leftMul_eq_translate L hc y]
    exact h
  obtain ⟨T0⟩ := triv_of_isInvertible_field ((Scheme.Modules.pullback y.1).obj Lv) (hLv.pullback y.1)
  let E1 : (Scheme.Modules.pullback σ).obj ((Scheme.Modules.pullback (addMor f L)).obj 𝓛) ≅
      (Scheme.Modules.pullback (L.translate y)).obj 𝓛 :=
    (Scheme.Modules.pullbackComp σ (addMor f L)).app 𝓛 ≪≫ (Scheme.Modules.pullbackCongr hσadd).app 𝓛
  let E2 : (Scheme.Modules.pullback σ).obj ((Scheme.Modules.pullback (pullback.fst f f)).obj Lv) ≅
      𝟙_ A.Modules :=
    (Scheme.Modules.pullbackComp σ (pullback.fst f f)).app Lv ≪≫ (Scheme.Modules.pullbackCongr hσ1).app Lv ≪≫
      ((Scheme.Modules.pullbackComp f y.1).app Lv).symm ≪≫ (Scheme.Modules.pullback f).mapIso T0 ≪≫
      Scheme.Modules.pullbackTensorUnitObjIso f
  let E3 : (Scheme.Modules.pullback σ).obj ((Scheme.Modules.pullback (pullback.snd f f)).obj Lv) ≅ Lv :=
    (Scheme.Modules.pullbackComp σ (pullback.snd f f)).app Lv ≪≫ (Scheme.Modules.pullbackCongr hσ2).app Lv ≪≫
      (Scheme.Modules.pullbackId A).app Lv
  refine ⟨?_⟩
  change (Scheme.Modules.pullback σ).obj (_ ⊗ (_ ⊗ _)) ≅ _ ⊗ _
  exact Scheme.Modules.pullbackTensorObjIso σ _ _ ≪≫ (E1 ⊗ᵢ (Scheme.Modules.pullbackTensorObjIso σ _ _)) ≪≫
    (Iso.refl _ ⊗ᵢ (E2 ⊗ᵢ E3)) ≪≫ (Iso.refl _ ⊗ᵢ λ_ _)

end SliceLink

theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    (y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) :
    Nonempty ((Scheme.Modules.pullback
        (pullback.lift (f ≫ y.1) (𝟙 A) (by rw [Category.assoc, y.2, Category.comp_id, Category.id_comp]))).obj (mumfordBundle f L 𝓛) ≅
      (Scheme.Modules.pullback (L.translate y)).obj 𝓛 ⊗ Scheme.Modules.dual 𝓛) :=
  SliceLink.mainLeft L hc 𝓛 h𝓛 y
end S_AlgebraicGeometry_Polarisation_nonempty_pullback_leftSlice_mumfordBundle_iso_pullback_translate_tensor_dual
end FermatProofs
end
section
attribute [-instance] PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback
attribute [-simp] PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.nonempty_pullback_leftSlice_mumfordBundle_iso_pullback_translate_tensor_dual
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    (y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) :
    Nonempty ((Scheme.Modules.pullback
        (pullback.lift (f ≫ y.1) (𝟙 A) (by rw [Category.assoc, y.2, Category.comp_id, Category.id_comp]))).obj (mumfordBundle f L 𝓛) ≅
      (Scheme.Modules.pullback (L.translate y)).obj 𝓛 ⊗ Scheme.Modules.dual 𝓛) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_nonempty_pullback_leftSlice_mumfordBundle_iso_pullback_translate_tensor_dual.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_H0_eq_bot_and_subsingleton_HSucc_of_forall_isMaximal_baseChange_quotient
attribute [-simp] AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

namespace AcyclicOfFibrewise

variable {B : Type u} [CommRing B]

theorem subsingleton_of_forall_isMaximal (M : Type u) [AddCommGroup M] [Module B M] [Module.Finite B M]
    (h : ∀ (𝔪 : Ideal B) (_ : 𝔪.IsMaximal), ∀ x : (B ⧸ 𝔪) ⊗[B] M, x = 0) : Subsingleton M := by
  classical
  by_contra hM
  rw [not_subsingleton_iff_nontrivial] at hM
  have hann : Module.annihilator B M ≠ ⊤ := by
    intro htop
    have h1 : (1 : B) ∈ Module.annihilator B M := htop ▸ Submodule.mem_top
    rw [Module.mem_annihilator] at h1
    obtain ⟨x, hx⟩ := exists_ne (0 : M)
    exact hx (by simpa using h1 x)
  obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal _ hann
  have htop : (𝔪 • ⊤ : Submodule B M) = ⊤ := by
    rw [← Submodule.Quotient.subsingleton_iff]
    refine ⟨fun a b => ?_⟩
    let e := TensorProduct.quotTensorEquivQuotSMul M 𝔪
    rw [← e.apply_symm_apply a, ← e.apply_symm_apply b, h 𝔪 h𝔪 (e.symm a), h 𝔪 h𝔪 (e.symm b)]
  obtain ⟨r, hr1, hr⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul 𝔪
    (⊤ : Submodule B M) Module.Finite.fg_top (by rw [htop])
  have hrann : r ∈ Module.annihilator B M := Module.mem_annihilator.2 fun m => hr m trivial
  have h1 : (1 : B) ∈ 𝔪 := by
    have := 𝔪.sub_mem (hle hrann) hr1
    simpa using this
  exact h𝔪.ne_top ((Ideal.eq_top_iff_one _).2 h1)

theorem flat_ker_of_surjective {C P : Type u} [AddCommGroup C] [Module B C] [AddCommGroup P] [Module B P]
    [Module.Flat B C] [Module.Flat B P] (f : C →ₗ[B] P) (hf : Function.Surjective f) :
    Module.Flat B (LinearMap.ker f) := by
  rw [Module.Flat.iff_rTensor_preserves_injective_linearMap]
  intro N N' _ _ _ _ g hg
  have h1 : Function.Injective ((LinearMap.ker f).subtype.lTensor N) :=
    LinearMap.lTensor_injective_of_exact_of_flat f hf _ (LinearMap.ker f).injective_subtype
      (LinearMap.exact_subtype_ker_map f) N
  have h2 : Function.Injective (g.rTensor C) := Module.Flat.rTensor_preserves_injective_linearMap g hg
  have hcomp : ((LinearMap.ker f).subtype.lTensor N') ∘ₗ (g.rTensor (LinearMap.ker f))
      = (g.rTensor C) ∘ₗ ((LinearMap.ker f).subtype.lTensor N) := by
    rw [LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]
  have : Function.Injective (((LinearMap.ker f).subtype.lTensor N') ∘ₗ (g.rTensor (LinearMap.ker f))) := by
    rw [hcomp]; exact h2.comp h1
  exact Function.Injective.of_comp this

section Complex

variable (C : ℕ → Type u) [∀ i, AddCommGroup (C i)] [∀ i, Module B (C i)]
  (d : ∀ i, C i →ₗ[B] C (i + 1))

def dZ (hdd : ∀ i, d (i + 1) ∘ₗ d i = 0) (i : ℕ) : C i →ₗ[B] LinearMap.ker (d (i + 1)) :=
  (d i).codRestrict (LinearMap.ker (d (i + 1))) fun x => by
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, hdd]; rfl

theorem subtype_comp_differentialToCycles (hdd : ∀ i, d (i + 1) ∘ₗ d i = 0) (i : ℕ) :
    (LinearMap.ker (d (i + 1))).subtype ∘ₗ dZ C d hdd i = d i := by
  ext x; rfl

theorem ker_differentialToCycles (hdd : ∀ i, d (i + 1) ∘ₗ d i = 0) (i : ℕ) :
    LinearMap.ker (dZ C d hdd i) = LinearMap.ker (d i) := by
  ext x; simp [dZ]

theorem range_differentialToCycles (hdd : ∀ i, d (i + 1) ∘ₗ d i = 0) (i : ℕ) :
    LinearMap.range (dZ C d hdd i)
      = (LinearMap.range (d i)).comap (LinearMap.ker (d (i + 1))).subtype := by
  ext ⟨x, hx⟩
  simp only [LinearMap.mem_range, Submodule.mem_comap, Submodule.coe_subtype]
  constructor
  · rintro ⟨y, hy⟩; exact ⟨y, congrArg Subtype.val hy⟩
  · rintro ⟨y, hy⟩; exact ⟨y, Subtype.ext hy⟩

def Inv (i : ℕ) : Prop :=
  Module.Flat B (LinearMap.ker (d i)) ∧
    ∀ (𝔪 : Ideal B) (_ : 𝔪.IsMaximal),
      Function.Injective ((LinearMap.ker (d i)).subtype.lTensor (B ⧸ 𝔪)) ∧
        LinearMap.range ((LinearMap.ker (d i)).subtype.lTensor (B ⧸ 𝔪))
          = LinearMap.ker ((d i).lTensor (B ⧸ 𝔪))

theorem inv_of_subsingleton (i : ℕ) [Subsingleton (C i)] : Inv C d i := by
  refine ⟨inferInstance, fun 𝔪 _ => ⟨fun a b _ => Subsingleton.elim a b, ?_⟩⟩
  haveI : Subsingleton ((B ⧸ 𝔪) ⊗[B] C i) := inferInstance
  exact Subsingleton.elim _ _

theorem step (hdd : ∀ i, d (i + 1) ∘ₗ d i = 0) (hflat : ∀ i, Module.Flat B (C i))
    (hfin : ∀ i, Module.Finite B
      (LinearMap.ker (d (i + 1)) ⧸ (LinearMap.range (d i)).comap (LinearMap.ker (d (i + 1))).subtype))
    (exists_place_above₆ : ∀ (𝔪 : Ideal B) (_ : 𝔪.IsMaximal) (i : ℕ),
      LinearMap.ker ((d (i + 1)).lTensor (B ⧸ 𝔪)) ≤ LinearMap.range ((d i).lTensor (B ⧸ 𝔪)))
    (i : ℕ) (hI : Inv C d (i + 1)) :
    Function.Surjective (dZ C d hdd i) ∧ Inv C d i := by
  classical
  obtain ⟨hZflat, hZ⟩ := hI
  haveI := hZflat
  haveI := hflat i
  set Z := LinearMap.ker (d (i + 1)) with hZdef
  set d' : C i →ₗ[B] Z := dZ C d hdd i with hd'

  have hsurjk : ∀ (𝔪 : Ideal B) (_ : 𝔪.IsMaximal), Function.Surjective (d'.lTensor (B ⧸ 𝔪)) := by
    intro 𝔪 h𝔪 w
    obtain ⟨hinj, hrange⟩ := hZ 𝔪 h𝔪
    have hw : (Z.subtype.lTensor (B ⧸ 𝔪)) w ∈ LinearMap.ker ((d (i + 1)).lTensor (B ⧸ 𝔪)) := by
      rw [← hrange]; exact LinearMap.mem_range_self _ w
    obtain ⟨v, hv⟩ := exists_place_above₆ 𝔪 h𝔪 i hw
    refine ⟨v, hinj ?_⟩
    rw [← hv, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, subtype_comp_differentialToCycles]

  have hH : Subsingleton (Z ⧸ LinearMap.range d') := by
    haveI hfinH : Module.Finite B (↥Z ⧸ LinearMap.range d') := by
      have h := hfin i; rwa [← range_differentialToCycles C d hdd i] at h
    refine subsingleton_of_forall_isMaximal (B := B) (Z ⧸ LinearMap.range d') fun 𝔪 h𝔪 x => ?_
    obtain ⟨y, rfl⟩ := LinearMap.lTensor_surjective (B ⧸ 𝔪) (LinearMap.range d').mkQ_surjective x
    obtain ⟨v, rfl⟩ := hsurjk 𝔪 h𝔪 y
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    have : (LinearMap.range d').mkQ ∘ₗ d' = 0 := by
      ext c; simp
    rw [this, LinearMap.lTensor_zero]; rfl
  have hsurj : Function.Surjective d' := by
    rw [← LinearMap.range_eq_top, ← Submodule.Quotient.subsingleton_iff]; exact hH
  refine ⟨hsurj, ?_, fun 𝔪 h𝔪 => ?_⟩
  ·
    have := flat_ker_of_surjective d' hsurj
    rwa [ker_differentialToCycles] at this
  · obtain ⟨hinj, hrange⟩ := hZ 𝔪 h𝔪
    have hex : Function.Exact (LinearMap.ker (d i)).subtype d' := by
      have := LinearMap.exact_subtype_ker_map d'
      rwa [ker_differentialToCycles] at this
    refine ⟨?_, ?_⟩
    · exact LinearMap.lTensor_injective_of_exact_of_flat d' hsurj _
        (LinearMap.ker (d i)).injective_subtype hex (B ⧸ 𝔪)
    · rw [← LinearMap.exact_iff.1 (lTensor_exact (B ⧸ 𝔪) hex hsurj)]

      conv_rhs => rw [← subtype_comp_differentialToCycles C d hdd i, LinearMap.lTensor_comp]
      exact (LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.2 hinj)).symm

theorem acyclic (hdd : ∀ i, d (i + 1) ∘ₗ d i = 0) (hflat : ∀ i, Module.Flat B (C i))
    (n : ℕ) (hbdd : ∀ i, n ≤ i → Subsingleton (C i))
    (hfin0 : Module.Finite B (LinearMap.ker (d 0)))
    (hfin : ∀ i, Module.Finite B
      (LinearMap.ker (d (i + 1)) ⧸ (LinearMap.range (d i)).comap (LinearMap.ker (d (i + 1))).subtype))
    (hfib0 : ∀ (𝔪 : Ideal B) (_ : 𝔪.IsMaximal), LinearMap.ker ((d 0).lTensor (B ⧸ 𝔪)) = ⊥)
    (exists_place_above₆ : ∀ (𝔪 : Ideal B) (_ : 𝔪.IsMaximal) (i : ℕ),
      LinearMap.ker ((d (i + 1)).lTensor (B ⧸ 𝔪)) ≤ LinearMap.range ((d i).lTensor (B ⧸ 𝔪))) :
    LinearMap.ker (d 0) = ⊥ ∧
      ∀ i, Subsingleton
        (LinearMap.ker (d (i + 1)) ⧸ (LinearMap.range (d i)).comap (LinearMap.ker (d (i + 1))).subtype) := by

  have key : ∀ m i, n ≤ i + m → Inv C d i := by
    intro m
    induction m with
    | zero =>
      intro i hi
      haveI := hbdd i (by omega)
      exact inv_of_subsingleton C d i
    | succ m ih =>
      intro i hi
      exact (step C d hdd hflat hfin exists_place_above₆ i (ih (i + 1) (by omega))).2
  have hInv : ∀ i, Inv C d i := fun i => key n i (by omega)
  refine ⟨?_, fun i => ?_⟩
  · obtain ⟨-, hZ⟩ := hInv 0
    haveI := hfin0
    have hsub : Subsingleton (LinearMap.ker (d 0)) :=
      subsingleton_of_forall_isMaximal (B := B) _ fun 𝔪 h𝔪 x => by
        obtain ⟨hinj, hrange⟩ := hZ 𝔪 h𝔪
        rw [hfib0 𝔪 h𝔪, LinearMap.range_eq_bot] at hrange
        apply hinj
        rw [hrange, map_zero, LinearMap.zero_apply]
    exact (Submodule.eq_bot_iff _).2 fun x hx =>
      congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : LinearMap.ker (d 0)) 0)
  · have hs := (step C d hdd hflat hfin exists_place_above₆ i (hInv (i + 1))).1
    rw [← LinearMap.range_eq_top, range_differentialToCycles] at hs
    exact Submodule.Quotient.subsingleton_iff.2 hs

end Complex

end AcyclicOfFibrewise

namespace RelAcyclicGlue

variable {B : Type u} [CommRing B] {P : Scheme.{u}} (ϖ : P ⟶ Spec (CommRingCat.of B))

theorem inter_zero (𝔚 : P.OrderedAffineCover) (s : 𝔚.Idx 0) : 𝔚.inter s = 𝔚.U (s.1 0) :=
  le_antisymm (iInf_le _ 0) (le_iInf fun j => by fin_cases j; exact le_rfl)

def idx0 (𝔚 : P.OrderedAffineCover) (i : 𝔚.ι) : 𝔚.Idx 0 :=
  ⟨fun _ => i, fun a b hab => by
    exfalso; have ha := a.isLt; have hb := b.isLt; rw [Fin.lt_def] at hab; omega⟩

theorem flat_of_forall_flat_sections (𝔚 : P.OrderedAffineCover)
    (hflat : ∀ (i : ℕ) (s : 𝔚.Idx i),
      letI := Scheme.TwoAffineOpenCover.algebraOfHom ϖ (𝔚.inter s); Module.Flat B Γ(P, 𝔚.inter s)) :
    Flat ϖ := by
  refine HasRingHomProperty.of_iSup_eq_top (P := @Flat) (f := ϖ)
    (fun s : 𝔚.Idx 0 => ⟨𝔚.inter s, (inter_zero 𝔚 s) ▸ 𝔚.isAffineOpen _⟩) ?_ ?_
  · rw [eq_top_iff, ← 𝔚.iSup_eq_top]
    refine iSup_le fun i => le_iSup_of_le (idx0 𝔚 i) ?_
    change 𝔚.U i ≤ 𝔚.inter (idx0 𝔚 i)
    rw [inter_zero]; rfl
  · intro s
    have h := hflat 0 s
    have := (RingHom.Flat.respectsIso.cancel_left_isIso (Scheme.ΓSpecIso (.of B)).inv
      (ϖ.appLE ⊤ (𝔚.inter s) le_top)).1 ?_
    · exact this
    · exact h

theorem subsingleton_cochain (F : OModulePresheaf ϖ) (𝔚 : P.OrderedAffineCover) (i : ℕ)
    (hi : Fintype.card 𝔚.ι ≤ i) : Subsingleton (F.cochain 𝔚 i) := by
  haveI : IsEmpty (𝔚.Idx i) := ⟨fun s => by
    have := Fintype.card_le_of_injective _ s.2.injective
    simp only [Fintype.card_fin] at this
    omega⟩
  infer_instance

end RelAcyclicGlue

open RelAcyclicGlue in
theorem solution
    {B : Type u} [CommRing B] {P : Scheme.{u}} (ϖ : P ⟶ Spec (CommRingCat.of B)) [IsSeparated ϖ]
    (𝔚 : P.OrderedAffineCover)
    (hflat : ∀ (i : ℕ) (s : 𝔚.Idx i),
      letI := Scheme.TwoAffineOpenCover.algebraOfHom ϖ (𝔚.inter s); Module.Flat B Γ(P, 𝔚.inter s))
    (N : P.Modules) (hN : Scheme.Modules.IsInvertible N)
    (hfin : (OModulePresheaf.ofModules ϖ N).CechFinite 𝔚)
    (exists_place_above₆ : ∀ (𝔪 : Ideal B) (_ : 𝔪.IsMaximal),
      (OModulePresheaf.ofModules (Limits.pullback.snd ϖ (Scheme.TwoAffineOpenCover.specMap B (B ⧸ 𝔪)))
          ((Scheme.Modules.pullback (Limits.pullback.fst ϖ (Scheme.TwoAffineOpenCover.specMap B (B ⧸ 𝔪)))).obj N)).H0
          (𝔚.baseChange ϖ (B ⧸ 𝔪)) = ⊥ ∧
        ∀ i, Subsingleton
          ((OModulePresheaf.ofModules (Limits.pullback.snd ϖ (Scheme.TwoAffineOpenCover.specMap B (B ⧸ 𝔪)))
            ((Scheme.Modules.pullback (Limits.pullback.fst ϖ (Scheme.TwoAffineOpenCover.specMap B (B ⧸ 𝔪)))).obj N)).HSucc
            (𝔚.baseChange ϖ (B ⧸ 𝔪)) i)) :
    (OModulePresheaf.ofModules ϖ N).H0 𝔚 = ⊥ ∧ ∀ i, Subsingleton ((OModulePresheaf.ofModules ϖ N).HSucc 𝔚 i) := by
  haveI : Flat ϖ := flat_of_forall_flat_sections ϖ 𝔚 hflat
  have htriv := hN.exists_trivialization
  have hflatC : ∀ i, Module.Flat B ((OModulePresheaf.ofModules ϖ N).cochain 𝔚 i) := fun i =>
    AlgebraicGeometry.OModulePresheaf.flat_cochain_ofModules_of_locallyTrivial ϖ N htriv 𝔚 i
  have hdd : ∀ i, (OModulePresheaf.ofModules ϖ N).d 𝔚 (i + 1) ∘ₗ (OModulePresheaf.ofModules ϖ N).d 𝔚 i = 0 := fun i =>
    AlgebraicGeometry.OModulePresheaf.d_comp_d (OModulePresheaf.ofModules ϖ N) 𝔚 i
  have hbdd : ∀ i, Fintype.card 𝔚.ι ≤ i → Subsingleton ((OModulePresheaf.ofModules ϖ N).cochain 𝔚 i) :=
    fun i hi => subsingleton_cochain ϖ (OModulePresheaf.ofModules ϖ N) 𝔚 i hi

  have hfibT : ∀ (𝔪 : Ideal B) (_ : 𝔪.IsMaximal),
      LinearMap.ker (((OModulePresheaf.ofModules ϖ N).d 𝔚 0).lTensor (B ⧸ 𝔪)) = ⊥ ∧
        ∀ i, LinearMap.ker (((OModulePresheaf.ofModules ϖ N).d 𝔚 (i + 1)).lTensor (B ⧸ 𝔪))
          ≤ LinearMap.range (((OModulePresheaf.ofModules ϖ N).d 𝔚 i).lTensor (B ⧸ 𝔪)) := by
    intro 𝔪 h𝔪
    obtain ⟨hH0, hHS⟩ := exists_place_above₆ 𝔪 h𝔪
    obtain ⟨E, hEd, -⟩ :=
      AlgebraicGeometry.OModulePresheaf.exists_cochain_baseChange_equiv_of_locallyTrivial ϖ 𝔚 N htriv (B ⧸ 𝔪)
    have hE : ∀ (i : ℕ) (x : (B ⧸ 𝔪) ⊗[B] (OModulePresheaf.ofModules ϖ N).cochain 𝔚 i),
        E (i + 1) ((((OModulePresheaf.ofModules ϖ N).d 𝔚 i).lTensor (B ⧸ 𝔪)) x)
          = (OModulePresheaf.ofModules
              (Limits.pullback.snd ϖ (Scheme.TwoAffineOpenCover.specMap B (B ⧸ 𝔪)))
              ((Scheme.Modules.pullback
                (Limits.pullback.fst ϖ (Scheme.TwoAffineOpenCover.specMap B (B ⧸ 𝔪)))).obj N)).d
              (𝔚.baseChange ϖ (B ⧸ 𝔪)) i (E i x) := by
      intro i x
      have h := LinearMap.congr_fun (hEd i) x
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe] at h
      have hbc : ((OModulePresheaf.ofModules ϖ N).d 𝔚 i).baseChange (B ⧸ 𝔪) x
          = (((OModulePresheaf.ofModules ϖ N).d 𝔚 i).lTensor (B ⧸ 𝔪)) x :=
        congrFun (LinearMap.baseChange_eq_ltensor (A := B ⧸ 𝔪) ((OModulePresheaf.ofModules ϖ N).d 𝔚 i)) x
      rw [hbc] at h
      exact h
    refine ⟨?_, fun i => ?_⟩
    · rw [LinearMap.ker_eq_bot']
      intro x hx
      have h1 : E 1 ((((OModulePresheaf.ofModules ϖ N).d 𝔚 0).lTensor (B ⧸ 𝔪)) x) = 0 := by
        rw [hx, map_zero]
      rw [hE 0 x, ← LinearMap.mem_ker] at h1
      have h3 : E 0 x = 0 := (Submodule.mem_bot _).1 (hH0.le h1)
      exact (E 0).injective (h3.trans (E 0).map_zero.symm)
    · intro y hy
      have h1 : E (i + 1) y ∈ LinearMap.ker ((OModulePresheaf.ofModules
              (Limits.pullback.snd ϖ (Scheme.TwoAffineOpenCover.specMap B (B ⧸ 𝔪)))
              ((Scheme.Modules.pullback
                (Limits.pullback.fst ϖ (Scheme.TwoAffineOpenCover.specMap B (B ⧸ 𝔪)))).obj N)).d
              (𝔚.baseChange ϖ (B ⧸ 𝔪)) (i + 1)) := by
        rw [LinearMap.mem_ker, ← hE (i + 1) y]
        rw [LinearMap.mem_ker] at hy
        rw [hy, map_zero]
      have h2 := Submodule.Quotient.subsingleton_iff.1 (hHS i)
      have h3 := (Submodule.eq_top_iff'.1 h2) ⟨E (i + 1) y, h1⟩
      obtain ⟨z, hz⟩ := h3
      obtain ⟨w, rfl⟩ := (E i).surjective z
      refine ⟨w, (E (i + 1)).injective ?_⟩
      rw [hE i w, hz]
      rfl
  exact AcyclicOfFibrewise.acyclic (fun i => (OModulePresheaf.ofModules ϖ N).cochain 𝔚 i) (fun i => (OModulePresheaf.ofModules ϖ N).d 𝔚 i) hdd hflatC
    (Fintype.card 𝔚.ι) hbdd hfin.1 hfin.2 (fun 𝔪 h𝔪 => (hfibT 𝔪 h𝔪).1) (fun 𝔪 h𝔪 => (hfibT 𝔪 h𝔪).2)
end S_AlgebraicGeometry_OModulePresheaf_H0_eq_bot_and_subsingleton_HSucc_of_forall_isMaximal_baseChange_quotient
end FermatProofs
end
section
attribute [-simp] AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry TensorProduct

theorem AlgebraicGeometry.OModulePresheaf.H0_eq_bot_and_subsingleton_HSucc_of_forall_isMaximal_baseChange_quotient
    {B : Type u} [CommRing B] {P : Scheme.{u}} (ϖ : P ⟶ Spec (CommRingCat.of B)) [IsSeparated ϖ]
    (𝔚 : P.OrderedAffineCover)
    (hflat : ∀ (i : ℕ) (s : 𝔚.Idx i),
      letI := Scheme.TwoAffineOpenCover.algebraOfHom ϖ (𝔚.inter s); Module.Flat B Γ(P, 𝔚.inter s))
    (N : P.Modules) (hN : Scheme.Modules.IsInvertible N)
    (hfin : (OModulePresheaf.ofModules ϖ N).CechFinite 𝔚)
    (exists_place_above₆ : ∀ (𝔪 : Ideal B) (_ : 𝔪.IsMaximal),
      (OModulePresheaf.ofModules (Limits.pullback.snd ϖ (Scheme.TwoAffineOpenCover.specMap B (B ⧸ 𝔪)))
          ((Scheme.Modules.pullback (Limits.pullback.fst ϖ (Scheme.TwoAffineOpenCover.specMap B (B ⧸ 𝔪)))).obj N)).H0
          (𝔚.baseChange ϖ (B ⧸ 𝔪)) = ⊥ ∧
        ∀ i, Subsingleton
          ((OModulePresheaf.ofModules (Limits.pullback.snd ϖ (Scheme.TwoAffineOpenCover.specMap B (B ⧸ 𝔪)))
            ((Scheme.Modules.pullback (Limits.pullback.fst ϖ (Scheme.TwoAffineOpenCover.specMap B (B ⧸ 𝔪)))).obj N)).HSucc
            (𝔚.baseChange ϖ (B ⧸ 𝔪)) i)) :
    (OModulePresheaf.ofModules ϖ N).H0 𝔚 = ⊥ ∧ ∀ i, Subsingleton ((OModulePresheaf.ofModules ϖ N).HSucc 𝔚 i) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_H0_eq_bot_and_subsingleton_HSucc_of_forall_isMaximal_baseChange_quotient.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_subsingleton_colH_biCech_of_forall_idx_restrict
attribute [-instance] AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx
attribute [-simp] AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry
namespace BiCechColumnVanishing

p2m_open "AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.OModulePresheaf~Hom"

variable {R : Type u} [CommRing R] {Z : Scheme.{u}} (π : Z ⟶ Spec (.of R)) (N : Z.Modules)
variable (W : Z.Opens) (𝔘 : Z.OrderedOpenFamily) (O : (p : ℕ) → 𝔘.Idx p → Z.Opens)
variable (hOface : ∀ (p : ℕ) (s : 𝔘.Idx (p + 1)) (j : Fin (p + 2)), O (p + 1) s ≤ O p (𝔘.face s j))

noncomputable def δ (p : ℕ) (c : ∀ s : 𝔘.Idx p, (ofModules π N).obj (O p s)) :
    ∀ s : 𝔘.Idx (p + 1), (ofModules π N).obj (O (p + 1) s) :=
  fun s => ∑ j : Fin (p + 2), ((-1 : ℤ) ^ (j : ℕ)) • (ofModules π N).res (hOface p s j) (c (𝔘.face s j))

theorem δ_apply (p : ℕ) (c : ∀ s : 𝔘.Idx p, (ofModules π N).obj (O p s)) (s : 𝔘.Idx (p + 1)) :
    δ π N 𝔘 O hOface p c s
      = ∑ j : Fin (p + 2), ((-1 : ℤ) ^ (j : ℕ)) • (ofModules π N).res (hOface p s j) (c (𝔘.face s j)) :=
  rfl

section transport

theorem map_map_eq {A B B' C : Z.Opens} (f : A ⟶ B) (g : B ⟶ C) (f' : A ⟶ B') (g' : B' ⟶ C)
    (x : Γ(N, C)) :
    N.presheaf.map f.op (N.presheaf.map g.op x) = N.presheaf.map f'.op (N.presheaf.map g'.op x) := by
  rw [← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply, ← Functor.map_comp, ← Functor.map_comp,
    ← op_comp, ← op_comp, Subsingleton.elim (f ≫ g) (f' ≫ g')]

theorem scalar_eq (V : (W : Scheme.{u}).Opens) (r : R) :
    (W.ι.appIso V).inv.hom ((Scheme.TwoAffineOpenCover.algebraOfHom (W.ι ≫ π) V).algebraMap r) =
      (Scheme.TwoAffineOpenCover.algebraOfHom π (W.ι ''ᵁ V)).algebraMap r := by
  rw [Scheme.TwoAffineOpenCover.algebraMap_algebraOfHom,
    Scheme.TwoAffineOpenCover.algebraMap_algebraOfHom, Scheme.Hom.comp_appLE]
  have h1 : W.ι.appLE (π ⁻¹ᵁ ⊤) V
      (show V ≤ W.ι ⁻¹ᵁ (π ⁻¹ᵁ ⊤) from le_top) =
      Z.presheaf.map (homOfLE (le_top : W.ι ''ᵁ V ≤ ⊤)).op ≫ (W.ι.appIso V).hom := by
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]
    rfl
  rw [h1]
  exact Iso.hom_inv_id_apply (W.ι.appIso V) _

theorem smul_eq (V : (W : Scheme.{u}).Opens) (r : R) (y : Γ(N, W.ι ''ᵁ V)) :
    (letI : Module R Γ(N, W.ι ''ᵁ V) :=
        (OModulePresheaf.ofModules (W.ι ≫ π) (N.restrict W.ι)).module V; r • y) =
    (letI : Module R Γ(N, W.ι ''ᵁ V) := (OModulePresheaf.ofModules π N).module (W.ι ''ᵁ V); r • y) := by
  show ((W.ι.appIso V).inv.hom ((Scheme.TwoAffineOpenCover.algebraOfHom (W.ι ≫ π) V).algebraMap r)) • y =
    ((Scheme.TwoAffineOpenCover.algebraOfHom π (W.ι ''ᵁ V)).algebraMap r) • y
  rw [scalar_eq]

def eEntry (V₂ : (W : Scheme.{u}).Opens) (V₁ : Z.Opens) (h : W.ι ''ᵁ V₂ = V₁) :
    (OModulePresheaf.ofModules π N).obj V₁ ≃ₗ[R]
      (OModulePresheaf.ofModules (W.ι ≫ π) (N.restrict W.ι)).obj V₂ := by
  subst h
  exact
    { toFun := fun x => x
      invFun := fun y => y
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => (smul_eq π N W V₂ r x).symm
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem eEntry_apply (V₂ : (W : Scheme.{u}).Opens) (V₁ : Z.Opens) (h : W.ι ''ᵁ V₂ = V₁)
    (x : Γ(N, V₁)) :
    (show Γ(N, W.ι ''ᵁ V₂) from eEntry π N W V₂ V₁ h x) = N.presheaf.map (eqToHom h).op x := by
  subst h
  rw [eqToHom_refl, op_id, N.presheaf.map_id]
  rfl

theorem eEntry_apply_res (V₂ : (W : Scheme.{u}).Opens) (V₁ : Z.Opens) (h : W.ι ''ᵁ V₂ = V₁)
    (x : Γ(N, V₁)) :
    (show Γ(N, W.ι ''ᵁ V₂) from eEntry π N W V₂ V₁ h x) = (OModulePresheaf.ofModules π N).res h.le x := by
  refine (eEntry_apply π N W V₂ V₁ h x).trans ?_
  change N.presheaf.map _ x = N.presheaf.map _ x
  exact congrArg (fun φ => N.presheaf.map (Quiver.Hom.op φ) x) (Subsingleton.elim _ _)

end transport

def coverW (hUaff : ∀ i, IsAffineOpen (𝔘.U i ⊓ W)) (hcovW : W ≤ ⨆ i, 𝔘.U i) :
    (W : Scheme.{u}).OrderedAffineCover where
  ι := 𝔘.ι
  U i := W.ι ⁻¹ᵁ (𝔘.U i ⊓ W)
  isAffineOpen i := (hUaff i).preimage_of_isOpenImmersion W.ι
    (by rw [Scheme.Opens.opensRange_ι]; exact inf_le_right)
  iSup_eq_top := by
    apply eq_top_iff.mpr
    intro x _
    have hxW : W.ι.base x ∈ W := x.2
    have hx : W.ι.base x ∈ (⨆ i, 𝔘.U i) := hcovW hxW
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, ⟨hi, hxW⟩⟩

theorem image_inter_coverW (hUaff : ∀ i, IsAffineOpen (𝔘.U i ⊓ W)) (hcovW : W ≤ ⨆ i, 𝔘.U i)
    (hO₁ : ∀ (p : ℕ) (s : 𝔘.Idx p), O p s ≤ 𝔘.inter s ⊓ W)
    (hO₂ : ∀ (p : ℕ) (s : 𝔘.Idx p), 𝔘.inter s ⊓ W ≤ O p s) (p : ℕ) (s : 𝔘.Idx p) :
    W.ι ''ᵁ (coverW W 𝔘 hUaff hcovW).inter (show (coverW W 𝔘 hUaff hcovW).Idx p from s) = O p s := by
  apply le_antisymm
  · refine le_trans ?_ (hO₂ p s)
    refine le_inf (le_iInf fun j => ?_)
      ((Scheme.Hom.image_le_opensRange _ _).trans (Scheme.Opens.opensRange_ι W).le)
    refine (Scheme.Hom.image_mono _ (iInf_le _ j)).trans ?_
    show W.ι ''ᵁ (W.ι ⁻¹ᵁ (𝔘.U (s.1 j) ⊓ W)) ≤ 𝔘.U (s.1 j)
    exact (Scheme.Hom.image_preimage_le _ _).trans inf_le_left
  · have hle : O p s ≤ W := (hO₁ p s).trans inf_le_right
    have h1 : W.ι ⁻¹ᵁ (O p s) ≤ (coverW W 𝔘 hUaff hcovW).inter (show (coverW W 𝔘 hUaff hcovW).Idx p from s) :=
      le_iInf fun j => Scheme.Hom.preimage_mono _ ((hO₁ p s).trans (inf_le_inf_right W (𝔘.inter_le s j)))
    calc O p s = W.ι ''ᵁ (W.ι ⁻¹ᵁ (O p s)) := by
          rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right.mpr hle]
      _ ≤ _ := Scheme.Hom.image_mono _ h1

def eSlot (hUaff : ∀ i, IsAffineOpen (𝔘.U i ⊓ W)) (hcovW : W ≤ ⨆ i, 𝔘.U i)
    (hO₁ : ∀ (p : ℕ) (s : 𝔘.Idx p), O p s ≤ 𝔘.inter s ⊓ W)
    (hO₂ : ∀ (p : ℕ) (s : 𝔘.Idx p), 𝔘.inter s ⊓ W ≤ O p s) (p : ℕ) (s : 𝔘.Idx p) :
    (OModulePresheaf.ofModules π N).obj (O p s) ≃ₗ[R]
      (OModulePresheaf.ofModules (W.ι ≫ π) (N.restrict W.ι)).obj
        ((coverW W 𝔘 hUaff hcovW).inter (show (coverW W 𝔘 hUaff hcovW).Idx p from s)) :=
  eEntry π N W _ _ (image_inter_coverW W 𝔘 O hUaff hcovW hO₁ hO₂ p s)

theorem eSlot_δ (hUaff : ∀ i, IsAffineOpen (𝔘.U i ⊓ W)) (hcovW : W ≤ ⨆ i, 𝔘.U i)
    (hO₁ : ∀ (p : ℕ) (s : 𝔘.Idx p), O p s ≤ 𝔘.inter s ⊓ W)
    (hO₂ : ∀ (p : ℕ) (s : 𝔘.Idx p), 𝔘.inter s ⊓ W ≤ O p s)
    (p : ℕ) (c : ∀ s : 𝔘.Idx p, (OModulePresheaf.ofModules π N).obj (O p s)) (s' : 𝔘.Idx (p + 1)) :
    eSlot π N W 𝔘 O hUaff hcovW hO₁ hO₂ (p + 1) s' (δ π N 𝔘 O hOface p c s') =
      (OModulePresheaf.ofModules (W.ι ≫ π) (N.restrict W.ι)).d (coverW W 𝔘 hUaff hcovW) p
        (fun s => eSlot π N W 𝔘 O hUaff hcovW hO₁ hO₂ p s (c s)) s' := by
  change (show Γ(N, W.ι ''ᵁ _) from eEntry π N W _ _ _ (δ π N 𝔘 O hOface p c s')) = _
  rw [eEntry_apply_res, δ_apply, OModulePresheaf.d_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul]
  congr 1
  change N.presheaf.map _ (N.presheaf.map _ _) =
    N.presheaf.map _ (show Γ(N, W.ι ''ᵁ _) from eEntry π N W _ _ _ (c (𝔘.face s' j)))
  rw [eEntry_apply_res]
  exact map_map_eq N _ _ _ _ _

section main

p2m_open "AlgebraicGeometry.OModulePresheaf~Hom"

theorem dV_eq_delta_inter_inf {R : Type u} [CommRing R] {Z : Scheme.{u}} (π : Z ⟶ Spec (.of R)) (N : Z.Modules)
    (𝔄 𝔅 : Z.OrderedOpenFamily) (p q : ℕ) (c : BiCech.C (ofModules π N) 𝔄 𝔅 p q)
    (s : 𝔄.Idx p) (t : 𝔅.Idx (q + 1)) :
    BiCech.dV (ofModules π N) 𝔄 𝔅 p q c (s, t) =
      δ π N 𝔅 (fun q t => 𝔄.inter s ⊓ 𝔅.inter t) (fun q t j => BiCech.inter_inf_le_right 𝔄 𝔅 s t j) q (fun t => c (s, t)) t := by
  rw [BiCech.verticalDifferential_apply, δ_apply]

theorem main
    {R : Type u} [CommRing R] {Z : Scheme.{u}} (π : Z ⟶ Spec (CommRingCat.of R)) [IsSeparated π]
    (N : Z.Modules) (hN : (OModulePresheaf.ofModules π N).IsQuasicoherent)
    (𝔄 𝔅 : Z.OrderedOpenFamily) (isAffineOpen_coverInter : ∀ i j, IsAffineOpen (𝔄.U i ⊓ 𝔅.U j)) (hcov : ⨆ j, 𝔅.U j = ⊤)
    (hA : ∀ (p : ℕ) (s : 𝔄.Idx p), ∃ 𝔚 : ((𝔄.inter s : Z.Opens) : Scheme.{u}).OrderedAffineCover,
      (OModulePresheaf.ofModules ((𝔄.inter s).ι ≫ π) (N.restrict (𝔄.inter s).ι)).H0 𝔚 = ⊥ ∧
        ∀ j : ℕ, Subsingleton ((OModulePresheaf.ofModules ((𝔄.inter s).ι ≫ π) (N.restrict (𝔄.inter s).ι)).HSucc 𝔚 j))
    (p q : ℕ) :
    Subsingleton (DoubleComplex.colH ((OModulePresheaf.ofModules π N).biCech 𝔄 𝔅) p q) := by
  classical

  have hsep : ∀ (A B : Z.Opens), IsAffineOpen A → IsAffineOpen B → IsAffineOpen (A ⊓ B) :=
    fun A B hA' hB => isAffineHom_diagonal_iff.mp
      (inferInstance : IsAffineHom (CategoryTheory.Limits.pullback.diagonal π))
      ⊤ (isAffineOpen_top _) A (by simp) B (by simp) hA' hB

  have hUaff : ∀ (s : 𝔄.Idx p) (j : 𝔅.ι), IsAffineOpen (𝔅.U j ⊓ 𝔄.inter s) := by
    intro s j
    have h : (⨅ i : Fin (p + 1), 𝔄.U (s.1 i) ⊓ 𝔅.U j) ∈ setOf IsAffineOpen :=
      InfClosed.iInf_mem_of_nonempty (s := setOf IsAffineOpen)
        (fun _ h _ h' => hsep _ _ h h') (f := fun i : Fin (p + 1) => 𝔄.U (s.1 i) ⊓ 𝔅.U j)
        (fun i => isAffineOpen_coverInter _ _)
    have e : (⨅ i : Fin (p + 1), 𝔄.U (s.1 i) ⊓ 𝔅.U j) = 𝔅.U j ⊓ 𝔄.inter s :=
      le_antisymm
        (le_inf ((iInf_le _ 0).trans inf_le_right)
          (le_iInf fun i => (iInf_le _ i).trans inf_le_left))
        (le_iInf fun i => le_inf (inf_le_right.trans (𝔄.inter_le s i)) inf_le_left)
    rw [← e]
    exact h
  have hcovW : ∀ s : 𝔄.Idx p, 𝔄.inter s ≤ ⨆ j, 𝔅.U j := fun s => by rw [hcov]; exact le_top

  have hO₁ : ∀ (s : 𝔄.Idx p) (q : ℕ) (t : 𝔅.Idx q), 𝔄.inter s ⊓ 𝔅.inter t ≤ 𝔅.inter t ⊓ 𝔄.inter s :=
    fun s q t => le_inf inf_le_right inf_le_left
  have hO₂ : ∀ (s : 𝔄.Idx p) (q : ℕ) (t : 𝔅.Idx q), 𝔅.inter t ⊓ 𝔄.inter s ≤ 𝔄.inter s ⊓ 𝔅.inter t :=
    fun s q t => le_inf inf_le_right inf_le_left

  have hvan : ∀ s : 𝔄.Idx p,
      Subsingleton ↥((ofModules ((𝔄.inter s).ι ≫ π) (N.restrict (𝔄.inter s).ι)).H0 (coverW (𝔄.inter s) 𝔅 (hUaff s) (hcovW s))) ∧ ∀ i : ℕ, Subsingleton ((ofModules ((𝔄.inter s).ι ≫ π) (N.restrict (𝔄.inter s).ι)).HSucc (coverW (𝔄.inter s) 𝔅 (hUaff s) (hcovW s)) i) := by
    intro s
    obtain ⟨𝔚, h0, hS⟩ := hA p s
    have hq := AlgebraicGeometry.OModulePresheaf.isQuasicoherent_ofModules_restrict π N hN (𝔄.inter s)
    obtain ⟨⟨c0⟩, cS⟩ :=
      AlgebraicGeometry.OModulePresheaf.nonempty_cechEquiv_ofModules_of_isQuasicoherent_of_isSeparated
        ((𝔄.inter s).ι ≫ π) (N.restrict (𝔄.inter s).ι) hq 𝔚 (coverW (𝔄.inter s) 𝔅 (hUaff s) (hcovW s))
    refine ⟨?_, fun i => ?_⟩
    · haveI : Subsingleton ↥((ofModules ((𝔄.inter s).ι ≫ π) (N.restrict (𝔄.inter s).ι)).H0 𝔚) := by
        rw [h0]; infer_instance
      exact c0.symm.toEquiv.subsingleton
    · haveI := hS i
      obtain ⟨c1⟩ := cS i
      exact c1.symm.toEquiv.subsingleton

  rw [Submodule.Quotient.subsingleton_iff]
  refine Submodule.eq_top_iff'.mpr fun x => ?_
  have hx : BiCech.dV (ofModules π N) 𝔄 𝔅 p q x.1 = 0 := LinearMap.mem_ker.mp x.2

  have hδ : ∀ (s : 𝔄.Idx p) (t' : 𝔅.Idx (q + 1)),
      δ π N 𝔅 (fun q t => 𝔄.inter s ⊓ 𝔅.inter t) (fun q t j => BiCech.inter_inf_le_right 𝔄 𝔅 s t j) q (fun t => x.1 (s, t)) t' = 0 := fun s t' => by
    rw [← dV_eq_delta_inter_inf π N 𝔄 𝔅 p q x.1 s t', hx]
    rfl
  have hcyc : ∀ s : 𝔄.Idx p,
      (ofModules ((𝔄.inter s).ι ≫ π) (N.restrict (𝔄.inter s).ι)).d (coverW (𝔄.inter s) 𝔅 (hUaff s) (hcovW s)) q (fun t => eSlot π N (𝔄.inter s) 𝔅 (fun q t => 𝔄.inter s ⊓ 𝔅.inter t) (hUaff s) (hcovW s) (hO₁ s) (hO₂ s) q t (x.1 (s, t))) = 0 := fun s => by
    funext t'
    have key := eSlot_δ π N (𝔄.inter s) 𝔅 (fun q t => 𝔄.inter s ⊓ 𝔅.inter t) (fun q t j => BiCech.inter_inf_le_right 𝔄 𝔅 s t j) (hUaff s) (hcovW s) (hO₁ s) (hO₂ s) q (fun t => x.1 (s, t)) t'
    rw [hδ s t', map_zero] at key
    rw [Pi.zero_apply]
    exact key.symm
  cases q with
  | zero =>

    simp only [DoubleComplex.colB, Submodule.mem_bot]
    refine Subtype.ext (funext fun st => ?_)
    obtain ⟨s, t⟩ := st
    show x.1 (s, t) = 0
    haveI := (hvan s).1
    have h0 : (⟨fun t => eSlot π N (𝔄.inter s) 𝔅 (fun q t => 𝔄.inter s ⊓ 𝔅.inter t) (hUaff s) (hcovW s) (hO₁ s) (hO₂ s) 0 t (x.1 (s, t)), LinearMap.mem_ker.mpr (hcyc s)⟩ :
        ↥((ofModules ((𝔄.inter s).ι ≫ π) (N.restrict (𝔄.inter s).ι)).H0 (coverW (𝔄.inter s) 𝔅 (hUaff s) (hcovW s)))) = 0 := Subsingleton.elim _ _
    have h1 : eSlot π N (𝔄.inter s) 𝔅 (fun q t => 𝔄.inter s ⊓ 𝔅.inter t) (hUaff s) (hcovW s) (hO₁ s) (hO₂ s) 0 t (x.1 (s, t)) = 0 := by
      have := congrArg (fun y => y.1 t) h0
      dsimp only at this
      rw [this]
      rfl
    apply (eSlot π N (𝔄.inter s) 𝔅 (fun q t => 𝔄.inter s ⊓ 𝔅.inter t) (hUaff s) (hcovW s) (hO₁ s) (hO₂ s) 0 t).injective
    rw [map_zero]
    exact h1
  | succ q' =>

    simp only [DoubleComplex.colB, Submodule.mem_comap, LinearMap.mem_range, Submodule.subtype_apply]
    have hb : ∀ s : 𝔄.Idx p, ∃ b' : (ofModules ((𝔄.inter s).ι ≫ π) (N.restrict (𝔄.inter s).ι)).cochain (coverW (𝔄.inter s) 𝔅 (hUaff s) (hcovW s)) q',
        (ofModules ((𝔄.inter s).ι ≫ π) (N.restrict (𝔄.inter s).ι)).d (coverW (𝔄.inter s) 𝔅 (hUaff s) (hcovW s)) q' b' = fun t => eSlot π N (𝔄.inter s) 𝔅 (fun q t => 𝔄.inter s ⊓ 𝔅.inter t) (hUaff s) (hcovW s) (hO₁ s) (hO₂ s) (q' + 1) t (x.1 (s, t)) := by
      intro s
      haveI := (hvan s).2 q'
      have htop := (Submodule.Quotient.subsingleton_iff).mp
        (inferInstance : Subsingleton ((ofModules ((𝔄.inter s).ι ≫ π) (N.restrict (𝔄.inter s).ι)).HSucc (coverW (𝔄.inter s) 𝔅 (hUaff s) (hcovW s)) q'))
      have hmem := Submodule.eq_top_iff'.mp htop ⟨_, LinearMap.mem_ker.mpr (hcyc s)⟩
      simp only [Submodule.mem_comap, LinearMap.mem_range, Submodule.subtype_apply] at hmem
      exact hmem
    choose b hb using hb
    refine ⟨fun st => (eSlot π N (𝔄.inter st.1) 𝔅 (fun q t => 𝔄.inter st.1 ⊓ 𝔅.inter t)
      (hUaff st.1) (hcovW st.1) (hO₁ st.1) (hO₂ st.1) q' st.2).symm (b st.1 st.2), ?_⟩
    show BiCech.dV (ofModules π N) 𝔄 𝔅 p q' _ = x.1
    funext st
    obtain ⟨s, t⟩ := st
    apply (eSlot π N (𝔄.inter s) 𝔅 (fun q t => 𝔄.inter s ⊓ 𝔅.inter t) (hUaff s) (hcovW s) (hO₁ s) (hO₂ s) (q' + 1) t).injective
    rw [dV_eq_delta_inter_inf, eSlot_δ]
    simp only [LinearEquiv.apply_symm_apply]
    exact congrFun (hb s) t

end main

end BiCechColumnVanishing

theorem solution
    {R : Type u} [CommRing R] {Z : Scheme.{u}} (π : Z ⟶ Spec (CommRingCat.of R)) [IsSeparated π]
    (N : Z.Modules) (hN : (OModulePresheaf.ofModules π N).IsQuasicoherent)
    (𝔄 𝔅 : Z.OrderedOpenFamily) (isAffineOpen_coverInter : ∀ i j, IsAffineOpen (𝔄.U i ⊓ 𝔅.U j)) (hcov : ⨆ j, 𝔅.U j = ⊤)
    (hA : ∀ (p : ℕ) (s : 𝔄.Idx p), ∃ 𝔚 : ((𝔄.inter s : Z.Opens) : Scheme.{u}).OrderedAffineCover,
      (OModulePresheaf.ofModules ((𝔄.inter s).ι ≫ π) (N.restrict (𝔄.inter s).ι)).H0 𝔚 = ⊥ ∧
        ∀ j : ℕ, Subsingleton ((OModulePresheaf.ofModules ((𝔄.inter s).ι ≫ π) (N.restrict (𝔄.inter s).ι)).HSucc 𝔚 j))
    (p q : ℕ) :
    Subsingleton (DoubleComplex.colH ((OModulePresheaf.ofModules π N).biCech 𝔄 𝔅) p q) :=
  BiCechColumnVanishing.main π N hN 𝔄 𝔅 isAffineOpen_coverInter hcov hA p q
end S_AlgebraicGeometry_OModulePresheaf_subsingleton_colH_biCech_of_forall_idx_restrict
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx
attribute [-simp] AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.OModulePresheaf.subsingleton_colH_biCech_of_forall_idx_restrict
    {R : Type u} [CommRing R] {Z : Scheme.{u}} (π : Z ⟶ Spec (CommRingCat.of R)) [IsSeparated π]
    (N : Z.Modules) (hN : (OModulePresheaf.ofModules π N).IsQuasicoherent)
    (𝔄 𝔅 : Z.OrderedOpenFamily) (isAffineOpen_coverInter : ∀ i j, IsAffineOpen (𝔄.U i ⊓ 𝔅.U j)) (hcov : ⨆ j, 𝔅.U j = ⊤)
    (hA : ∀ (p : ℕ) (s : 𝔄.Idx p), ∃ 𝔚 : ((𝔄.inter s : Z.Opens) : Scheme.{u}).OrderedAffineCover,
      (OModulePresheaf.ofModules ((𝔄.inter s).ι ≫ π) (N.restrict (𝔄.inter s).ι)).H0 𝔚 = ⊥ ∧
        ∀ j : ℕ, Subsingleton ((OModulePresheaf.ofModules ((𝔄.inter s).ι ≫ π) (N.restrict (𝔄.inter s).ι)).HSucc 𝔚 j))
    (p q : ℕ) :
    Subsingleton (DoubleComplex.colH ((OModulePresheaf.ofModules π N).biCech 𝔄 𝔅) p q) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_subsingleton_colH_biCech_of_forall_idx_restrict.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_H0_eq_bot_and_subsingleton_HSucc_of_forall_idx_preimage_of_isAffineOpen_inf
attribute [-instance] AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx
attribute [-simp] AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

namespace AcyclicOfPreimages

theorem preimage_iInf_fin {X Y : Scheme.{u}} (q : X ⟶ Y) {n : ℕ} (V : Fin (n + 1) → Y.Opens) :
    q ⁻¹ᵁ (⨅ j, V j) = ⨅ j, q ⁻¹ᵁ V j := by
  rw [← Finset.inf_univ_eq_iInf, ← Finset.inf_univ_eq_iInf]
  exact Finset.comp_inf_eq_inf_comp _ (fun _ _ => rfl) rfl

theorem isAffineOpen_preimage_inf {X Y : Scheme.{u}} (q : X ⟶ Y) (V V' : Y.Opens)
    (hV' : IsAffineOpen V') (hVV : IsAffineOpen (V' ⊓ V)) (B : X.Opens) (hB : IsAffineOpen B)
    (hle : B ≤ q ⁻¹ᵁ V') : IsAffineOpen (q ⁻¹ᵁ V ⊓ B) := by
  haveI : IsAffine (B : Scheme.{u}) := hB
  haveI : IsAffine (V' : Scheme.{u}) := hV'
  have h1 : IsAffineOpen (V'.ι ⁻¹ᵁ (V' ⊓ V)) :=
    hVV.preimage_of_isOpenImmersion V'.ι (by rw [Scheme.Opens.opensRange_ι]; exact inf_le_left)
  have h2 : IsAffineOpen ((q.resLE V' B hle) ⁻¹ᵁ (V'.ι ⁻¹ᵁ (V' ⊓ V))) := h1.preimage _
  have h3 := h2.image_of_isOpenImmersion B.ι
  have e : B.ι ''ᵁ ((q.resLE V' B hle) ⁻¹ᵁ (V'.ι ⁻¹ᵁ (V' ⊓ V))) = q ⁻¹ᵁ V ⊓ B := by
    rw [Scheme.Hom.resLE_preimage, Scheme.Hom.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι, Scheme.Hom.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι, inf_eq_right.mpr (inf_le_left : V' ⊓ V ≤ V'),
      Scheme.Hom.preimage_inf, ← inf_assoc, inf_eq_left.mpr hle, inf_comm]
  rw [e] at h3
  exact h3

p2m_open "AlgebraicGeometry.OModulePresheaf~Hom" in
theorem main
    {R : Type u} [CommRing R] {P Y : Scheme.{u}} (π : P ⟶ Spec (CommRingCat.of R)) [IsSeparated π]
    (q : P ⟶ Y) (𝔙 : Y.OrderedAffineCover) (hVV : ∀ i j, IsAffineOpen (𝔙.U i ⊓ 𝔙.U j))
    (N : P.Modules) (hN : (OModulePresheaf.ofModules π N).IsQuasicoherent)
    (hV : ∀ (i : ℕ) (s : 𝔙.Idx i), ∃ 𝔚 : ((q ⁻¹ᵁ 𝔙.inter s : P.Opens) : Scheme.{u}).OrderedAffineCover,
      (OModulePresheaf.ofModules ((q ⁻¹ᵁ 𝔙.inter s).ι ≫ π) (N.restrict (q ⁻¹ᵁ 𝔙.inter s).ι)).H0 𝔚 = ⊥ ∧
        ∀ j : ℕ, Subsingleton ((OModulePresheaf.ofModules ((q ⁻¹ᵁ 𝔙.inter s).ι ≫ π) (N.restrict (q ⁻¹ᵁ 𝔙.inter s).ι)).HSucc 𝔚 j))
    (𝔚 : P.OrderedAffineCover) :
    (OModulePresheaf.ofModules π N).H0 𝔚 = ⊥ ∧ ∀ j : ℕ, Subsingleton ((OModulePresheaf.ofModules π N).HSucc 𝔚 j) := by
  classical

  let s₀ : 𝔙.ι → 𝔙.Idx 0 := fun i => ⟨fun _ => i, fun a b hab => absurd hab (by omega)⟩
  have hO : ∀ i, q ⁻¹ᵁ 𝔙.inter (s₀ i) = q ⁻¹ᵁ 𝔙.U i := fun i => by
    show q ⁻¹ᵁ (⨅ _ : Fin 1, 𝔙.U i) = _
    rw [iInf_const]
  choose W hW using fun i => hV 0 (s₀ i)

  let 𝔄 : P.OrderedOpenFamily := { ι := 𝔙.ι, U := fun i => q ⁻¹ᵁ 𝔙.U i }
  let 𝔅 : P.OrderedOpenFamily :=
    { ι := Σₗ i, (W i).ι
      instFintype := Lex.fintype _
      U := fun b => (q ⁻¹ᵁ 𝔙.inter (s₀ (ofLex b).1)).ι ''ᵁ (W (ofLex b).1).U (ofLex b).2 }
  have hBle : ∀ b : 𝔅.ι, 𝔅.U b ≤ q ⁻¹ᵁ 𝔙.U (ofLex b).1 := fun b =>
    (Scheme.Opens.ι_image_le _ _).trans (hO _).le
  have hBaff : ∀ b : 𝔅.ι, IsAffineOpen (𝔅.U b) := fun b =>
    ((W (ofLex b).1).isAffineOpen (ofLex b).2).image_of_isOpenImmersion
      (q ⁻¹ᵁ 𝔙.inter (s₀ (ofLex b).1)).ι
  have isAffineOpen_coverInter : ∀ i b, IsAffineOpen (𝔄.U i ⊓ 𝔅.U b) := fun i b =>
    isAffineOpen_preimage_inf q (𝔙.U i) (𝔙.U (ofLex b).1) (𝔙.isAffineOpen _) (hVV _ _)
      (𝔅.U b) (hBaff b) (hBle b)

  have hcovB : ⨆ b, 𝔅.U b = ⊤ := by
    show ⨆ b : Lex (Σ i, (W i).ι),
      (q ⁻¹ᵁ 𝔙.inter (s₀ (ofLex b).1)).ι ''ᵁ (W (ofLex b).1).U (ofLex b).2 = ⊤
    rw [Equiv.iSup_comp (g := fun x : (Σ i, (W i).ι) =>
      (q ⁻¹ᵁ 𝔙.inter (s₀ x.1)).ι ''ᵁ (W x.1).U x.2) ofLex, iSup_sigma]
    have h1 : ∀ i, (⨆ k, (q ⁻¹ᵁ 𝔙.inter (s₀ i)).ι ''ᵁ (W i).U k) = q ⁻¹ᵁ 𝔙.U i := fun i => by
      rw [← Scheme.Hom.image_iSup, (W i).iSup_eq_top, Scheme.Opens.ι_image_top, hO]
    simp_rw [h1]
    rw [← Scheme.Hom.preimage_iSup, 𝔙.iSup_eq_top]
    rfl
  have hcovAB : ⨆ ib : 𝔄.ι × 𝔅.ι, 𝔄.U ib.1 ⊓ 𝔅.U ib.2 = ⊤ := by
    refine eq_top_iff.mpr ?_
    rw [← hcovB]
    exact iSup_le fun b => le_iSup_of_le ((ofLex b).1, b) (le_inf (hBle b) le_rfl)

  have hcol : ∀ p q', Subsingleton (DoubleComplex.colH ((ofModules π N).biCech 𝔄 𝔅) p q') :=
    subsingleton_colH_biCech_of_forall_idx_restrict π N hN 𝔄 𝔅 isAffineOpen_coverInter hcovB (by
      intro p s
      rw [show 𝔄.inter s = q ⁻¹ᵁ 𝔙.inter ⟨s.1, s.2⟩ from
        (preimage_iInf_fin q fun j => 𝔙.U (s.1 j)).symm]
      exact hV p ⟨s.1, s.2⟩)

  have hTot := DoubleComplex.subsingleton_totalCohomology_of_exact_columns _ hcol

  obtain ⟨⟨e0⟩, eS⟩ :=
    nonempty_HTot_biCech_equiv_prodCover_of_isQuasicoherent π N hN 𝔄 𝔅 isAffineOpen_coverInter hcovAB
  obtain ⟨⟨c0⟩, cS⟩ :=
    nonempty_cechEquiv_ofModules_of_isQuasicoherent_of_isSeparated π N hN (𝔄.prodCover 𝔅 isAffineOpen_coverInter hcovAB) 𝔚
  refine ⟨?_, fun j => ?_⟩
  · haveI := hTot 0
    haveI : Subsingleton ↥((ofModules π N).H0 (𝔄.prodCover 𝔅 isAffineOpen_coverInter hcovAB)) :=
      e0.symm.toEquiv.subsingleton
    haveI : Subsingleton ↥((ofModules π N).H0 𝔚) := c0.symm.toEquiv.subsingleton
    exact Submodule.eq_bot_of_subsingleton
  · haveI := hTot (j + 1)
    obtain ⟨e1⟩ := eS j
    obtain ⟨c1⟩ := cS j
    haveI := e1.symm.toEquiv.subsingleton
    exact c1.symm.toEquiv.subsingleton

end AcyclicOfPreimages

theorem solution
    {R : Type u} [CommRing R] {P Y : Scheme.{u}} (π : P ⟶ Spec (CommRingCat.of R)) [IsSeparated π]
    (q : P ⟶ Y) (𝔙 : Y.OrderedAffineCover) (hVV : ∀ i j, IsAffineOpen (𝔙.U i ⊓ 𝔙.U j))
    (N : P.Modules) (hN : (OModulePresheaf.ofModules π N).IsQuasicoherent)
    (hV : ∀ (i : ℕ) (s : 𝔙.Idx i), ∃ 𝔚 : ((q ⁻¹ᵁ 𝔙.inter s : P.Opens) : Scheme.{u}).OrderedAffineCover,
      (OModulePresheaf.ofModules ((q ⁻¹ᵁ 𝔙.inter s).ι ≫ π) (N.restrict (q ⁻¹ᵁ 𝔙.inter s).ι)).H0 𝔚 = ⊥ ∧
        ∀ j : ℕ, Subsingleton ((OModulePresheaf.ofModules ((q ⁻¹ᵁ 𝔙.inter s).ι ≫ π) (N.restrict (q ⁻¹ᵁ 𝔙.inter s).ι)).HSucc 𝔚 j))
    (𝔚 : P.OrderedAffineCover) :
    (OModulePresheaf.ofModules π N).H0 𝔚 = ⊥ ∧ ∀ j : ℕ, Subsingleton ((OModulePresheaf.ofModules π N).HSucc 𝔚 j) :=
  AcyclicOfPreimages.main π q 𝔙 hVV N hN hV 𝔚
end S_AlgebraicGeometry_OModulePresheaf_H0_eq_bot_and_subsingleton_HSucc_of_forall_idx_preimage_of_isAffineOpen_inf
end FermatProofs
end
section
attribute [-instance] DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.Scheme.OrderedOpenFamily.instFintype AlgebraicGeometry.Scheme.OrderedOpenFamily.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedOpenFamily.instLinearOrder AlgebraicGeometry.Scheme.OrderedOpenFamily.instFintypeIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx
attribute [-simp] DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.Scheme.OrderedOpenFamily.mk.injEq AlgebraicGeometry.Scheme.OrderedOpenFamily.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.OModulePresheaf.H0_eq_bot_and_subsingleton_HSucc_of_forall_idx_preimage_of_isAffineOpen_inf
    {R : Type u} [CommRing R] {P Y : Scheme.{u}} (π : P ⟶ Spec (CommRingCat.of R)) [IsSeparated π]
    (q : P ⟶ Y) (𝔙 : Y.OrderedAffineCover) (hVV : ∀ i j, IsAffineOpen (𝔙.U i ⊓ 𝔙.U j))
    (N : P.Modules) (hN : (OModulePresheaf.ofModules π N).IsQuasicoherent)
    (hV : ∀ (i : ℕ) (s : 𝔙.Idx i), ∃ 𝔚 : ((q ⁻¹ᵁ 𝔙.inter s : P.Opens) : Scheme.{u}).OrderedAffineCover,
      (OModulePresheaf.ofModules ((q ⁻¹ᵁ 𝔙.inter s).ι ≫ π) (N.restrict (q ⁻¹ᵁ 𝔙.inter s).ι)).H0 𝔚 = ⊥ ∧
        ∀ j : ℕ, Subsingleton ((OModulePresheaf.ofModules ((q ⁻¹ᵁ 𝔙.inter s).ι ≫ π) (N.restrict (q ⁻¹ᵁ 𝔙.inter s).ι)).HSucc 𝔚 j))
    (𝔚 : P.OrderedAffineCover) :
    (OModulePresheaf.ofModules π N).H0 𝔚 = ⊥ ∧ ∀ j : ℕ, Subsingleton ((OModulePresheaf.ofModules π N).HSucc 𝔚 j) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_H0_eq_bot_and_subsingleton_HSucc_of_forall_idx_preimage_of_isAffineOpen_inf.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_H0_eq_bot_and_subsingleton_HSucc_baseChange_of_isInvertible_of_flat
attribute [-simp] AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry TensorProduct

theorem solution
    {B : Type u} [CommRing B] {P : Scheme.{u}} (ϖ : P ⟶ Spec (CommRingCat.of B)) [IsSeparated ϖ]
    (𝔚 : P.OrderedAffineCover)
    (hflat : ∀ (i : ℕ) (s : 𝔚.Idx i),
      letI := Scheme.TwoAffineOpenCover.algebraOfHom ϖ (𝔚.inter s); Module.Flat B Γ(P, 𝔚.inter s))
    (N : P.Modules) (hN : Scheme.Modules.IsInvertible N)
    (h0 : (OModulePresheaf.ofModules ϖ N).H0 𝔚 = ⊥)
    (hS : ∀ i, Subsingleton ((OModulePresheaf.ofModules ϖ N).HSucc 𝔚 i))
    (A : Type u) [CommRing A] [Algebra B A] :
    (OModulePresheaf.ofModules (Limits.pullback.snd ϖ (Scheme.TwoAffineOpenCover.specMap B A))
        ((Scheme.Modules.pullback (Limits.pullback.fst ϖ (Scheme.TwoAffineOpenCover.specMap B A))).obj N)).H0
        (𝔚.baseChange ϖ A) = ⊥ ∧
      ∀ i, Subsingleton
        ((OModulePresheaf.ofModules (Limits.pullback.snd ϖ (Scheme.TwoAffineOpenCover.specMap B A))
          ((Scheme.Modules.pullback (Limits.pullback.fst ϖ (Scheme.TwoAffineOpenCover.specMap B A))).obj N)).HSucc
          (𝔚.baseChange ϖ A) i) := by
  classical

  haveI hsep : IsSeparated ϖ := inferInstance
  haveI : Flat ϖ := by
    apply HasRingHomProperty.of_iSup_eq_top (P := @Flat) (fun s : 𝔚.Idx 0 =>
      𝔚.affineInter ϖ s)
    · apply le_antisymm le_top
      rw [← 𝔚.iSup_eq_top]
      refine iSup_le fun j => ?_
      let s : 𝔚.Idx 0 := ⟨fun _ => j, fun a b h => absurd h (by omega)⟩
      exact le_trans (le_iInf fun _ => le_rfl : 𝔚.U j ≤ 𝔚.inter s) (le_iSup (fun s : 𝔚.Idx 0 => (𝔚.inter s : P.Opens)) s)
    · intro s
      have h := hflat 0 s

      let ι := (Scheme.ΓSpecIso (CommRingCat.of B)).inv
      have hcomp : ((ϖ.appLE ⊤ (𝔚.inter s) le_top).hom.comp ι.hom).Flat := h
      have hι : (Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom.Flat :=
        RingHom.Flat.of_bijective (Scheme.ΓSpecIso (CommRingCat.of B)).commRingCatIsoToRingEquiv.bijective
      have := RingHom.Flat.comp hι hcomp
      rwa [RingHom.comp_assoc, ← CommRingCat.hom_comp, Iso.hom_inv_id, CommRingCat.hom_id, RingHom.comp_id] at this

  have htriv : ∀ x : P, ∃ (U : P.Opens), x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj N ≅ SheafOfModules.unit U.toScheme.ringCatSheaf) :=
    hN.exists_trivialization
  haveI hflatC : ∀ i, Module.Flat B ((OModulePresheaf.ofModules ϖ N).cochain 𝔚 i) := fun i =>
    OModulePresheaf.flat_cochain_ofModules_of_locallyTrivial ϖ N htriv 𝔚 i
  have hdd : ∀ i, (OModulePresheaf.ofModules ϖ N).d 𝔚 (i + 1) ∘ₗ (OModulePresheaf.ofModules ϖ N).d 𝔚 i = 0 := fun i => OModulePresheaf.d_comp_d (OModulePresheaf.ofModules ϖ N) 𝔚 i
  have hbd : ∀ i, Fintype.card 𝔚.ι ≤ i → Subsingleton ((OModulePresheaf.ofModules ϖ N).cochain 𝔚 i) := by
    intro i hi
    haveI : IsEmpty (𝔚.Idx i) := ⟨fun t => by
      have := Fintype.card_le_of_injective t.1 t.2.injective
      simp only [Fintype.card_fin] at this
      omega⟩
    infer_instance
  have hex : ∀ i, LinearMap.ker ((OModulePresheaf.ofModules ϖ N).d 𝔚 (i + 1)) ≤ LinearMap.range ((OModulePresheaf.ofModules ϖ N).d 𝔚 i) := by
    intro i x hx
    have htop := Submodule.Quotient.subsingleton_iff.mp (hS i)
    have : (⟨x, hx⟩ : LinearMap.ker ((OModulePresheaf.ofModules ϖ N).d 𝔚 (i + 1))) ∈
        (LinearMap.range ((OModulePresheaf.ofModules ϖ N).d 𝔚 i)).comap (LinearMap.ker ((OModulePresheaf.ofModules ϖ N).d 𝔚 (i + 1))).subtype := by
      rw [htop]; exact Submodule.mem_top
    exact this

  obtain ⟨hA0, hAex⟩ := Module.Flat.ker_baseChange_eq_bot_and_ker_le_range_of_flat_of_exact
    ((OModulePresheaf.ofModules ϖ N).cochain 𝔚) ((OModulePresheaf.ofModules ϖ N).d 𝔚) hdd (Fintype.card 𝔚.ι) hbd h0 hex A

  obtain ⟨E, hEd, -⟩ := OModulePresheaf.exists_cochain_baseChange_equiv_of_locallyTrivial ϖ 𝔚 N htriv A
  have hEd' : ∀ i x, (OModulePresheaf.ofModules (Limits.pullback.snd ϖ (Scheme.TwoAffineOpenCover.specMap B A)) ((Scheme.Modules.pullback (Limits.pullback.fst ϖ (Scheme.TwoAffineOpenCover.specMap B A))).obj N)).d (𝔚.baseChange ϖ A) i (E i x) = E (i + 1) ((((OModulePresheaf.ofModules ϖ N).d 𝔚 i).baseChange A) x) := by
    intro i x
    have := LinearMap.congr_fun (hEd i) x
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] using this.symm
  refine ⟨?_, fun i => ?_⟩
  ·
    refine (Submodule.eq_bot_iff _).mpr fun y hy => ?_
    obtain ⟨x, rfl⟩ := (E 0).surjective y
    rw [LinearMap.mem_ker, hEd'] at hy
    have hx : x ∈ LinearMap.ker (((OModulePresheaf.ofModules ϖ N).d 𝔚 0).baseChange A) := by
      rw [LinearMap.mem_ker]; exact (E 1).injective (by rw [hy, map_zero])
    rw [hA0] at hx
    rw [(Submodule.mem_bot _).mp hx, map_zero]
  ·
    refine Submodule.Quotient.subsingleton_iff.mpr (Submodule.eq_top_iff'.mpr fun y => ?_)
    obtain ⟨y, hy⟩ := y
    show y ∈ LinearMap.range ((OModulePresheaf.ofModules (Limits.pullback.snd ϖ (Scheme.TwoAffineOpenCover.specMap B A)) ((Scheme.Modules.pullback (Limits.pullback.fst ϖ (Scheme.TwoAffineOpenCover.specMap B A))).obj N)).d (𝔚.baseChange ϖ A) i)
    obtain ⟨x, rfl⟩ := (E (i + 1)).surjective y
    rw [LinearMap.mem_ker, hEd'] at hy
    have hx : x ∈ LinearMap.ker (((OModulePresheaf.ofModules ϖ N).d 𝔚 (i + 1)).baseChange A) := by
      rw [LinearMap.mem_ker]; exact (E (i + 2)).injective (by rw [hy, map_zero])
    obtain ⟨z, rfl⟩ := hAex i hx
    exact ⟨E i z, hEd' i z⟩
end S_AlgebraicGeometry_OModulePresheaf_H0_eq_bot_and_subsingleton_HSucc_baseChange_of_isInvertible_of_flat
end FermatProofs
end
section
attribute [-simp] AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry TensorProduct

theorem AlgebraicGeometry.OModulePresheaf.H0_eq_bot_and_subsingleton_HSucc_baseChange_of_isInvertible_of_flat
    {B : Type u} [CommRing B] {P : Scheme.{u}} (ϖ : P ⟶ Spec (CommRingCat.of B)) [IsSeparated ϖ]
    (𝔚 : P.OrderedAffineCover)
    (hflat : ∀ (i : ℕ) (s : 𝔚.Idx i),
      letI := Scheme.TwoAffineOpenCover.algebraOfHom ϖ (𝔚.inter s); Module.Flat B Γ(P, 𝔚.inter s))
    (N : P.Modules) (hN : Scheme.Modules.IsInvertible N)
    (h0 : (OModulePresheaf.ofModules ϖ N).H0 𝔚 = ⊥)
    (hS : ∀ i, Subsingleton ((OModulePresheaf.ofModules ϖ N).HSucc 𝔚 i))
    (A : Type u) [CommRing A] [Algebra B A] :
    (OModulePresheaf.ofModules (Limits.pullback.snd ϖ (Scheme.TwoAffineOpenCover.specMap B A))
        ((Scheme.Modules.pullback (Limits.pullback.fst ϖ (Scheme.TwoAffineOpenCover.specMap B A))).obj N)).H0
        (𝔚.baseChange ϖ A) = ⊥ ∧
      ∀ i, Subsingleton
        ((OModulePresheaf.ofModules (Limits.pullback.snd ϖ (Scheme.TwoAffineOpenCover.specMap B A))
          ((Scheme.Modules.pullback (Limits.pullback.fst ϖ (Scheme.TwoAffineOpenCover.specMap B A))).obj N)).HSucc
          (𝔚.baseChange ϖ A) i) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_H0_eq_bot_and_subsingleton_HSucc_baseChange_of_isInvertible_of_flat.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_pullback_comp_point_iso_unit

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry"

noncomputable section

theorem solution
    {k : Type u} [Field k] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of k))
    (y : Spec (CommRingCat.of k) ⟶ A) (hy : y ≫ f = 𝟙 _)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) :
    Nonempty ((Scheme.Modules.pullback (f ≫ y)).obj 𝓛 ≅ 𝟙_ (A.Modules)) := by

  have hN := Scheme.Modules.IsInvertible.pullback y h𝓛
  obtain ⟨s⟩ := (inferInstance : Nonempty (Spec (CommRingCat.of k)))
  obtain ⟨U, hsU, ⟨eU⟩⟩ := hN.1 s
  have hU : U = ⊤ := by
    ext z
    exact ⟨fun _ => trivial, fun _ => (Subsingleton.elim s z) ▸ hsU⟩
  subst hU

  let e := (Spec (CommRingCat.of k)).topIso
  have eN : (Scheme.Modules.pullback y).obj 𝓛 ≅ 𝟙_ _ :=
    ((Scheme.Modules.pullbackId _).app _).symm ≪≫
      (Scheme.Modules.pullbackCongr e.inv_hom_id.symm).app _ ≪≫
      ((Scheme.Modules.pullbackComp e.inv e.hom).app _).symm ≪≫
      (Scheme.Modules.pullback e.inv).mapIso eU ≪≫
      Scheme.Modules.pullbackUnitIso e.inv ≪≫ (Scheme.Modules.pullbackTensorUnitObjIso (𝟙 _)).symm ≪≫
      (Scheme.Modules.pullbackId _).app _
  exact ⟨((Scheme.Modules.pullbackComp f y).app 𝓛).symm ≪≫ (Scheme.Modules.pullback f).mapIso eN ≪≫
    Scheme.Modules.pullbackTensorUnitObjIso f⟩
end
end S_AlgebraicGeometry_Scheme_Modules_nonempty_pullback_comp_point_iso_unit
end FermatProofs
end
section
attribute [-instance] PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback
attribute [-simp] PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.nonempty_pullback_comp_point_iso_unit
    {k : Type u} [Field k] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of k))
    (y : Spec (CommRingCat.of k) ⟶ A) (hy : y ≫ f = 𝟙 _)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) :
    Nonempty ((Scheme.Modules.pullback (f ≫ y)).obj 𝓛 ≅ 𝟙_ (A.Modules)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_pullback_comp_point_iso_unit.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_exists_isAffineOpen_mem_disjoint_of_finite_of_isClosed

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

theorem solution
    {X : Scheme.{u}} (S : Set X) (hS : S.Finite) (hcl : ∀ s ∈ S, IsClosed ({s} : Set X))
    (x : X) (hx : x ∉ S) :
    ∃ V : X.Opens, IsAffineOpen V ∧ x ∈ V ∧ Disjoint (V : Set X) S := by
  classical
  have hSc : IsClosed S := by
    have h : S = ⋃ s ∈ S, ({s} : Set X) := (Set.biUnion_of_singleton S).symm
    rw [h]
    exact hS.isClosed_biUnion fun s hs => hcl s hs
  let U : X.Opens := ⟨Sᶜ, hSc.isOpen_compl⟩
  have hxU : x ∈ U := hx
  obtain ⟨V, hV, hxV, hVU⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens) hxU
  exact ⟨V, hV, hxV, Set.disjoint_left.mpr fun z hz hzS => (hVU hz) hzS⟩
end S_AlgebraicGeometry_Scheme_exists_isAffineOpen_mem_disjoint_of_finite_of_isClosed
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.exists_isAffineOpen_mem_disjoint_of_finite_of_isClosed
    {X : Scheme.{u}} (S : Set X) (hS : S.Finite) (hcl : ∀ s ∈ S, IsClosed ({s} : Set X))
    (x : X) (hx : x ∉ S) :
    ∃ V : X.Opens, IsAffineOpen V ∧ x ∈ V ∧ Disjoint (V : Set X) S := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_exists_isAffineOpen_mem_disjoint_of_finite_of_isClosed.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_H0_eq_bot_and_subsingleton_HSucc_iff_of_ofModules

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

theorem solution
    {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂] {P : Scheme.{u}}
    (π₁ : P ⟶ Spec (CommRingCat.of R₁)) (π₂ : P ⟶ Spec (CommRingCat.of R₂))
    (N : P.Modules) (𝔚 : P.OrderedAffineCover) :
    ((OModulePresheaf.ofModules π₁ N).H0 𝔚 = ⊥ ∧ ∀ j : ℕ, Subsingleton ((OModulePresheaf.ofModules π₁ N).HSucc 𝔚 j)) ↔
      ((OModulePresheaf.ofModules π₂ N).H0 𝔚 = ⊥ ∧ ∀ j : ℕ, Subsingleton ((OModulePresheaf.ofModules π₂ N).HSucc 𝔚 j)) := by

  have e : ∀ i : ℕ, (⇑((OModulePresheaf.ofModules π₁ N).d 𝔚 i) : ((OModulePresheaf.ofModules π₁ N).cochain 𝔚 i) → _) =
      ⇑((OModulePresheaf.ofModules π₂ N).d 𝔚 i) := by
    intro i; funext c; funext s
    rw [OModulePresheaf.d_apply, OModulePresheaf.d_apply]
    rfl

  have Obj12 : ∀ {R : Type u} [CommRing R] (π : P ⟶ Spec (CommRingCat.of R)),
      (OModulePresheaf.ofModules π N).H0 𝔚 = ⊥ ↔
        ∀ c : (OModulePresheaf.ofModules π N).cochain 𝔚 0, (OModulePresheaf.ofModules π N).d 𝔚 0 c = 0 → c = 0 := by
    intro R _ π
    simp only [OModulePresheaf.H0, Submodule.eq_bot_iff, LinearMap.mem_ker]
  have HSiff : ∀ {R : Type u} [CommRing R] (π : P ⟶ Spec (CommRingCat.of R)) (j : ℕ),
      Subsingleton ((OModulePresheaf.ofModules π N).HSucc 𝔚 j) ↔
        ∀ c : (OModulePresheaf.ofModules π N).cochain 𝔚 (j + 1), (OModulePresheaf.ofModules π N).d 𝔚 (j + 1) c = 0 →
          ∃ b, (OModulePresheaf.ofModules π N).d 𝔚 j b = c := by
    intro R _ π j
    rw [OModulePresheaf.HSucc, Submodule.Quotient.subsingleton_iff, Submodule.eq_top_iff']
    constructor
    · intro h c hc
      have := h ⟨c, LinearMap.mem_ker.2 hc⟩
      rw [Submodule.mem_comap, LinearMap.mem_range] at this
      exact this
    · rintro h ⟨c, hc⟩
      rw [Submodule.mem_comap, LinearMap.mem_range]
      exact h c (LinearMap.mem_ker.1 hc)
  rw [Obj12 π₁, Obj12 π₂]
  simp only [HSiff]

  constructor
  · rintro ⟨h0, hS⟩
    refine ⟨fun c hc => h0 c (by rw [e]; exact hc), fun j c hc => ?_⟩
    obtain ⟨b, hb⟩ := hS j c (by rw [e]; exact hc)
    exact ⟨b, by rw [← e]; exact hb⟩
  · rintro ⟨h0, hS⟩
    refine ⟨fun c hc => h0 c (by rw [← e]; exact hc), fun j c hc => ?_⟩
    obtain ⟨b, hb⟩ := hS j c (by rw [← e]; exact hc)
    exact ⟨b, by rw [e]; exact hb⟩
end S_AlgebraicGeometry_OModulePresheaf_H0_eq_bot_and_subsingleton_HSucc_iff_of_ofModules
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.OModulePresheaf.H0_eq_bot_and_subsingleton_HSucc_iff_of_ofModules
    {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂] {P : Scheme.{u}}
    (π₁ : P ⟶ Spec (CommRingCat.of R₁)) (π₂ : P ⟶ Spec (CommRingCat.of R₂))
    (N : P.Modules) (𝔚 : P.OrderedAffineCover) :
    ((OModulePresheaf.ofModules π₁ N).H0 𝔚 = ⊥ ∧ ∀ j : ℕ, Subsingleton ((OModulePresheaf.ofModules π₁ N).HSucc 𝔚 j)) ↔
      ((OModulePresheaf.ofModules π₂ N).H0 𝔚 = ⊥ ∧ ∀ j : ℕ, Subsingleton ((OModulePresheaf.ofModules π₂ N).HSucc 𝔚 j)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_H0_eq_bot_and_subsingleton_HSucc_iff_of_ofModules.solution
end
section
namespace FermatProofs.S_IsLocalRing_exists_algHom_residueField_ker_eq_of_isMaximal_of_finiteType

set_option autoImplicit false

universe u v

open IsLocalRing

theorem solution
    {A : Type u} [CommRing A] [IsLocalRing A] [IsAlgClosed (ResidueField A)]
    {C : Type v} [CommRing C] [Algebra A C] [Algebra.FiniteType A C]
    (y : Ideal C) [y.IsMaximal] (hy : (maximalIdeal A).map (algebraMap A C) ≤ y) :
    ∃ ψ : C →ₐ[A] ResidueField A, RingHom.ker ψ.toRingHom = y := by
  classical
  letI : Field (C ⧸ y) := Ideal.Quotient.field y

  have hker : ∀ a ∈ maximalIdeal A, ((Ideal.Quotient.mk y).comp (algebraMap A C)) a = 0 := by
    intro a ha
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact hy (Ideal.mem_map_of_mem _ ha)
  let f : ResidueField A →+* C ⧸ y := Ideal.Quotient.lift (maximalIdeal A) ((Ideal.Quotient.mk y).comp (algebraMap A C)) hker
  have hf : ∀ a : A, f (residue A a) = Ideal.Quotient.mk y (algebraMap A C a) := fun a => rfl
  letI : Algebra (ResidueField A) (C ⧸ y) := f.toAlgebra
  haveI : IsScalarTower A (ResidueField A) (C ⧸ y) :=
    IsScalarTower.of_algebraMap_eq (fun a => (hf a).symm)

  haveI : Algebra.FiniteType A (C ⧸ y) :=
    (‹Algebra.FiniteType A C›).of_surjective (Ideal.Quotient.mkₐ A y) (Ideal.Quotient.mkₐ_surjective A y)
  haveI : Algebra.FiniteType (ResidueField A) (C ⧸ y) :=
    Algebra.FiniteType.of_restrictScalars_finiteType A (ResidueField A) (C ⧸ y)
  haveI : Module.Finite (ResidueField A) (C ⧸ y) := finite_of_finite_type_of_isJacobsonRing (ResidueField A) (C ⧸ y)
  haveI : Algebra.IsIntegral (ResidueField A) (C ⧸ y) := Algebra.IsIntegral.of_finite (ResidueField A) (C ⧸ y)

  have hbij : Function.Bijective (algebraMap (ResidueField A) (C ⧸ y)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ResidueField A) (K := C ⧸ y)
  let e : ResidueField A ≃+* C ⧸ y := RingEquiv.ofBijective (algebraMap (ResidueField A) (C ⧸ y)) hbij
  have he : ∀ k : ResidueField A, e k = algebraMap (ResidueField A) (C ⧸ y) k := fun _ => rfl

  let ψ₀ : C →+* ResidueField A := e.symm.toRingHom.comp (Ideal.Quotient.mk y)
  have hψ₀ : ∀ c : C, e (ψ₀ c) = Ideal.Quotient.mk y c := fun c => e.apply_symm_apply _
  have hcomm : ∀ a : A, ψ₀ (algebraMap A C a) = algebraMap A (ResidueField A) a := by
    intro a
    apply e.injective
    rw [hψ₀, he]
    show Ideal.Quotient.mk y (algebraMap A C a) = f (algebraMap A (ResidueField A) a)
    exact (hf a).symm
  refine ⟨⟨ψ₀, hcomm⟩, ?_⟩
  ext c
  rw [RingHom.mem_ker]
  show ψ₀ c = 0 ↔ c ∈ y
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← hψ₀, map_eq_zero_iff _ e.injective]
end S_IsLocalRing_exists_algHom_residueField_ker_eq_of_isMaximal_of_finiteType
end FermatProofs
end
section

set_option autoImplicit false

universe u v

open IsLocalRing

theorem IsLocalRing.exists_algHom_residueField_ker_eq_of_isMaximal_of_finiteType
    {A : Type u} [CommRing A] [IsLocalRing A] [IsAlgClosed (ResidueField A)]
    {C : Type v} [CommRing C] [Algebra A C] [Algebra.FiniteType A C]
    (y : Ideal C) [y.IsMaximal] (hy : (maximalIdeal A).map (algebraMap A C) ≤ y) :
    ∃ ψ : C →ₐ[A] ResidueField A, RingHom.ker ψ.toRingHom = y := by p2m_exact_reverting @_root_.FermatProofs.S_IsLocalRing_exists_algHom_residueField_ker_eq_of_isMaximal_of_finiteType.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_exists_nonempty_tensor_iso_pullback_translate_of_inPicZero_of_kernelPts_finite
attribute [-instance] DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.Scheme.OrderedOpenFamily.instFintype AlgebraicGeometry.Scheme.OrderedOpenFamily.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedOpenFamily.instLinearOrder AlgebraicGeometry.Scheme.OrderedOpenFamily.instFintypeIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq
attribute [-instance] ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule ModuleCochainComplex.Bounded.abGrp ModuleCochainComplex.Bounded.modR AlgebraicGeometry.SmoothOfRelativeDimension.fiberToSpecResidueField AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd AlgebraicGeometry.SmoothOfRelativeDimension.pullback_fst AlgebraicGeometry.SmoothOfRelativeDimension.smooth_one AlgebraicGeometry.SmoothProperCurve.isIntegral_pullback_Spec_field AlgebraicGeometry.IsProper.fiberToSpecResidueField AlgebraicCurve.CurveModel.isProper AlgebraicCurve.CurveModel.isIntegral AlgebraicCurve.CurveModel.smooth AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Divisor.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instSMulAlgEquiv AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Pic0.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instMulActionAlgEquiv AlgebraicCurve.Pic0.instSMulAlgEquiv AlgebraicCurve.IsCurveOver.instNontrivialKaehler AlgebraicCurve.IsCurveOver.instFreeKaehler AlgebraicCurve.IsCurveOver.toHasPrincipalDivisors AlgebraicCurve.IsCurveOver.instFiniteResidue AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsLocallyInjectiveFunUliftYonedaGluedToSheaf AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsLocallySurjectiveFunUliftYonedaGluedToSheafOfIsLocallySurjectiveZariskiTopologyDescFunctorOppositeType AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsOpenImmersionToGlued AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsIsoSheafZariskiTopologyTypeUliftYonedaGluedToSheaf AlgebraicGeometry.RelPicard.instIsOpenImmersionToGlued AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt
attribute [-instance] AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor AlgebraicCurve.Pic0.instModuleZModTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instSMulTorsion AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup instDecEqAlgebraicClosureRat WeierstrassCurve.Affine.Point.instDistribMulActionAlgEquiv WeierstrassCurve.Affine.Point.instModuleZModTorsionBy WeierstrassCurve.Affine.Point.instSMulTorsionBy WeierstrassCurve.Affine.Point.instDistribMulActionTorsionBy WeierstrassCurve.Affine.Point.instSMulAlgEquiv WeierstrassCurve.Affine.Point.instSMulCommClassAlgEquivZModTorsionBy AlgebraicCurve.RationalFunctionField.instNontrivialSubtypeUnitsWithZeroMultiplicativeIntMemSubgroupValueGroupRatFuncValuationInftyValuation_definitions PresheafOfModules.ExteriorPower.instModulePresheafAb AlgebraicGeometry.RelEffCartierDiv.subsingleton_of_degree_zero AlgebraicGeometry.RelEffCartierDiv.isIso_subschemeIota_snd_of_degree_one AlgebraicGeometry.isIso_ker_graphOver_subschemeIota_snd AlgebraicGeometry.isClosedImmersion_graphOver AlgebraicGeometry.FGSubalgebra.instIsDirectedLe AlgebraicGeometry.FGSubalgebra.instQuasiSeparatedSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsCofilteredOpposite AlgebraicGeometry.FGSubalgebra.instIsAffineObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instNonempty AlgebraicGeometry.FGSubalgebra.instNonemptySubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instCompactSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsDirectedSubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instIsAffineHomMapOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsFiltered AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instNeg AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulInt AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAddCommGroup AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAdd
attribute [-instance] AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSub AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulNat AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instZero AlgebraicCurve.instHasLocalResidue_of_hasCanonicalLocalResidueK AlgebraicCurve.instHasCanonicalLocalResidueK_of_hasCanonicalLocalResidueKStar AlgebraicCurve.Place.finiteDimensional_adicCompletion instAlgebraSubtypeMemValuationSubring AlgebraicCurve.Place.isScalarTower_integers_integers ModularCurve.TateResidue.instAlgebraKAdicCompletionIntegers AlgebraicCurve.Place.continuousSMul_adicCompletionComap AlgebraicCurve.Place.isScalarTower_integers_completion IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.adicCompletion.instDimensionLEOneSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.instLiesOverSubtypeAdicCompletionMemValuationSubringAdicCompletionIntegersCompletionIdealAsIdeal IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsPrincipalIdealRingSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt IsDedekindDomain.HeightOneSpectrum.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicCompletionV_algebraicGeometry AlgebraicCurve.instHasCanonicalLocalResidueK AlgebraicCurve.Place.instAlgebra_restrictResidueField AlgebraicCurve.Place.instIsScalarTower_restrictResidueField AlgebraicCurve.instHasLocalResidue AlgebraicCurve.HasSeparableResidue.of_perfectField_of_isCurveOver AlgebraicCurve.HasSeparableResidue.of_perfectField AlgebraicCurve.Place.instIsLocalHom_restrictSubringHom AlgebraicCurve.instHasCanonicalLocalResidueKStar ModularCurve.CanonicalLocalResidue.isLocalRing_completion SheafOfModules.isIso_ihomModelToIhom AlgebraicGeometry.FGSubalgebra.tensorStage_directedSystem AlgebraicGeometry.RelEffCartierDiv.isClosedImmersion_subschemeι_resProdMap AlgebraicGeometry.RelEffCartierDiv.isOpenImmersion_resProdMap AlgebraicCurve.CurveModel.locallyOfFiniteType_gluedToBase AlgebraicCurve.CurveModel.isFractionRing_overlap AlgebraicCurve.CurveModel.isLocallyNoetherian_glued AlgebraicCurve.CurveModel.jacobsonSpace_glued AlgebraicCurve.CurveModel.isOpenImmersion_ι₀ AlgebraicCurve.CurveModel.isIntegral_glued AlgebraicCurve.CurveModel.quasiSeparated_gluedToBase AlgebraicCurve.CurveModel.compactSpace_glued
attribute [-instance] AlgebraicCurve.CurveModel.isIntegral_adjoin_chartRing AlgebraicCurve.CurveModel.isFractionRing_overlap_functionField AlgebraicCurve.CurveModel.isProper_gluedToBase AlgebraicCurve.CurveModel.isOpenImmersion_ιU AlgebraicCurve.CurveModel.isOpenImmersion_f₀ AlgebraicCurve.CurveModel.isOpenImmersion_fInf AlgebraicCurve.CurveModel.isOpenImmersion_ιInf AlgebraicCurve.CurveModel.algebra_overlap_functionField AlgebraicCurve.CurveModel.quasiCompact_gluedToBase AlgebraicCurve.CurveModel.algebraAdjoin AlgebraicCurve.CurveModel.isDedekindDomain_chartRing AlgebraicCurve.CurveModel.isIntegralClosure AlgebraicCurve.CurveModel.finite_chartRing AlgebraicCurve.CurveModel.centre_isPrime AlgebraicCurve.CurveModel.isFractionRing_chartRing AlgebraicCurve.CurveModel.finiteType_chartRing AlgebraicCurve.CurveModel.isNoetherianRing_chartRing AlgebraicCurve.CurveModel.isScalarTower_base_adjoin AlgebraicCurve.CurveModel.isScalarTower_adjoin AlgebraicCurve.CurveModel.chartRing_finitePresentation
attribute [-simp] DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.Scheme.OrderedOpenFamily.mk.injEq AlgebraicGeometry.Scheme.OrderedOpenFamily.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec
attribute [-simp] ProjSpaceCech.GradedModule.Hom.mk.injEq ModuleCochainComplex.Bounded.mk.sizeOf_spec ModuleCochainComplex.Bounded.mk.injEq AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection AlgebraicGeometry.Scheme.Modules.pullbackSection_def AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_ofRelEffDivisor AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_I AlgebraicGeometry.mapOnProdOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.mk.sizeOf_spec AlgebraicGeometry.RelEffCartierDiv.mk.injEq AlgebraicGeometry.mapOnProdOver_snd AlgebraicGeometry.mapOnProdOver_fst AlgebraicGeometry.mapOnProdOver_snd_assoc AlgebraicGeometry.mapOnProdOver_id AlgebraicCurve.RelEffDivisor.mk.sizeOf_spec AlgebraicCurve.mapOnProd_fst AlgebraicCurve.mapOnProd_fst_assoc AlgebraicCurve.mapOnProd_snd AlgebraicCurve.UnivDivisorPack.mk.injEq AlgebraicCurve.RelEffDivisor.mk.injEq AlgebraicCurve.UnivDivisorPack.mk.sizeOf_spec AlgebraicCurve.mapOnProd_snd_assoc GoodReductionJacobian.relativeGroupLawOfGrpObj_inv GoodReductionJacobian.relativeGroupLawOfGrpObj_mul GoodReductionJacobian.overHomEquivSchemeHomOver_apply_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_one GoodReductionJacobian.overHomEquivSchemeHomOver_symm_apply_left AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.sizeOf_spec AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_snd AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_fst
attribute [-simp] AlgebraicCurve.CurveModel.mk.injEq AlgebraicCurve.CurveModel.mk.sizeOf_spec AlgebraicCurve.Place.mk.injEq AlgebraicCurve.Divisor.degree_single AlgebraicCurve.Divisor.smul_single AlgebraicCurve.Place.smul_toValuationSubring AlgebraicCurve.Place.heightOneSpectrum_asIdeal AlgebraicCurve.Place.coe_algebraMap AlgebraicCurve.Place.ord_one AlgebraicCurve.Place.coe_smulRingEquiv_apply AlgebraicCurve.Pic0.coe_degZeroSMulHom AlgebraicCurve.Place.deg_smul AlgebraicCurve.Pic0.mk_zero AlgebraicCurve.Place.mk.sizeOf_spec AlgebraicCurve.Divisor.degree_smul AlgebraicCurve.Pic0.mk_add AlgebraicCurve.Place.ord_zero AlgebraicCurve.Place.ofHeightOneSpectrum_toValuationSubring AlgebraicCurve.mulAdele_apply AlgebraicCurve.residuePairing_apply_coe AlgebraicCurve.mem_adeleBdd AlgebraicCurve.weilSmul_one AlgebraicCurve.diagonalHom_apply AlgebraicCurve.weilSmul_apply AlgebraicCurve.adeleSpaceMul_coe AlgebraicCurve.mulAdele_one AlgebraicGeometry.SmoothProperCurve.FiniteMapData.twoAffineOpenCover_U1 AlgebraicGeometry.SmoothProperCurve.FiniteMapData.mk.injEq AlgebraicGeometry.SmoothProperCurve.FiniteMapData.mk.sizeOf_spec AlgebraicGeometry.SmoothProperCurve.FiniteMapData.twoAffineOpenCover_U0 AlgebraicGeometry.RelPicard.SubPicCondition.onClasses_mk AlgebraicGeometry.RelPicard.relSubPicPresheaf_map_coe CategoryTheory.Functor.OverTotal.ofFibre_fst CategoryTheory.Functor.overTotal_map_fst AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_J AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYoneda_toGlued_uliftYonedaGluedToSheaf AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_t' AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYoneda_toGlued_uliftYonedaGluedToSheaf_assoc AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYonedaGluedToSheaf_app_toGlued AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_openCover_map
attribute [-simp] AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYonedaGluedToSheaf_app_comp AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_V AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_t AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_U AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_f AlgebraicGeometry.RelPicard.pic0CandidateOfRepresentableBy_P AlgebraicGeometry.RelPicard.pic0CandidateOfRepresentableBy_toBase AlgebraicGeometry.RelPicard.rigSection_snd AlgebraicGeometry.RelPicard.RigidifiedLineBundle.ofInvertible_L AlgebraicGeometry.RelPicard.rigSection_snd_assoc AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.sizeOf_spec AlgebraicCurve.coe_cechH0Equiv_apply AlgebraicCurve.cechH1ToH1_mk AlgebraicCurve.lSpaceOn_univ AlgebraicCurve.lSpaceOn_empty AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero
attribute [-simp] ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.torsionRep_apply AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.jExpansionAtQPowOverField_one ModularCurve.qExpand_coeff_mul ModularCurve.qExpandₐ_apply ModularCurve.jExpansionLevel_one ModularCurve.qExpand_single ModularCurve.dedekindPsi_one
attribute [-simp] ModularCurve.ModularPolynomialData.mk.sizeOf_spec ModularCurve.evalAtJ_X ModularCurve.ModularPolynomialData.mk.injEq ModularCurve.constantCoeff_jNum ModularCurve.constantCoeff_eisenstein4 ModularCurve.qExpand_C ModularCurve.coeff_jQExpansion_neg_one ModularCurve.constantCoeff_jNumeratorSeriesRat ModularCurve.reduceBivariateMod_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceBivariateMod_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jExpansionAtQPowZMod_one ModularCurve.aeval_heckeGen ModularCurve.coe_mTorsionGaloisRep_apply ModularCurve.eisensteinSystem_of_dvd ModularCurve.eisensteinSystem_of_not_dvd FreyPackage.mk.sizeOf_spec FreyPackage.mk.injEq WeierstrassCurve.Affine.Point.galoisRepModuleEnd_apply AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one AlgebraicCurve.Place.differentialCoeff_zero AlgebraicCurve.Place.differentialCoeff_dCoord AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.injEq AlgebraicCurve.TranscendenceTower.mk.injEq AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq AlgebraicGeometry.RelPicard.thetaBundle_def AlgebraicGeometry.RelPicard.picardBundle_def AlgebraicGeometry.Scheme.Modules.exteriorPower_obj
attribute [-simp] PresheafOfModules.exteriorPower_map_ιMulti PresheafOfModules.ExteriorPower.appₗ_apply AlgebraicGeometry.prodKerGraph_one AlgebraicGeometry.fibrePowOver.proj_comp AlgebraicGeometry.prodKerGraph_zero AlgebraicGeometry.RelEffCartierDiv.empty_I AlgebraicGeometry.fibrePowOver.proj_comp_assoc AlgebraicGeometry.graphOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.toPoint_comp AlgebraicGeometry.RelEffCartierDiv.toPoint_comp_assoc AlgebraicGeometry.graphOver_fst AlgebraicGeometry.RelEffCartierDiv.ofPoint_I AlgebraicGeometry.graphOver_snd AlgebraicGeometry.graphOver_snd_assoc AlgebraicCurve.SymmetricPowerPackage.mk.sizeOf_spec AlgebraicCurve.SymmetricPowerPackage.mk.injEq AlgebraicGeometry.FGSubalgebra.cocone_ι_app_apply AlgebraicGeometry.RelPicard.fst_toProdSpec AlgebraicGeometry.RelPicard.toProdSpec_fst_assoc AlgebraicGeometry.RelPicard.pointsSubBasepointModule_cons AlgebraicGeometry.RelPicard.pointsSubBasepointModule_nil AlgebraicGeometry.RelPicard.fst_toProdSpec_assoc AlgebraicGeometry.RelPicard.toProdSpec_fst AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.sub_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_restrictGlobalSections AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.add_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.sizeOf_spec AlgebraicGeometry.Scheme.IdealSheafData.coe_resLE AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.smul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_ofLE_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.ideal_range AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zero_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_sectionRestrict AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.comp_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.neg_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.id_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_mulRight_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.nsmul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.injEq AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zsmul_app
attribute [-simp] AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.sizeOf_spec AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.injEq AlgebraicCurve.adeleSingle_coe AlgebraicCurve.kaehlerResidueTermKFam_apply AlgebraicCurve.Place.LocalResidueData.mk.injEq AlgebraicCurve.Place.LocalResidueData.mk.sizeOf_spec AlgebraicCurve.Place.placeCompletionIntegersComap_coe AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.sizeOf_spec AlgebraicCurve.Place.mem_simplePoleSubmodule AlgebraicCurve.Place.coe_uniformizerSubring ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.injEq AlgebraicCurve.Place.CoefficientFieldSection.mk.injEq AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.injEq ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.sizeOf_spec AlgebraicCurve.Place.CoefficientFieldSection.mk.sizeOf_spec AlgebraicCurve.Place.poleSubmodule_one AlgebraicCurve.Place.mem_poleSubmodule PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply TwoChartCech.Mumford.dK_apply TwoChartCech.Mumford.ι0_apply TwoChartCech.Mumford.ι1_apply TwoChartCech.KerCoprod.dK_apply TwoChartCech.KerCoprod.ι1_apply TwoChartCech.KerCoprod.ι0_apply AlgebraicGeometry.RelPicard.algEquivZeroGroupCut_toSubPicCondition AlgebraicGeometry.RelPicard.LocallyOfFinitePresentation₂.stageHom_val AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_hom_app_coe AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_inv_app_coe
attribute [-simp] AlgebraicGeometry.RelPicard.BaseChange.restrict_P AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp AlgebraicGeometry.RelEffCartierDiv.functor_map_fst AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_apply AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_pullbackAlong AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_symm_apply AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp_assoc AlgebraicGeometry.RelEffCartierDiv.supportedIn_top AlgebraicGeometry.RelEffCartierDiv.mem_supportedIn_iff AlgebraicGeometry.RelEffCartierDiv.supportedIn_top_eq AlgebraicGeometry.RelEffCartierDiv.restrictAlong_extendAlong AlgebraicGeometry.RelEffCartierDiv.extendAlong_I AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd AlgebraicGeometry.RelEffCartierDiv.restrictAlong_I AlgebraicGeometry.RelEffCartierDiv.extendAlong_restrictAlong AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst CoherentBaseChange.FibreH0Family.mk.sizeOf_spec CoherentBaseChange.FibreH0Family.mk.injEq AlgebraicCurve.CurveModel.coe_gInf AlgebraicCurve.CurveModel.coe_tInvChart AlgebraicCurve.CurveModel.ιInf_gluedToBase_assoc AlgebraicCurve.CurveModel.ιInf_gluedToBase AlgebraicCurve.CurveModel.primeOfι₀_asIdeal AlgebraicCurve.CurveModel.coe_tChart AlgebraicCurve.CurveModel.ι₀_gluedToBase_assoc AlgebraicCurve.CurveModel.primeOfιInf_asIdeal AlgebraicCurve.CurveModel.ι₀_gluedToBase AlgebraicCurve.CurveModel.coe_parameterSubConst AlgebraicCurve.CurveModel.coe_primeEquivChartPlaces

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation TensorProduct"

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

universe u

namespace L4Asm

p2m_open "AlgebraicGeometry.OModulePresheaf~tensor~ker AlgebraicGeometry.Scheme.TwoAffineOpenCover"

theorem submodule_eq_bot_of_equiv {R : Type u} [CommRing R] {M₁ M₂ : Type u} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] {p : Submodule R M₁} {q : Submodule R M₂} (e : p ≃ₗ[R] q) (h : p = ⊥) :
    q = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  have h1 : e.symm ⟨x, hx⟩ = 0 :=
    Subtype.ext ((Submodule.eq_bot_iff p).mp h _ (e.symm ⟨x, hx⟩).2)
  have h2 : (⟨x, hx⟩ : q) = 0 := by
    rw [← e.apply_symm_apply ⟨x, hx⟩, h1, map_zero]
  exact congrArg Subtype.val h2

theorem van_iff_of_iso {R : Type u} [CommRing R] {P : Scheme.{u}} (π : P ⟶ Spec (.of R)) {N N' : P.Modules}
    (e : N ≅ N') (𝔚 : P.OrderedAffineCover) :
    ((ofModules π N).H0 𝔚 = ⊥ ∧ ∀ j : ℕ, Subsingleton ((ofModules π N).HSucc 𝔚 j)) ↔
      ((ofModules π N').H0 𝔚 = ⊥ ∧ ∀ j : ℕ, Subsingleton ((ofModules π N').HSucc 𝔚 j)) := by
  obtain ⟨⟨q0⟩, qS, -⟩ := OModulePresheaf.nonempty_cechEquiv_ofModules_of_iso π e 𝔚
  constructor
  · rintro ⟨h0, hS⟩
    exact ⟨submodule_eq_bot_of_equiv q0 h0, fun j => by obtain ⟨q⟩ := qS j; exact q.symm.toEquiv.subsingleton⟩
  · rintro ⟨h0, hS⟩
    exact ⟨submodule_eq_bot_of_equiv q0.symm h0, fun j => by obtain ⟨q⟩ := qS j; exact q.toEquiv.subsingleton⟩

theorem isInvertible_of_iso {X : Scheme.{u}} {M M' : X.Modules} (e : M ≅ M') (h : Scheme.Modules.IsInvertible M) :
    Scheme.Modules.IsInvertible M' := by
  refine ⟨fun x => ?_⟩
  obtain ⟨U, hx, ⟨eU⟩⟩ := h.exists_trivialization x
  exact ⟨U, hx, ⟨((Scheme.Modules.pullback U.ι).mapIso e).symm ≪≫ eU⟩⟩

theorem isInvertible_tensorUnit (X : Scheme.{u}) : Scheme.Modules.IsInvertible (𝟙_ X.Modules) :=
  Scheme.Modules.isInvertible_unit X

noncomputable def isoPullbackInv {P P' : Scheme.{u}} (Φ : P ⟶ P') [IsIso Φ] (N' : P'.Modules) (X : P.Modules)
    (e : (Scheme.Modules.pullback Φ).obj N' ≅ X) : N' ≅ (Scheme.Modules.pullback (inv Φ)).obj X :=
  ((Scheme.Modules.pullbackId P').app N').symm ≪≫ (Scheme.Modules.pullbackCongr (IsIso.inv_hom_id Φ).symm).app N' ≪≫
    ((Scheme.Modules.pullbackComp (inv Φ) Φ).app N').symm ≪≫ (Scheme.Modules.pullback (inv Φ)).mapIso e

noncomputable def pullbackCompIso' {X Y Z : Scheme.{u}} (a : X ⟶ Y) (b : Y ⟶ Z) (c : X ⟶ Z) (h : a ≫ b = c)
    (N : Z.Modules) :
    (Scheme.Modules.pullback c).obj N ≅ (Scheme.Modules.pullback a).obj ((Scheme.Modules.pullback b).obj N) :=
  (Scheme.Modules.pullbackCongr h.symm).app N ≪≫ ((Scheme.Modules.pullbackComp a b).app N).symm

noncomputable def restrictIsoPullback {X Y : Scheme.{u}} (N : Y.Modules) (ι : X ⟶ Y) [IsOpenImmersion ι] :
    N.restrict ι ≅ (Scheme.Modules.pullback ι).obj N :=
  (Scheme.Modules.restrictFunctorIsoPullback ι).app N

noncomputable def coverComap {P P' : Scheme.{u}} (Φ : P ⟶ P') [IsIso Φ] (𝔚 : P'.OrderedAffineCover) :
    P.OrderedAffineCover :=
  𝔚.comap Φ

theorem van_transfer {R R' : Type u} [CommRing R] [CommRing R'] {P P' : Scheme.{u}}
    (π : P ⟶ Spec (.of R)) (π' : P' ⟶ Spec (.of R')) [IsSeparated π'] (Φ : P ⟶ P') [IsIso Φ]
    (N' : P'.Modules) (hN' : Scheme.Modules.IsInvertible N') (N : P.Modules)
    (e : N ≅ (Scheme.Modules.pullback Φ).obj N') (𝔚' : P'.OrderedAffineCover)
    (h : (ofModules π' N').H0 𝔚' = ⊥ ∧ ∀ j : ℕ, Subsingleton ((ofModules π' N').HSucc 𝔚' j))
    (𝔚 : P.OrderedAffineCover) :
    (ofModules π N).H0 𝔚 = ⊥ ∧ ∀ j : ℕ, Subsingleton ((ofModules π N).HSucc 𝔚 j) := by
  have h1 := OModulePresheaf.H0_eq_bot_and_subsingleton_HSucc_of_iso_pullback_of_isIso π' Φ N' hN' N e 𝔚' h 𝔚
  exact (OModulePresheaf.H0_eq_bot_and_subsingleton_HSucc_iff_of_ofModules (Φ ≫ π') π N 𝔚).mp h1

theorem van_any_cover {R : Type u} [CommRing R] {P : Scheme.{u}} (π : P ⟶ Spec (.of R)) [IsSeparated π]
    (N : P.Modules) (hN : Scheme.Modules.IsInvertible N) (𝔚' : P.OrderedAffineCover)
    (h : (ofModules π N).H0 𝔚' = ⊥ ∧ ∀ j : ℕ, Subsingleton ((ofModules π N).HSucc 𝔚' j))
    (𝔚 : P.OrderedAffineCover) :
    (ofModules π N).H0 𝔚 = ⊥ ∧ ∀ j : ℕ, Subsingleton ((ofModules π N).HSucc 𝔚 j) :=
  van_transfer π π (𝟙 P) N hN N ((Scheme.Modules.pullbackId P).app N).symm 𝔚' h 𝔚

theorem flat_baseChange_inter {k : Type u} [Field k] {X : Scheme.{u}} (π : X ⟶ Spec (.of k)) [IsSeparated π]
    (𝒰 : X.OrderedAffineCover) (B : Type u) [CommRing B] [Algebra k B] (i : ℕ) (s : (𝒰.baseChange π B).Idx i) :
    letI := algebraOfHom (pullback.snd π (specMap k B)) ((𝒰.baseChange π B).inter s)
    Module.Flat B Γ(pullback π (specMap k B), (𝒰.baseChange π B).inter s) := by
  letI i1 := algebraOfHom π (𝒰.inter s)
  letI i2 := algebraOfHom (pullback.snd π (specMap k B)) ((𝒰.baseChange π B).inter s)
  obtain ⟨σ, -, hσ⟩ := Scheme.OrderedAffineCover.exists_ringEquiv_tensor_sections_baseChange_inter π 𝒰 B s
  have hlin : ∀ (b : B) (x : B ⊗[k] Γ(X, 𝒰.inter s)), σ (b • x) = b • σ x := by
    intro b x
    rw [Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      map_mul, hσ, ← Algebra.smul_def]
  let e : (B ⊗[k] Γ(X, 𝒰.inter s)) ≃ₗ[B] Γ(pullback π (specMap k B), (𝒰.baseChange π B).inter s) :=
    { toFun := σ, map_add' := fun x y => map_add σ x y, map_smul' := hlin, invFun := σ.symm,
      left_inv := σ.left_inv, right_inv := σ.right_inv }
  haveI : Module.Flat k Γ(X, 𝒰.inter s) := inferInstance
  exact Module.Flat.of_linearEquiv e.symm

theorem fromSpec_comp_eq_specMap {k : Type u} [CommRing k] {X : Scheme.{u}} (π : X ⟶ Spec (.of k))
    (V : X.Opens) (hV : IsAffineOpen V) :
    letI := algebraOfHom π V
    hV.fromSpec ≫ π = specMap k Γ(X, V) := by
  letI := algebraOfHom π V
  have h1 := IsAffineOpen.SpecMap_appLE_fromSpec π (isAffineOpen_top _) hV (le_top : V ≤ π ⁻¹ᵁ ⊤)
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp] at h1
  rw [← h1]
  rfl

theorem P6w {k : Type u} [Field k] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of k))
    (B : Type u) [CommRing B] [Algebra k B] (i : Spec (CommRingCat.of B) ⟶ A)
    (g : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of k)) (hg : i ≫ f = g)
    (hi : g = Spec.map (CommRingCat.ofHom (algebraMap k B)))
    (𝔪 : Ideal B) [𝔪.IsMaximal] (χ : B →ₐ[k] k) (hχ : ∀ b : B, b ∈ 𝔪 ↔ χ b = 0) :
    ∃ (Φ : A ⟶ pullback (pullback.snd f g) (Scheme.TwoAffineOpenCover.specMap B (B ⧸ 𝔪))),
      IsIso Φ ∧
      Φ ≫ pullback.fst (pullback.snd f g) (Scheme.TwoAffineOpenCover.specMap B (B ⧸ 𝔪)) ≫ pullback.fst f g = 𝟙 A ∧
      Φ ≫ pullback.fst (pullback.snd f g) (Scheme.TwoAffineOpenCover.specMap B (B ⧸ 𝔪)) ≫ pullback.snd f g =
        f ≫ Spec.map (CommRingCat.ofHom χ.toRingHom) ∧
      Φ ≫ pullback.snd (pullback.snd f g) (Scheme.TwoAffineOpenCover.specMap B (B ⧸ 𝔪)) =
        f ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.lift 𝔪 χ.toRingHom (fun b hb => (hχ b).mp hb))) ∧
      ∀ N : (pullback f f).Modules,
        Nonempty ((Scheme.Modules.pullback Φ).obj
          ((Scheme.Modules.pullback (pullback.fst (pullback.snd f g) (Scheme.TwoAffineOpenCover.specMap B (B ⧸ 𝔪)))).obj
            ((Scheme.Modules.pullback
              (pullback.lift (pullback.fst f g) (pullback.snd f g ≫ i)
                (by rw [Category.assoc, hg]; exact pullback.condition))).obj N)) ≅
          (Scheme.Modules.pullback
            (pullback.lift (𝟙 A) (f ≫ Spec.map (CommRingCat.ofHom χ.toRingHom) ≫ i)
              (by rw [Category.id_comp, Category.assoc, Category.assoc, hg, hi, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
                    show χ.toRingHom.comp (algebraMap k B) = RingHom.id k from RingHom.ext fun x => χ.commutes x,
                    CommRingCat.ofHom_id, Spec.map_id, Category.comp_id]))).obj N) := by
  subst hg
  exact Scheme.exists_iso_pullback_snd_specMap_quotient_comp_fst_fst_eq_id f B i hi 𝔪 χ hχ

theorem nonempty_orderedAffineCover (X : Scheme.{u}) [CompactSpace X] : Nonempty X.OrderedAffineCover := by
  classical
  let 𝒱 := X.affineCover.finiteSubcover
  letI : LinearOrder 𝒱.I₀ := LinearOrder.lift' (Fintype.equivFin 𝒱.I₀) (Fintype.equivFin 𝒱.I₀).injective
  exact ⟨Scheme.OrderedAffineCover.mk (ι := 𝒱.I₀) (U := fun j => (𝒱.f j).opensRange)
    (isAffineOpen := fun j => isAffineOpen_opensRange (𝒱.f j)) (iSup_eq_top := 𝒱.iSup_opensRange)⟩

noncomputable def dualTensorIso {X : Scheme.{u}} {L : X.Modules} (hL : Scheme.Modules.IsInvertible L) :
    Scheme.Modules.dual L ⊗ L ≅ 𝟙_ X.Modules :=
  β_ _ _ ≪≫ (hL.dual_monoidalV2).2.some

noncomputable def isoOfTensorDualIsoUnit {X : Scheme.{u}} (T L : X.Modules) (hL : Scheme.Modules.IsInvertible L)
    (e : T ⊗ Scheme.Modules.dual L ≅ 𝟙_ X.Modules) : T ≅ L :=
  (ρ_ T).symm ≪≫ whiskerLeftIso T (dualTensorIso hL).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso e L ≪≫ λ_ L

noncomputable def isoOfTensorDualTensorDualIsoUnit {X : Scheme.{u}} (T L M : X.Modules)
    (hL : Scheme.Modules.IsInvertible L) (hM : Scheme.Modules.IsInvertible M)
    (e : (T ⊗ Scheme.Modules.dual L) ⊗ Scheme.Modules.dual M ≅ 𝟙_ X.Modules) : M ⊗ L ≅ T :=
  whiskerRightIso (isoOfTensorDualIsoUnit _ M hM e).symm L ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso T (dualTensorIso hL) ≪≫ ρ_ T

section Slices

variable {k : Type} [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
  (L : RelativeGroupLaw k f)

noncomputable def rightSlice (y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) : A ⟶ pullback f f :=
  pullback.lift (𝟙 A) (f ≫ y.1) (by rw [Category.id_comp, Category.assoc, y.2, Category.comp_id])

noncomputable def lslice (y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) : A ⟶ pullback f f :=
  pullback.lift (f ≫ y.1) (𝟙 A) (by rw [Category.assoc, y.2, Category.comp_id, Category.id_comp])

omit [IsAlgClosed k] in
theorem rightSlice_fst (y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) : rightSlice f y ≫ pullback.fst f f = 𝟙 A :=
  pullback.lift_fst _ _ _

omit [IsAlgClosed k] in
theorem rightSlice_snd (y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) : rightSlice f y ≫ pullback.snd f f = f ≫ y.1 :=
  pullback.lift_snd _ _ _

omit [IsAlgClosed k] in
theorem leftSlice_fst (y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) : lslice f y ≫ pullback.fst f f = f ≫ y.1 :=
  pullback.lift_fst _ _ _

omit [IsAlgClosed k] in
theorem leftSlice_snd (y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) : lslice f y ≫ pullback.snd f f = 𝟙 A :=
  pullback.lift_snd _ _ _

omit [IsAlgClosed k] in
theorem rightSlice_symmetry (y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) :
    rightSlice f y ≫ (pullbackSymmetry f f).hom = lslice f y := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullbackSymmetry_hom_comp_fst, rightSlice_snd, leftSlice_fst]
  · rw [Category.assoc, pullbackSymmetry_hom_comp_snd, rightSlice_fst, leftSlice_snd]

theorem nonempty_rightSlice_mumfordBundle_iso (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    (y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) :
    Nonempty ((Scheme.Modules.pullback (rightSlice f y)).obj (mumfordBundle f L 𝓛) ≅
      (Scheme.Modules.pullback (L.translate y)).obj 𝓛 ⊗ Scheme.Modules.dual 𝓛) := by
  obtain ⟨e1⟩ := nonempty_pullback_sliceAt_mumfordBundle_iso_pullback_fst_translate_tensor_dual k f L 𝓛 h𝓛 y
  let τ : A ⟶ pullback f (𝟙 (Spec (CommRingCat.of k))) := pullback.lift (𝟙 A) f (by simp)
  have hτ : τ ≫ sliceAt f y = rightSlice f y := by
    apply pullback.hom_ext
    · rw [Category.assoc, sliceAt, pullback.lift_fst, pullback.lift_fst, rightSlice_fst]
    · rw [Category.assoc, sliceAt, pullback.lift_snd, ← Category.assoc, pullback.lift_snd, rightSlice_snd]
  have hτ1 : τ ≫ pullback.fst f (𝟙 _) = 𝟙 A := pullback.lift_fst _ _ _
  exact ⟨pullbackCompIso' τ (sliceAt f y) (rightSlice f y) hτ _ ≪≫ (Scheme.Modules.pullback τ).mapIso e1 ≪≫
    (pullbackCompIso' τ (pullback.fst f (𝟙 _)) (𝟙 A) hτ1 _).symm ≪≫ (Scheme.Modules.pullbackId A).app _⟩

theorem nonempty_rightSlice_iso (𝓛 M : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    (y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) :
    Nonempty ((Scheme.Modules.pullback (rightSlice f y)).obj
        (mumfordBundle f L 𝓛 ⊗ (Scheme.Modules.pullback (pullback.fst f f)).obj (Scheme.Modules.dual M)) ≅
      ((Scheme.Modules.pullback (L.translate y)).obj 𝓛 ⊗ Scheme.Modules.dual 𝓛) ⊗ Scheme.Modules.dual M) := by
  obtain ⟨e1⟩ := nonempty_rightSlice_mumfordBundle_iso f L 𝓛 h𝓛 y
  have e2 : (Scheme.Modules.pullback (rightSlice f y)).obj
      ((Scheme.Modules.pullback (pullback.fst f f)).obj (Scheme.Modules.dual M)) ≅ Scheme.Modules.dual M :=
    (pullbackCompIso' (rightSlice f y) (pullback.fst f f) (𝟙 A) (rightSlice_fst f y) _).symm ≪≫
      (Scheme.Modules.pullbackId A).app _
  exact ⟨Scheme.Modules.pullbackTensorObjIso _ _ _ ≪≫ (whiskerRightIso e1 _) ≪≫ whiskerLeftIso _ e2⟩

theorem nonempty_leftSlice_iso (hc : L.IsCommutative) (𝓛 M : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    (hM : Scheme.Modules.IsInvertible M) (y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) :
    Nonempty ((Scheme.Modules.pullback (lslice f y)).obj
        (mumfordBundle f L 𝓛 ⊗ (Scheme.Modules.pullback (pullback.fst f f)).obj (Scheme.Modules.dual M)) ≅
      (Scheme.Modules.pullback (L.translate y)).obj 𝓛 ⊗ Scheme.Modules.dual 𝓛) := by
  obtain ⟨e1⟩ := nonempty_pullback_leftSlice_mumfordBundle_iso_pullback_translate_tensor_dual k f L hc 𝓛 h𝓛 y
  obtain ⟨e3⟩ := Scheme.Modules.nonempty_pullback_comp_point_iso_unit f y.1
    (by rw [y.2]) (Scheme.Modules.dual M) (hM.dual_monoidalV2).1
  have e2 : (Scheme.Modules.pullback (lslice f y)).obj
      ((Scheme.Modules.pullback (pullback.fst f f)).obj (Scheme.Modules.dual M)) ≅ 𝟙_ A.Modules :=
    (pullbackCompIso' (lslice f y) (pullback.fst f f) (f ≫ y.1) (leftSlice_fst f y) _).symm ≪≫ e3
  exact ⟨Scheme.Modules.pullbackTensorObjIso _ _ _ ≪≫ (whiskerRightIso e1 _) ≪≫ whiskerLeftIso _ e2 ≪≫ ρ_ _⟩

end Slices

section Points

variable {k : Type} [Field k]

noncomputable def resEquiv (k : Type) [Field k] : k ≃+* IsLocalRing.ResidueField k :=
  RingEquiv.ofBijective (IsLocalRing.residue k)
    ⟨(RingHom.injective_iff_ker_eq_bot _).mpr (IsLocalRing.ker_residue.trans IsLocalRing.maximalIdeal_eq_bot),
      IsLocalRing.residue_surjective⟩

theorem exists_algHom_of_isMaximal [IsAlgClosed k] {B : Type} [CommRing B] [Algebra k B] [Algebra.FiniteType k B]
    (𝔪 : Ideal B) [𝔪.IsMaximal] : ∃ χ : B →ₐ[k] k, ∀ b : B, b ∈ 𝔪 ↔ χ b = 0 := by
  haveI : IsAlgClosed (IsLocalRing.ResidueField k) := IsAlgClosed.of_ringEquiv k _ (resEquiv k)
  obtain ⟨ψ, hψ⟩ := IsLocalRing.exists_algHom_residueField_ker_eq_of_isMaximal_of_finiteType (A := k) 𝔪
    (by rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.map_bot]; exact bot_le)
  let χ : B →ₐ[k] k :=
    { toRingHom := (resEquiv k).symm.toRingHom.comp ψ.toRingHom
      commutes' := fun a => by
        change (resEquiv k).symm (ψ (algebraMap k B a)) = a
        rw [ψ.commutes, IsLocalRing.ResidueField.algebraMap_eq]
        exact (resEquiv k).symm_apply_apply a }
  refine ⟨χ, fun b => ?_⟩
  change b ∈ 𝔪 ↔ (resEquiv k).symm (ψ b) = 0
  rw [← hψ, RingHom.mem_ker, map_eq_zero_iff _ (resEquiv k).symm.injective]
  rfl

variable {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))

noncomputable def pt (y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) : A := y.1.base default

theorem range_eq_pt (y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) :
    Set.range y.1.base = {pt f y} := Set.range_unique

theorem isClosed_pt [IsSeparated f] (y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) :
    IsClosed ({pt f y} : Set A) := by
  have : IsClosedImmersion (y.1 ≫ f) := by rw [y.2]; infer_instance
  haveI : IsClosedImmersion y.1 := IsClosedImmersion.of_comp y.1 f
  rw [← range_eq_pt]
  exact y.1.isClosedEmbedding.isClosed_range

noncomputable def ptOfAlgHom (V : A.Opens) (hV : IsAffineOpen V)
    (χ : letI := algebraOfHom f V; Γ(A, V) →ₐ[k] k) : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f :=
  letI := algebraOfHom f V
  ⟨Spec.map (CommRingCat.ofHom χ.toRingHom) ≫ hV.fromSpec, by
    rw [Category.assoc, fromSpec_comp_eq_specMap f V hV, specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      show χ.toRingHom.comp (algebraMap k Γ(A, V)) = RingHom.id k from RingHom.ext fun x => χ.commutes x,
      CommRingCat.ofHom_id, Spec.map_id]⟩

theorem pt_ptOfAlgHom_mem (V : A.Opens) (hV : IsAffineOpen V)
    (χ : letI := algebraOfHom f V; Γ(A, V) →ₐ[k] k) : pt f (ptOfAlgHom f V hV χ) ∈ (V : Set A) := by
  rw [← hV.range_fromSpec]
  exact ⟨_, rfl⟩

end Points

section Engine

variable {k : Type} [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))

noncomputable def gV (V : A.Opens) (hV : IsAffineOpen V) :
    letI := algebraOfHom f V
    pullback f (specMap k Γ(A, V)) ⟶ pullback f f :=
  letI := algebraOfHom f V
  pullback.lift (pullback.fst f (specMap k Γ(A, V))) (pullback.snd f (specMap k Γ(A, V)) ≫ hV.fromSpec)
    (by rw [Category.assoc, fromSpec_comp_eq_specMap f V hV]; exact pullback.condition)

omit [IsAlgClosed k] in
theorem isOpenImmersion_and_range_gV_of_isAffineOpen (V : A.Opens) (hV : IsAffineOpen V) :
    letI := algebraOfHom f V
    IsOpenImmersion (gV f V hV) ∧
      Set.range (gV f V hV).base = (((pullback.snd f f) ⁻¹ᵁ V : (pullback f f).Opens) : Set ↑(pullback f f)) := by
  letI := algebraOfHom f V
  obtain ⟨g', hpb, hfst⟩ := Scheme.TwoAffineOpenCover.exists_isPullback_snd_specMap_algebraOfHom f f V hV
  have hg' : g' = gV f V hV := by
    apply pullback.hom_ext
    · rw [hfst, gV, pullback.lift_fst]
    · rw [gV, pullback.lift_snd]; exact hpb.w
  rw [← hg']
  refine ⟨MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb.flip inferInstance, ?_⟩
  have hs : Function.Surjective hpb.isoPullback.hom := hpb.isoPullback.hom.homeomorph.surjective
  rw [← hpb.isoPullback_hom_fst, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    Set.range_eq_univ.mpr hs, Set.image_univ]
  change Set.range (pullback.fst (pullback.snd f f) hV.fromSpec).base = _
  rw [IsOpenImmersion.range_pullbackFst, IsAffineOpen.opensRange_fromSpec]

theorem engine [IsProper f] (𝒰A : A.OrderedAffineCover) (N : (pullback f f).Modules) (hN : Scheme.Modules.IsInvertible N)
    (V : A.Opens) (hV : IsAffineOpen V)
    (exists_place_above₆ : ∀ y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f, pt f y ∈ (V : Set A) →
      ∃ X : A.Modules, Scheme.Modules.IsInvertible X ∧
        ((ofModules f X).H0 𝒰A = ⊥ ∧ ∀ j : ℕ, Subsingleton ((ofModules f X).HSucc 𝒰A j)) ∧
        Nonempty ((Scheme.Modules.pullback (rightSlice f y)).obj N ≅ X)) :
    letI := algebraOfHom f V
    (ofModules (pullback.snd f (specMap k Γ(A, V))) ((Scheme.Modules.pullback (gV f V hV)).obj N)).H0
        (𝒰A.baseChange f Γ(A, V)) = ⊥ ∧
      ∀ j : ℕ, Subsingleton ((ofModules (pullback.snd f (specMap k Γ(A, V)))
        ((Scheme.Modules.pullback (gV f V hV)).obj N)).HSucc (𝒰A.baseChange f Γ(A, V)) j) := by
  letI := algebraOfHom f V
  haveI : Algebra.FiniteType k Γ(A, V) := Scheme.TwoAffineOpenCover.finiteType_algebraOfHom f V hV
  haveI : IsNoetherianRing Γ(A, V) := Algebra.FiniteType.isNoetherianRing k _
  have hNV : Scheme.Modules.IsInvertible ((Scheme.Modules.pullback (gV f V hV)).obj N) := hN.pullback _
  refine OModulePresheaf.H0_eq_bot_and_subsingleton_HSucc_of_forall_isMaximal_baseChange_quotient
    (pullback.snd f (specMap k Γ(A, V))) (𝒰A.baseChange f Γ(A, V)) (fun i s => flat_baseChange_inter f 𝒰A Γ(A, V) i s)
    _ hNV (OModulePresheaf.cechFinite_ofModules_of_locallyTrivial _ _ hNV.exists_trivialization _) ?_
  intro 𝔪 h𝔪
  haveI := h𝔪
  obtain ⟨χ, hχ⟩ := exists_algHom_of_isMaximal (k := k) 𝔪

  obtain ⟨X, hX, hvan, ⟨eX⟩⟩ := exists_place_above₆ (ptOfAlgHom f V hV χ) (pt_ptOfAlgHom_mem f V hV χ)

  obtain ⟨Φ, hΦ, -, -, -, hmod⟩ := P6w f Γ(A, V) hV.fromSpec (specMap k Γ(A, V)) (fromSpec_comp_eq_specMap f V hV)
    rfl 𝔪 χ hχ
  haveI := hΦ
  obtain ⟨eΦ⟩ := hmod N
  exact van_transfer _ f (inv Φ) X hX _ (isoPullbackInv Φ _ X (eΦ ≪≫ eX)) 𝒰A hvan _

end Engine

section Restrict

theorem van_restrict {R R' : Type u} [CommRing R] [CommRing R'] {P Q : Scheme.{u}}
    (π : P ⟶ Spec (.of R)) (ϖ : Q ⟶ Spec (.of R')) [IsSeparated ϖ] (g : Q ⟶ P) [IsOpenImmersion g]
    (U : P.Opens) (hU : Set.range g.base = (U : Set P)) (N : P.Modules) (hN : Scheme.Modules.IsInvertible N)
    (𝔚Q : Q.OrderedAffineCover)
    (h : (ofModules ϖ ((Scheme.Modules.pullback g).obj N)).H0 𝔚Q = ⊥ ∧
      ∀ j : ℕ, Subsingleton ((ofModules ϖ ((Scheme.Modules.pullback g).obj N)).HSucc 𝔚Q j))
    (𝔚 : (U : Scheme.{u}).OrderedAffineCover) :
    (ofModules (U.ι ≫ π) (N.restrict U.ι)).H0 𝔚 = ⊥ ∧
      ∀ j : ℕ, Subsingleton ((ofModules (U.ι ≫ π) (N.restrict U.ι)).HSucc 𝔚 j) := by
  let e : (U : Scheme.{u}) ≅ Q := IsOpenImmersion.isoOfRangeEq U.ι g (by rw [Scheme.Opens.range_ι, hU])
  have he : e.hom ≫ g = U.ι := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have em : N.restrict U.ι ≅ (Scheme.Modules.pullback e.hom).obj ((Scheme.Modules.pullback g).obj N) :=
    restrictIsoPullback N U.ι ≪≫ pullbackCompIso' e.hom g U.ι he N
  exact van_transfer (U.ι ≫ π) ϖ e.hom _ (hN.pullback g) _ em 𝔚Q h 𝔚

theorem exists_van_restrict {R R' : Type u} [CommRing R] [CommRing R'] {P Q : Scheme.{u}}
    (π : P ⟶ Spec (.of R)) (ϖ : Q ⟶ Spec (.of R')) [IsSeparated ϖ] (g : Q ⟶ P) [IsOpenImmersion g]
    (U : P.Opens) (hU : Set.range g.base = (U : Set P)) (N : P.Modules) (hN : Scheme.Modules.IsInvertible N)
    (𝔚Q : Q.OrderedAffineCover)
    (h : (ofModules ϖ ((Scheme.Modules.pullback g).obj N)).H0 𝔚Q = ⊥ ∧
      ∀ j : ℕ, Subsingleton ((ofModules ϖ ((Scheme.Modules.pullback g).obj N)).HSucc 𝔚Q j)) :
    ∃ 𝔚 : (U : Scheme.{u}).OrderedAffineCover, (ofModules (U.ι ≫ π) (N.restrict U.ι)).H0 𝔚 = ⊥ ∧
      ∀ j : ℕ, Subsingleton ((ofModules (U.ι ≫ π) (N.restrict U.ι)).HSucc 𝔚 j) := by
  let e : (U : Scheme.{u}) ≅ Q := IsOpenImmersion.isoOfRangeEq U.ι g (by rw [Scheme.Opens.range_ι, hU])
  exact ⟨coverComap e.hom 𝔚Q, van_restrict π ϖ g U hU N hN 𝔚Q h _⟩

theorem van_of_restrict {R R' : Type u} [CommRing R] [CommRing R'] {P Q : Scheme.{u}}
    (π : P ⟶ Spec (.of R)) [IsSeparated π] (ϖ : Q ⟶ Spec (.of R')) (g : Q ⟶ P) [IsOpenImmersion g]
    (U : P.Opens) (hU : Set.range g.base = (U : Set P)) (N : P.Modules) (hN : Scheme.Modules.IsInvertible N)
    (h : ∀ 𝔚 : (U : Scheme.{u}).OrderedAffineCover, (ofModules (U.ι ≫ π) (N.restrict U.ι)).H0 𝔚 = ⊥ ∧
      ∀ j : ℕ, Subsingleton ((ofModules (U.ι ≫ π) (N.restrict U.ι)).HSucc 𝔚 j))
    (𝔚Q : Q.OrderedAffineCover) :
    (ofModules ϖ ((Scheme.Modules.pullback g).obj N)).H0 𝔚Q = ⊥ ∧
      ∀ j : ℕ, Subsingleton ((ofModules ϖ ((Scheme.Modules.pullback g).obj N)).HSucc 𝔚Q j) := by
  let e : (U : Scheme.{u}) ≅ Q := IsOpenImmersion.isoOfRangeEq U.ι g (by rw [Scheme.Opens.range_ι, hU])
  have he : e.inv ≫ U.ι = g := IsOpenImmersion.isoOfRangeEq_inv_fac _ _ _
  have em : (Scheme.Modules.pullback g).obj N ≅ (Scheme.Modules.pullback e.inv).obj (N.restrict U.ι) :=
    pullbackCompIso' e.inv U.ι g he N ≪≫ (Scheme.Modules.pullback e.inv).mapIso (restrictIsoPullback N U.ι).symm
  haveI : IsSeparated (U.ι ≫ π) := inferInstance
  exact van_transfer ϖ (U.ι ≫ π) e.inv _ (isInvertible_of_iso (restrictIsoPullback N U.ι).symm (hN.pullback _)) _ em
    (coverComap e.hom 𝔚Q) (h _) 𝔚Q

end Restrict

end L4Asm

p2m_open "AlgebraicGeometry.OModulePresheaf~tensor~ker" in open L4Asm _root_.AlgebraicGeometry.Scheme.TwoAffineOpenCover in
theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f) (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) (hK : (kernelPts f L 𝓛).Finite)
    (M : A.Modules) (hM : InPicZero f L M) :
    ∃ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f,
      Nonempty (M ⊗ 𝓛 ≅ (Scheme.Modules.pullback (L.translate x)).obj 𝓛) := by
  classical
  by_contra hneg
  rw [not_exists] at hneg
  haveI hPr : IsProper f := hA.proper

  haveI : CompactSpace ↑A := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨𝒰A⟩ := nonempty_orderedAffineCover A
  haveI : CompactSpace ↑(pullback f f) := QuasiCompact.compactSpace_of_compactSpace (pullback.fst f f ≫ f)
  obtain ⟨𝔛⟩ := nonempty_orderedAffineCover (pullback f f)
  have hAA : ∀ i j, IsAffineOpen (𝒰A.U i ⊓ 𝒰A.U j) := fun i j =>
    Scheme.OrderedAffineCover.isAffineOpen_inf_of_isSeparated f (𝒰A.isAffineOpen i) (𝒰A.isAffineOpen j)

  have hMi : Scheme.Modules.IsInvertible M := hM.1
  have hMd : Scheme.Modules.IsInvertible (Scheme.Modules.dual M) := (hMi.dual_monoidalV2).1
  have h𝓛d : Scheme.Modules.IsInvertible (Scheme.Modules.dual 𝓛) := (h𝓛.dual_monoidalV2).1
  have hΛ : Scheme.Modules.IsInvertible (mumfordBundle f L 𝓛) :=
    (h𝓛.pullback _).tensor_monoidalV2 ((h𝓛d.pullback _).tensor_monoidalV2 (h𝓛d.pullback _))

  obtain ⟨N₀, ⟨eN₀⟩⟩ : ∃ N₀ : (pullback f f).Modules,
      Nonempty (N₀ ≅ mumfordBundle f L 𝓛 ⊗ (Scheme.Modules.pullback (pullback.fst f f)).obj (Scheme.Modules.dual M)) :=
    ⟨_, ⟨Iso.refl _⟩⟩
  have hN₀ : Scheme.Modules.IsInvertible N₀ := isInvertible_of_iso eN₀.symm (hΛ.tensor_monoidalV2 (hMd.pullback _))

  have hR₀ : ∀ y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f, pt f y ∈ ((⊤ : A.Opens) : Set A) →
      ∃ X : A.Modules, Scheme.Modules.IsInvertible X ∧
        ((ofModules f X).H0 𝒰A = ⊥ ∧ ∀ j : ℕ, Subsingleton ((ofModules f X).HSucc 𝒰A j)) ∧
        Nonempty ((Scheme.Modules.pullback (rightSlice f y)).obj N₀ ≅ X) := by
    intro y _
    obtain ⟨e1⟩ := nonempty_rightSlice_iso f L 𝓛 M h𝓛 y
    have hPic : InPicZero f L (((Scheme.Modules.pullback (L.translate y)).obj 𝓛 ⊗ Scheme.Modules.dual 𝓛) ⊗
        Scheme.Modules.dual M) :=
      InPicZero.tensor k f L (inPicZero_pullback_translate_tensor_dual k f L hc hA 𝓛 h𝓛 y) (InPicZero.dual k f L hM)
    have hne : ¬ Nonempty ((((Scheme.Modules.pullback (L.translate y)).obj 𝓛 ⊗ Scheme.Modules.dual 𝓛) ⊗
        Scheme.Modules.dual M) ≅ 𝟙_ A.Modules) := by
      rintro ⟨e⟩
      exact hneg y ⟨isoOfTensorDualTensorDualIsoUnit _ 𝓛 M h𝓛 hMi e⟩
    exact ⟨_, hPic.1, H0_eq_bot_and_subsingleton_HSucc_of_inPicZero_of_not_iso_unit k f L hc hA _ hPic hne 𝒰A,
      ⟨(Scheme.Modules.pullback (rightSlice f y)).mapIso eN₀ ≪≫ e1⟩⟩

  have hVanP : ∀ 𝔚 : (pullback f f).OrderedAffineCover, (ofModules (pullback.fst f f ≫ f) N₀).H0 𝔚 = ⊥ ∧
      ∀ j : ℕ, Subsingleton ((ofModules (pullback.fst f f ≫ f) N₀).HSucc 𝔚 j) := by
    refine OModulePresheaf.H0_eq_bot_and_subsingleton_HSucc_of_forall_idx_preimage_of_isAffineOpen_inf
      (pullback.fst f f ≫ f) (pullback.snd f f) 𝒰A hAA N₀
      (OModulePresheaf.isQuasicoherent_ofModules_of_locallyTrivial _ _ hN₀.exists_trivialization) ?_
    intro i s
    have hW : IsAffineOpen (𝒰A.inter s) := 𝒰A.isAffineOpen_inter f s
    have hg := isOpenImmersion_and_range_gV_of_isAffineOpen f (𝒰A.inter s) hW
    haveI := hg.1
    exact exists_van_restrict (pullback.fst f f ≫ f) _ (gV f (𝒰A.inter s) hW) _ hg.2 N₀ hN₀ _
      (engine f 𝒰A N₀ hN₀ (𝒰A.inter s) hW (fun y _ => hR₀ y trivial))

  obtain ⟨N₁, ⟨eN₁⟩⟩ : ∃ N₁ : (pullback f f).Modules,
      Nonempty (N₁ ≅ (Scheme.Modules.pullback (pullbackSymmetry f f).hom).obj N₀) := ⟨_, ⟨Iso.refl _⟩⟩
  have hN₁ : Scheme.Modules.IsInvertible N₁ := isInvertible_of_iso eN₁.symm (hN₀.pullback _)
  have hVanP₁ : ∀ 𝔚 : (pullback f f).OrderedAffineCover, (ofModules (pullback.fst f f ≫ f) N₁).H0 𝔚 = ⊥ ∧
      ∀ j : ℕ, Subsingleton ((ofModules (pullback.fst f f ≫ f) N₁).HSucc 𝔚 j) := fun 𝔚 =>
    van_transfer (pullback.fst f f ≫ f) (pullback.fst f f ≫ f) (pullbackSymmetry f f).hom N₀ hN₀ N₁ eN₁ 𝔛 (hVanP 𝔛) 𝔚
  have hR₁ : ∀ y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f,
      Nonempty ((Scheme.Modules.pullback (rightSlice f y)).obj N₁ ≅
        (Scheme.Modules.pullback (L.translate y)).obj 𝓛 ⊗ Scheme.Modules.dual 𝓛) := by
    intro y
    obtain ⟨e1⟩ := nonempty_leftSlice_iso f L hc 𝓛 M h𝓛 hMi y
    exact ⟨(Scheme.Modules.pullback (rightSlice f y)).mapIso eN₁ ≪≫
      (pullbackCompIso' (rightSlice f y) (pullbackSymmetry f f).hom (lslice f y) (rightSlice_symmetry f y) N₀).symm ≪≫
      (Scheme.Modules.pullback (lslice f y)).mapIso eN₀ ≪≫ e1⟩
  have hY : ∀ y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f, y ∉ kernelPts f L 𝓛 →
      ∃ X : A.Modules, Scheme.Modules.IsInvertible X ∧
        ((ofModules f X).H0 𝒰A = ⊥ ∧ ∀ j : ℕ, Subsingleton ((ofModules f X).HSucc 𝒰A j)) ∧
        Nonempty ((Scheme.Modules.pullback (rightSlice f y)).obj N₁ ≅ X) := by
    intro y hy
    have hPic := inPicZero_pullback_translate_tensor_dual k f L hc hA 𝓛 h𝓛 y
    have hne : ¬ Nonempty (((Scheme.Modules.pullback (L.translate y)).obj 𝓛 ⊗ Scheme.Modules.dual 𝓛) ≅ 𝟙_ A.Modules) := by
      rintro ⟨e⟩
      exact hy ((mem_kernelPts_iff_nonempty_pullback_translate_iso k f L 𝓛 y).mpr ⟨isoOfTensorDualIsoUnit _ 𝓛 h𝓛 e⟩)
    exact ⟨_, hPic.1, H0_eq_bot_and_subsingleton_HSucc_of_inPicZero_of_not_iso_unit k f L hc hA _ hPic hne 𝒰A, hR₁ y⟩

  let e₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f := L.one (𝟙 _)
  obtain ⟨S, hS⟩ : ∃ S : Set A, S = (pt f '' kernelPts f L 𝓛) \ {pt f e₀} := ⟨_, rfl⟩
  have hSfin : S.Finite := by rw [hS]; exact (hK.image _).diff
  have hScl : ∀ s ∈ S, IsClosed ({s} : Set A) := by
    rw [hS]; rintro s ⟨⟨y, -, rfl⟩, -⟩; exact isClosed_pt f y
  obtain ⟨V, hV, heV, hVS⟩ := Scheme.exists_isAffineOpen_mem_disjoint_of_finite_of_isClosed S hSfin hScl (pt f e₀)
    (by rw [hS]; exact fun h => h.2 rfl)
  let O : A.Opens := ⟨{pt f e₀}ᶜ, (isClosed_pt f e₀).isOpen_compl⟩
  have hOV : O ⊔ V = ⊤ := by
    refine top_le_iff.mp fun a _ => TopologicalSpace.Opens.mem_sup.mpr ?_
    by_cases ha : a = pt f e₀
    · exact Or.inr (ha ▸ heV)
    · exact Or.inl ha
  have hkey : ∀ y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f,
      pt f y ∈ ((O ⊓ V : A.Opens) : Set A) → y ∉ kernelPts f L 𝓛 := by
    intro y h1 h3
    exact (Set.disjoint_left.mp hVS) h1.2 (hS ▸ ⟨⟨y, h3, rfl⟩, h1.1⟩)

  haveI : IsLocallyNoetherian A := LocallyOfFiniteType.isLocallyNoetherian f
  haveI : IsNoetherian A := {}
  haveI : CompactSpace ↑((O ⊓ V : A.Opens) : Scheme.{0}) :=
    (inferInstance : TopologicalSpace.NoetherianSpace ((O ⊓ V : A.Opens) : Set A)).compactSpace
  obtain ⟨𝒱⟩ := nonempty_orderedAffineCover ((O ⊓ V : A.Opens) : Scheme.{0})
  haveI : IsSeparated ((O ⊓ V).ι ≫ f) := inferInstance
  have hVVV : ∀ i j, IsAffineOpen (𝒱.U i ⊓ 𝒱.U j) := fun i j =>
    Scheme.OrderedAffineCover.isAffineOpen_inf_of_isSeparated ((O ⊓ V).ι ≫ f) (𝒱.isAffineOpen i) (𝒱.isAffineOpen j)

  set q := pullback.snd f f with hq
  set πP := pullback.fst f f ≫ f with hπP
  have hN₁q : (ofModules πP N₁).IsQuasicoherent :=
    OModulePresheaf.isQuasicoherent_ofModules_of_locallyTrivial _ _ hN₁.exists_trivialization
  have hW : ∀ 𝔚 : ((q ⁻¹ᵁ O ⊓ q ⁻¹ᵁ V : (pullback f f).Opens) : Scheme.{0}).OrderedAffineCover,
      (ofModules ((q ⁻¹ᵁ O ⊓ q ⁻¹ᵁ V).ι ≫ πP) (N₁.restrict (q ⁻¹ᵁ O ⊓ q ⁻¹ᵁ V).ι)).H0 𝔚 = ⊥ ∧
      ∀ j : ℕ, Subsingleton ((ofModules ((q ⁻¹ᵁ O ⊓ q ⁻¹ᵁ V).ι ≫ πP) (N₁.restrict (q ⁻¹ᵁ O ⊓ q ⁻¹ᵁ V).ι)).HSucc 𝔚 j) := by
    change ∀ 𝔚 : ((q ⁻¹ᵁ (O ⊓ V) : (pullback f f).Opens) : Scheme.{0}).OrderedAffineCover,
      (ofModules ((q ⁻¹ᵁ (O ⊓ V)).ι ≫ πP) (N₁.restrict (q ⁻¹ᵁ (O ⊓ V)).ι)).H0 𝔚 = ⊥ ∧
      ∀ j : ℕ, Subsingleton ((ofModules ((q ⁻¹ᵁ (O ⊓ V)).ι ≫ πP) (N₁.restrict (q ⁻¹ᵁ (O ⊓ V)).ι)).HSucc 𝔚 j)
    have hN₁r : Scheme.Modules.IsInvertible (N₁.restrict (q ⁻¹ᵁ (O ⊓ V)).ι) :=
      isInvertible_of_iso (restrictIsoPullback N₁ _).symm (hN₁.pullback _)
    haveI : IsSeparated ((q ⁻¹ᵁ (O ⊓ V)).ι ≫ πP) := inferInstance
    refine OModulePresheaf.H0_eq_bot_and_subsingleton_HSucc_of_forall_idx_preimage_of_isAffineOpen_inf
      ((q ⁻¹ᵁ (O ⊓ V)).ι ≫ πP) (q ∣_ (O ⊓ V)) 𝒱 hVVV _
      (OModulePresheaf.isQuasicoherent_ofModules_of_locallyTrivial _ _ hN₁r.exists_trivialization) ?_
    intro i s
    have hW' : IsAffineOpen (𝒱.inter s) := 𝒱.isAffineOpen_inter ((O ⊓ V).ι ≫ f) s
    have hWA : IsAffineOpen ((O ⊓ V).ι ''ᵁ 𝒱.inter s) := hW'.image_of_isOpenImmersion _
    letI := algebraOfHom f ((O ⊓ V).ι ''ᵁ 𝒱.inter s)
    have hsub : (((O ⊓ V).ι ''ᵁ 𝒱.inter s : A.Opens) : Set A) ⊆ ((O ⊓ V : A.Opens) : Set A) :=
      Scheme.Opens.ι_image_le _ _

    have hE := engine f 𝒰A N₁ hN₁ _ hWA (fun y hy => hY y (hkey y (hsub hy)))
    have hg := isOpenImmersion_and_range_gV_of_isAffineOpen f _ hWA
    haveI := hg.1

    have hrange : Set.range (gV f _ hWA).base ⊆ Set.range (q ⁻¹ᵁ (O ⊓ V)).ι.base := by
      rw [hg.2, Scheme.Opens.range_ι]
      exact fun p hp => hsub hp
    let g' := IsOpenImmersion.lift (q ⁻¹ᵁ (O ⊓ V)).ι (gV f _ hWA) hrange
    have hg' : g' ≫ (q ⁻¹ᵁ (O ⊓ V)).ι = gV f _ hWA := IsOpenImmersion.lift_fac _ _ _
    haveI : IsOpenImmersion g' := by
      have : IsOpenImmersion (g' ≫ (q ⁻¹ᵁ (O ⊓ V)).ι) := by rw [hg']; infer_instance
      exact IsOpenImmersion.of_comp g' (q ⁻¹ᵁ (O ⊓ V)).ι
    have hg'range : Set.range g'.base = (((q ∣_ (O ⊓ V)) ⁻¹ᵁ 𝒱.inter s :
        (↑(q ⁻¹ᵁ (O ⊓ V)) : Scheme.{0}).Opens) : Set ↑(q ⁻¹ᵁ (O ⊓ V))) := by
      apply (Scheme.Opens.ι _).isOpenEmbedding.injective.image_injective
      rw [← Set.range_comp, ← TopCat.coe_comp, ← Scheme.Hom.comp_base, hg', hg.2,
        ← Scheme.Hom.coe_image, image_morphismRestrict_preimage]
    refine exists_van_restrict ((q ⁻¹ᵁ (O ⊓ V)).ι ≫ πP) (pullback.snd f (specMap k Γ(A, (O ⊓ V).ι ''ᵁ 𝒱.inter s)))
      g' _ hg'range _ hN₁r (𝒰A.baseChange f _) ?_
    have em : (Scheme.Modules.pullback g').obj (N₁.restrict (q ⁻¹ᵁ (O ⊓ V)).ι) ≅
        (Scheme.Modules.pullback (gV f _ hWA)).obj N₁ :=
      (Scheme.Modules.pullback g').mapIso (restrictIsoPullback N₁ _) ≪≫ (pullbackCompIso' g' _ _ hg' N₁).symm
    exact (van_iff_of_iso _ em _).mpr hE

  have hUV : q ⁻¹ᵁ O ⊔ q ⁻¹ᵁ V = ⊤ := by rw [← Scheme.Hom.preimage_sup, hOV]; rfl
  have hVg := isOpenImmersion_and_range_gV_of_isAffineOpen f V hV
  haveI := hVg.1
  letI := algebraOfHom f V
  obtain ⟨𝔚OV⟩ : Nonempty (((q ⁻¹ᵁ O ⊓ q ⁻¹ᵁ V : (pullback f f).Opens) : Scheme.{0}).OrderedAffineCover) := by
    haveI : IsLocallyNoetherian ↑(pullback f f) := LocallyOfFiniteType.isLocallyNoetherian πP
    haveI : IsNoetherian ↑(pullback f f) := {}
    haveI : CompactSpace ↑((q ⁻¹ᵁ O ⊓ q ⁻¹ᵁ V : (pullback f f).Opens) : Scheme.{0}) :=
      (inferInstance : TopologicalSpace.NoetherianSpace ((q ⁻¹ᵁ O ⊓ q ⁻¹ᵁ V : (pullback f f).Opens) : Set ↑(pullback f f))).compactSpace
    exact nonempty_orderedAffineCover _
  have hExc : ∀ 𝔙 : ((q ⁻¹ᵁ V : (pullback f f).Opens) : Scheme.{0}).OrderedAffineCover,
      (ofModules ((q ⁻¹ᵁ V).ι ≫ πP) (N₁.restrict (q ⁻¹ᵁ V).ι)).H0 𝔙 = ⊥ ∧
      ∀ j : ℕ, Subsingleton ((ofModules ((q ⁻¹ᵁ V).ι ≫ πP) (N₁.restrict (q ⁻¹ᵁ V).ι)).HSucc 𝔙 j) := fun 𝔙 =>
    OModulePresheaf.forall_subsingleton_HSucc_restrict_of_sup_eq_top πP N₁ hN₁q (q ⁻¹ᵁ O) (q ⁻¹ᵁ V) hUV 𝔛 𝔙 𝔚OV
      (hVanP₁ 𝔛) (hW 𝔚OV)

  have hPV := van_of_restrict πP (pullback.snd f (specMap k Γ(A, V))) (gV f V hV) (q ⁻¹ᵁ V) hVg.2 N₁ hN₁ hExc
    (𝒰A.baseChange f Γ(A, V))

  have hrng : Set.range e₀.1.base ⊆ Set.range hV.fromSpec.base := by
    rw [range_eq_pt, IsAffineOpen.range_fromSpec]; exact Set.singleton_subset_iff.mpr heV
  let ℓ := IsOpenImmersion.lift hV.fromSpec e₀.1 hrng
  have hℓ : ℓ ≫ hV.fromSpec = e₀.1 := IsOpenImmersion.lift_fac _ _ _
  let φ := Spec.preimage ℓ
  have hφ : Spec.map φ = ℓ := Spec.map_preimage ℓ
  have hφalg : ∀ a : k, φ.hom (algebraMap k Γ(A, V) a) = a := by
    have h1 : Spec.map (CommRingCat.ofHom (algebraMap k Γ(A, V)) ≫ φ) = 𝟙 _ := by
      rw [Spec.map_comp, hφ, show Spec.map (CommRingCat.ofHom (algebraMap k Γ(A, V))) = specMap k Γ(A, V) from rfl,
        ← fromSpec_comp_eq_specMap f V hV, ← Category.assoc, hℓ]
      exact e₀.2
    have h2 : CommRingCat.ofHom (algebraMap k Γ(A, V)) ≫ φ = 𝟙 _ := Spec.map_injective (by rw [h1, Spec.map_id])
    intro a
    exact congrArg (fun ψ : CommRingCat.of k ⟶ CommRingCat.of k => ψ.hom a) h2
  let χ : Γ(A, V) →ₐ[k] k := { toRingHom := φ.hom, commutes' := hφalg }
  let 𝔪 : Ideal Γ(A, V) := RingHom.ker χ.toRingHom
  have hχ : ∀ b, b ∈ 𝔪 ↔ χ b = 0 := fun b => RingHom.mem_ker
  haveI : 𝔪.IsMaximal := RingHom.ker_isMaximal_of_surjective χ.toRingHom
    (fun a => ⟨algebraMap k Γ(A, V) a, hφalg a⟩)
  have hχe : Spec.map (CommRingCat.ofHom χ.toRingHom) ≫ hV.fromSpec = e₀.1 := by
    rw [show CommRingCat.ofHom χ.toRingHom = φ from rfl, hφ, hℓ]

  have hBF := OModulePresheaf.H0_eq_bot_and_subsingleton_HSucc_baseChange_of_isInvertible_of_flat
    (pullback.snd f (specMap k Γ(A, V))) (𝒰A.baseChange f Γ(A, V)) (fun i s => flat_baseChange_inter f 𝒰A Γ(A, V) i s)
    _ (hN₁.pullback _) hPV.1 hPV.2 (Γ(A, V) ⧸ 𝔪)

  obtain ⟨Φ, hΦ, -, -, -, hmod⟩ := P6w f Γ(A, V) hV.fromSpec (specMap k Γ(A, V)) (fromSpec_comp_eq_specMap f V hV)
    rfl 𝔪 χ hχ
  haveI := hΦ
  obtain ⟨eΦ⟩ := hmod N₁
  have hsl : rightSlice f (ptOfAlgHom f V hV χ) = rightSlice f e₀ := by
    apply pullback.hom_ext
    · rw [rightSlice_fst, rightSlice_fst]
    · rw [rightSlice_snd, rightSlice_snd]
      exact congrArg (f ≫ ·) hχe
  obtain ⟨eY⟩ := hR₁ e₀
  have eT : (Scheme.Modules.pullback (L.translate e₀)).obj 𝓛 ⊗ Scheme.Modules.dual 𝓛 ≅ 𝟙_ A.Modules :=
    whiskerRightIso ((Scheme.Modules.pullbackCongr (L.translate_one)).app 𝓛 ≪≫ (Scheme.Modules.pullbackId A).app 𝓛) _ ≪≫
      (h𝓛.dual_monoidalV2).2.some
  have e1 : 𝟙_ A.Modules ≅ (Scheme.Modules.pullback Φ).obj
      ((Scheme.Modules.pullback (pullback.fst (pullback.snd f (specMap k Γ(A, V))) (specMap Γ(A, V) (Γ(A, V) ⧸ 𝔪)))).obj
        ((Scheme.Modules.pullback (gV f V hV)).obj N₁)) :=
    (eΦ ≪≫ (Scheme.Modules.pullbackCongr hsl).app N₁ ≪≫ eY ≪≫ eT).symm
  have hfin := van_transfer f _ Φ _ ((hN₁.pullback _).pullback _) (𝟙_ A.Modules) e1 _ hBF 𝒰A

  obtain ⟨⟨u0⟩, -⟩ := OModulePresheaf.nonempty_cechEquiv_ofModules_tensorUnit_unit f 𝒰A
  have h1 := GoodReductionJacobian.AbelianSchemePropertyBundle.cechFinrank_unit_zero_eq_one k f hA 𝒰A
  rw [OModulePresheaf.cechFinrank_zero, ← u0.finrank_eq, hfin.1, finrank_bot] at h1
  exact zero_ne_one h1
end S_AlgebraicGeometry_Polarisation_exists_nonempty_tensor_iso_pullback_translate_of_inPicZero_of_kernelPts_finite
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal
attribute [-instance] PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.Scheme.OrderedOpenFamily.instFintype AlgebraicGeometry.Scheme.OrderedOpenFamily.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedOpenFamily.instLinearOrder AlgebraicGeometry.Scheme.OrderedOpenFamily.instFintypeIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂
attribute [-instance] ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule ModuleCochainComplex.Bounded.abGrp ModuleCochainComplex.Bounded.modR AlgebraicGeometry.SmoothOfRelativeDimension.fiberToSpecResidueField AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd AlgebraicGeometry.SmoothOfRelativeDimension.pullback_fst AlgebraicGeometry.SmoothOfRelativeDimension.smooth_one AlgebraicGeometry.SmoothProperCurve.isIntegral_pullback_Spec_field AlgebraicGeometry.IsProper.fiberToSpecResidueField AlgebraicCurve.CurveModel.isProper AlgebraicCurve.CurveModel.isIntegral AlgebraicCurve.CurveModel.smooth AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Divisor.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instSMulAlgEquiv AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Pic0.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instMulActionAlgEquiv AlgebraicCurve.Pic0.instSMulAlgEquiv AlgebraicCurve.IsCurveOver.instNontrivialKaehler AlgebraicCurve.IsCurveOver.instFreeKaehler AlgebraicCurve.IsCurveOver.toHasPrincipalDivisors AlgebraicCurve.IsCurveOver.instFiniteResidue AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsLocallyInjectiveFunUliftYonedaGluedToSheaf AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsLocallySurjectiveFunUliftYonedaGluedToSheafOfIsLocallySurjectiveZariskiTopologyDescFunctorOppositeType
attribute [-instance] AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsOpenImmersionToGlued AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsIsoSheafZariskiTopologyTypeUliftYonedaGluedToSheaf AlgebraicGeometry.RelPicard.instIsOpenImmersionToGlued AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor AlgebraicCurve.Pic0.instModuleZModTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instSMulTorsion AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup instDecEqAlgebraicClosureRat WeierstrassCurve.Affine.Point.instDistribMulActionAlgEquiv WeierstrassCurve.Affine.Point.instModuleZModTorsionBy WeierstrassCurve.Affine.Point.instSMulTorsionBy WeierstrassCurve.Affine.Point.instDistribMulActionTorsionBy WeierstrassCurve.Affine.Point.instSMulAlgEquiv WeierstrassCurve.Affine.Point.instSMulCommClassAlgEquivZModTorsionBy AlgebraicCurve.RationalFunctionField.instNontrivialSubtypeUnitsWithZeroMultiplicativeIntMemSubgroupValueGroupRatFuncValuationInftyValuation_definitions PresheafOfModules.ExteriorPower.instModulePresheafAb AlgebraicGeometry.RelEffCartierDiv.subsingleton_of_degree_zero AlgebraicGeometry.RelEffCartierDiv.isIso_subschemeIota_snd_of_degree_one AlgebraicGeometry.isIso_ker_graphOver_subschemeIota_snd AlgebraicGeometry.isClosedImmersion_graphOver AlgebraicGeometry.FGSubalgebra.instIsDirectedLe AlgebraicGeometry.FGSubalgebra.instQuasiSeparatedSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsCofilteredOpposite
attribute [-instance] AlgebraicGeometry.FGSubalgebra.instIsAffineObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instNonempty AlgebraicGeometry.FGSubalgebra.instNonemptySubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instCompactSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsDirectedSubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instIsAffineHomMapOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsFiltered AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instNeg AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulInt AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAddCommGroup AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAdd AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSub AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulNat AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instZero AlgebraicCurve.instHasLocalResidue_of_hasCanonicalLocalResidueK AlgebraicCurve.instHasCanonicalLocalResidueK_of_hasCanonicalLocalResidueKStar AlgebraicCurve.Place.finiteDimensional_adicCompletion instAlgebraSubtypeMemValuationSubring AlgebraicCurve.Place.isScalarTower_integers_integers ModularCurve.TateResidue.instAlgebraKAdicCompletionIntegers AlgebraicCurve.Place.continuousSMul_adicCompletionComap AlgebraicCurve.Place.isScalarTower_integers_completion IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.adicCompletion.instDimensionLEOneSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.instLiesOverSubtypeAdicCompletionMemValuationSubringAdicCompletionIntegersCompletionIdealAsIdeal IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsPrincipalIdealRingSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt IsDedekindDomain.HeightOneSpectrum.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicCompletionV_algebraicGeometry AlgebraicCurve.instHasCanonicalLocalResidueK AlgebraicCurve.Place.instAlgebra_restrictResidueField AlgebraicCurve.Place.instIsScalarTower_restrictResidueField AlgebraicCurve.instHasLocalResidue AlgebraicCurve.HasSeparableResidue.of_perfectField_of_isCurveOver AlgebraicCurve.HasSeparableResidue.of_perfectField AlgebraicCurve.Place.instIsLocalHom_restrictSubringHom AlgebraicCurve.instHasCanonicalLocalResidueKStar ModularCurve.CanonicalLocalResidue.isLocalRing_completion SheafOfModules.isIso_ihomModelToIhom
attribute [-instance] AlgebraicGeometry.FGSubalgebra.tensorStage_directedSystem AlgebraicGeometry.RelEffCartierDiv.isClosedImmersion_subschemeι_resProdMap AlgebraicGeometry.RelEffCartierDiv.isOpenImmersion_resProdMap AlgebraicCurve.CurveModel.locallyOfFiniteType_gluedToBase AlgebraicCurve.CurveModel.isFractionRing_overlap AlgebraicCurve.CurveModel.isLocallyNoetherian_glued AlgebraicCurve.CurveModel.jacobsonSpace_glued AlgebraicCurve.CurveModel.isOpenImmersion_ι₀ AlgebraicCurve.CurveModel.isIntegral_glued AlgebraicCurve.CurveModel.quasiSeparated_gluedToBase AlgebraicCurve.CurveModel.compactSpace_glued AlgebraicCurve.CurveModel.isIntegral_adjoin_chartRing AlgebraicCurve.CurveModel.isFractionRing_overlap_functionField AlgebraicCurve.CurveModel.isProper_gluedToBase AlgebraicCurve.CurveModel.isOpenImmersion_ιU AlgebraicCurve.CurveModel.isOpenImmersion_f₀ AlgebraicCurve.CurveModel.isOpenImmersion_fInf AlgebraicCurve.CurveModel.isOpenImmersion_ιInf AlgebraicCurve.CurveModel.algebra_overlap_functionField AlgebraicCurve.CurveModel.quasiCompact_gluedToBase AlgebraicCurve.CurveModel.algebraAdjoin AlgebraicCurve.CurveModel.isDedekindDomain_chartRing AlgebraicCurve.CurveModel.isIntegralClosure AlgebraicCurve.CurveModel.finite_chartRing AlgebraicCurve.CurveModel.centre_isPrime AlgebraicCurve.CurveModel.isFractionRing_chartRing AlgebraicCurve.CurveModel.finiteType_chartRing AlgebraicCurve.CurveModel.isNoetherianRing_chartRing AlgebraicCurve.CurveModel.isScalarTower_base_adjoin AlgebraicCurve.CurveModel.isScalarTower_adjoin AlgebraicCurve.CurveModel.chartRing_finitePresentation
attribute [-simp] AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec
attribute [-simp] DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.Scheme.OrderedOpenFamily.mk.injEq AlgebraicGeometry.Scheme.OrderedOpenFamily.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq ModuleCochainComplex.Bounded.mk.sizeOf_spec ModuleCochainComplex.Bounded.mk.injEq AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg
attribute [-simp] AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection AlgebraicGeometry.Scheme.Modules.pullbackSection_def AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_ofRelEffDivisor AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_I AlgebraicGeometry.mapOnProdOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.mk.sizeOf_spec AlgebraicGeometry.RelEffCartierDiv.mk.injEq AlgebraicGeometry.mapOnProdOver_snd AlgebraicGeometry.mapOnProdOver_fst AlgebraicGeometry.mapOnProdOver_snd_assoc AlgebraicGeometry.mapOnProdOver_id AlgebraicCurve.RelEffDivisor.mk.sizeOf_spec AlgebraicCurve.mapOnProd_fst AlgebraicCurve.mapOnProd_fst_assoc AlgebraicCurve.mapOnProd_snd AlgebraicCurve.UnivDivisorPack.mk.injEq AlgebraicCurve.RelEffDivisor.mk.injEq AlgebraicCurve.UnivDivisorPack.mk.sizeOf_spec AlgebraicCurve.mapOnProd_snd_assoc GoodReductionJacobian.relativeGroupLawOfGrpObj_inv GoodReductionJacobian.relativeGroupLawOfGrpObj_mul GoodReductionJacobian.overHomEquivSchemeHomOver_apply_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_one GoodReductionJacobian.overHomEquivSchemeHomOver_symm_apply_left AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.sizeOf_spec AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_snd AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_fst AlgebraicCurve.CurveModel.mk.injEq AlgebraicCurve.CurveModel.mk.sizeOf_spec AlgebraicCurve.Place.mk.injEq AlgebraicCurve.Divisor.degree_single
attribute [-simp] AlgebraicCurve.Divisor.smul_single AlgebraicCurve.Place.smul_toValuationSubring AlgebraicCurve.Place.heightOneSpectrum_asIdeal AlgebraicCurve.Place.coe_algebraMap AlgebraicCurve.Place.ord_one AlgebraicCurve.Place.coe_smulRingEquiv_apply AlgebraicCurve.Pic0.coe_degZeroSMulHom AlgebraicCurve.Place.deg_smul AlgebraicCurve.Pic0.mk_zero AlgebraicCurve.Place.mk.sizeOf_spec AlgebraicCurve.Divisor.degree_smul AlgebraicCurve.Pic0.mk_add AlgebraicCurve.Place.ord_zero AlgebraicCurve.Place.ofHeightOneSpectrum_toValuationSubring AlgebraicCurve.mulAdele_apply AlgebraicCurve.residuePairing_apply_coe AlgebraicCurve.mem_adeleBdd AlgebraicCurve.weilSmul_one AlgebraicCurve.diagonalHom_apply AlgebraicCurve.weilSmul_apply AlgebraicCurve.adeleSpaceMul_coe AlgebraicCurve.mulAdele_one AlgebraicGeometry.SmoothProperCurve.FiniteMapData.twoAffineOpenCover_U1 AlgebraicGeometry.SmoothProperCurve.FiniteMapData.mk.injEq AlgebraicGeometry.SmoothProperCurve.FiniteMapData.mk.sizeOf_spec AlgebraicGeometry.SmoothProperCurve.FiniteMapData.twoAffineOpenCover_U0 AlgebraicGeometry.RelPicard.SubPicCondition.onClasses_mk AlgebraicGeometry.RelPicard.relSubPicPresheaf_map_coe CategoryTheory.Functor.OverTotal.ofFibre_fst CategoryTheory.Functor.overTotal_map_fst AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_J AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYoneda_toGlued_uliftYonedaGluedToSheaf AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_t' AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYoneda_toGlued_uliftYonedaGluedToSheaf_assoc AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYonedaGluedToSheaf_app_toGlued AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_openCover_map AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYonedaGluedToSheaf_app_comp AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_V AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_t AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_U
attribute [-simp] AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_f AlgebraicGeometry.RelPicard.pic0CandidateOfRepresentableBy_P AlgebraicGeometry.RelPicard.pic0CandidateOfRepresentableBy_toBase AlgebraicGeometry.RelPicard.rigSection_snd AlgebraicGeometry.RelPicard.RigidifiedLineBundle.ofInvertible_L AlgebraicGeometry.RelPicard.rigSection_snd_assoc AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.sizeOf_spec AlgebraicCurve.coe_cechH0Equiv_apply AlgebraicCurve.cechH1ToH1_mk AlgebraicCurve.lSpaceOn_univ AlgebraicCurve.lSpaceOn_empty AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero
attribute [-simp] ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.torsionRep_apply AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.jExpansionAtQPowOverField_one ModularCurve.qExpand_coeff_mul ModularCurve.qExpandₐ_apply ModularCurve.jExpansionLevel_one ModularCurve.qExpand_single ModularCurve.dedekindPsi_one ModularCurve.ModularPolynomialData.mk.sizeOf_spec ModularCurve.evalAtJ_X ModularCurve.ModularPolynomialData.mk.injEq ModularCurve.constantCoeff_jNum
attribute [-simp] ModularCurve.constantCoeff_eisenstein4 ModularCurve.qExpand_C ModularCurve.coeff_jQExpansion_neg_one ModularCurve.constantCoeff_jNumeratorSeriesRat ModularCurve.reduceBivariateMod_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceBivariateMod_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jExpansionAtQPowZMod_one ModularCurve.aeval_heckeGen ModularCurve.coe_mTorsionGaloisRep_apply ModularCurve.eisensteinSystem_of_dvd ModularCurve.eisensteinSystem_of_not_dvd FreyPackage.mk.sizeOf_spec FreyPackage.mk.injEq WeierstrassCurve.Affine.Point.galoisRepModuleEnd_apply AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one AlgebraicCurve.Place.differentialCoeff_zero AlgebraicCurve.Place.differentialCoeff_dCoord AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.injEq AlgebraicCurve.TranscendenceTower.mk.injEq AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq AlgebraicGeometry.RelPicard.thetaBundle_def AlgebraicGeometry.RelPicard.picardBundle_def AlgebraicGeometry.Scheme.Modules.exteriorPower_obj PresheafOfModules.exteriorPower_map_ιMulti PresheafOfModules.ExteriorPower.appₗ_apply AlgebraicGeometry.prodKerGraph_one AlgebraicGeometry.fibrePowOver.proj_comp
attribute [-simp] AlgebraicGeometry.prodKerGraph_zero AlgebraicGeometry.RelEffCartierDiv.empty_I AlgebraicGeometry.fibrePowOver.proj_comp_assoc AlgebraicGeometry.graphOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.toPoint_comp AlgebraicGeometry.RelEffCartierDiv.toPoint_comp_assoc AlgebraicGeometry.graphOver_fst AlgebraicGeometry.RelEffCartierDiv.ofPoint_I AlgebraicGeometry.graphOver_snd AlgebraicGeometry.graphOver_snd_assoc AlgebraicCurve.SymmetricPowerPackage.mk.sizeOf_spec AlgebraicCurve.SymmetricPowerPackage.mk.injEq AlgebraicGeometry.FGSubalgebra.cocone_ι_app_apply AlgebraicGeometry.RelPicard.fst_toProdSpec AlgebraicGeometry.RelPicard.toProdSpec_fst_assoc AlgebraicGeometry.RelPicard.pointsSubBasepointModule_cons AlgebraicGeometry.RelPicard.pointsSubBasepointModule_nil AlgebraicGeometry.RelPicard.fst_toProdSpec_assoc AlgebraicGeometry.RelPicard.toProdSpec_fst AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.sub_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_restrictGlobalSections AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.add_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.sizeOf_spec AlgebraicGeometry.Scheme.IdealSheafData.coe_resLE AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.smul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_ofLE_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.ideal_range AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zero_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_sectionRestrict AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.comp_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.neg_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.id_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_mulRight_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.nsmul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.injEq AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zsmul_app AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.sizeOf_spec AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.injEq AlgebraicCurve.adeleSingle_coe AlgebraicCurve.kaehlerResidueTermKFam_apply
attribute [-simp] AlgebraicCurve.Place.LocalResidueData.mk.injEq AlgebraicCurve.Place.LocalResidueData.mk.sizeOf_spec AlgebraicCurve.Place.placeCompletionIntegersComap_coe AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.sizeOf_spec AlgebraicCurve.Place.mem_simplePoleSubmodule AlgebraicCurve.Place.coe_uniformizerSubring ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.injEq AlgebraicCurve.Place.CoefficientFieldSection.mk.injEq AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.injEq ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.sizeOf_spec AlgebraicCurve.Place.CoefficientFieldSection.mk.sizeOf_spec AlgebraicCurve.Place.poleSubmodule_one AlgebraicCurve.Place.mem_poleSubmodule PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply TwoChartCech.Mumford.dK_apply TwoChartCech.Mumford.ι0_apply TwoChartCech.Mumford.ι1_apply TwoChartCech.KerCoprod.dK_apply TwoChartCech.KerCoprod.ι1_apply TwoChartCech.KerCoprod.ι0_apply AlgebraicGeometry.RelPicard.algEquivZeroGroupCut_toSubPicCondition AlgebraicGeometry.RelPicard.LocallyOfFinitePresentation₂.stageHom_val AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_hom_app_coe AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_inv_app_coe AlgebraicGeometry.RelPicard.BaseChange.restrict_P AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp AlgebraicGeometry.RelEffCartierDiv.functor_map_fst AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_apply
attribute [-simp] AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_pullbackAlong AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_symm_apply AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp_assoc AlgebraicGeometry.RelEffCartierDiv.supportedIn_top AlgebraicGeometry.RelEffCartierDiv.mem_supportedIn_iff AlgebraicGeometry.RelEffCartierDiv.supportedIn_top_eq AlgebraicGeometry.RelEffCartierDiv.restrictAlong_extendAlong AlgebraicGeometry.RelEffCartierDiv.extendAlong_I AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd AlgebraicGeometry.RelEffCartierDiv.restrictAlong_I AlgebraicGeometry.RelEffCartierDiv.extendAlong_restrictAlong AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst CoherentBaseChange.FibreH0Family.mk.sizeOf_spec CoherentBaseChange.FibreH0Family.mk.injEq AlgebraicCurve.CurveModel.coe_gInf AlgebraicCurve.CurveModel.coe_tInvChart AlgebraicCurve.CurveModel.ιInf_gluedToBase_assoc AlgebraicCurve.CurveModel.ιInf_gluedToBase AlgebraicCurve.CurveModel.primeOfι₀_asIdeal AlgebraicCurve.CurveModel.coe_tChart AlgebraicCurve.CurveModel.ι₀_gluedToBase_assoc AlgebraicCurve.CurveModel.primeOfιInf_asIdeal AlgebraicCurve.CurveModel.ι₀_gluedToBase AlgebraicCurve.CurveModel.coe_parameterSubConst AlgebraicCurve.CurveModel.coe_primeEquivChartPlaces

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.exists_nonempty_tensor_iso_pullback_translate_of_inPicZero_of_kernelPts_finite
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f) (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) (hK : (kernelPts f L 𝓛).Finite)
    (M : A.Modules) (hM : InPicZero f L M) :
    ∃ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f,
      Nonempty (M ⊗ 𝓛 ≅ (Scheme.Modules.pullback (L.translate x)).obj 𝓛) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_exists_nonempty_tensor_iso_pullback_translate_of_inPicZero_of_kernelPts_finite.solution
end
