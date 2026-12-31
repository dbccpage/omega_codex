import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Nilpotent.Defs
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.CoherentBaseChange
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.RingTheory.Support
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalProperties.Projective
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.RingTheory.Noetherian.Basic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.TwoChartCech
import Mathlib.LinearAlgebra.Dimension.Finrank
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.TwoAffineOpenCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.TwoAffineOpenCover.ToH0Bijective
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.TwoAffineOpenCover.StructureSheafBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.HomologicalAlgebra.TwoChartCech.TwoTermComplexBaseChange
import Mathlib.RingTheory.LocalProperties.Exactness
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.RingTheory.Flat.Localization
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.OrzechProperty
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.Schemes.SmoothProperCurveFiniteMap
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.HomologicalAlgebra.TwoChartCech.FiniteH1
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.HomologicalAlgebra.TwoChartCech.FiniteH0
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModels.MappingProperty
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.Schemes.SmoothProperCurve
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.TwoAffineOpenCover.CechDifferentialRankAlgebraicallyClosed
section
namespace FermatProofs.S_CoherentBaseChange_TwoTermComplex_projective_ker_of_isReduced_of_fibreH0_const

set_option autoImplicit false

noncomputable section

universe u v w

open scoped TensorProduct
p2m_open "CoherentBaseChange FermatProofs.S_CoherentBaseChange_TwoTermComplex_projective_ker_of_isReduced_of_fibreH0_const.CoherentBaseChange"

namespace ConstantFibreRankProjective

section SplitKer

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {N : Type w} [AddCommGroup N] [Module R N]

def kerRetraction (d : M →ₗ[R] N) {s : N →ₗ[R] M} (hs : d ∘ₗ s = LinearMap.id) :
    M →ₗ[R] LinearMap.ker d :=
  (LinearMap.id - s ∘ₗ d).codRestrict (LinearMap.ker d) (fun x => by
    simp only [LinearMap.mem_ker, map_sub, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.comp_apply, ← LinearMap.comp_apply d s, hs, sub_self])

theorem kerRetraction_apply_coe (d : M →ₗ[R] N) {s : N →ₗ[R] M}
    (hs : d ∘ₗ s = LinearMap.id) (x : M) :
    (kerRetraction d hs x : M) = x - s (d x) := rfl

theorem kerRetraction_comp_subtype (d : M →ₗ[R] N) {s : N →ₗ[R] M}
    (hs : d ∘ₗ s = LinearMap.id) :
    (kerRetraction d hs) ∘ₗ (LinearMap.ker d).subtype = LinearMap.id := by
  ext ⟨x, hx⟩
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.id_apply,
    kerRetraction_apply_coe, LinearMap.mem_ker.mp hx, map_zero, sub_zero]

variable (A : Type*) [CommRing A] [Algebra R A]

def kerBaseChangeHomOf (d : M →ₗ[R] N) :
    A ⊗[R] (LinearMap.ker d) →ₗ[A] LinearMap.ker (d.baseChange A) :=
  ((LinearMap.ker d).subtype.baseChange A).codRestrict (LinearMap.ker (d.baseChange A)) (fun x => by
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
    suffices h : d ∘ₗ (LinearMap.ker d).subtype = 0 by rw [h]; simp
    ext ⟨y, hy⟩; exact hy)

theorem kerBaseChangeHomOf_apply_coe (d : M →ₗ[R] N) (x : A ⊗[R] (LinearMap.ker d)) :
    (kerBaseChangeHomOf A d x : A ⊗[R] M) = (LinearMap.ker d).subtype.baseChange A x := rfl

theorem kerBaseChangeHomOf_bijective [Module.Projective R N] (d : M →ₗ[R] N)
    (hd : Function.Surjective d) :
    Function.Bijective (kerBaseChangeHomOf A d) := by
  obtain ⟨s, hs⟩ := d.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hd)
  refine ⟨?_, ?_⟩
  · have hri : ((kerRetraction d hs).baseChange A) ∘ₗ ((LinearMap.ker d).subtype.baseChange A)
        = LinearMap.id := by
      rw [← LinearMap.baseChange_comp, kerRetraction_comp_subtype, LinearMap.baseChange_id]
    intro x y hxy
    have heq : (kerRetraction d hs).baseChange A ((LinearMap.ker d).subtype.baseChange A x)
        = (kerRetraction d hs).baseChange A ((LinearMap.ker d).subtype.baseChange A y) := by
      rw [← kerBaseChangeHomOf_apply_coe, ← kerBaseChangeHomOf_apply_coe, hxy]
    simpa only [← LinearMap.comp_apply, hri, LinearMap.id_apply] using heq
  · rintro ⟨y, hy⟩
    have hyk : y ∈ LinearMap.ker (d.lTensor A) := by
      rwa [LinearMap.mem_ker, ← d.baseChange_eq_ltensor, ← LinearMap.mem_ker]
    obtain ⟨x, hx⟩ := (lTensor_exact A (LinearMap.exact_subtype_ker_map d) hd y).mp hyk
    refine ⟨x, Subtype.ext ?_⟩
    simp only [kerBaseChangeHomOf_apply_coe, LinearMap.baseChange_eq_ltensor]
    exact hx

theorem projective_ker_of_surjective_of_projective
    [Module.Projective R M] [Module.Projective R N]
    (d : M →ₗ[R] N) (hd : Function.Surjective d) :
    Module.Projective R (LinearMap.ker d) := by
  obtain ⟨s, hs⟩ := d.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hd)
  exact Module.Projective.of_split (LinearMap.ker d).subtype (kerRetraction d hs)
    (kerRetraction_comp_subtype d hs)

theorem finite_ker_of_surjective_of_projective
    [Module.Finite R M] [Module.Projective R N]
    (d : M →ₗ[R] N) (hd : Function.Surjective d) :
    Module.Finite R (LinearMap.ker d) := by
  obtain ⟨s, hs⟩ := d.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hd)
  exact Module.Finite.of_surjective (kerRetraction d hs)
    (Function.LeftInverse.surjective
      (congrFun <| congrArg DFunLike.coe <| kerRetraction_comp_subtype d hs))

end SplitKer

section FittingFree

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

abbrev κ (𝔭 : PrimeSpectrum R) : Type u := 𝔭.asIdeal.ResidueField

theorem span_one_tmul_eq_top (𝔭 : PrimeSpectrum R) :
    Submodule.span (κ 𝔭) (Set.range fun x : M => (1 : κ 𝔭) ⊗ₜ[R] x) = ⊤ := by
  rw [eq_top_iff]
  rintro t -
  induction t using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | tmul a x =>
    have : a ⊗ₜ[R] x = a • ((1 : κ 𝔭) ⊗ₜ[R] x) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  | add s t hs ht => exact Submodule.add_mem _ hs ht

theorem exists_basis_one_tmul [Module.Finite R M] (𝔭 : PrimeSpectrum R) :
    ∃ (ι : Type v) (_ : Fintype ι) (m : ι → M) (b : Module.Basis ι (κ 𝔭) (κ 𝔭 ⊗[R] M)),
      ∀ i, b i = (1 : κ 𝔭) ⊗ₜ[R] m i := by
  obtain ⟨ι, a, -, haspan, hli⟩ :=
    exists_linearIndependent' (κ 𝔭) (fun x : M => (1 : κ 𝔭) ⊗ₜ[R] x)
  haveI : Finite ι := hli.finite_of_isNoetherian
  let _ : Fintype ι := Fintype.ofFinite ι
  refine ⟨ι, inferInstance, a, Module.Basis.mk hli ?_, fun i => ?_⟩
  · rw [haspan, span_one_tmul_eq_top]
  · simp only [Module.Basis.mk_apply, Function.comp_apply]

theorem subsingleton_residue_tensor_coker (𝔭 : PrimeSpectrum R) {ι : Type v} [Fintype ι]
    (m : ι → M) (b : Module.Basis ι (κ 𝔭) (κ 𝔭 ⊗[R] M)) (hb : ∀ i, b i = (1 : κ 𝔭) ⊗ₜ[R] m i) :
    Subsingleton (κ 𝔭 ⊗[R] (M ⧸ LinearMap.range (Fintype.linearCombination R m))) := by
  classical
  set φ := Fintype.linearCombination R m with hφ
  have hrange : LinearMap.range (φ.baseChange (κ 𝔭)) = ⊤ := by
    rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨(1 : κ 𝔭) ⊗ₜ[R] Pi.single i 1, ?_⟩
    rw [LinearMap.baseChange_tmul, hb i, hφ, Fintype.linearCombination_apply_single, one_smul]
  have hexact : Function.Exact (φ.baseChange (κ 𝔭))
      ((LinearMap.range φ).mkQ.baseChange (κ 𝔭)) := by
    have := lTensor_exact (κ 𝔭) (LinearMap.exact_map_mkQ_range φ)
      (Submodule.Quotient.mk_surjective _)
    simpa only [LinearMap.baseChange_eq_ltensor] using this
  have hsurj : Function.Surjective ((LinearMap.range φ).mkQ.baseChange (κ 𝔭)) := by
    rw [LinearMap.baseChange_eq_ltensor]
    exact LinearMap.lTensor_surjective _ (Submodule.Quotient.mk_surjective _)
  have hker : LinearMap.ker ((LinearMap.range φ).mkQ.baseChange (κ 𝔭)) = ⊤ := by
    rw [LinearMap.exact_iff.mp hexact, hrange]
  have hzero : (LinearMap.range φ).mkQ.baseChange (κ 𝔭) = 0 := LinearMap.ker_eq_top.mp hker
  refine ⟨fun p q => ?_⟩
  obtain ⟨p', rfl⟩ := hsurj p
  obtain ⟨q', rfl⟩ := hsurj q
  rw [hzero]
  rfl

theorem baseChange_injective_of_le [Module.Finite R M] {e : ℕ}
    (hconst : ∀ 𝔮 : PrimeSpectrum R, Module.finrank (κ 𝔮) (κ 𝔮 ⊗[R] M) = e)
    (𝔭 : PrimeSpectrum R) {ι : Type v}
    [Fintype ι] (m : ι → M) (b : Module.Basis ι (κ 𝔭) (κ 𝔭 ⊗[R] M))
    (hb : ∀ i, b i = (1 : κ 𝔭) ⊗ₜ[R] m i) {𝔮 : PrimeSpectrum R} (hle : 𝔮 ≤ 𝔭) :
    Function.Injective ((Fintype.linearCombination R m).baseChange (κ 𝔮)) := by
  set φ := Fintype.linearCombination R m with hφ
  set M' := M ⧸ LinearMap.range φ
  have h𝔭 : 𝔭 ∉ Module.support R M' := by
    rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct, not_nontrivial_iff_subsingleton]
    exact subsingleton_residue_tensor_coker 𝔭 m b hb
  have h𝔮 : 𝔮 ∉ Module.support R M' := fun h => h𝔭 (Module.mem_support_mono hle h)
  have hsub : Subsingleton (κ 𝔮 ⊗[R] M') := by
    rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct,
      not_nontrivial_iff_subsingleton] at h𝔮
    exact h𝔮
  have hexact : Function.Exact (φ.baseChange (κ 𝔮))
      ((LinearMap.range φ).mkQ.baseChange (κ 𝔮)) := by
    have := lTensor_exact (κ 𝔮) (LinearMap.exact_map_mkQ_range φ)
      (Submodule.Quotient.mk_surjective _)
    simpa only [LinearMap.baseChange_eq_ltensor] using this
  have hsurjφ : Function.Surjective (φ.baseChange (κ 𝔮)) := by
    rw [← LinearMap.range_eq_top, ← LinearMap.exact_iff.mp hexact, LinearMap.ker_eq_top]
    ext x
    exact hsub.elim _ _
  haveI : Nontrivial R := by
    by_contra hR
    rw [not_nontrivial_iff_subsingleton] at hR
    exact (inferInstance : IsEmpty (PrimeSpectrum R)).false 𝔮
  haveI : StrongRankCondition R := commRing_strongRankCondition R
  have hdom : Module.finrank (κ 𝔮) (κ 𝔮 ⊗[R] (ι → R)) = e := by
    rw [Module.finrank_baseChange, Module.finrank_fintype_fun_eq_card,
      ← hconst 𝔭, Module.finrank_eq_card_basis b]
  have hcod : Module.finrank (κ 𝔮) (κ 𝔮 ⊗[R] M) = e := hconst 𝔮
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hdom.trans hcod.symm)).mpr
    hsurjφ

theorem coeff_mem_of_rel [Module.Finite R M] {e : ℕ}
    (hconst : ∀ 𝔮 : PrimeSpectrum R, Module.finrank (κ 𝔮) (κ 𝔮 ⊗[R] M) = e)
    (𝔭 : PrimeSpectrum R) {ι : Type v} [Fintype ι]
    (m : ι → M) (b : Module.Basis ι (κ 𝔭) (κ 𝔭 ⊗[R] M))
    (hb : ∀ i, b i = (1 : κ 𝔭) ⊗ₜ[R] m i) {𝔮 : PrimeSpectrum R} (hle : 𝔮 ≤ 𝔭)
    (x : ι → R) (hx : Fintype.linearCombination R m x = 0) (i : ι) : x i ∈ 𝔮.asIdeal := by
  classical
  have hinj := baseChange_injective_of_le hconst 𝔭 m b hb hle
  have h1x : (1 : κ 𝔮) ⊗ₜ[R] x = 0 := by
    apply hinj
    rw [LinearMap.baseChange_tmul, hx, TensorProduct.tmul_zero, map_zero]
  have hcoord : TensorProduct.piScalarRight R (κ 𝔮) (κ 𝔮) ι ((1 : κ 𝔮) ⊗ₜ[R] x) i = 0 := by
    rw [h1x, map_zero, Pi.zero_apply]
  rw [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul] at hcoord
  rw [← Ideal.ker_algebraMap_residueField 𝔮.asIdeal, RingHom.mem_ker,
    Algebra.algebraMap_eq_smul_one]
  exact hcoord

theorem algebraMap_coeff_eq_zero [IsReduced R] [Module.Finite R M] {e : ℕ}
    (hconst : ∀ 𝔮 : PrimeSpectrum R, Module.finrank (κ 𝔮) (κ 𝔮 ⊗[R] M) = e)
    (𝔭 : PrimeSpectrum R)
    {ι : Type v} [Fintype ι] (m : ι → M) (b : Module.Basis ι (κ 𝔭) (κ 𝔭 ⊗[R] M))
    (hb : ∀ i, b i = (1 : κ 𝔭) ⊗ₜ[R] m i)
    (x : ι → R) (hx : Fintype.linearCombination R m x = 0) (i : ι) :
    algebraMap R (Localization.AtPrime 𝔭.asIdeal) (x i) = 0 := by
  apply IsNilpotent.eq_zero
  rw [nilpotent_iff_mem_prime]
  intro P hP
  have hdis := ((IsLocalization.isPrime_iff_isPrime_disjoint 𝔭.asIdeal.primeCompl
    (Localization.AtPrime 𝔭.asIdeal) P).mp hP)
  let 𝔮 : PrimeSpectrum R := ⟨P.under R, hdis.1⟩
  have hle : 𝔮 ≤ 𝔭 := by
    intro r hr
    by_contra hnot
    exact Set.disjoint_left.mp hdis.2 hnot hr
  have hmem : x i ∈ 𝔮.asIdeal := coeff_mem_of_rel hconst 𝔭 m b hb hle x hx i
  exact Ideal.mem_comap.mp hmem

theorem free_localizedModule_of_isReduced [IsReduced R] [Module.Finite R M] {e : ℕ}
    (hconst : ∀ 𝔮 : PrimeSpectrum R, Module.finrank (κ 𝔮) (κ 𝔮 ⊗[R] M) = e)
    (𝔭 : PrimeSpectrum R) :
    Module.Free (Localization.AtPrime 𝔭.asIdeal)
      (LocalizedModule 𝔭.asIdeal.primeCompl M) := by
  classical
  obtain ⟨ι, _, m, b, hb⟩ := exists_basis_one_tmul (M := M) 𝔭
  set Rp := Localization.AtPrime 𝔭.asIdeal
  set S := 𝔭.asIdeal.primeCompl
  set Mp := LocalizedModule S M
  let f : M →ₗ[R] Mp := LocalizedModule.mkLinearMap S M
  let bv : ι → Mp := fun i => f (m i)
  have hspan : Submodule.span Rp (Set.range bv) = ⊤ := by
    let ebc : Rp ⊗[R] M ≃ₗ[Rp] Mp := (IsLocalizedModule.isBaseChange S Rp f).equiv
    let E : κ 𝔭 ⊗[Rp] Mp ≃ₗ[κ 𝔭] κ 𝔭 ⊗[R] M :=
      (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl (κ 𝔭) (κ 𝔭)) ebc.symm)
        ≪≫ₗ TensorProduct.AlgebraTensorModule.cancelBaseChange R Rp (κ 𝔭) (κ 𝔭) M
    refine IsLocalRing.span_eq_top_of_tmul_eq_basis (R := Rp) bv (b.map E.symm) ?_
    intro i
    rw [Module.Basis.map_apply, LinearEquiv.eq_symm_apply, hb i]
    simp only [E, bv, f, LinearEquiv.trans_apply, TensorProduct.AlgebraTensorModule.congr_tmul,
      LinearEquiv.refl_apply]
    have hsymm : ebc.symm (LocalizedModule.mkLinearMap S M (m i)) = (1 : Rp) ⊗ₜ[R] m i := by
      rw [LinearEquiv.symm_apply_eq, IsBaseChange.equiv_tmul, one_smul]
    rw [hsymm, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul]
  have hli : LinearIndependent Rp bv := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finite S c
    choose r hr using hs
    have hrel : f (∑ j, r j • m j) = 0 := by
      have : ∑ j, (algebraMap R Rp (r j)) • bv j = (s : R) • ∑ j, c j • bv j := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hr j, smul_assoc]
      rw [hc, smul_zero] at this
      rw [map_sum]
      simpa only [bv, map_smul, algebraMap_smul] using this
    obtain ⟨t, ht⟩ := (IsLocalizedModule.eq_zero_iff S f).mp hrel
    have hx : Fintype.linearCombination R m (fun j => (t : R) * r j) = 0 := by
      rw [Fintype.linearCombination_apply]
      simp only [mul_smul, ← Finset.smul_sum] at ht ⊢
      exact ht
    have hzero := algebraMap_coeff_eq_zero hconst 𝔭 m b hb _ hx i
    rw [map_mul] at hzero
    have ht_unit : IsUnit (algebraMap R Rp (t : R)) := IsLocalization.map_units Rp t
    have hri : algebraMap R Rp (r i) = 0 := (ht_unit.mul_right_eq_zero).mp hzero
    have hs_unit : IsUnit (algebraMap R Rp (s : R)) := IsLocalization.map_units Rp s
    have : (s : R) • c i = 0 := by rw [← hr i, hri]
    rw [Algebra.smul_def] at this
    exact (hs_unit.mul_right_eq_zero).mp this
  exact Module.Free.of_basis (Module.Basis.mk hli (by rw [hspan]))

theorem projective_of_isReduced_of_finrank_const [IsReduced R] [Module.FinitePresentation R M]
    {e : ℕ} (hconst : ∀ 𝔮 : PrimeSpectrum R, Module.finrank (κ 𝔮) (κ 𝔮 ⊗[R] M) = e) :
    Module.Projective R M := by
  refine Module.projective_of_localization_maximal (fun I hI => ?_)
  haveI := free_localizedModule_of_isReduced hconst ⟨I, hI.isPrime⟩
  exact Module.Projective.of_free

end FittingFree

end ConstantFibreRankProjective

namespace CoherentBaseChange
p2m_export "CoherentBaseChange" "TwoTermComplex"
namespace TwoTermComplex
p2m_export "CoherentBaseChange.TwoTermComplex" "fibreH0 fibreH1 kerBaseChangeHom mk C0 d C1"
p2m_open "CoherentBaseChange.TwoTermComplex CoherentBaseChange"

open ConstantFibreRankProjective

variable {R : Type u} [CommRing R] (G : TwoTermComplex.{u, v} R)

private def _root_.CoherentBaseChange.TwoTermComplex.fibreRank (𝔭 : PrimeSpectrum R) : ℕ :=
  Module.finrank (κ 𝔭) (LinearMap.range (G.d.baseChange (κ 𝔭)))

p2m_export "CoherentBaseChange.TwoTermComplex" "fibreRank"
private theorem _root_.CoherentBaseChange.TwoTermComplex.fibreH0_add_fibreRank (𝔭 : PrimeSpectrum R) :
    G.fibreH0 𝔭 + G.fibreRank 𝔭 = Module.finrank (κ 𝔭) (κ 𝔭 ⊗[R] G.C0) := by
  have h := LinearMap.finrank_range_add_finrank_ker (G.d.baseChange (κ 𝔭))
  show Module.finrank (κ 𝔭) (LinearMap.ker (G.d.baseChange (κ 𝔭)))
      + Module.finrank (κ 𝔭) (LinearMap.range (G.d.baseChange (κ 𝔭))) = _
  omega

p2m_export "CoherentBaseChange.TwoTermComplex" "fibreH0_add_fibreRank"
private theorem _root_.CoherentBaseChange.TwoTermComplex.fibreRank_add_fibreH1 (𝔭 : PrimeSpectrum R) :
    G.fibreRank 𝔭 + G.fibreH1 𝔭 = Module.finrank (κ 𝔭) (κ 𝔭 ⊗[R] G.C1) := by
  have h := Submodule.finrank_quotient_add_finrank
    (LinearMap.range (G.d.baseChange (κ 𝔭)))
  show Module.finrank (κ 𝔭) (LinearMap.range (G.d.baseChange (κ 𝔭)))
      + Module.finrank (κ 𝔭)
          ((κ 𝔭 ⊗[R] G.C1) ⧸ LinearMap.range (G.d.baseChange (κ 𝔭))) = _
  omega

p2m_export "CoherentBaseChange.TwoTermComplex" "fibreRank_add_fibreH1"

private theorem _root_.CoherentBaseChange.TwoTermComplex.fibre_euler [StrongRankCondition R] (𝔭 : PrimeSpectrum R) :
    (G.fibreH0 𝔭 : ℤ) - (G.fibreH1 𝔭 : ℤ)
      = (Module.finrank R G.C0 : ℤ) - (Module.finrank R G.C1 : ℤ) := by
  have h0 := G.fibreH0_add_fibreRank 𝔭
  have h1 := G.fibreRank_add_fibreH1 𝔭
  rw [Module.finrank_baseChange] at h0 h1
  have h0' : (G.fibreH0 𝔭 : ℤ) + (G.fibreRank 𝔭 : ℤ) = (Module.finrank R G.C0 : ℤ) := by
    exact_mod_cast h0
  have h1' : (G.fibreRank 𝔭 : ℤ) + (G.fibreH1 𝔭 : ℤ) = (Module.finrank R G.C1 : ℤ) := by
    exact_mod_cast h1
  omega

p2m_export "CoherentBaseChange.TwoTermComplex" "fibre_euler"

private abbrev _root_.CoherentBaseChange.TwoTermComplex.coker : Type v := G.C1 ⧸ LinearMap.range G.d

p2m_export "CoherentBaseChange.TwoTermComplex" "coker"
scoped instance coker_finitePresentation : Module.FinitePresentation R G.coker :=
  haveI : Module.FinitePresentation R G.C1 := Module.finitePresentation_of_projective R G.C1
  Module.finitePresentation_of_surjective (LinearMap.range G.d).mkQ
    (Submodule.Quotient.mk_surjective _) (by
      rw [Submodule.ker_mkQ]; exact Submodule.fg_range G.d)

private def _root_.CoherentBaseChange.TwoTermComplex.cokerBaseChangeEquiv (𝔭 : PrimeSpectrum R) :
    ((κ 𝔭 ⊗[R] G.C1) ⧸ LinearMap.range (G.d.baseChange (κ 𝔭))) ≃ₗ[κ 𝔭] κ 𝔭 ⊗[R] G.coker := by
  have hexact : Function.Exact (G.d.baseChange (κ 𝔭))
      ((LinearMap.range G.d).mkQ.baseChange (κ 𝔭)) := by
    have := lTensor_exact (κ 𝔭) (LinearMap.exact_map_mkQ_range G.d)
      (Submodule.Quotient.mk_surjective _)
    simpa only [LinearMap.baseChange_eq_ltensor] using this
  have hsurj : Function.Surjective ((LinearMap.range G.d).mkQ.baseChange (κ 𝔭)) := by
    rw [LinearMap.baseChange_eq_ltensor]
    exact LinearMap.lTensor_surjective _ (Submodule.Quotient.mk_surjective _)
  exact hexact.linearEquivOfSurjective hsurj

p2m_export "CoherentBaseChange.TwoTermComplex" "cokerBaseChangeEquiv"
private theorem _root_.CoherentBaseChange.TwoTermComplex.finrank_residue_tensor_coker (𝔭 : PrimeSpectrum R) :
    Module.finrank (κ 𝔭) (κ 𝔭 ⊗[R] G.coker) = G.fibreH1 𝔭 :=
  ((G.cokerBaseChangeEquiv 𝔭).finrank_eq).symm

p2m_export "CoherentBaseChange.TwoTermComplex" "finrank_residue_tensor_coker"

private theorem _root_.CoherentBaseChange.TwoTermComplex.fibreH1_eq_of_fibreH0_const {c : ℕ} (h0 : ∀ 𝔭, G.fibreH0 𝔭 = c)
    (𝔭 𝔮 : PrimeSpectrum R) : G.fibreH1 𝔭 = G.fibreH1 𝔮 := by
  haveI : Nontrivial R :=
    ⟨0, 1, fun h01 => 𝔭.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (h01 ▸ 𝔭.asIdeal.zero_mem))⟩
  haveI : StrongRankCondition R := commRing_strongRankCondition R
  have h𝔭 := G.fibre_euler 𝔭
  have h𝔮 := G.fibre_euler 𝔮
  rw [h0 𝔭] at h𝔭
  rw [h0 𝔮] at h𝔮
  omega

p2m_export "CoherentBaseChange.TwoTermComplex" "fibreH1_eq_of_fibreH0_const"

private theorem _root_.CoherentBaseChange.TwoTermComplex.projective_coker_of_isReduced_of_fibreH0_const [IsReduced R] {c : ℕ}
    (h0 : ∀ 𝔭, G.fibreH0 𝔭 = c) : Module.Projective R G.coker := by
  refine Module.projective_of_localization_maximal (fun I hI => ?_)
  let 𝔪 : PrimeSpectrum R := ⟨I, hI.isPrime⟩
  haveI := free_localizedModule_of_isReduced (M := G.coker) (e := G.fibreH1 𝔪)
    (fun 𝔮 => by rw [G.finrank_residue_tensor_coker, G.fibreH1_eq_of_fibreH0_const h0 𝔮 𝔪]) 𝔪
  exact Module.Projective.of_free

p2m_export "CoherentBaseChange.TwoTermComplex" "projective_coker_of_isReduced_of_fibreH0_const"

private theorem _root_.CoherentBaseChange.TwoTermComplex.exists_retraction_range [Module.Projective R G.coker] :
    ∃ r : G.C1 →ₗ[R] LinearMap.range G.d,
      r ∘ₗ (LinearMap.range G.d).subtype = LinearMap.id := by
  obtain ⟨s, hs⟩ := (LinearMap.range G.d).mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (Submodule.Quotient.mk_surjective _))
  have hsec : ∀ q, (LinearMap.range G.d).mkQ (s q) = q := fun q => LinearMap.congr_fun hs q
  have hmem : ∀ x : G.C1, x - s ((LinearMap.range G.d).mkQ x) ∈ LinearMap.range G.d := by
    intro x
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, hsec, sub_self]
  let r : G.C1 →ₗ[R] LinearMap.range G.d :=
    (LinearMap.id - s ∘ₗ (LinearMap.range G.d).mkQ).codRestrict (LinearMap.range G.d) hmem
  refine ⟨r, ?_⟩
  apply LinearMap.ext
  rintro ⟨x, hx⟩
  apply Subtype.ext
  have hx0 : (LinearMap.range G.d).mkQ x = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hx
  simp [r, LinearMap.codRestrict_apply, hx0]

p2m_export "CoherentBaseChange.TwoTermComplex" "exists_retraction_range"

private theorem _root_.CoherentBaseChange.TwoTermComplex.projective_range_of_isReduced_of_fibreH0_const [IsReduced R] {c : ℕ}
    (h0 : ∀ 𝔭, G.fibreH0 𝔭 = c) : Module.Projective R (LinearMap.range G.d) := by
  haveI := G.projective_coker_of_isReduced_of_fibreH0_const h0
  obtain ⟨r, hr⟩ := G.exists_retraction_range
  exact Module.Projective.of_split (LinearMap.range G.d).subtype r hr

p2m_export "CoherentBaseChange.TwoTermComplex" "projective_range_of_isReduced_of_fibreH0_const"

private theorem _root_.CoherentBaseChange.TwoTermComplex.projective_ker_of_isReduced_impl [IsReduced R] {c : ℕ}
    (h0 : ∀ 𝔭, G.fibreH0 𝔭 = c) : Module.Projective R (LinearMap.ker G.d) := by
  haveI := G.projective_range_of_isReduced_of_fibreH0_const h0
  rw [← LinearMap.ker_rangeRestrict]
  exact projective_ker_of_surjective_of_projective G.d.rangeRestrict
    (LinearMap.surjective_rangeRestrict G.d)

p2m_export "CoherentBaseChange.TwoTermComplex" "projective_ker_of_isReduced_impl"

theorem kerBaseChangeHom_eq (A : Type w) [CommRing A] [Algebra R A] :
    G.kerBaseChangeHom A = kerBaseChangeHomOf A G.d := rfl

private theorem _root_.CoherentBaseChange.TwoTermComplex.kerBaseChangeHom_bijective_of_isReduced_impl [IsReduced R] {c : ℕ}
    (h0 : ∀ 𝔭, G.fibreH0 𝔭 = c) (A : Type w) [CommRing A] [Algebra R A] :
    Function.Bijective (G.kerBaseChangeHom A) := by
  haveI := G.projective_coker_of_isReduced_of_fibreH0_const h0
  haveI := G.projective_range_of_isReduced_of_fibreH0_const h0
  set d' := G.d.rangeRestrict with hd'
  set ι := (LinearMap.range G.d).subtype with hι
  have hfac : G.d = ι ∘ₗ d' := (LinearMap.subtype_comp_codRestrict _ _ _).symm
  obtain ⟨r, hr⟩ := G.exists_retraction_range
  have hιinj : Function.Injective (ι.baseChange A) := by
    have hri : (r.baseChange A) ∘ₗ (ι.baseChange A) = LinearMap.id := by
      rw [← LinearMap.baseChange_comp, hr, LinearMap.baseChange_id]
    exact Function.LeftInverse.injective (congrFun (congrArg DFunLike.coe hri))
  have hbc : G.d.baseChange A = (ι.baseChange A) ∘ₗ (d'.baseChange A) := by
    rw [← LinearMap.baseChange_comp]; exact congrArg (LinearMap.baseChange A) hfac
  have hker : ∀ x, x ∈ LinearMap.ker (G.d.baseChange A) ↔ x ∈ LinearMap.ker (d'.baseChange A) := by
    intro x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, hbc, LinearMap.comp_apply]
    exact ⟨fun h => hιinj (by rw [map_zero]; exact h), fun h => by rw [h, map_zero]⟩
  have hbij := kerBaseChangeHomOf_bijective A d' (LinearMap.surjective_rangeRestrict G.d)
  have hkd : LinearMap.ker d' = LinearMap.ker G.d := LinearMap.ker_rangeRestrict G.d
  rw [kerBaseChangeHom_eq]
  refine ⟨fun x y hxy => ?_, fun z => ?_⟩
  · obtain ⟨s, hs⟩ := d'.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr (LinearMap.surjective_rangeRestrict G.d))
    let ρ : G.C0 →ₗ[R] LinearMap.ker G.d :=
      (LinearEquiv.ofEq _ _ hkd).toLinearMap ∘ₗ kerRetraction d' hs
    have hρ : ρ ∘ₗ (LinearMap.ker G.d).subtype = LinearMap.id := by
      ext ⟨w, hw⟩
      have hw' : d' w = 0 := by rw [← LinearMap.mem_ker, hkd]; exact hw
      simp [ρ, hw', kerRetraction_apply_coe]
    have hri : (ρ.baseChange A) ∘ₗ ((LinearMap.ker G.d).subtype.baseChange A) = LinearMap.id := by
      rw [← LinearMap.baseChange_comp, hρ, LinearMap.baseChange_id]
    have hsub_inj : Function.Injective ((LinearMap.ker G.d).subtype.baseChange A) :=
      Function.LeftInverse.injective (congrFun (congrArg DFunLike.coe hri))
    apply hsub_inj
    have hxy' := congrArg (fun t : LinearMap.ker (G.d.baseChange A) => (t : A ⊗[R] G.C0)) hxy
    exact hxy'
  · obtain ⟨z, hz⟩ := z
    have hz' : z ∈ LinearMap.ker (d'.baseChange A) := (hker z).mp hz
    obtain ⟨w, hw⟩ := hbij.2 ⟨z, hz'⟩
    refine ⟨((LinearEquiv.ofEq _ _ hkd).toLinearMap).baseChange A w, ?_⟩
    apply Subtype.ext
    have hw0 := congrArg (fun t : LinearMap.ker (d'.baseChange A) => (t : A ⊗[R] G.C0)) hw
    change (LinearMap.ker G.d).subtype.baseChange A
      (((LinearEquiv.ofEq _ _ hkd).toLinearMap).baseChange A w) = z
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
    have hcomp : (LinearMap.ker G.d).subtype ∘ₗ (LinearEquiv.ofEq _ _ hkd).toLinearMap
        = (LinearMap.ker d').subtype := by
      ext; simp
    rw [hcomp]
    exact hw0

p2m_export "CoherentBaseChange.TwoTermComplex" "kerBaseChangeHom_bijective_of_isReduced_impl"

private theorem _root_.CoherentBaseChange.TwoTermComplex.finrank_residue_ker_of_isReduced_impl [IsReduced R] {c : ℕ}
    (h0 : ∀ 𝔭, G.fibreH0 𝔭 = c) (𝔭 : PrimeSpectrum R) :
    Module.finrank (κ 𝔭) (κ 𝔭 ⊗[R] LinearMap.ker G.d) = c := by
  have hb := G.kerBaseChangeHom_bijective_of_isReduced_impl h0 (κ 𝔭)
  rw [(LinearEquiv.ofBijective (G.kerBaseChangeHom (κ 𝔭)) hb).finrank_eq]
  exact h0 𝔭

p2m_export "CoherentBaseChange.TwoTermComplex" "finrank_residue_ker_of_isReduced_impl"
end CoherentBaseChange.TwoTermComplex
p2m_reactivate "FermatProofs.S_CoherentBaseChange_TwoTermComplex_projective_ker_of_isReduced_of_fibreH0_const.CoherentBaseChange FermatProofs.S_CoherentBaseChange_TwoTermComplex_projective_ker_of_isReduced_of_fibreH0_const.CoherentBaseChange.TwoTermComplex"
p2m_reactivate "FermatProofs.S_CoherentBaseChange_TwoTermComplex_projective_ker_of_isReduced_of_fibreH0_const.CoherentBaseChange"

theorem solution
    {R : Type u} [CommRing R] [IsReduced R] (G : TwoTermComplex.{u, v} R) {c : ℕ}
    (h0 : ∀ 𝔭 : PrimeSpectrum R, G.fibreH0 𝔭 = c) :
    Module.Projective R (LinearMap.ker G.d) ∧
      (∀ (A : Type w) [CommRing A] [Algebra R A], Function.Bijective (G.kerBaseChangeHom A)) ∧
      ∀ 𝔭 : PrimeSpectrum R, Module.finrank 𝔭.asIdeal.ResidueField
        (𝔭.asIdeal.ResidueField ⊗[R] LinearMap.ker G.d) = c :=
  ⟨G.projective_ker_of_isReduced_impl h0,
    fun A _ _ => G.kerBaseChangeHom_bijective_of_isReduced_impl h0 A,
    fun 𝔭 => G.finrank_residue_ker_of_isReduced_impl h0 𝔭⟩
end
end S_CoherentBaseChange_TwoTermComplex_projective_ker_of_isReduced_of_fibreH0_const
end FermatProofs
end
section

universe u v w

open scoped TensorProduct
open CoherentBaseChange

theorem CoherentBaseChange.TwoTermComplex.projective_ker_of_isReduced_of_fibreH0_const
    {R : Type u} [CommRing R] [IsReduced R] (G : TwoTermComplex.{u, v} R) {c : ℕ}
    (h0 : ∀ 𝔭 : PrimeSpectrum R, G.fibreH0 𝔭 = c) :
    Module.Projective R (LinearMap.ker G.d) ∧
      (∀ (A : Type w) [CommRing A] [Algebra R A], Function.Bijective (G.kerBaseChangeHom A)) ∧
      ∀ 𝔭 : PrimeSpectrum R, Module.finrank 𝔭.asIdeal.ResidueField
        (𝔭.asIdeal.ResidueField ⊗[R] LinearMap.ker G.d) = c := by p2m_exact_reverting @_root_.FermatProofs.S_CoherentBaseChange_TwoTermComplex_projective_ker_of_isReduced_of_fibreH0_const.solution
end
section
namespace FermatProofs.S_TwoChartCech_projective_ker_of_isReduced_of_kerMapBaseChange_bijective

set_option autoImplicit false

noncomputable section

open scoped TensorProduct

universe u

namespace TwoChartCech
p2m_export "TwoChartCech" "kerBaseChangeHom kerMap kerMapBaseChange"
p2m_open "TwoChartCech"
namespace KerModel

section Lid
variable {R : Type u} [CommRing R] {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

theorem lid_baseChange (f : M →ₗ[R] N) (x : R ⊗[R] M) :
    TensorProduct.lid R N (f.baseChange R x) = f (TensorProduct.lid R M x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r m => simp [LinearMap.baseChange_tmul]
  | add x y hx hy => simp [map_add, hx, hy]

def kerLidEquiv (f : M →ₗ[R] N) : LinearMap.ker (f.baseChange R) ≃ₗ[R] LinearMap.ker f where
  toFun x := ⟨TensorProduct.lid R M x, by
    rw [LinearMap.mem_ker, ← lid_baseChange, LinearMap.mem_ker.mp x.2, map_zero]⟩
  invFun y := ⟨(TensorProduct.lid R M).symm y, by
    rw [LinearMap.mem_ker]
    apply (TensorProduct.lid R N).injective
    rw [lid_baseChange, LinearEquiv.apply_symm_apply, LinearMap.mem_ker.mp y.2, map_zero]⟩
  map_add' x y := Subtype.ext (by simp)
  map_smul' r x := Subtype.ext (by simp)
  left_inv x := Subtype.ext (by simp)
  right_inv y := Subtype.ext (by simp)
end Lid

variable {R : Type u} [CommRing R] {C0 C1 : Type u} [AddCommGroup C0] [Module R C0] [AddCommGroup C1]
  [Module R C1] {d : C0 →ₗ[R] C1}
  (G : CoherentBaseChange.TwoTermComplex.{u, u} R) (ι0 : G.C0 →ₗ[R] C0) (ι1 : G.C1 →ₗ[R] C1)
  (comm : d ∘ₗ ι0 = ι1 ∘ₗ G.d)
  (hG : ∀ (A : Type u) [CommRing A] [Algebra R A], Function.Bijective (kerMapBaseChange G.d d ι0 ι1 comm A))

include hG in
theorem bijective_kerMap_self : Function.Bijective (kerMap G.d d ι0 ι1 comm) := by
  have h : (kerMap G.d d ι0 ι1 comm) ∘ (kerLidEquiv G.d) = (kerLidEquiv d) ∘ (kerMapBaseChange G.d d ι0 ι1 comm R) := by
    funext x
    apply Subtype.ext
    show ι0 (TensorProduct.lid R G.C0 (x : R ⊗[R] G.C0)) = TensorProduct.lid R C0 ((ι0.baseChange R) (x : R ⊗[R] G.C0))
    rw [lid_baseChange]
  have hb : Function.Bijective ((kerMap G.d d ι0 ι1 comm) ∘ (kerLidEquiv G.d)) := by
    rw [h]; exact (kerLidEquiv d).bijective.comp (hG R)
  exact (Function.Bijective.of_comp_iff _ (kerLidEquiv G.d).bijective).mp hb

def kerEquiv : LinearMap.ker G.d ≃ₗ[R] LinearMap.ker d :=
  LinearEquiv.ofBijective _ (bijective_kerMap_self G ι0 ι1 comm hG)

theorem square (A : Type u) [CommRing A] [Algebra R A] (x : A ⊗[R] LinearMap.ker G.d) :
    kerMapBaseChange G.d d ι0 ι1 comm A (G.kerBaseChangeHom A x)
      = kerBaseChangeHom d A ((kerMap G.d d ι0 ι1 comm).baseChange A x) := by
  apply Subtype.ext
  show (ι0.baseChange A) (((LinearMap.ker G.d).subtype.baseChange A) x)
    = ((LinearMap.ker d).subtype.baseChange A) (((kerMap G.d d ι0 ι1 comm).baseChange A) x)
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
  congr 1

include hG in
theorem bijective_kerBaseChangeHom_iff (A : Type u) [CommRing A] [Algebra R A] :
    Function.Bijective (kerBaseChangeHom d A) ↔ Function.Bijective (G.kerBaseChangeHom A) := by
  have hsq : (kerMapBaseChange G.d d ι0 ι1 comm A) ∘ (G.kerBaseChangeHom A)
      = (kerBaseChangeHom d A) ∘ ((kerMap G.d d ι0 ι1 comm).baseChange A) := funext (square G ι0 ι1 comm A)
  have hl : Function.Bijective ((kerMap G.d d ι0 ι1 comm).baseChange A) :=
    ((kerEquiv G ι0 ι1 comm hG).baseChange R A _ _).bijective
  have hr : Function.Bijective (kerMapBaseChange G.d d ι0 ι1 comm A) := hG A
  constructor
  · intro h
    have : Function.Bijective ((kerBaseChangeHom d A) ∘ ((kerMap G.d d ι0 ι1 comm).baseChange A)) := h.comp hl
    rw [← hsq] at this
    exact (Function.Bijective.of_comp_iff' hr _).mp this
  · intro h
    have : Function.Bijective ((kerMapBaseChange G.d d ι0 ι1 comm A) ∘ (G.kerBaseChangeHom A)) := hr.comp h
    rw [hsq] at this
    exact (Function.Bijective.of_comp_iff _ hl).mp this

include hG in
theorem fibreH0_eq (𝔭 : PrimeSpectrum R) :
    G.fibreH0 𝔭 = Module.finrank 𝔭.asIdeal.ResidueField (LinearMap.ker (d.baseChange 𝔭.asIdeal.ResidueField)) :=
  (LinearEquiv.ofBijective _ (hG 𝔭.asIdeal.ResidueField)).finrank_eq

end KerModel
end TwoChartCech

theorem solution
    {R : Type u} [CommRing R] [IsReduced R] {C0 C1 : Type u} [AddCommGroup C0] [Module R C0]
    [AddCommGroup C1] [Module R C1] {d : C0 →ₗ[R] C1}
    (G : CoherentBaseChange.TwoTermComplex.{u, u} R) (ι0 : G.C0 →ₗ[R] C0) (ι1 : G.C1 →ₗ[R] C1)
    (comm : d ∘ₗ ι0 = ι1 ∘ₗ G.d)
    (hG : ∀ (A : Type u) [CommRing A] [Algebra R A],
      Function.Bijective (TwoChartCech.kerMapBaseChange G.d d ι0 ι1 comm A))
    {n : ℕ} (hH0 : ∀ 𝔭 : PrimeSpectrum R, Module.finrank 𝔭.asIdeal.ResidueField
      (LinearMap.ker (d.baseChange 𝔭.asIdeal.ResidueField)) = n) :
    Module.Projective R (LinearMap.ker d) ∧
      (∀ (A : Type u) [CommRing A] [Algebra R A], Function.Bijective (TwoChartCech.kerBaseChangeHom d A)) ∧
      ∀ 𝔭 : PrimeSpectrum R, Module.finrank 𝔭.asIdeal.ResidueField
          (𝔭.asIdeal.ResidueField ⊗[R] LinearMap.ker d) = n := by
  obtain ⟨hproj, hbc, hrank⟩ :=
    CoherentBaseChange.TwoTermComplex.projective_ker_of_isReduced_of_fibreH0_const.{u, u, u} G
      (fun 𝔭 => by rw [TwoChartCech.KerModel.fibreH0_eq G ι0 ι1 comm hG]; exact hH0 𝔭)
  refine ⟨Module.Projective.of_equiv (TwoChartCech.KerModel.kerEquiv G ι0 ι1 comm hG),
    fun A _ _ => (TwoChartCech.KerModel.bijective_kerBaseChangeHom_iff G ι0 ι1 comm hG A).mpr (hbc A), fun 𝔭 => ?_⟩
  rw [← hrank 𝔭]
  exact ((TwoChartCech.KerModel.kerEquiv G ι0 ι1 comm hG).baseChange R 𝔭.asIdeal.ResidueField _ _).symm.finrank_eq

end
end S_TwoChartCech_projective_ker_of_isReduced_of_kerMapBaseChange_bijective
end FermatProofs
end
section

universe u

open scoped TensorProduct

theorem TwoChartCech.projective_ker_of_isReduced_of_kerMapBaseChange_bijective
    {R : Type u} [CommRing R] [IsReduced R] {C0 C1 : Type u} [AddCommGroup C0] [Module R C0]
    [AddCommGroup C1] [Module R C1] {d : C0 →ₗ[R] C1}
    (G : CoherentBaseChange.TwoTermComplex.{u, u} R) (ι0 : G.C0 →ₗ[R] C0) (ι1 : G.C1 →ₗ[R] C1)
    (comm : d ∘ₗ ι0 = ι1 ∘ₗ G.d)
    (hG : ∀ (A : Type u) [CommRing A] [Algebra R A],
      Function.Bijective (TwoChartCech.kerMapBaseChange G.d d ι0 ι1 comm A))
    {n : ℕ} (hH0 : ∀ 𝔭 : PrimeSpectrum R, Module.finrank 𝔭.asIdeal.ResidueField
      (LinearMap.ker (d.baseChange 𝔭.asIdeal.ResidueField)) = n) :
    Module.Projective R (LinearMap.ker d) ∧
      (∀ (A : Type u) [CommRing A] [Algebra R A], Function.Bijective (TwoChartCech.kerBaseChangeHom d A)) ∧
      ∀ 𝔭 : PrimeSpectrum R, Module.finrank 𝔭.asIdeal.ResidueField
          (𝔭.asIdeal.ResidueField ⊗[R] LinearMap.ker d) = n := by p2m_exact_reverting @_root_.FermatProofs.S_TwoChartCech_projective_ker_of_isReduced_of_kerMapBaseChange_bijective.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_bijective_algebraMap_sections_baseChange_of_isReduced

set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Spec.map_comp Surjective IsAffineOpen.fromSpec_top IsAffineOpen.SpecMap_appLE_fromSpec Spec Spec.map Scheme Scheme.isoSpec_Spec_inv Flat IsReduced HasRingHomProperty.Spec_iff isAffineOpen_top IsAffineOpen HasRingHomProperty geometrically Scheme.ΓSpecIso Scheme.TwoAffineOpenCover Scheme.TwoAffineOpenCover.specMap Scheme.TwoAffineOpenCover.algebraOfHom"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "mk Γ isoSpec_Spec_inv Opens ΓSpecIso TwoAffineOpenCover TwoAffineOpenCover.specMap TwoAffineOpenCover.algebraOfHom"
namespace TwoAffineOpenCover
p2m_export "AlgebraicGeometry.Scheme.TwoAffineOpenCover" "specMap algebraOfHom restrictAlgHom cover structureSheafSections toH0 toH0_apply_coe pullback isAffineOpen_U0 isAffineOpen_inf U1 U0 mk isAffineOpen_U1 toH0_bijective exists_baseChangeIsos_structureSheaf"
p2m_open "AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicGeometry.Scheme AlgebraicGeometry"

namespace PushforwardStructureSheaf

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (c : X ⟶ Spec (.of R))

theorem specMap_algebraMap_eq' (U : X.Opens) (hU : IsAffineOpen U) :
    letI := algebraOfHom c U
    Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, U))) = hU.fromSpec ≫ c := by
  letI := algebraOfHom c U
  have halg : (algebraMap R Γ(X, U)) = ((Scheme.ΓSpecIso (.of R)).inv ≫ c.appLE ⊤ U le_top).hom := rfl
  rw [halg, CommRingCat.ofHom_hom, Spec.map_comp, ← Scheme.isoSpec_Spec_inv, ← IsAffineOpen.fromSpec_top,
    IsAffineOpen.SpecMap_appLE_fromSpec c (isAffineOpen_top (Spec (.of R))) hU (le_top : U ≤ c ⁻¹ᵁ ⊤)]

theorem flat_sections [Flat c] (U : X.Opens) (hU : IsAffineOpen U) :
    letI := algebraOfHom c U; Module.Flat R Γ(X, U) := by
  letI := algebraOfHom c U
  have hflat : Flat (Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, U)))) := by
    rw [specMap_algebraMap_eq' c U hU]; infer_instance
  exact (HasRingHomProperty.Spec_iff (P := @Flat)).mp hflat

theorem flat_prod' {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module.Flat R M] [Module.Flat R N] : Module.Flat R (M × N) := by
  rw [Module.Flat.iff_rTensor_injectiveₛ]
  intro P _ _ Q
  have hM : Function.Injective (Q.subtype.rTensor M) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ Q.subtype_injective
  have hN : Function.Injective (Q.subtype.rTensor N) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ Q.subtype_injective
  have key : (TensorProduct.prodRight R R P M N).toLinearMap ∘ₗ (Q.subtype.rTensor (M × N))
      = ((Q.subtype.rTensor M).prodMap (Q.subtype.rTensor N)) ∘ₗ (TensorProduct.prodRight R R Q M N).toLinearMap := by
    apply TensorProduct.ext'; intro a mn; simp [TensorProduct.prodRight_tmul]
  intro x y hxy
  have hL : ((TensorProduct.prodRight R R P M N).toLinearMap ∘ₗ (Q.subtype.rTensor (M × N))) x
      = ((TensorProduct.prodRight R R P M N).toLinearMap ∘ₗ (Q.subtype.rTensor (M × N))) y := by
    simp only [LinearMap.comp_apply, hxy]
  rw [key] at hL
  simp only [LinearMap.comp_apply] at hL
  exact (TensorProduct.prodRight R R Q M N).injective ((hM.prodMap hN) hL)

theorem bijective_algebraMap_of_finrank_eq_one {B : Type u} [CommRing B] [Algebra R B] [IsLocalRing R]
    [Module.Finite R B] [Module.Free R B]
    (h1 : Module.finrank (IsLocalRing.ResidueField R) ((IsLocalRing.ResidueField R) ⊗[R] B) = 1) :
    Function.Bijective (algebraMap R B) := by
  classical
  let κ := IsLocalRing.ResidueField R
  haveI : Nontrivial (κ ⊗[R] B) := Module.nontrivial_of_finrank_pos (R := κ) (by rw [h1]; exact Nat.one_pos)
  have hne : ((1 : κ) ⊗ₜ[R] (1 : B)) ≠ 0 := by rw [← Algebra.TensorProduct.one_def]; exact one_ne_zero
  let b : Module.Basis Unit κ (κ ⊗[R] B) := FiniteDimensional.basisSingleton Unit h1 _ hne
  have hspan : Submodule.span R (Set.range fun _ : Unit => (1 : B)) = ⊤ :=
    IsLocalRing.span_eq_top_of_tmul_eq_basis (fun _ : Unit => (1 : B)) b
      (fun i => by rw [FiniteDimensional.basisSingleton_apply])
  have hsurj : Function.Surjective (algebraMap R B) := by
    intro x
    have hx : x ∈ Submodule.span R (Set.range fun _ : Unit => (1 : B)) := by rw [hspan]; trivial
    rw [Set.range_const, Submodule.mem_span_singleton] at hx
    obtain ⟨r, rfl⟩ := hx
    exact ⟨r, by rw [Algebra.smul_def, mul_one]⟩
  have hrank : Module.finrank R B = 1 := by rw [← Module.finrank_baseChange (R := κ)]; exact h1
  let e : B ≃ₗ[R] R := LinearEquiv.ofFinrankEq B R (by rw [hrank, Module.finrank_self])
  let f : R →ₗ[R] R := e.toLinearMap ∘ₗ (Algebra.linearMap R B)
  have hf : Function.Surjective f := e.surjective.comp hsurj
  have hfinj : Function.Injective f := OrzechProperty.injective_of_surjective_endomorphism f hf
  refine ⟨fun x y hxy => hfinj ?_, hsurj⟩
  show e (algebraMap R B x) = e (algebraMap R B y)
  rw [hxy]

theorem bijective_algebraMap_of_forall_finrank_eq_one {B : Type u} [CommRing B] [Algebra R B]
    [Module.Finite R B] [Module.Projective R B]
    (h1 : ∀ 𝔭 : PrimeSpectrum R, Module.finrank 𝔭.asIdeal.ResidueField (𝔭.asIdeal.ResidueField ⊗[R] B) = 1) :
    Function.Bijective (algebraMap R B) := by

  change Function.Bijective (Algebra.linearMap R B)
  refine bijective_of_isLocalized_maximal
    (fun P _ => Localization.AtPrime P) (fun P _ => Algebra.linearMap R (Localization.AtPrime P))
    (fun P _ => Localization.AtPrime P ⊗[R] B) (fun P _ => TensorProduct.mk R (Localization.AtPrime P) B 1)
    (Algebra.linearMap R B) ?_
  intro P hP
  let R' := Localization.AtPrime P

  haveI : Module.Finite R' (R' ⊗[R] B) := inferInstance
  haveI : Module.Projective R' (R' ⊗[R] B) := inferInstance
  haveI : Module.Flat R' (R' ⊗[R] B) := inferInstance
  haveI : Module.Free R' (R' ⊗[R] B) := Module.free_of_flat_of_isLocalRing
  have hdim : Module.finrank (IsLocalRing.ResidueField R') ((IsLocalRing.ResidueField R') ⊗[R'] (R' ⊗[R] B)) = 1 := by
    rw [(TensorProduct.AlgebraTensorModule.cancelBaseChange R R' (IsLocalRing.ResidueField R')
      (IsLocalRing.ResidueField R') B).finrank_eq]
    exact h1 ⟨P, hP.isPrime⟩
  have hloc : Function.Bijective (algebraMap R' (R' ⊗[R] B)) := bijective_algebraMap_of_finrank_eq_one hdim

  have hmap : (IsLocalizedModule.map P.primeCompl (Algebra.linearMap R (Localization.AtPrime P))
      (TensorProduct.mk R (Localization.AtPrime P) B 1)) (Algebra.linearMap R B)
      = (Algebra.linearMap R' (R' ⊗[R] B)).restrictScalars R := by
    apply IsLocalizedModule.ext P.primeCompl (Algebra.linearMap R (Localization.AtPrime P))
      (IsLocalizedModule.map_units (TensorProduct.mk R (Localization.AtPrime P) B 1))
    rw [IsLocalizedModule.map_comp]
    ext
    simp [Algebra.algebraMap_eq_smul_one]
    rw [Algebra.linearMap_apply, map_one, Algebra.TensorProduct.one_def]
  rw [hmap]
  exact hloc

end PushforwardStructureSheaf

open PushforwardStructureSheaf

theorem bijective_algebraMap_sections_baseChange_of_isReduced'
    {R : Type u} [CommRing R] [IsNoetherianRing R] [_root_.IsReduced R]
    {X : Scheme.{u}} (𝒱 : X.TwoAffineOpenCover) (c : X ⟶ Spec (.of R)) [Flat c]
    (hfin : Module.Finite R (𝒱.structureSheafSections c).H0 ∧ Module.Finite R (𝒱.structureSheafSections c).H1)
    (hH0 : ∀ (K : Type u) [Field K] [Algebra R K],
      Module.finrank K (LinearMap.ker ((𝒱.structureSheafSections c).cechDiff.baseChange K)) = 1)
    (A : Type u) [CommRing A] [Algebra R A] :
    letI := algebraOfHom (Limits.pullback.snd c (specMap R A)) ⊤
    Function.Bijective (algebraMap A Γ(Limits.pullback c (specMap R A), ⊤)) := by
  classical
  letI instA := algebraOfHom (Limits.pullback.snd c (specMap R A)) ⊤

  set S := 𝒱.structureSheafSections c with hS
  haveI : Module.Flat R (𝒱.cover c).A0 := flat_sections c 𝒱.U0 𝒱.isAffineOpen_U0
  haveI : Module.Flat R (𝒱.cover c).A1 := flat_sections c 𝒱.U1 𝒱.isAffineOpen_U1
  haveI : Module.Flat R (𝒱.cover c).A01 := flat_sections c (𝒱.U0 ⊓ 𝒱.U1) 𝒱.isAffineOpen_inf
  haveI : Module.Flat R (S.M0 × S.M1) := flat_prod'
  haveI : Module.Flat R S.M01 := inferInstanceAs (Module.Flat R (𝒱.cover c).A01)
  haveI : Module.Finite R (LinearMap.ker S.cechDiff) := hfin.1
  haveI : Module.Finite R (S.M01 ⧸ LinearMap.range S.cechDiff) := hfin.2
  obtain ⟨G, ι0, ι1, comm, hG⟩ := TwoChartCech.exists_twoTermComplex_kerMapBaseChange_bijective S.cechDiff
  obtain ⟨hproj, hbc, hrank⟩ :=
    TwoChartCech.projective_ker_of_isReduced_of_kerMapBaseChange_bijective G ι0 ι1 comm hG (n := 1)
      (fun 𝔭 => hH0 𝔭.asIdeal.ResidueField)

  letI instB := algebraOfHom c ⊤
  let eB : Γ(X, ⊤) ≃ₗ[R] S.H0 := LinearEquiv.ofBijective (𝒱.toH0 c) (toH0_bijective 𝒱 c)
  haveI : Module.Finite R Γ(X, ⊤) := Module.Finite.equiv eB.symm
  haveI : Module.Projective R Γ(X, ⊤) := Module.Projective.of_equiv eB.symm

  have hdim : ∀ 𝔭 : PrimeSpectrum R,
      Module.finrank 𝔭.asIdeal.ResidueField (𝔭.asIdeal.ResidueField ⊗[R] Γ(X, ⊤)) = 1 := by
    intro 𝔭
    rw [(eB.baseChange R 𝔭.asIdeal.ResidueField _ _).finrank_eq]
    exact hrank 𝔭
  have hB : Function.Bijective (algebraMap R Γ(X, ⊤)) := bijective_algebraMap_of_forall_finrank_eq_one hdim

  obtain ⟨e0, e1, e01, eH0, eH1, he0, he1, overlapIso_one_tmul, heH0, -⟩ := exists_baseChangeIsos_structureSheaf 𝒱 c A
  have hA : Function.Bijective (letI := algebraOfHom (Limits.pullback.snd c (specMap R A)) ⊤;
      (𝒱.pullback c A).toH0 (Limits.pullback.snd c (specMap R A))) := toH0_bijective _ _

  let u : S.H0 := 𝒱.toH0 c 1
  have hu : (u : S.M0 × S.M1)
      = ((X.presheaf.map (homOfLE (le_top : 𝒱.U0 ≤ ⊤)).op).hom 1,
          (X.presheaf.map (homOfLE (le_top : 𝒱.U1 ≤ ⊤)).op).hom 1) := toH0_apply_coe 𝒱 c 1

  let eR : R ≃ₗ[R] S.H0 :=
    LinearEquiv.ofBijective ((𝒱.toH0 c) ∘ₗ Algebra.linearMap R Γ(X, ⊤)) ((toH0_bijective 𝒱 c).comp hB)
  have heR : eR 1 = u := by
    show 𝒱.toH0 c (algebraMap R Γ(X, ⊤) 1) = 𝒱.toH0 c 1
    rw [RingHom.map_one]
  let ι : A → A ⊗[R] S.H0 := fun a => a ⊗ₜ[R] u
  have hιbij : Function.Bijective ι := by
    have hι : ι = (eR.baseChange R A _ _) ∘ (TensorProduct.rid R A).symm := by
      funext a
      show a ⊗ₜ[R] u = (eR.baseChange R A _ _) ((TensorProduct.rid R A).symm a)
      rw [TensorProduct.rid_symm_apply, LinearEquiv.baseChange_tmul, heR]
    rw [hι]
    exact (eR.baseChange R A _ _).bijective.comp (TensorProduct.rid R A).symm.bijective

  have hE0 : ∀ a : A, e0 (a ⊗ₜ[R] ((X.presheaf.map (homOfLE (le_top : 𝒱.U0 ≤ ⊤)).op).hom 1))
      = algebraMap A ((𝒱.pullback c A).cover (Limits.pullback.snd c (specMap R A))).A0 a := by
    intro a
    have hsm : ∀ x : (𝒱.cover c).A0, a ⊗ₜ[R] x = a • ((1 : A) ⊗ₜ[R] x) := fun x => by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hsm, map_smul, he0, map_one, map_one, Algebra.smul_def]
    exact mul_one _
  have hE1 : ∀ a : A, e1 (a ⊗ₜ[R] ((X.presheaf.map (homOfLE (le_top : 𝒱.U1 ≤ ⊤)).op).hom 1))
      = algebraMap A ((𝒱.pullback c A).cover (Limits.pullback.snd c (specMap R A))).A1 a := by
    intro a
    have hsm : ∀ x : (𝒱.cover c).A1, a ⊗ₜ[R] x = a • ((1 : A) ⊗ₜ[R] x) := fun x => by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hsm, map_smul, he1, map_one, map_one, Algebra.smul_def]
    exact mul_one _

  have key : ∀ a : A,
      (letI := algebraOfHom (Limits.pullback.snd c (specMap R A)) ⊤;
        (𝒱.pullback c A).toH0 (Limits.pullback.snd c (specMap R A))
          (algebraMap A Γ(Limits.pullback c (specMap R A), ⊤) a))
        = eH0 (TwoChartCech.kerBaseChangeHom S.cechDiff A (ι a)) := by
    intro a
    letI := algebraOfHom (Limits.pullback.snd c (specMap R A)) ⊤
    letI := algebraOfHom (Limits.pullback.snd c (specMap R A)) (𝒱.pullback c A).U0
    letI := algebraOfHom (Limits.pullback.snd c (specMap R A)) (𝒱.pullback c A).U1
    apply Subtype.ext
    rw [heH0, toH0_apply_coe, TwoChartCech.kerBaseChangeHom_apply_coe]
    show _ = (e0 (TensorProduct.prodRight R A A _ _ (((LinearMap.ker S.cechDiff).subtype.baseChange A) (a ⊗ₜ[R] u))).1,
      e1 (TensorProduct.prodRight R A A _ _ (((LinearMap.ker S.cechDiff).subtype.baseChange A) (a ⊗ₜ[R] u))).2)
    rw [LinearMap.baseChange_tmul, Submodule.subtype_apply, hu, TensorProduct.prodRight_tmul, hE0, hE1]
    exact Prod.ext
      ((restrictAlgHom (Limits.pullback.snd c (specMap R A)) (le_top : (𝒱.pullback c A).U0 ≤ ⊤)).commutes a)
      ((restrictAlgHom (Limits.pullback.snd c (specMap R A)) (le_top : (𝒱.pullback c A).U1 ≤ ⊤)).commutes a)

  have hcomp : (letI := algebraOfHom (Limits.pullback.snd c (specMap R A)) ⊤;
      ((𝒱.pullback c A).toH0 (Limits.pullback.snd c (specMap R A)))
        ∘ (algebraMap A Γ(Limits.pullback c (specMap R A), ⊤)))
      = eH0 ∘ (TwoChartCech.kerBaseChangeHom S.cechDiff A) ∘ ι := funext key
  have hbij : Function.Bijective (letI := algebraOfHom (Limits.pullback.snd c (specMap R A)) ⊤;
      ((𝒱.pullback c A).toH0 (Limits.pullback.snd c (specMap R A)))
        ∘ (algebraMap A Γ(Limits.pullback c (specMap R A), ⊤))) := by
    rw [hcomp]; exact eH0.bijective.comp ((hbc A).comp hιbij)
  exact (Function.Bijective.of_comp_iff' hA _).mp hbij

end AlgebraicGeometry.Scheme.TwoAffineOpenCover

open _root_.AlgebraicGeometry _root_.FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_bijective_algebraMap_sections_baseChange_of_isReduced.AlgebraicGeometry in
theorem solution
    {R : Type u} [CommRing R] [IsNoetherianRing R] [_root_.IsReduced R]
    {X : Scheme.{u}} (𝒱 : X.TwoAffineOpenCover) (c : X ⟶ Spec (.of R)) [Flat c]
    (hfin : Module.Finite R (𝒱.structureSheafSections c).H0 ∧ Module.Finite R (𝒱.structureSheafSections c).H1)
    (hH0 : ∀ (K : Type u) [Field K] [Algebra R K],
      Module.finrank K (LinearMap.ker ((𝒱.structureSheafSections c).cechDiff.baseChange K)) = 1)
    (A : Type u) [CommRing A] [Algebra R A] :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom
      (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R A)) ⊤
    Function.Bijective (algebraMap A Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A), ⊤)) :=
  AlgebraicGeometry.Scheme.TwoAffineOpenCover.bijective_algebraMap_sections_baseChange_of_isReduced' 𝒱 c hfin hH0 A

end
end S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_bijective_algebraMap_sections_baseChange_of_isReduced
end FermatProofs
end
section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

theorem AlgebraicGeometry.Scheme.TwoAffineOpenCover.bijective_algebraMap_sections_baseChange_of_isReduced
    {R : Type u} [CommRing R] [IsNoetherianRing R] [_root_.IsReduced R]
    {X : Scheme.{u}} (𝒱 : X.TwoAffineOpenCover) (c : X ⟶ Spec (.of R)) [Flat c]
    (hfin : Module.Finite R (𝒱.structureSheafSections c).H0 ∧ Module.Finite R (𝒱.structureSheafSections c).H1)
    (hH0 : ∀ (K : Type u) [Field K] [Algebra R K],
      Module.finrank K (LinearMap.ker ((𝒱.structureSheafSections c).cechDiff.baseChange K)) = 1)
    (A : Type u) [CommRing A] [Algebra R A] :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom
      (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R A)) ⊤
    Function.Bijective (algebraMap A Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A), ⊤)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_bijective_algebraMap_sections_baseChange_of_isReduced.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_SmoothProperCurve_FiniteMapData_finite_H0_H1_lineBundle

set_option autoImplicit false

noncomputable section

universe u

p2m_open "CategoryTheory AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_SmoothProperCurve_FiniteMapData_finite_H0_H1_lineBundle.AlgebraicGeometry Opposite NeronModelInfra"

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Spec Scheme IsAffineOpen SmoothProperCurve.FiniteMapData Scheme.TwoAffineOpenCover"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "Γ basicOpen Opens basicOpen_le Cover TwoAffineOpenCover"
namespace TwoAffineOpenCover
p2m_export "AlgebraicGeometry.Scheme.TwoAffineOpenCover" "cover cover_ρ0_apply cover_ρ1_apply lineBundleSections"
p2m_open "AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicGeometry.Scheme AlgebraicGeometry"
namespace ChartFiniteInstances

variable {X : Scheme.{u}}

abbrev res {U W : X.Opens} (h : W ≤ U) : Γ(X, U) → Γ(X, W) := fun x => (X.presheaf.map (homOfLE h).op).hom x

theorem res_res' {V₁ V₂ V₃ : X.Opens} (h₂₁ : V₂ ≤ V₁) (h₃₂ : V₃ ≤ V₂) (x : Γ(X, V₁)) :
    res h₃₂ (res h₂₁ x) = res (h₃₂.trans h₂₁) x := by
  show (X.presheaf.map (homOfLE h₃₂).op).hom ((X.presheaf.map (homOfLE h₂₁).op).hom x) = _
  rw [← CategoryTheory.ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl

theorem res_self {V : X.Opens} (h : V ≤ V) (x : Γ(X, V)) : res h x = x := by
  show (X.presheaf.map (homOfLE h).op).hom x = x
  rw [Subsingleton.elim (homOfLE h) (𝟙 V), op_id, X.presheaf.map_id]; rfl

theorem exists_pow_mul_eq_res {U W : X.Opens} (hU : IsAffineOpen U) (f : Γ(X, U)) (hW : W = X.basicOpen f)
    (m : Γ(X, W)) :
    ∃ (x : Γ(X, U)) (n : ℕ), res (hW.le.trans (X.basicOpen_le f)) f ^ n * m
      = res (hW.le.trans (X.basicOpen_le f)) x := by
  subst hW
  haveI := hU.isLocalization_basicOpen f
  obtain ⟨⟨x, ⟨_, n, rfl⟩⟩, h⟩ := IsLocalization.surj (Submonoid.powers f) m
  refine ⟨x, n, ?_⟩

  rw [mul_comm]
  simp [map_pow] at h
  exact h

theorem exists_pow_mul_eq_zero {U W : X.Opens} (hU : IsAffineOpen U) (f : Γ(X, U)) (hW : W = X.basicOpen f)
    (x : Γ(X, U)) (hx : res (hW.le.trans (X.basicOpen_le f)) x = 0) :
    ∃ n : ℕ, f ^ n * x = 0 := by
  subst hW
  haveI := hU.isLocalization_basicOpen f
  have hx' : algebraMap Γ(X, U) Γ(X, X.basicOpen f) x = 0 := hx
  rw [IsLocalization.map_eq_zero_iff (Submonoid.powers f)] at hx'
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := hx'
  exact ⟨n, hn⟩

theorem finite_adjoin_of_aeval_finite {R : Type u} [CommRing R] {A : Type u} [CommRing A] [Algebra R A] (f : A)
    (h : (Polynomial.aeval f : Polynomial R →ₐ[R] A).toRingHom.Finite) :
    Module.Finite (Algebra.adjoin R ({f} : Set A)) A := by
  letI : Algebra (Polynomial R) A := (Polynomial.aeval f : Polynomial R →ₐ[R] A).toRingHom.toAlgebra
  haveI : Module.Finite (Polynomial R) A := h
  obtain ⟨s, hs⟩ := Module.finite_def.mp (inferInstance : Module.Finite (Polynomial R) A)
  refine Module.finite_def.mpr ⟨s, ?_⟩
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ Submodule.span (Polynomial R) (s : Set A) := by rw [hs]; trivial
  refine Submodule.span_induction (p := fun y _ => y ∈ Submodule.span (Algebra.adjoin R ({f} : Set A)) (s : Set A))
    (fun y hy => Submodule.subset_span hy) (Submodule.zero_mem _) (fun y z _ _ hy hz => Submodule.add_mem _ hy hz)
    (fun p y _ hy => ?_) hx

  have hp : (Polynomial.aeval f p : A) ∈ Algebra.adjoin R ({f} : Set A) := by
    rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨p, rfl⟩
  have : (p • y : A) = (⟨Polynomial.aeval f p, hp⟩ : Algebra.adjoin R ({f} : Set A)) • y := rfl
  show p • y ∈ Submodule.span (Algebra.adjoin R ({f} : Set A)) (s : Set A)
  rw [this]
  exact Submodule.smul_mem _ _ hy

end ChartFiniteInstances
end AlgebraicGeometry.Scheme.TwoAffineOpenCover

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Spec Scheme IsAffineOpen SmoothProperCurve.FiniteMapData Scheme.TwoAffineOpenCover"
namespace SmoothProperCurve
p2m_export "AlgebraicGeometry.SmoothProperCurve" "FiniteMapData"
namespace FiniteMapData
p2m_export "AlgebraicGeometry.SmoothProperCurve.FiniteMapData" "twoAffineOpenCover finite_f U f m V isAffineOpen_U inf_eq_basicOpen_g isAffineOpen_V finite_g g inf_eq_basicOpen res_f_mul_res_g"
p2m_open "AlgebraicGeometry.SmoothProperCurve.FiniteMapData AlgebraicGeometry.SmoothProperCurve AlgebraicGeometry"

p2m_open "AlgebraicGeometry.Scheme.TwoAffineOpenCover FermatProofs.S_AlgebraicGeometry_SmoothProperCurve_FiniteMapData_finite_H0_H1_lineBundle.AlgebraicGeometry.Scheme.TwoAffineOpenCover FermatProofs.S_AlgebraicGeometry_SmoothProperCurve_FiniteMapData_finite_H0_H1_lineBundle.AlgebraicGeometry.Scheme.TwoAffineOpenCover.ChartFiniteInstances"

variable {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (.of R)}
  {ε : SchemeHomOver (𝟙 (Spec (.of R))) c} (𝔉 : FiniteMapData c ε)

theorem chart_inf_le_right : 𝔉.V ⊓ 𝔉.U ≤ 𝔉.U := inf_le_right
theorem chart_inf_le_left : 𝔉.V ⊓ 𝔉.U ≤ 𝔉.V := inf_le_left
private theorem _root_.AlgebraicGeometry.SmoothProperCurve.FiniteMapData.eq_basicOpen_g : 𝔉.V ⊓ 𝔉.U = C.basicOpen 𝔉.g := by rw [inf_comm, 𝔉.inf_eq_basicOpen_g]
p2m_export "AlgebraicGeometry.SmoothProperCurve.FiniteMapData" "eq_basicOpen_g"
private theorem _root_.AlgebraicGeometry.SmoothProperCurve.FiniteMapData.eq_basicOpen_f : 𝔉.V ⊓ 𝔉.U = C.basicOpen 𝔉.f := by rw [inf_comm, 𝔉.inf_eq_basicOpen]

p2m_export "AlgebraicGeometry.SmoothProperCurve.FiniteMapData" "eq_basicOpen_f"
variable (c) in

private abbrev _root_.AlgebraicGeometry.SmoothProperCurve.FiniteMapData.gA0 : (𝔉.twoAffineOpenCover.cover c).A0 := 𝔉.g
p2m_export "AlgebraicGeometry.SmoothProperCurve.FiniteMapData" "gA0"
variable (c) in

private abbrev _root_.AlgebraicGeometry.SmoothProperCurve.FiniteMapData.fA1 : (𝔉.twoAffineOpenCover.cover c).A1 := 𝔉.f

p2m_export "AlgebraicGeometry.SmoothProperCurve.FiniteMapData" "fA1"

private theorem _root_.AlgebraicGeometry.SmoothProperCurve.FiniteMapData.ρ0_g_mul_ρ1_f :
    (𝔉.twoAffineOpenCover.cover c).ρ0 (𝔉.gA0 c) * (𝔉.twoAffineOpenCover.cover c).ρ1 (𝔉.fA1 c) = 1 := by
  rw [cover_ρ0_apply, cover_ρ1_apply, mul_comm]
  have h := congrArg (res (X := C) (inf_comm 𝔉.V 𝔉.U).le) 𝔉.res_f_mul_res_g
  simp only [res, map_mul, map_one] at h
  rw [← CategoryTheory.ConcreteCategory.comp_apply, ← Functor.map_comp,
    ← CategoryTheory.ConcreteCategory.comp_apply, ← Functor.map_comp] at h
  exact h

p2m_export "AlgebraicGeometry.SmoothProperCurve.FiniteMapData" "ρ0_g_mul_ρ1_f"
private theorem _root_.AlgebraicGeometry.SmoothProperCurve.FiniteMapData.loc0 (m : (𝔉.twoAffineOpenCover.cover c).A01) :
    ∃ (x : (𝔉.twoAffineOpenCover.cover c).A0) (n : ℕ),
      (𝔉.twoAffineOpenCover.cover c).ρ0 (𝔉.gA0 c) ^ n * m = (𝔉.twoAffineOpenCover.cover c).ρ0 x := by
  obtain ⟨x, n, h⟩ := exists_pow_mul_eq_res 𝔉.isAffineOpen_V 𝔉.g 𝔉.eq_basicOpen_g m
  exact ⟨x, n, h⟩

p2m_export "AlgebraicGeometry.SmoothProperCurve.FiniteMapData" "loc0"
private theorem _root_.AlgebraicGeometry.SmoothProperCurve.FiniteMapData.loc1 (m : (𝔉.twoAffineOpenCover.cover c).A01) :
    ∃ (y : (𝔉.twoAffineOpenCover.cover c).A1) (n : ℕ),
      (𝔉.twoAffineOpenCover.cover c).ρ1 (𝔉.fA1 c) ^ n * m = (𝔉.twoAffineOpenCover.cover c).ρ1 y := by
  obtain ⟨y, n, h⟩ := exists_pow_mul_eq_res 𝔉.isAffineOpen_U 𝔉.f 𝔉.eq_basicOpen_f m
  exact ⟨y, n, h⟩

p2m_export "AlgebraicGeometry.SmoothProperCurve.FiniteMapData" "loc1"
private theorem _root_.AlgebraicGeometry.SmoothProperCurve.FiniteMapData.tors0 (x : (𝔉.twoAffineOpenCover.cover c).A0) (hx : (𝔉.twoAffineOpenCover.cover c).ρ0 x = 0) :
    ∃ n : ℕ, 𝔉.gA0 c ^ n * x = 0 :=
  exists_pow_mul_eq_zero 𝔉.isAffineOpen_V 𝔉.g 𝔉.eq_basicOpen_g x hx

p2m_export "AlgebraicGeometry.SmoothProperCurve.FiniteMapData" "tors0"
private theorem _root_.AlgebraicGeometry.SmoothProperCurve.FiniteMapData.tors1 (y : (𝔉.twoAffineOpenCover.cover c).A1) (hy : (𝔉.twoAffineOpenCover.cover c).ρ1 y = 0) :
    ∃ n : ℕ, 𝔉.fA1 c ^ n * y = 0 :=
  exists_pow_mul_eq_zero 𝔉.isAffineOpen_U 𝔉.f 𝔉.eq_basicOpen_f y hy

p2m_export "AlgebraicGeometry.SmoothProperCurve.FiniteMapData" "tors1"

private theorem _root_.AlgebraicGeometry.SmoothProperCurve.FiniteMapData.chartFinite_lineBundle (t : (𝔉.twoAffineOpenCover.cover c).A01ˣ) :
    let 𝒰 := 𝔉.twoAffineOpenCover.cover c
    let S := 𝔉.twoAffineOpenCover.lineBundleSections c t
    (𝒰.ρ0 (𝔉.gA0 c) * 𝒰.ρ1 (𝔉.fA1 c) = 1) ∧
    Module.Finite (Algebra.adjoin R ({𝔉.gA0 c} : Set 𝒰.A0)) S.M0 ∧
    Module.Finite (Algebra.adjoin R ({𝔉.fA1 c} : Set 𝒰.A1)) S.M1 ∧
    (∀ m : S.M01, ∃ n : ℕ, (𝒰.ρ0 (𝔉.gA0 c)) ^ n • m ∈ LinearMap.range S.r0) ∧
    (∀ m : S.M01, ∃ n : ℕ, (𝒰.ρ1 (𝔉.fA1 c)) ^ n • m ∈ LinearMap.range S.r1) ∧
    (∀ x : S.M0, S.r0 x = 0 → ∃ n : ℕ, 𝔉.gA0 c ^ n • x = 0) ∧
    (∀ y : S.M1, S.r1 y = 0 → ∃ n : ℕ, 𝔉.fA1 c ^ n • y = 0) := by
  intro 𝒰 S
  refine ⟨𝔉.ρ0_g_mul_ρ1_f, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact finite_adjoin_of_aeval_finite (𝔉.gA0 c) 𝔉.finite_g
  · exact finite_adjoin_of_aeval_finite (𝔉.fA1 c) 𝔉.finite_f
  · intro m
    obtain ⟨x, n, h⟩ := 𝔉.loc0 m
    exact ⟨n, x, by rw [TwoChartCech.Cover.lineBundle_r0_apply, smul_eq_mul]; exact h.symm⟩
  · intro m
    obtain ⟨y, n, h⟩ := 𝔉.loc1 ((↑t⁻¹ : 𝒰.A01) * m)
    refine ⟨n, y, ?_⟩
    rw [TwoChartCech.Cover.lineBundle_r1_apply, smul_eq_mul, ← h, mul_left_comm, ← mul_assoc (t : 𝒰.A01),
      Units.mul_inv, one_mul]
  · intro x hx
    rw [TwoChartCech.Cover.lineBundle_r0_apply] at hx
    obtain ⟨n, hn⟩ := 𝔉.tors0 x hx
    exact ⟨n, by rw [smul_eq_mul]; exact hn⟩
  · intro y hy
    rw [TwoChartCech.Cover.lineBundle_r1_apply] at hy
    obtain ⟨n, hn⟩ := 𝔉.tors1 y ((Units.mul_right_eq_zero t).mp hy)
    exact ⟨n, by rw [smul_eq_mul]; exact hn⟩

p2m_export "AlgebraicGeometry.SmoothProperCurve.FiniteMapData" "chartFinite_lineBundle"
end AlgebraicGeometry.SmoothProperCurve.FiniteMapData

theorem solution
    {R : Type u} [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} {c : C ⟶ Spec (.of R)}
    {ε : SchemeHomOver (𝟙 (Spec (.of R))) c} (𝔉 : SmoothProperCurve.FiniteMapData c ε)
    (t : (𝔉.twoAffineOpenCover.cover c).A01ˣ) :
    Module.Finite R (𝔉.twoAffineOpenCover.lineBundleSections c t).H0 ∧
      Module.Finite R (𝔉.twoAffineOpenCover.lineBundleSections c t).H1 := by
  obtain ⟨hfg, hfin0, hfin1, hloc0, hloc1, htors0, htors1⟩ := 𝔉.chartFinite_lineBundle t
  exact ⟨TwoChartCech.Sections.finite_H0_of_chartFinite _ (𝔉.gA0 c) (𝔉.fA1 c) hfg hfin0 hfin1 hloc0 hloc1 htors0 htors1,
    TwoChartCech.Sections.finite_H1_of_chartFinite _ (𝔉.gA0 c) (𝔉.fA1 c) hfg hfin0 hloc0 hloc1⟩

end
end S_AlgebraicGeometry_SmoothProperCurve_FiniteMapData_finite_H0_H1_lineBundle
end FermatProofs
end
section

universe u

open CategoryTheory AlgebraicGeometry NeronModelInfra

theorem AlgebraicGeometry.SmoothProperCurve.FiniteMapData.finite_H0_H1_lineBundle
    {R : Type u} [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} {c : C ⟶ Spec (.of R)}
    {ε : SchemeHomOver (𝟙 (Spec (.of R))) c} (𝔉 : SmoothProperCurve.FiniteMapData c ε)
    (t : (𝔉.twoAffineOpenCover.cover c).A01ˣ) :
    Module.Finite R (𝔉.twoAffineOpenCover.lineBundleSections c t).H0 ∧
      Module.Finite R (𝔉.twoAffineOpenCover.lineBundleSections c t).H1 := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_SmoothProperCurve_FiniteMapData_finite_H0_H1_lineBundle.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_finrank_ker_cechDiff_baseChange_eq_one

set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

namespace TwoChartCech
p2m_export "TwoChartCech" "kerBaseChangeHom kerBaseChangeHom_apply_coe"
p2m_open "TwoChartCech"

theorem kerBaseChangeHom_bijective_of_flat {R : Type u} [CommRing R] {C0 C1 : Type u} [AddCommGroup C0]
    [Module R C0] [AddCommGroup C1] [Module R C1] (d : C0 →ₗ[R] C1) (A : Type u) [CommRing A] [Algebra R A]
    [Module.Flat R A] : Function.Bijective (kerBaseChangeHom d A) := by
  constructor
  ·
    intro x y h
    have h' := congrArg Subtype.val h
    rw [kerBaseChangeHom_apply_coe, kerBaseChangeHom_apply_coe] at h'
    have hinj : Function.Injective ((LinearMap.ker d).subtype.baseChange A) := by
      rw [LinearMap.baseChange_eq_ltensor]
      exact Module.Flat.lTensor_preserves_injective_linearMap _ (LinearMap.ker d).subtype_injective
    exact hinj h'
  ·
    rintro ⟨y, hy⟩
    have hex := Module.Flat.lTensor_exact A (LinearMap.exact_subtype_ker_map d)
    have hy' : (d.lTensor A) y = 0 := by rw [← LinearMap.baseChange_eq_ltensor]; exact hy
    obtain ⟨x, hx⟩ := (hex y).mp hy'
    refine ⟨x, Subtype.ext ?_⟩
    rw [kerBaseChangeHom_apply_coe, LinearMap.baseChange_eq_ltensor]
    exact hx

section ChangeField

variable {R : Type u} [CommRing R] {C0 C1 : Type u} [AddCommGroup C0] [Module R C0] [AddCommGroup C1]
  [Module R C1] (d : C0 →ₗ[R] C1)
variable (K L : Type u) [Field K] [Field L] [Algebra R K] [Algebra R L] [Algebra K L] [IsScalarTower R K L]

theorem cancelBaseChange_tmul_baseChange (l : L) (x : K ⊗[R] C0) :
    TensorProduct.AlgebraTensorModule.cancelBaseChange R K L L C1 (l ⊗ₜ[K] (d.baseChange K x))
      = (d.baseChange L) (TensorProduct.AlgebraTensorModule.cancelBaseChange R K L L C0 (l ⊗ₜ[K] x)) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, TensorProduct.tmul_add, map_add, hx, hy, TensorProduct.tmul_add, map_add, map_add]
  | tmul k m => simp [LinearMap.baseChange_tmul, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul]

theorem cancelBaseChange_baseChange (z : L ⊗[K] (K ⊗[R] C0)) :
    TensorProduct.AlgebraTensorModule.cancelBaseChange R K L L C1 (((d.baseChange K).baseChange L) z)
      = (d.baseChange L) (TensorProduct.AlgebraTensorModule.cancelBaseChange R K L L C0 z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul l x => rw [LinearMap.baseChange_tmul]; exact cancelBaseChange_tmul_baseChange d K L l x

theorem map_cancelBaseChange_ker :
    Submodule.map (TensorProduct.AlgebraTensorModule.cancelBaseChange R K L L C0).toLinearMap
        (LinearMap.ker ((d.baseChange K).baseChange L))
      = LinearMap.ker (d.baseChange L) := by
  ext w
  rw [Submodule.mem_map_equiv, LinearMap.mem_ker, LinearMap.mem_ker]
  have hw : w = TensorProduct.AlgebraTensorModule.cancelBaseChange R K L L C0
      ((TensorProduct.AlgebraTensorModule.cancelBaseChange R K L L C0).symm w) :=
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange R K L L C0).apply_symm_apply w).symm
  constructor
  · intro h
    rw [hw, ← cancelBaseChange_baseChange, h, map_zero]
  · intro h
    apply (TensorProduct.AlgebraTensorModule.cancelBaseChange R K L L C1).injective
    rw [cancelBaseChange_baseChange, ← hw, h, map_zero]

def kerCancelEquiv : LinearMap.ker ((d.baseChange K).baseChange L) ≃ₗ[L] LinearMap.ker (d.baseChange L) :=
  (TensorProduct.AlgebraTensorModule.cancelBaseChange R K L L C0).ofSubmodules _ _
    (map_cancelBaseChange_ker d K L)

theorem finrank_ker_baseChange_eq :
    Module.finrank K (LinearMap.ker (d.baseChange K)) = Module.finrank L (LinearMap.ker (d.baseChange L)) := by
  have e1 : (L ⊗[K] LinearMap.ker (d.baseChange K)) ≃ₗ[L] LinearMap.ker ((d.baseChange K).baseChange L) :=
    LinearEquiv.ofBijective _ (kerBaseChangeHom_bijective_of_flat (d.baseChange K) L)
  let b := Module.Basis.ofVectorSpace K (LinearMap.ker (d.baseChange K))
  have h1 : Module.finrank K (LinearMap.ker (d.baseChange K))
      = Nat.card (Module.Basis.ofVectorSpaceIndex K (LinearMap.ker (d.baseChange K))) :=
    Module.finrank_eq_nat_card_basis b
  have h2 : Module.finrank L (L ⊗[K] LinearMap.ker (d.baseChange K))
      = Nat.card (Module.Basis.ofVectorSpaceIndex K (LinearMap.ker (d.baseChange K))) :=
    Module.finrank_eq_nat_card_basis (Algebra.TensorProduct.basis L b)
  rw [h1, ← h2, e1.finrank_eq, (kerCancelEquiv d K L).finrank_eq]

end ChangeField

end TwoChartCech

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Spec IsIntegral Scheme Flat Scheme.TwoAffineOpenCover Scheme.TwoAffineOpenCover.specMap"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "Γ TwoAffineOpenCover TwoAffineOpenCover.specMap"
namespace TwoAffineOpenCover
p2m_export "AlgebraicGeometry.Scheme.TwoAffineOpenCover" "specMap algebraOfHom structureSheafSections pullback toH0_bijective exists_baseChangeIsos_structureSheaf"
p2m_open "AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicGeometry.Scheme AlgebraicGeometry"

theorem finrank_ker_eq_one_of_isAlgClosed
    {R : Type u} [CommRing R] {X : Scheme.{u}} (𝒱 : X.TwoAffineOpenCover) (c : X ⟶ Spec (.of R))
    (L : Type u) [Field L] [IsAlgClosed L] [Algebra R L]
    [IsIntegral (Limits.pullback c (specMap R L))]
    [Module.Finite L (LinearMap.ker ((𝒱.structureSheafSections c).cechDiff.baseChange L))] :
    Module.finrank L (LinearMap.ker ((𝒱.structureSheafSections c).cechDiff.baseChange L)) = 1 := by
  obtain ⟨e0, e1, e01, eH0, eH1, -, -, -, -, -⟩ := exists_baseChangeIsos_structureSheaf 𝒱 c L
  letI := algebraOfHom (Limits.pullback.snd c (specMap R L)) ⊤
  have hT := toH0_bijective (𝒱.pullback c L) (Limits.pullback.snd c (specMap R L))

  let e : Γ(Limits.pullback c (specMap R L), ⊤) ≃ₗ[L]
      LinearMap.ker ((𝒱.structureSheafSections c).cechDiff.baseChange L) :=
    (LinearEquiv.ofBijective _ hT).trans eH0.symm
  haveI : Module.Finite L Γ(Limits.pullback c (specMap R L), ⊤) := Module.Finite.equiv e.symm
  haveI : Algebra.IsIntegral L Γ(Limits.pullback c (specMap R L), ⊤) := Algebra.IsIntegral.of_finite L _
  have hbij : Function.Bijective (algebraMap L Γ(Limits.pullback c (specMap R L), ⊤)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let eL : L ≃ₗ[L] Γ(Limits.pullback c (specMap R L), ⊤) :=
    LinearEquiv.ofBijective (Algebra.linearMap L _) hbij
  rw [← e.finrank_eq, ← eL.finrank_eq, Module.finrank_self]

open _root_.AlgebraicGeometry _root_.FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_finrank_ker_cechDiff_baseChange_eq_one.AlgebraicGeometry in
theorem _root_.FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_finrank_ker_cechDiff_baseChange_eq_one.solution
    {R : Type u} [CommRing R] {X : Scheme.{u}} (𝒱 : X.TwoAffineOpenCover) (c : X ⟶ Spec (.of R))
    (hint : ∀ (L : Type u) [Field L] [IsAlgClosed L] [Algebra R L],
      IsIntegral (Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R L)))
    (hfin : ∀ (L : Type u) [Field L] [IsAlgClosed L] [Algebra R L],
      Module.Finite L (LinearMap.ker ((𝒱.structureSheafSections c).cechDiff.baseChange L)))
    (K : Type u) [Field K] [Algebra R K] :
    Module.finrank K (LinearMap.ker ((𝒱.structureSheafSections c).cechDiff.baseChange K)) = 1 := by
  let L := AlgebraicClosure K
  haveI := hint L
  haveI := hfin L
  rw [TwoChartCech.finrank_ker_baseChange_eq _ K L]
  exact finrank_ker_eq_one_of_isAlgClosed 𝒱 c L

end AlgebraicGeometry.Scheme.TwoAffineOpenCover

end
end S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_finrank_ker_cechDiff_baseChange_eq_one
end FermatProofs
end
section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

theorem AlgebraicGeometry.Scheme.TwoAffineOpenCover.finrank_ker_cechDiff_baseChange_eq_one
    {R : Type u} [CommRing R] {X : Scheme.{u}} (𝒱 : X.TwoAffineOpenCover) (c : X ⟶ Spec (.of R))
    (hint : ∀ (L : Type u) [Field L] [IsAlgClosed L] [Algebra R L],
      IsIntegral (Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R L)))
    (hfin : ∀ (L : Type u) [Field L] [IsAlgClosed L] [Algebra R L],
      Module.Finite L (LinearMap.ker ((𝒱.structureSheafSections c).cechDiff.baseChange L)))
    (K : Type u) [Field K] [Algebra R K] :
    Module.finrank K (LinearMap.ker ((𝒱.structureSheafSections c).cechDiff.baseChange K)) = 1 := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_finrank_ker_cechDiff_baseChange_eq_one.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_SmoothProperCurve_bijective_algebraMap_sections_baseChange_of_finiteMapData
attribute [-instance] AlgebraicCurve.IsCurveOver.instNontrivialKaehler AlgebraicCurve.IsCurveOver.instFreeKaehler AlgebraicCurve.IsCurveOver.toHasPrincipalDivisors AlgebraicCurve.IsCurveOver.instFiniteResidue AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor AlgebraicCurve.Pic0.instModuleZModTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instSMulTorsion AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup instDecEqAlgebraicClosureRat WeierstrassCurve.Affine.Point.instDistribMulActionAlgEquiv WeierstrassCurve.Affine.Point.instModuleZModTorsionBy WeierstrassCurve.Affine.Point.instSMulTorsionBy WeierstrassCurve.Affine.Point.instDistribMulActionTorsionBy WeierstrassCurve.Affine.Point.instSMulAlgEquiv WeierstrassCurve.Affine.Point.instSMulCommClassAlgEquivZModTorsionBy AlgebraicCurve.RationalFunctionField.instNontrivialSubtypeUnitsWithZeroMultiplicativeIntMemSubgroupValueGroupRatFuncValuationInftyValuation_definitions
attribute [-simp] AlgebraicCurve.mulAdele_apply AlgebraicCurve.residuePairing_apply_coe AlgebraicCurve.mem_adeleBdd AlgebraicCurve.weilSmul_one AlgebraicCurve.diagonalHom_apply AlgebraicCurve.weilSmul_apply AlgebraicCurve.adeleSpaceMul_coe AlgebraicCurve.mulAdele_one AlgebraicCurve.coe_cechH0Equiv_apply AlgebraicCurve.cechH1ToH1_mk AlgebraicCurve.lSpaceOn_univ AlgebraicCurve.lSpaceOn_empty AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero
attribute [-simp] ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.torsionRep_apply AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.jExpansionAtQPowOverField_one ModularCurve.qExpand_coeff_mul ModularCurve.qExpandₐ_apply ModularCurve.jExpansionLevel_one ModularCurve.qExpand_single ModularCurve.dedekindPsi_one ModularCurve.ModularPolynomialData.mk.sizeOf_spec ModularCurve.evalAtJ_X ModularCurve.ModularPolynomialData.mk.injEq ModularCurve.constantCoeff_jNum
attribute [-simp] ModularCurve.constantCoeff_eisenstein4 ModularCurve.qExpand_C ModularCurve.coeff_jQExpansion_neg_one ModularCurve.constantCoeff_jNumeratorSeriesRat ModularCurve.reduceBivariateMod_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceBivariateMod_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jExpansionAtQPowZMod_one ModularCurve.aeval_heckeGen ModularCurve.coe_mTorsionGaloisRep_apply ModularCurve.eisensteinSystem_of_dvd ModularCurve.eisensteinSystem_of_not_dvd FreyPackage.mk.sizeOf_spec FreyPackage.mk.injEq WeierstrassCurve.Affine.Point.galoisRepModuleEnd_apply AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one AlgebraicCurve.Place.differentialCoeff_zero AlgebraicCurve.Place.differentialCoeff_dCoord AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.injEq AlgebraicCurve.TranscendenceTower.mk.injEq AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

theorem solution
    (R : Type u) [CommRing R] [IsNoetherianRing R] [_root_.IsReduced R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m)
    (A : Type u) [CommRing A] [Algebra R A] :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom
      (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R A)) ⊤
    Function.Bijective (algebraMap A Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A), ⊤)) := by
  obtain ⟨𝔉, -⟩ := h𝔉 0
  refine Scheme.TwoAffineOpenCover.bijective_algebraMap_sections_baseChange_of_isReduced
    𝔉.twoAffineOpenCover c (SmoothProperCurve.FiniteMapData.finite_H0_H1_lineBundle 𝔉 1) ?_ A
  intro K _ _
  refine Scheme.TwoAffineOpenCover.finrank_ker_cechDiff_baseChange_eq_one 𝔉.twoAffineOpenCover c ?_ ?_ K
  · intro L _ _ _
    infer_instance
  · intro L _ _ _
    exact (Scheme.TwoAffineOpenCover.finrank_cechDiff_baseChange_of_isAlgClosed 𝔉.twoAffineOpenCover c L).1
end S_AlgebraicGeometry_SmoothProperCurve_bijective_algebraMap_sections_baseChange_of_finiteMapData
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.SmoothOfRelativeDimension.fiberToSpecResidueField AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd AlgebraicGeometry.SmoothOfRelativeDimension.pullback_fst AlgebraicGeometry.SmoothOfRelativeDimension.smooth_one AlgebraicGeometry.SmoothProperCurve.isIntegral_pullback_Spec_field AlgebraicGeometry.IsProper.fiberToSpecResidueField AlgebraicCurve.CurveModel.isProper AlgebraicCurve.CurveModel.isIntegral AlgebraicCurve.CurveModel.smooth AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Divisor.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instSMulAlgEquiv AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Pic0.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instMulActionAlgEquiv AlgebraicCurve.Pic0.instSMulAlgEquiv AlgebraicCurve.IsCurveOver.instNontrivialKaehler AlgebraicCurve.IsCurveOver.instFreeKaehler AlgebraicCurve.IsCurveOver.toHasPrincipalDivisors AlgebraicCurve.IsCurveOver.instFiniteResidue AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor AlgebraicCurve.Pic0.instModuleZModTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instSMulTorsion
attribute [-instance] AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup instDecEqAlgebraicClosureRat WeierstrassCurve.Affine.Point.instDistribMulActionAlgEquiv WeierstrassCurve.Affine.Point.instModuleZModTorsionBy WeierstrassCurve.Affine.Point.instSMulTorsionBy WeierstrassCurve.Affine.Point.instDistribMulActionTorsionBy WeierstrassCurve.Affine.Point.instSMulAlgEquiv WeierstrassCurve.Affine.Point.instSMulCommClassAlgEquivZModTorsionBy AlgebraicCurve.RationalFunctionField.instNontrivialSubtypeUnitsWithZeroMultiplicativeIntMemSubgroupValueGroupRatFuncValuationInftyValuation_definitions
attribute [-simp] AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_snd AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_fst AlgebraicCurve.CurveModel.mk.injEq AlgebraicCurve.CurveModel.mk.sizeOf_spec AlgebraicCurve.Place.mk.injEq AlgebraicCurve.Divisor.degree_single AlgebraicCurve.Divisor.smul_single AlgebraicCurve.Place.smul_toValuationSubring AlgebraicCurve.Place.heightOneSpectrum_asIdeal AlgebraicCurve.Place.coe_algebraMap AlgebraicCurve.Place.ord_one AlgebraicCurve.Place.coe_smulRingEquiv_apply AlgebraicCurve.Pic0.coe_degZeroSMulHom AlgebraicCurve.Place.deg_smul AlgebraicCurve.Pic0.mk_zero AlgebraicCurve.Place.mk.sizeOf_spec AlgebraicCurve.Divisor.degree_smul AlgebraicCurve.Pic0.mk_add AlgebraicCurve.Place.ord_zero AlgebraicCurve.Place.ofHeightOneSpectrum_toValuationSubring AlgebraicCurve.mulAdele_apply AlgebraicCurve.residuePairing_apply_coe AlgebraicCurve.mem_adeleBdd AlgebraicCurve.weilSmul_one AlgebraicCurve.diagonalHom_apply AlgebraicCurve.weilSmul_apply AlgebraicCurve.adeleSpaceMul_coe AlgebraicCurve.mulAdele_one AlgebraicCurve.coe_cechH0Equiv_apply AlgebraicCurve.cechH1ToH1_mk AlgebraicCurve.lSpaceOn_univ AlgebraicCurve.lSpaceOn_empty AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single
attribute [-simp] AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.torsionRep_apply AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul
attribute [-simp] AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.jExpansionAtQPowOverField_one ModularCurve.qExpand_coeff_mul ModularCurve.qExpandₐ_apply ModularCurve.jExpansionLevel_one ModularCurve.qExpand_single ModularCurve.dedekindPsi_one ModularCurve.ModularPolynomialData.mk.sizeOf_spec ModularCurve.evalAtJ_X ModularCurve.ModularPolynomialData.mk.injEq ModularCurve.constantCoeff_jNum ModularCurve.constantCoeff_eisenstein4 ModularCurve.qExpand_C ModularCurve.coeff_jQExpansion_neg_one ModularCurve.constantCoeff_jNumeratorSeriesRat ModularCurve.reduceBivariateMod_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceBivariateMod_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jExpansionAtQPowZMod_one ModularCurve.aeval_heckeGen ModularCurve.coe_mTorsionGaloisRep_apply ModularCurve.eisensteinSystem_of_dvd ModularCurve.eisensteinSystem_of_not_dvd FreyPackage.mk.sizeOf_spec FreyPackage.mk.injEq WeierstrassCurve.Affine.Point.galoisRepModuleEnd_apply AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty
attribute [-simp] AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one AlgebraicCurve.Place.differentialCoeff_zero AlgebraicCurve.Place.differentialCoeff_dCoord AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.injEq AlgebraicCurve.TranscendenceTower.mk.injEq AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

theorem AlgebraicGeometry.SmoothProperCurve.bijective_algebraMap_sections_baseChange_of_finiteMapData
    (R : Type u) [CommRing R] [IsNoetherianRing R] [_root_.IsReduced R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m)
    (A : Type u) [CommRing A] [Algebra R A] :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom
      (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R A)) ⊤
    Function.Bijective (algebraMap A Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A), ⊤)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_SmoothProperCurve_bijective_algebraMap_sections_baseChange_of_finiteMapData.solution
end
