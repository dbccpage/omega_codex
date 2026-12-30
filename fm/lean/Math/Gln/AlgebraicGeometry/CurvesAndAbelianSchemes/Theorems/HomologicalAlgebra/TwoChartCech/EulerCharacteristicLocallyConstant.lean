import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.MumfordTruncation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.TwoChartCech
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.HomologicalAlgebra.TwoChartCech.MumfordComplexFinite
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.HomologicalAlgebra.TwoChartCech.MumfordComplexFlat
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.HomologicalAlgebra.TwoChartCech.MumfordKernelBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.HomologicalAlgebra.TwoChartCech.MumfordCokernelBaseChange
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.TensorProduct.Finite
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
section
namespace FermatProofs.S_TwoChartCech_isLocallyConstant_fibreEulerChar

set_option autoImplicit false

noncomputable section

open scoped TensorProduct

universe u

namespace TwoChartCech
p2m_export "TwoChartCech" "Mumford.rank Mumford.K0 kerMapBaseChange cokerMapBaseChange Mumford.finite_K0 Mumford.flat_K0 Mumford.bijective_kerMapBaseChange Mumford.bijective_cokerMapBaseChange"
namespace Mumford
p2m_export "TwoChartCech.Mumford" "rank K0 dK ι0 ι1 comm finite_K0 flat_K0 bijective_kerMapBaseChange bijective_cokerMapBaseChange"
p2m_open "TwoChartCech.Mumford TwoChartCech"

variable {R : Type u} [CommRing R]
variable {C0 C1 : Type u} [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
variable (d : C0 →ₗ[R] C1) [Module.Finite R (C1 ⧸ LinearMap.range d)]

theorem finrank_ker_sub_finrank_coker {K : Type u} [Field K] {V W : Type u} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [Module.Finite K V] [Module.Finite K W] (f : V →ₗ[K] W) :
    (Module.finrank K (LinearMap.ker f) : ℤ) - Module.finrank K (W ⧸ LinearMap.range f)
      = (Module.finrank K V : ℤ) - Module.finrank K W := by
  have h1 := f.finrank_range_add_finrank_ker
  have h2 := (LinearMap.range f).finrank_quotient_add_finrank
  omega

theorem fibreEulerChar_eq_of_bijective [Module.Flat R C0] [Module.Flat R C1] [IsNoetherianRing R]
    [Module.Finite R (LinearMap.ker d)] (𝔭 : PrimeSpectrum R)
    (hker : Function.Bijective
      (kerMapBaseChange (dK d) d (ι0 d) (ι1 d) (comm d) 𝔭.asIdeal.ResidueField))
    (hcoker : Function.Bijective
      (cokerMapBaseChange (dK d) d (ι0 d) (ι1 d) (comm d) 𝔭.asIdeal.ResidueField)) :
    (Module.finrank 𝔭.asIdeal.ResidueField
        (LinearMap.ker (d.baseChange 𝔭.asIdeal.ResidueField)) : ℤ)
      - Module.finrank 𝔭.asIdeal.ResidueField
          ((𝔭.asIdeal.ResidueField ⊗[R] C1) ⧸ LinearMap.range (d.baseChange 𝔭.asIdeal.ResidueField))
    = (Module.rankAtStalk (K0 d) 𝔭 : ℤ) - Module.rankAtStalk (Fin (rank d) → R) 𝔭 := by
  haveI := finite_K0 d; haveI := flat_K0 d
  rw [← (LinearEquiv.ofBijective _ hker).finrank_eq, ← (LinearEquiv.ofBijective _ hcoker).finrank_eq,
    finrank_ker_sub_finrank_coker, Module.rankAtStalk_eq, Module.rankAtStalk_eq]

end TwoChartCech.Mumford

open _root_.TwoChartCech _root_.FermatProofs.S_TwoChartCech_isLocallyConstant_fibreEulerChar.TwoChartCech _root_.TwoChartCech.Mumford _root_.FermatProofs.S_TwoChartCech_isLocallyConstant_fibreEulerChar.TwoChartCech.Mumford in
theorem solution
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {C0 C1 : Type u} [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
    [Module.Flat R C0] [Module.Flat R C1] (d : C0 →ₗ[R] C1)
    [Module.Finite R (LinearMap.ker d)] [Module.Finite R (C1 ⧸ LinearMap.range d)] :
    IsLocallyConstant fun 𝔭 : PrimeSpectrum R =>
      (Module.finrank 𝔭.asIdeal.ResidueField
          (LinearMap.ker (d.baseChange 𝔭.asIdeal.ResidueField)) : ℤ)
        - Module.finrank 𝔭.asIdeal.ResidueField
            ((𝔭.asIdeal.ResidueField ⊗[R] C1) ⧸ LinearMap.range (d.baseChange 𝔭.asIdeal.ResidueField)) := by
  haveI := Mumford.finite_K0 d; haveI := Mumford.flat_K0 d
  haveI : Module.FinitePresentation R (Mumford.K0 d) := Module.finitePresentation_of_finite R _
  have h0 : IsLocallyConstant (Module.rankAtStalk (R := R) (Mumford.K0 d)) :=
    Module.isLocallyConstant_rankAtStalk
  have h1 : IsLocallyConstant (Module.rankAtStalk (R := R) (Fin (Mumford.rank d) → R)) :=
    Module.isLocallyConstant_rankAtStalk
  have h := (h0.prodMk h1).comp (fun p : ℕ × ℕ => (p.1 : ℤ) - p.2)
  convert h using 1
  funext 𝔭
  exact Mumford.fibreEulerChar_eq_of_bijective d 𝔭 (Mumford.bijective_kerMapBaseChange d _)
    (Mumford.bijective_cokerMapBaseChange d _)

end
end S_TwoChartCech_isLocallyConstant_fibreEulerChar
end FermatProofs
end
section
attribute [-instance] TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free
attribute [-simp] TwoChartCech.Mumford.dK_apply TwoChartCech.Mumford.ι0_apply TwoChartCech.Mumford.ι1_apply TwoChartCech.KerCoprod.dK_apply TwoChartCech.KerCoprod.ι1_apply TwoChartCech.KerCoprod.ι0_apply TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq

universe u

open scoped TensorProduct

theorem TwoChartCech.isLocallyConstant_fibreEulerChar
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {C0 C1 : Type u} [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
    [Module.Flat R C0] [Module.Flat R C1] (d : C0 →ₗ[R] C1)
    [Module.Finite R (LinearMap.ker d)] [Module.Finite R (C1 ⧸ LinearMap.range d)] :
    IsLocallyConstant fun 𝔭 : PrimeSpectrum R =>
      (Module.finrank 𝔭.asIdeal.ResidueField
          (LinearMap.ker (d.baseChange 𝔭.asIdeal.ResidueField)) : ℤ)
        - Module.finrank 𝔭.asIdeal.ResidueField
            ((𝔭.asIdeal.ResidueField ⊗[R] C1) ⧸ LinearMap.range (d.baseChange 𝔭.asIdeal.ResidueField)) := by p2m_exact_reverting @_root_.FermatProofs.S_TwoChartCech_isLocallyConstant_fibreEulerChar.solution
end
