import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.DivisorClassGroup
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.RatFuncPlaces
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.IsCurveOver
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModularCurve.CanonicalDivisor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModularCurve.CanonicalDivisorUniformizer
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.Repartitions
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.AdelicIndex
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.CanonicalDivisor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.LocalResidue
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.DivisorPushforwardPullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.DedekindDomain.CompletionResidueField
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.PlaceCompletion
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.TateResidue
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.PlacesOverDVR
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.ResidueOrderAtPlace
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.Residues.TateResidueTraceCompatibility
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.Residues.TateResidueAgreement
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.Residues.TateResidueChainRule
section
attribute [-ext] IsDedekindDomain.HeightOneSpectrum.adicCompletion.ext
namespace FermatProofs.S_AlgebraicCurve_tateCommFinite

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 6400000
set_option maxHeartbeats 12800000

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Divisor Pic0 HasCanonicalLocalResidueKStar algebraMap_mem_adicCompletionIntegers_iff"
p2m_open "AlgebraicCurve"
end AlgebraicCurve
namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Divisor Pic0 HasCanonicalLocalResidueKStar algebraMap_mem_adicCompletionIntegers_iff"
namespace Place
p2m_export "AlgebraicCurve.Place" "ext ResidueField FiniteResidue heightOneSpectrum heightOneSpectrum_asIdeal ord ord_unit_smul_zpow exists_unit_mul_zpow FiniteResidue.finite algebraMap_mem' toValuationSubring mk restrict adicCompletion adicCompletionIntegers"
p2m_open "AlgebraicCurve.Place AlgebraicCurve"
end AlgebraicCurve.Place
namespace Filter
p2m_export "Filter" "mem_bot ker mk mem_comap mem_ker comap unique map"
p2m_open "Filter"
end Filter
namespace IsDedekindDomain
p2m_export "IsDedekindDomain" "HeightOneSpectrum.ext mk HeightOneSpectrum"
p2m_open "IsDedekindDomain"
end IsDedekindDomain
namespace IsDedekindDomain
p2m_export "IsDedekindDomain" "HeightOneSpectrum.ext mk HeightOneSpectrum"
namespace HeightOneSpectrum
p2m_export "IsDedekindDomain.HeightOneSpectrum" "valuation_of_algebraMap intValuation_le_pow_iff_mem isMaximal mk comap valuedAdicCompletion_eq_valuation' adicCompletion valuation adicCompletionIntegers valuedAdicCompletion_surjective mem_integers_of_valuation_le_one denseRange_algebraMap intValuation completionIdeal adicCompletion.mem_completionIdeal_pow"
p2m_open "IsDedekindDomain.HeightOneSpectrum IsDedekindDomain"
end IsDedekindDomain.HeightOneSpectrum
namespace IsLocalRing
p2m_export "IsLocalRing" "ResidueField maximalIdeal maximalIdeal.isMaximal of_injective"
p2m_open "IsLocalRing"
end IsLocalRing
namespace LinearMap
p2m_export "LinearMap" "mulLeft_apply mem_range range sub_apply ker_eq_bot id range_comp mulLeft ker_comp mk id_apply ext comp quotKerEquivRange restrictScalars ker mem_ker comp_apply mem_range_self restrict"
p2m_open "LinearMap"
end LinearMap
namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite"
namespace PlaceCompletionComparison
p2m_open "ModularCurve"
end ModularCurve.PlaceCompletionComparison
namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite"
namespace TateResidue
p2m_export "ModularCurve.TateResidue" "tateCommRestrict_apply tateComm_eq_of_commute adicIntegersKSubmod tateProj completionMulLeft TateCommutatorFinite"
p2m_open "ModularCurve.TateResidue ModularCurve"
end ModularCurve.TateResidue
namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite"
namespace PlaceCompletion₃
p2m_open "ModularCurve"
end ModularCurve.PlaceCompletion₃
namespace MonoidWithZeroHom
p2m_export "MonoidWithZeroHom" "id_apply id ext mk coe_one comp_apply comp"
p2m_open "MonoidWithZeroHom"
end MonoidWithZeroHom
namespace Multiplicative
p2m_export "Multiplicative" "ext"
p2m_open "Multiplicative"
end Multiplicative
namespace NumberField
p2m_export "NumberField" "mk"
p2m_open "NumberField"
end NumberField
namespace Pointwise
p2m_open "Pointwise"
end Pointwise
namespace Submodule
p2m_export "Submodule" "quotEquivOfEq inclusion mem_sup_right smul_mem' mk mem_bot coe_mem Quotient.mk span restrictScalars projectionOnto_apply_left restrictScalars_top mem_closure_iff comapSubtypeEquivOfLe Quotient.restrictScalarsEquiv mem_comap Quotient.equiv mem_span_singleton mkQ map_smul' zero quotientQuotientEquivQuotient Quotient.mk_surjective restrictScalars_mono map mem_inf inclusion_apply Quotient.mk_eq_zero exists_isCompl projectionOnto finiteDimensional_of_le smul_def mk_eq_zero restrictScalarsEquiv mkQ_apply ext subtype_apply ker_mkQ comap finiteDimensional_sup mem_sup_left restrictScalars_mem"
p2m_open "Submodule"
end Submodule
namespace Topology
p2m_open "Topology"
end Topology
namespace WithZero
p2m_export "WithZero" "coe_one map coe_mul exp_eq_coe_ofAdd exp_ne_zero exp exp_zero exp_le_exp"
p2m_open "WithZero"
end WithZero

section
namespace IsLocalRing p2m_export "IsLocalRing" "ResidueField maximalIdeal maximalIdeal.isMaximal of_injective" end IsLocalRing
p2m_open_scoped "IsLocalRing" in
theorem IsLocalRing.maximalIdeal_le {R : Type*} [CommSemiring R] [IsLocalRing R] {J : Ideal R}
    (hJ : J ≠ ⊤) (h : IsLocalRing.maximalIdeal R ≤ J) :
    J.IsMaximal :=
  (IsLocalRing.maximalIdeal.isMaximal R).eq_of_le hJ h ▸ IsLocalRing.maximalIdeal.isMaximal R

end

section
section

set_option maxHeartbeats 6400000
set_option linter.unusedSectionVars false

p2m_open "LinearMap FermatProofs.S_AlgebraicCurve_tateCommFinite.LinearMap Submodule FermatProofs.S_AlgebraicCurve_tateCommFinite.Submodule"

noncomputable section

namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite"
namespace TateResidue
p2m_export "ModularCurve.TateResidue" "tateCommRestrict_apply tateComm_eq_of_commute adicIntegersKSubmod tateProj completionMulLeft TateCommutatorFinite"
p2m_open "ModularCurve.TateResidue ModularCurve"

section FinrankTrace

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

end FinrankTrace

section TateComm

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

end TateComm

section TateFactoring

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

end TateFactoring

end ModularCurve.TateResidue

end

end

end

section
section

noncomputable section

p2m_open "IsDedekindDomain FermatProofs.S_AlgebraicCurve_tateCommFinite.IsDedekindDomain WithZero FermatProofs.S_AlgebraicCurve_tateCommFinite.WithZero IsLocalRing FermatProofs.S_AlgebraicCurve_tateCommFinite.IsLocalRing"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Divisor Pic0 HasCanonicalLocalResidueKStar algebraMap_mem_adicCompletionIntegers_iff"
p2m_open "AlgebraicCurve"

variable (K F : Type*) [Field K] [Field F] [Algebra K F]

namespace Place
p2m_export "AlgebraicCurve.Place" "ext ResidueField FiniteResidue heightOneSpectrum heightOneSpectrum_asIdeal ord ord_unit_smul_zpow exists_unit_mul_zpow FiniteResidue.finite algebraMap_mem' toValuationSubring mk restrict adicCompletion adicCompletionIntegers"
p2m_open "AlgebraicCurve.Place"

variable {K F}

variable (v : Place K F)

end Place

namespace Divisor
p2m_export "AlgebraicCurve.Divisor" "smul_def"
p2m_open "AlgebraicCurve.Divisor"

variable {K F}

end Divisor

namespace Pic0
p2m_export "AlgebraicCurve.Pic0" "mk mk_surjective"
p2m_open "AlgebraicCurve.Pic0"

variable {K F}

end Pic0

namespace Place
p2m_export "AlgebraicCurve.Place" "ext ResidueField FiniteResidue heightOneSpectrum heightOneSpectrum_asIdeal ord ord_unit_smul_zpow exists_unit_mul_zpow FiniteResidue.finite algebraMap_mem' toValuationSubring mk restrict adicCompletion adicCompletionIntegers"
p2m_open "AlgebraicCurve.Place"

p2m_open_scoped "Pointwise FermatProofs.S_AlgebraicCurve_tateCommFinite.Pointwise"

variable {K F}
variable (σ : F ≃ₐ[K] F)

variable (v : Place K F)

end Place

namespace Divisor
p2m_export "AlgebraicCurve.Divisor" "smul_def"
p2m_open "AlgebraicCurve.Divisor"

p2m_open_scoped "Pointwise FermatProofs.S_AlgebraicCurve_tateCommFinite.Pointwise"

variable {K F}

end Divisor

namespace Pic0
p2m_export "AlgebraicCurve.Pic0" "mk mk_surjective"
p2m_open "AlgebraicCurve.Pic0"

p2m_open_scoped "Pointwise FermatProofs.S_AlgebraicCurve_tateCommFinite.Pointwise"

variable {K F}

end Pic0

namespace Place
p2m_export "AlgebraicCurve.Place" "ext ResidueField FiniteResidue heightOneSpectrum heightOneSpectrum_asIdeal ord ord_unit_smul_zpow exists_unit_mul_zpow FiniteResidue.finite algebraMap_mem' toValuationSubring mk restrict adicCompletion adicCompletionIntegers"
p2m_open "AlgebraicCurve.Place"

variable {K F}
variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Algebra R F] [IsFractionRing R F]

end Place

end AlgebraicCurve

end
end

end

section
section

noncomputable section

p2m_open "IsDedekindDomain FermatProofs.S_AlgebraicCurve_tateCommFinite.IsDedekindDomain WithZero FermatProofs.S_AlgebraicCurve_tateCommFinite.WithZero IsLocalRing FermatProofs.S_AlgebraicCurve_tateCommFinite.IsLocalRing"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Divisor Pic0 HasCanonicalLocalResidueKStar algebraMap_mem_adicCompletionIntegers_iff"
p2m_open "AlgebraicCurve"

namespace Place
p2m_export "AlgebraicCurve.Place" "ext ResidueField FiniteResidue heightOneSpectrum heightOneSpectrum_asIdeal ord ord_unit_smul_zpow exists_unit_mul_zpow FiniteResidue.finite algebraMap_mem' toValuationSubring mk restrict adicCompletion adicCompletionIntegers"
p2m_open "AlgebraicCurve.Place"

section SinglePlace

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F)

theorem ord_nonneg_of_mem {f : F} (hf : f ∈ v.toValuationSubring) : 0 ≤ v.ord f := by
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible v.toValuationSubring
  obtain ⟨n, u, hu⟩ :=
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      (x := (⟨f, hf⟩ : v.toValuationSubring)) (by simpa [Subtype.ext_iff] using hf0) hπ
  have hcoe : f = ((u : v.toValuationSubring) : F) * ((π : F) ^ (n : ℤ)) := by
    have h := congrArg (Subtype.val) hu
    push_cast at h
    rw [zpow_natCast]
    exact h
  rw [hcoe, v.ord_unit_smul_zpow u hπ (n : ℤ)]
  exact Int.natCast_nonneg n

theorem mem_of_ord_nonneg {f : F} (hf : f ≠ 0) (h : 0 ≤ v.ord f) :
    f ∈ v.toValuationSubring := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible v.toValuationSubring
  obtain ⟨u, hu⟩ := v.exists_unit_mul_zpow hf hπ
  rw [hu, show v.ord f = (((v.ord f).toNat : ℕ) : ℤ) from (Int.toNat_of_nonneg h).symm,
    zpow_natCast]
  exact mul_mem (u : v.toValuationSubring).2 (pow_mem (π : v.toValuationSubring).2 _)

end SinglePlace

section Restrict

variable {K F F' : Type*} [Field K] [Field F] [Field F']
  [Algebra K F'] [Algebra F F']

variable (w : Place K F')

variable [Algebra.IsIntegral F F']

section RestrictDef

variable [Algebra K F] [IsScalarTower K F F']

end RestrictDef

end Restrict

end Place

end AlgebraicCurve

end
end

end

section
section

section

variable {F : Type*} [Field F]

namespace ValuationSubring p2m_export "ValuationSubring" "comap subtype mem_comap subtype_apply algebraMap_apply ext zero_mem mk mul_mem add_mem valuation inclusion" end ValuationSubring
p2m_open_scoped "ValuationSubring" in
theorem ValuationSubring.valued_eq_one_of_isUnit {K : Type*} [Field K] {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] [hv : Valued K Γ₀] (x : hv.v.valuationSubring)
    (hx : IsUnit x) : Valued.v x.val = 1 := by
  obtain ⟨u, hu⟩ := hx
  apply le_antisymm ((hv.v.mem_valuationSubring_iff _).1 x.2)
  rw [← Valued.v.map_one (R := K), ← Submonoid.coe_one, ← u.mul_inv, hu,
    Submonoid.coe_mul, Valued.v.map_mul]
  nth_rw 2 [← mul_one (Valued.v x.val)]
  exact mul_le_mul_right ((hv.v.mem_valuationSubring_iff _).1 (u⁻¹.val.property)) _

p2m_open_scoped "ValuationSubring" in
theorem ValuationSubring.isUnit_of_valued_eq_one {K : Type*} [Field K] {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] [hv : Valued K Γ₀] (x : hv.v.valuationSubring)
    (hx : Valued.v x.val = 1) : IsUnit x := by
  have : IsUnit x.val := by rw [isUnit_iff_ne_zero, ne_eq, ← map_eq_zero hv.v, hx]; aesop
  obtain ⟨u, hu⟩ := this
  have exists_unit_solvesRepEquation_near_one_le : Valued.v u⁻¹.val ≤ 1 := by
    rw [← one_mul (Valued.v _), ← hx, ← hu, ← Valued.v.map_mul, u.mul_inv, hu, hx, Valued.v.map_one]
  rw [isUnit_iff_exists]
  exact ⟨⟨u⁻¹.val, exists_unit_solvesRepEquation_near_one_le⟩,  ⟨by aesop, by aesop⟩⟩

p2m_open_scoped "ValuationSubring" in
theorem ValuationSubring.isUnit_iff_valued_eq_one {K : Type*} [Field K] {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] [hv : Valued K Γ₀] (x : hv.v.valuationSubring) :
    IsUnit x ↔ Valued.v x.val = 1 :=
  ⟨valued_eq_one_of_isUnit x, isUnit_of_valued_eq_one x⟩

end

end

end

section
section

set_option synthInstance.maxHeartbeats 3200000
set_option maxHeartbeats 6400000

noncomputable section

p2m_open "IsDedekindDomain FermatProofs.S_AlgebraicCurve_tateCommFinite.IsDedekindDomain IsDedekindDomain.HeightOneSpectrum FermatProofs.S_AlgebraicCurve_tateCommFinite.IsDedekindDomain.HeightOneSpectrum IsLocalRing FermatProofs.S_AlgebraicCurve_tateCommFinite.IsLocalRing WithZero FermatProofs.S_AlgebraicCurve_tateCommFinite.WithZero MonoidWithZeroHom FermatProofs.S_AlgebraicCurve_tateCommFinite.MonoidWithZeroHom"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Divisor Pic0 HasCanonicalLocalResidueKStar algebraMap_mem_adicCompletionIntegers_iff"
namespace Place
p2m_export "AlgebraicCurve.Place" "ext ResidueField FiniteResidue heightOneSpectrum heightOneSpectrum_asIdeal ord ord_unit_smul_zpow exists_unit_mul_zpow FiniteResidue.finite algebraMap_mem' toValuationSubring mk restrict adicCompletion adicCompletionIntegers"
p2m_open "AlgebraicCurve.Place AlgebraicCurve"

section AdicCompletion

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (V : Place K F)

end AdicCompletion

section Henselian

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (V : Place K F)

end Henselian

section WithValLevel

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
variable (F)
variable [Algebra F F'] [IsScalarTower K F F'] [Algebra.IsIntegral F F'] (W : Place K F')

end WithValLevel

section CompletionComap

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
variable (F)
variable [Algebra F F'] [IsScalarTower K F F'] [Algebra.IsIntegral F F'] (W : Place K F')

end CompletionComap

section Bridge

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
variable (F)
variable [Algebra F F'] [IsScalarTower K F F'] [Algebra.IsIntegral F F'] (W : Place K F')

end Bridge

end AlgebraicCurve.Place

end
end

end

section
section

set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 3200000
set_option linter.unusedSectionVars false

p2m_open "AlgebraicCurve FermatProofs.S_AlgebraicCurve_tateCommFinite.AlgebraicCurve AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_tateCommFinite.AlgebraicCurve.Place LinearMap FermatProofs.S_AlgebraicCurve_tateCommFinite.LinearMap Submodule FermatProofs.S_AlgebraicCurve_tateCommFinite.Submodule"
p2m_open "ModularCurve.TateResidue FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.TateResidue"

noncomputable section

namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite"
namespace TateResidue
p2m_export "ModularCurve.TateResidue" "tateCommRestrict_apply tateComm_eq_of_commute adicIntegersKSubmod tateProj completionMulLeft TateCommutatorFinite"
p2m_open "ModularCurve.TateResidue ModularCurve"

section TateProj

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (u : Place K L)

theorem mem_adicIntegersKSubmod_iff (x : u.adicCompletion) :
    x ∈ adicIntegersKSubmod u ↔ x ∈ u.adicCompletionIntegers := Iff.rfl

theorem tateProj_mem_integers (x : u.adicCompletion) :
    tateProj u x ∈ u.adicCompletionIntegers :=
  (mem_adicIntegersKSubmod_iff u _).mp
    (Submodule.coe_mem
      (Submodule.projectionOnto (adicIntegersKSubmod u) _
        (Classical.choose_spec (Submodule.exists_isCompl (adicIntegersKSubmod u))) x))

theorem tateProj_of_mem {x : u.adicCompletion} (hx : x ∈ u.adicCompletionIntegers) :
    tateProj u x = x := by
  have h := Submodule.projectionOnto_apply_left
    (Classical.choose_spec (Submodule.exists_isCompl (adicIntegersKSubmod u)))
    (⟨x, (mem_adicIntegersKSubmod_iff u x).mpr hx⟩ : adicIntegersKSubmod u)
  have hcoe := congrArg (Subtype.val (p := fun y => y ∈ adicIntegersKSubmod u)) h
  exact hcoe

theorem range_tateProj : LinearMap.range (tateProj u) = adicIntegersKSubmod u := by
  apply le_antisymm
  · rintro x ⟨y, rfl⟩
    exact tateProj_mem_integers u y
  · intro x hx
    exact ⟨x, tateProj_of_mem u hx⟩

end TateProj

section TateResDef

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (u : Place K L)

end TateResDef

section TateAtoms

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

variable [HasCanonicalLocalResidueKStar K L]

variable (F E : Type*) [Field F] [Algebra K F] [Field E] [Algebra K E]
variable [Algebra E F] [IsScalarTower K E F] [Algebra.IsIntegral E F]
variable [HasCanonicalLocalResidueKStar K F] [HasCanonicalLocalResidueKStar K E]

end TateAtoms

end ModularCurve.TateResidue

end

end

end

section
section

set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 3200000
set_option linter.unusedSectionVars false

p2m_open "AlgebraicCurve FermatProofs.S_AlgebraicCurve_tateCommFinite.AlgebraicCurve AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_tateCommFinite.AlgebraicCurve.Place LinearMap FermatProofs.S_AlgebraicCurve_tateCommFinite.LinearMap Submodule FermatProofs.S_AlgebraicCurve_tateCommFinite.Submodule"
p2m_open "ModularCurve.TateResidue FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.TateResidue"
p2m_open "IsDedekindDomain FermatProofs.S_AlgebraicCurve_tateCommFinite.IsDedekindDomain IsDedekindDomain.HeightOneSpectrum FermatProofs.S_AlgebraicCurve_tateCommFinite.IsDedekindDomain.HeightOneSpectrum IsLocalRing FermatProofs.S_AlgebraicCurve_tateCommFinite.IsLocalRing"

noncomputable section

namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite"
namespace TateResidue
p2m_export "ModularCurve.TateResidue" "tateCommRestrict_apply tateComm_eq_of_commute adicIntegersKSubmod tateProj completionMulLeft TateCommutatorFinite"
p2m_open "ModularCurve.TateResidue ModularCurve"

section PoleWindow

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (u : Place K L)

def poleWindowKSubmod (πh : u.adicCompletionIntegers) (M : ℕ) :
    Submodule K u.adicCompletion where
  carrier := {x | (πh : u.adicCompletion)^M * x ∈ u.adicCompletionIntegers}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, mul_add] at ha hb ⊢; exact add_mem ha hb
  zero_mem' := by simp only [Set.mem_setOf_eq, mul_zero]; exact zero_mem _
  smul_mem' c x hx := by
    simp only [Set.mem_setOf_eq] at hx ⊢
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply K L u.adicCompletion, mul_left_comm]
    exact mul_mem ((algebraMap_mem_adicCompletionIntegers_iff u _).mpr
      (u.algebraMap_mem' c)) hx

theorem mem_poleWindowKSubmod_iff (πh : u.adicCompletionIntegers) (M : ℕ)
    (x : u.adicCompletion) :
    x ∈ poleWindowKSubmod u πh M ↔ (πh : u.adicCompletion)^M * x ∈ u.adicCompletionIntegers :=
  Iff.rfl

theorem adicIntegersKSubmod_le_poleWindowKSubmod (πh : u.adicCompletionIntegers) (M : ℕ) :
    adicIntegersKSubmod u ≤ poleWindowKSubmod u πh M :=
  fun _ hx => mul_mem (pow_mem πh.2 M) hx

theorem tateResidue_clearPole (πh : u.adicCompletionIntegers) (hπh : Irreducible πh)
    (fh : u.adicCompletion) :
    ∃ M : ℕ, (πh : u.adicCompletion)^M * fh ∈ u.adicCompletionIntegers := by
  obtain ⟨a, b, hb, hfh⟩ := IsFractionRing.div_surjective
    (A := u.adicCompletionIntegers) (K := u.adicCompletion) fh
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  obtain ⟨M, ub, hbeq⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb0 hπh
  refine ⟨M, ?_⟩

  have hcoe : ∀ x : u.adicCompletionIntegers,
      (x : u.adicCompletion) = algebraMap _ u.adicCompletion x := fun _ => rfl
  have hbK0 : (b : u.adicCompletion) ≠ 0 := by
    rw [hcoe]; exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb0
  have hbfh : (b : u.adicCompletion) * fh = (a : u.adicCompletion) := by
    rw [← hfh, hcoe b, hcoe a, mul_div_cancel₀ _ (hcoe b ▸ hbK0)]

  have hπheq : ((ub⁻¹ : u.adicCompletionIntegersˣ) : u.adicCompletionIntegers) * b = πh ^ M := by
    rw [hbeq, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

  have hπheqK : ((((ub⁻¹ : u.adicCompletionIntegersˣ) : u.adicCompletionIntegers)
        : u.adicCompletion)) * (b : u.adicCompletion)
      = (πh : u.adicCompletion)^M := by
    have := congrArg (algebraMap u.adicCompletionIntegers u.adicCompletion) hπheq
    simp only [map_mul, map_pow] at this
    exact this

  rw [← hπheqK, mul_assoc, hbfh]
  exact mul_mem (Subtype.coe_prop _) a.2

variable (K L) in

def TateResidueClearPole : Prop :=
  ∀ (u : Place K L) (πh : u.adicCompletionIntegers) (_ : Irreducible πh)
    (fh : u.adicCompletion),
    ∃ M : ℕ, (πh : u.adicCompletion)^M * fh ∈ u.adicCompletionIntegers

theorem clearPole_discharged : TateResidueClearPole K L :=
  fun u πh hπh fh => tateResidue_clearPole u πh hπh fh

theorem lmul_mem_poleWindow (πh : u.adicCompletionIntegers) (M : ℕ) (fh : u.adicCompletion)
    (hM : (πh : u.adicCompletion)^M * fh ∈ u.adicCompletionIntegers)
    {a : u.adicCompletion} (ha : a ∈ u.adicCompletionIntegers) :
    fh * a ∈ poleWindowKSubmod u πh M := by
  rw [mem_poleWindowKSubmod_iff, ← mul_assoc]; exact mul_mem hM ha

variable (K L) in

def TateBoundedPoleQuotientFinite : Prop :=
  ∀ (u : Place K L) [u.FiniteResidue] (πh : u.adicCompletionIntegers) (_ : Irreducible πh)
    (M : ℕ),
    FiniteDimensional K
      (poleWindowKSubmod u πh M ⧸
        (adicIntegersKSubmod u).comap (poleWindowKSubmod u πh M).subtype)

theorem ker_tateProj_inf_integers :
    LinearMap.ker (tateProj u) ⊓ adicIntegersKSubmod u = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨hker, hint⟩ := Submodule.mem_inf.mp hx
  have h0 : tateProj u x = 0 := LinearMap.mem_ker.mp hker
  rw [Submodule.mem_bot, ← tateProj_of_mem u hint, h0]

theorem finiteDimensional_ker_inf_poleWindow [u.FiniteResidue]
    (hPW : TateBoundedPoleQuotientFinite K L)
    (πh : u.adicCompletionIntegers) (hπh : Irreducible πh) (M : ℕ) :
    FiniteDimensional K
      ((LinearMap.ker (tateProj u) ⊓ poleWindowKSubmod u πh M : Submodule K _)) := by
  haveI := hPW u πh hπh M
  set A := adicIntegersKSubmod u
  set P := poleWindowKSubmod u πh M
  let A' : Submodule K P := A.comap P.subtype
  let ι : (LinearMap.ker (tateProj u) ⊓ P : Submodule K _) →ₗ[K] P ⧸ A' :=
    (A'.mkQ).comp (Submodule.inclusion inf_le_right)
  refine FiniteDimensional.of_injective ι ?_
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro xh hxker
  obtain ⟨x, hxkp⟩ := xh
  obtain ⟨hxk, hxp⟩ := Submodule.mem_inf.mp hxkp
  simp only [ι, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, Submodule.inclusion_apply] at hxker
  have hxA : x ∈ A := hxker
  have hx0 : x = 0 := by
    have hbot : x ∈ (⊥ : Submodule K u.adicCompletion) := by
      rw [← ker_tateProj_inf_integers u]; exact Submodule.mem_inf.mpr ⟨hxk, hxA⟩
    exact (Submodule.mem_bot K).mp hbot
  exact Subtype.ext hx0

theorem finiteDimensional_principalPart_range [u.FiniteResidue]
    (hCP : TateResidueClearPole K L) (hPW : TateBoundedPoleQuotientFinite K L)
    (fh : u.adicCompletion) :
    FiniteDimensional K
      (LinearMap.range
        ((LinearMap.id - tateProj u) ∘ₗ completionMulLeft u fh ∘ₗ (adicIntegersKSubmod u).subtype)) := by
  obtain ⟨πh, hπh⟩ := IsDiscreteValuationRing.exists_irreducible u.adicCompletionIntegers
  obtain ⟨M, hM⟩ := hCP u πh hπh fh
  haveI := finiteDimensional_ker_inf_poleWindow u hPW πh hπh M
  refine Submodule.finiteDimensional_of_le
    (S₂ := LinearMap.ker (tateProj u) ⊓ poleWindowKSubmod u πh M) ?_
  rintro y ⟨⟨a, ha⟩, rfl⟩
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.sub_apply,
    LinearMap.id_apply]
  refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
  · rw [LinearMap.mem_ker, map_sub, tateProj_of_mem u (tateProj_mem_integers u _), sub_self]
  · exact sub_mem (lmul_mem_poleWindow u πh M fh hM ha)
      (adicIntegersKSubmod_le_poleWindowKSubmod u πh M (tateProj_mem_integers u _))

theorem tateComm_target_le_range (pA φ ψ : u.adicCompletion →ₗ[K] u.adicCompletion)
    (Rf Rg : Submodule K u.adicCompletion) :
    Submodule.map (pA ∘ₗ ψ) Rf ⊔ Submodule.map (pA ∘ₗ φ) Rg ≤ LinearMap.range pA := by
  refine sup_le ?_ ?_ <;>
  · rintro y ⟨x, _, rfl⟩; exact LinearMap.mem_range_self pA _

theorem commFinite_of_clearPole_of_poleWindowFinite
    [∀ u : Place K L, u.FiniteResidue]
    (hCP : TateResidueClearPole K L) (hPW : TateBoundedPoleQuotientFinite K L) :
    TateCommutatorFinite K L := by
  intro u fh gh
  have hcomm : completionMulLeft u fh ∘ₗ completionMulLeft u gh = completionMulLeft u gh ∘ₗ completionMulLeft u fh := by
    ext x
    show fh * (gh * x) = gh * (fh * x)
    ring
  haveI hRf := finiteDimensional_principalPart_range u hCP hPW fh
  haveI hRg := finiteDimensional_principalPart_range u hCP hPW gh
  set pA := tateProj u
  set A := adicIntegersKSubmod u
  set Rf := LinearMap.range ((LinearMap.id - pA) ∘ₗ completionMulLeft u fh ∘ₗ A.subtype)
  set Rg := LinearMap.range ((LinearMap.id - pA) ∘ₗ completionMulLeft u gh ∘ₗ A.subtype)
  set S : Submodule K u.adicCompletion :=
    Submodule.map (pA ∘ₗ completionMulLeft u gh) Rf ⊔ Submodule.map (pA ∘ₗ completionMulLeft u fh) Rg

  haveI : FiniteDimensional K (Submodule.map (pA ∘ₗ completionMulLeft u gh) Rf) := Module.Finite.map _ _
  haveI : FiniteDimensional K (Submodule.map (pA ∘ₗ completionMulLeft u fh) Rg) := Module.Finite.map _ _
  haveI hSfin : FiniteDimensional K S := Submodule.finiteDimensional_sup _ _

  have hSle : S ≤ LinearMap.range pA :=
    tateComm_target_le_range u pA (completionMulLeft u fh) (completionMulLeft u gh) Rf Rg
  haveI : FiniteDimensional K (S.comap (LinearMap.range pA).subtype) := by
    have e := Submodule.comapSubtypeEquivOfLe hSle
    exact FiniteDimensional.of_injective e.toLinearMap e.injective

  refine Submodule.finiteDimensional_of_le (S₂ := S.comap (LinearMap.range pA).subtype) ?_
  rintro y ⟨⟨a, haR⟩, rfl⟩
  have haA : a ∈ adicIntegersKSubmod u := range_tateProj u ▸ haR
  rw [Submodule.mem_comap, Submodule.subtype_apply, tateCommRestrict_apply,
    tateComm_eq_of_commute hcomm a]
  refine sub_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
  · exact ⟨(completionMulLeft u fh) a - pA ((completionMulLeft u fh) a), ⟨⟨a, haA⟩, rfl⟩, rfl⟩
  · exact ⟨(completionMulLeft u gh) a - pA ((completionMulLeft u gh) a), ⟨⟨a, haA⟩, rfl⟩, rfl⟩

theorem commFinite_of_poleWindowFinite [∀ u : Place K L, u.FiniteResidue]
    (hPW : TateBoundedPoleQuotientFinite K L) :
    TateCommutatorFinite K L :=
  commFinite_of_clearPole_of_poleWindowFinite
    clearPole_discharged hPW

end PoleWindow

end ModularCurve.TateResidue

end

end

end

section
section

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 1600000

p2m_open_scoped "WithZero FermatProofs.S_AlgebraicCurve_tateCommFinite.WithZero Multiplicative FermatProofs.S_AlgebraicCurve_tateCommFinite.Multiplicative Topology FermatProofs.S_AlgebraicCurve_tateCommFinite.Topology"
p2m_open "Filter FermatProofs.S_AlgebraicCurve_tateCommFinite.Filter"

namespace IsDedekindDomain
p2m_export "IsDedekindDomain" "HeightOneSpectrum.ext mk HeightOneSpectrum"
namespace HeightOneSpectrum
p2m_export "IsDedekindDomain.HeightOneSpectrum" "valuation_of_algebraMap intValuation_le_pow_iff_mem isMaximal mk comap valuedAdicCompletion_eq_valuation' adicCompletion valuation adicCompletionIntegers valuedAdicCompletion_surjective mem_integers_of_valuation_le_one denseRange_algebraMap intValuation completionIdeal adicCompletion.mem_completionIdeal_pow"
p2m_open "IsDedekindDomain.HeightOneSpectrum IsDedekindDomain"

variable {A : Type*} (K : Type*) [CommRing A] [Field K] [Algebra A K] [IsFractionRing A K]
    [IsDedekindDomain A] (v : HeightOneSpectrum A)

namespace adicCompletion
p2m_export "IsDedekindDomain.HeightOneSpectrum.adicCompletion" "mem_completionIdeal_pow"
p2m_open "IsDedekindDomain.HeightOneSpectrum.adicCompletion"

local notation "vK" => (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)

theorem isOpen_setOf_valued_le {γ : ℤᵐ⁰} (hγ : γ ≠ 0) :
    IsOpen {y : v.adicCompletion K | Valued.v y ≤ γ} := by

  obtain ⟨z, hz⟩ := valuedAdicCompletion_surjective K v γ
  have hz0 : vK z ≠ 0 := by rw [hz]; exact hγ
  have hr0 : (vK).restrict z ≠ 0 := fun h =>
    hz0 ((Valuation.restrict_eq_zero_iff vK).mp h)
  have hset : {y : v.adicCompletion K | Valued.v y ≤ γ}
      = {y : v.adicCompletion K | (vK).restrict y ≤ (vK).restrict z} := by
    ext y
    simp only [Set.mem_setOf_eq, Valuation.restrict_le_iff, hz]
  rw [hset]
  exact Valued.isOpen_closedBall _ hr0

end adicCompletion

section NumberField

p2m_open "NumberField FermatProofs.S_AlgebraicCurve_tateCommFinite.NumberField"

variable (F : Type*) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))

end NumberField

end IsDedekindDomain.HeightOneSpectrum

section AxiomAudit

p2m_open "IsDedekindDomain.HeightOneSpectrum FermatProofs.S_AlgebraicCurve_tateCommFinite.IsDedekindDomain.HeightOneSpectrum"

end AxiomAudit

end

end

section
section

set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 3200000
set_option linter.unusedSectionVars false

noncomputable section

p2m_open "IsDedekindDomain FermatProofs.S_AlgebraicCurve_tateCommFinite.IsDedekindDomain IsDedekindDomain.HeightOneSpectrum FermatProofs.S_AlgebraicCurve_tateCommFinite.IsDedekindDomain.HeightOneSpectrum IsLocalRing FermatProofs.S_AlgebraicCurve_tateCommFinite.IsLocalRing WithZero FermatProofs.S_AlgebraicCurve_tateCommFinite.WithZero"
p2m_open "FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.PlaceCompletion₃ AlgebraicCurve FermatProofs.S_AlgebraicCurve_tateCommFinite.AlgebraicCurve AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_tateCommFinite.AlgebraicCurve.Place"

namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite"
namespace PlaceCompletionComparison
p2m_open "ModularCurve"

scoped instance placeCompletionComparison_subsingletonHeightOneSpectrumDVR
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] :
    Subsingleton (HeightOneSpectrum O) :=
  ⟨fun a b => IsDedekindDomain.HeightOneSpectrum.ext
    (((IsDiscreteValuationRing.iff_pid_with_one_nonzero_prime O).mp
      inferInstance).2.unique ⟨a.3, a.2⟩ ⟨b.3, b.2⟩)⟩

section Bridge

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (w : Place K F)

local notation "O_w" => w.toValuationSubring
local notation "𝔪_w" => IsLocalRing.maximalIdeal w.toValuationSubring
local notation "O_W" => w.adicCompletionIntegers
local notation "𝔪_W" => w.heightOneSpectrum.completionIdeal F

theorem algebraMap_mem_completionIdeal_pow_iff (n : ℕ) (x : O_w) :
    algebraMap (O_w) (O_W) x ∈ (𝔪_W) ^ n ↔ x ∈ (𝔪_w) ^ n := by
  have hval : Valued.v (algebraMap (O_w) (O_W) x).val
      = w.heightOneSpectrum.intValuation x := by
    have h1 : (algebraMap (O_w) (O_W) x).val
        = ((algebraMap (O_w) F x : F) : w.adicCompletion) := rfl
    rw [h1, valuedAdicCompletion_eq_valuation' (K := F) w.heightOneSpectrum,
      valuation_of_algebraMap]
  rw [adicCompletion.mem_completionIdeal_pow, hval, ← WithZero.exp_eq_coe_ofAdd,
    intValuation_le_pow_iff_mem, w.heightOneSpectrum_asIdeal]

theorem exists_sub_mem_completionIdeal_pow (n : ℕ) (y : O_W) :
    ∃ x : O_w, y - algebraMap (O_w) (O_W) x ∈ (𝔪_W) ^ n := by

  have hball_open : IsOpen {z : w.adicCompletion |
      Valued.v (z - y.val) ≤ WithZero.exp (-(n : ℤ))} :=
    (adicCompletion.isOpen_setOf_valued_le F w.heightOneSpectrum
      WithZero.exp_ne_zero).preimage (continuous_sub_right y.val)
  have hy_mem : y.val ∈ {z : w.adicCompletion |
      Valued.v (z - y.val) ≤ WithZero.exp (-(n : ℤ))} := by
    simp only [Set.mem_setOf_eq, sub_self, _root_.map_zero]; exact WithZero.zero_le _
  have hmeet := mem_closure_iff.mp
    ((denseRange_algebraMap F w.heightOneSpectrum) y.val) _ hball_open hy_mem

  have hexists : ∃ z : F, Valued.v (algebraMap F w.adicCompletion z - y.val)
      ≤ WithZero.exp (-(n : ℤ)) := by
    rcases hmeet with ⟨z₀, hz₀_ball, z, hz_eq⟩
    exact ⟨z, hz_eq ▸ hz₀_ball⟩
  obtain ⟨z, hz⟩ := hexists
  rw [show algebraMap F w.adicCompletion z = ((z : F) : w.adicCompletion) from rfl] at hz

  have hz_val_le : w.heightOneSpectrum.valuation F z ≤ 1 := by
    have hzhat : Valued.v ((z : w.adicCompletion)) ≤ (1 : ℤᵐ⁰) := by
      calc Valued.v ((z : w.adicCompletion))
          = Valued.v (((z : w.adicCompletion) - y.val) + y.val) := by ring_nf
        _ ≤ max (Valued.v ((z : w.adicCompletion) - y.val)) (Valued.v y.val) :=
            Valuation.map_add _ _ _
        _ ≤ (1 : ℤᵐ⁰) := max_le
            (hz.trans (by rw [← WithZero.exp_zero]; exact WithZero.exp_le_exp.mpr (by omega)))
            y.2
    rwa [valuedAdicCompletion_eq_valuation'] at hzhat
  have hz_mem : z ∈ (O_w : ValuationSubring F) := by
    obtain ⟨r, hr⟩ := mem_integers_of_valuation_le_one F z
      (fun v' => by
        obtain rfl : v' = w.heightOneSpectrum := Subsingleton.elim _ _
        exact hz_val_le)
    exact hr ▸ r.2
  refine ⟨⟨z, hz_mem⟩, ?_⟩
  rw [adicCompletion.mem_completionIdeal_pow, ← WithZero.exp_eq_coe_ofAdd]
  have hsub : (y - algebraMap (O_w) (O_W) ⟨z, hz_mem⟩ : O_W).val
      = y.val - ((z : F) : w.adicCompletion) := rfl
  rw [hsub, Valuation.map_sub_swap]
  exact hz

def completionQuotientPowEquiv (n : ℕ) :
    (O_w) ⧸ (𝔪_w) ^ n ≃+* (O_W) ⧸ (𝔪_W) ^ n :=
  RingEquiv.ofBijective
    (Ideal.quotientMap _ (algebraMap (O_w) (O_W))
      (fun x hx => (algebraMap_mem_completionIdeal_pow_iff w n x).mpr hx))
    ⟨Ideal.quotientMap_injective'
      (fun x hx => (algebraMap_mem_completionIdeal_pow_iff w n x).mp
        (Ideal.mem_comap.mp hx)),
    fun y => by
      obtain ⟨y', rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨x, hx⟩ := exists_sub_mem_completionIdeal_pow w n y'
      refine ⟨Ideal.Quotient.mk _ x, ?_⟩
      rw [Ideal.quotientMap_mk]
      exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr (by
        rw [← neg_sub, neg_mem_iff]; exact hx)⟩

theorem completionQuotientPowEquiv_mk (n : ℕ) (x : O_w) :
    completionQuotientPowEquiv w n (Ideal.Quotient.mk _ x)
      = Ideal.Quotient.mk _ (algebraMap (O_w) (O_W) x) := rfl

end Bridge

end ModularCurve.PlaceCompletionComparison
p2m_reactivate "FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.PlaceCompletionComparison"
p2m_reactivate "FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.PlaceCompletionComparison"
end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.PlaceCompletionComparison"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.PlaceCompletionComparison"

section
section

set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 3200000
set_option linter.unusedSectionVars false

p2m_open "AlgebraicCurve FermatProofs.S_AlgebraicCurve_tateCommFinite.AlgebraicCurve AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_tateCommFinite.AlgebraicCurve.Place LinearMap FermatProofs.S_AlgebraicCurve_tateCommFinite.LinearMap Submodule FermatProofs.S_AlgebraicCurve_tateCommFinite.Submodule"
p2m_open "ModularCurve.TateResidue FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.TateResidue FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.PlaceCompletionComparison"
p2m_open "IsDedekindDomain FermatProofs.S_AlgebraicCurve_tateCommFinite.IsDedekindDomain IsDedekindDomain.HeightOneSpectrum FermatProofs.S_AlgebraicCurve_tateCommFinite.IsDedekindDomain.HeightOneSpectrum IsLocalRing FermatProofs.S_AlgebraicCurve_tateCommFinite.IsLocalRing"

noncomputable section

namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite"
namespace TateResidue
p2m_export "ModularCurve.TateResidue" "tateCommRestrict_apply tateComm_eq_of_commute adicIntegersKSubmod tateProj completionMulLeft TateCommutatorFinite"
p2m_open "ModularCurve.TateResidue ModularCurve"

section PoleWindowShift

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (u : Place K L)

theorem coe_smul_K (c : K) (x : u.adicCompletionIntegers) :
    ((c • x : u.adicCompletionIntegers) : u.adicCompletion) = c • (x : u.adicCompletion) := by
  rw [Algebra.smul_def, Algebra.smul_def]
  rfl

def poleWindowShift (πh : u.adicCompletionIntegers) (M : ℕ) :
    poleWindowKSubmod u πh M →ₗ[K] u.adicCompletionIntegers where
  toFun x := ⟨(πh : u.adicCompletion)^M * (x : u.adicCompletion), x.2⟩
  map_add' x y := by apply Subtype.ext; push_cast; ring
  map_smul' c x := by
    apply Subtype.ext
    rw [coe_smul_K]
    show (πh : u.adicCompletion)^M * (c • (x : u.adicCompletion))
        = c • ((πh : u.adicCompletion)^M * (x : u.adicCompletion))
    rw [mul_smul_comm]

theorem poleWindowShift_injective (πh : u.adicCompletionIntegers) (hπh : Irreducible πh)
    (M : ℕ) : Function.Injective (poleWindowShift u πh M) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker] at hx
  have hπhM0 : (πh : u.adicCompletion)^M ≠ 0 := by
    refine pow_ne_zero M ?_
    intro hz
    exact hπh.ne_zero (Subtype.ext hz)
  have hx0 : (x : u.adicCompletion) = 0 := by
    have := congrArg Subtype.val hx
    exact (mul_eq_zero.mp this).resolve_left hπhM0
  exact Subtype.ext hx0

theorem poleWindowShift_surjective (πh : u.adicCompletionIntegers) (hπh : Irreducible πh)
    (M : ℕ) : Function.Surjective (poleWindowShift u πh M) := by
  intro y
  have hπhM0 : (πh : u.adicCompletion)^M ≠ 0 := by
    refine pow_ne_zero M ?_
    intro hz; exact hπh.ne_zero (Subtype.ext hz)
  refine ⟨⟨(y : u.adicCompletion) / (πh : u.adicCompletion)^M, ?_⟩, ?_⟩
  · rw [mem_poleWindowKSubmod_iff, mul_div_cancel₀ _ hπhM0]; exact y.2
  · apply Subtype.ext
    show (πh : u.adicCompletion)^M * ((y : u.adicCompletion) / (πh : u.adicCompletion)^M)
        = (y : u.adicCompletion)
    rw [mul_div_cancel₀ _ hπhM0]

def poleWindowShiftEquiv (πh : u.adicCompletionIntegers) (hπh : Irreducible πh) (M : ℕ) :
    poleWindowKSubmod u πh M ≃ₗ[K] u.adicCompletionIntegers :=
  LinearEquiv.ofBijective (poleWindowShift u πh M)
    ⟨poleWindowShift_injective u πh hπh M, poleWindowShift_surjective u πh hπh M⟩

def piPowKSubmod (πh : u.adicCompletionIntegers) (M : ℕ) :
    Submodule K u.adicCompletionIntegers where
  carrier := {y | ∃ x : u.adicCompletionIntegers, y = πh^M * x}
  add_mem' := by rintro a b ⟨xa, rfl⟩ ⟨xb, rfl⟩; exact ⟨xa + xb, by ring⟩
  zero_mem' := ⟨0, by ring⟩
  smul_mem' c y := by
    rintro ⟨x, rfl⟩
    exact ⟨c • x, by rw [Algebra.smul_def, Algebra.smul_def, mul_left_comm]⟩

theorem poleWindowShift_image_integers (πh : u.adicCompletionIntegers) (M : ℕ) :
    Submodule.map (poleWindowShift u πh M)
        ((adicIntegersKSubmod u).comap (poleWindowKSubmod u πh M).subtype)
      = piPowKSubmod u πh M := by
  ext y
  constructor
  · rintro ⟨⟨x, hxP⟩, hxA, rfl⟩
    refine ⟨⟨(x : u.adicCompletion), hxA⟩, ?_⟩
    apply Subtype.ext; push_cast; rfl
  · rintro ⟨x, rfl⟩
    refine ⟨⟨(x : u.adicCompletion),
      adicIntegersKSubmod_le_poleWindowKSubmod u πh M x.2⟩, x.2, ?_⟩
    apply Subtype.ext; push_cast; rfl

variable (K L) in

def DVRQuotientPowFinite : Prop :=
  ∀ (u : Place K L) [u.FiniteResidue] (πh : u.adicCompletionIntegers) (_ : Irreducible πh)
    (M : ℕ),
    FiniteDimensional K (u.adicCompletionIntegers ⧸ piPowKSubmod u πh M)

theorem poleWindowFinite_of_DVRQuotPowKFinite
    (hDVR : DVRQuotientPowFinite K L) :
    TateBoundedPoleQuotientFinite K L := by
  intro u _ πh hπh M
  haveI := hDVR u πh hπh M

  have e := (poleWindowShiftEquiv u πh hπh M).toLinearMap
  let e' := Submodule.Quotient.equiv
    ((adicIntegersKSubmod u).comap (poleWindowKSubmod u πh M).subtype)
    (piPowKSubmod u πh M)
    (poleWindowShiftEquiv u πh hπh M)
    (poleWindowShift_image_integers u πh M)
  exact FiniteDimensional.of_injective e'.toLinearMap e'.injective

theorem commFinite_of_DVRQuotPowKFinite [∀ u : Place K L, u.FiniteResidue]
    (hDVR : DVRQuotientPowFinite K L) :
    TateCommutatorFinite K L :=
  commFinite_of_poleWindowFinite
    (poleWindowFinite_of_DVRQuotPowKFinite hDVR)

end PoleWindowShift
p2m_reactivate "FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.PlaceCompletionComparison"

end ModularCurve.TateResidue
p2m_reactivate "FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.PlaceCompletionComparison"
p2m_reactivate "FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.PlaceCompletionComparison"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.PlaceCompletionComparison"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.PlaceCompletionComparison"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.PlaceCompletionComparison"

section
section

set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 3200000
set_option linter.unusedSectionVars false

p2m_open "AlgebraicCurve FermatProofs.S_AlgebraicCurve_tateCommFinite.AlgebraicCurve AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_tateCommFinite.AlgebraicCurve.Place LinearMap FermatProofs.S_AlgebraicCurve_tateCommFinite.LinearMap Submodule FermatProofs.S_AlgebraicCurve_tateCommFinite.Submodule"
p2m_open "ModularCurve.TateResidue FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.TateResidue"
p2m_open "IsDedekindDomain FermatProofs.S_AlgebraicCurve_tateCommFinite.IsDedekindDomain IsDedekindDomain.HeightOneSpectrum FermatProofs.S_AlgebraicCurve_tateCommFinite.IsDedekindDomain.HeightOneSpectrum IsLocalRing FermatProofs.S_AlgebraicCurve_tateCommFinite.IsLocalRing"

noncomputable section

namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite"
namespace TateResidue
p2m_export "ModularCurve.TateResidue" "tateCommRestrict_apply tateComm_eq_of_commute adicIntegersKSubmod tateProj completionMulLeft TateCommutatorFinite"
p2m_open "ModularCurve.TateResidue ModularCurve"

section DVRQuotDischarge

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (u : Place K L)

theorem piPowKSubmod_eq_restrictScalars (πh : u.adicCompletionIntegers) (M : ℕ) :
    piPowKSubmod u πh M
      = (Ideal.span {πh^M} : Ideal u.adicCompletionIntegers).restrictScalars K := by
  ext y
  rw [Submodule.restrictScalars_mem, Ideal.mem_span_singleton]
  exact ⟨fun ⟨x, h⟩ => ⟨x, h⟩, fun ⟨x, h⟩ => ⟨x, h⟩⟩

def quotPiPowEquivIdealQuot (πh : u.adicCompletionIntegers) (M : ℕ) :
    (u.adicCompletionIntegers ⧸ piPowKSubmod u πh M)
      ≃ₗ[K] (u.adicCompletionIntegers ⧸ (Ideal.span {πh^M} : Ideal u.adicCompletionIntegers)) :=
  (Submodule.quotEquivOfEq _ _ (piPowKSubmod_eq_restrictScalars u πh M)).trans
    (Submodule.Quotient.restrictScalarsEquiv K _)

variable (K L) in

def DVRCotangentFinite : Prop :=
  ∀ (u : Place K L) [u.FiniteResidue] (πh : u.adicCompletionIntegers) (_ : Irreducible πh),
    FiniteDimensional K
      (u.adicCompletionIntegers ⧸ (Ideal.span {πh} : Ideal u.adicCompletionIntegers))

theorem range_mulLeft_eq_restrictScalars_span (a : u.adicCompletionIntegers) :
    LinearMap.range (LinearMap.mulLeft K a)
      = (Ideal.span {a} : Ideal u.adicCompletionIntegers).restrictScalars K := by
  ext y
  simp only [LinearMap.mem_range, LinearMap.mulLeft_apply, Submodule.restrictScalars_mem,
    Ideal.mem_span_singleton]
  exact ⟨fun ⟨x, hx⟩ => ⟨x, hx.symm⟩, fun ⟨x, hx⟩ => ⟨x, hx.symm⟩⟩

set_option maxHeartbeats 25600000 in

theorem finiteDimensional_restrictScalarsQuot_pow [u.FiniteResidue]
    (hCot : DVRCotangentFinite K L)
    (πh : u.adicCompletionIntegers) (hπh : Irreducible πh) (M : ℕ) :
    FiniteDimensional K (u.adicCompletionIntegers ⧸
      (Ideal.span {πh^M} : Ideal u.adicCompletionIntegers).restrictScalars K) := by
  induction M with
  | zero =>
    rw [pow_zero, Ideal.span_singleton_one, Submodule.restrictScalars_top]
    infer_instance
  | succ M ih =>
    have hle : (Ideal.span {πh^(M+1)} : Ideal u.adicCompletionIntegers)
        ≤ Ideal.span {πh^M} := by
      rw [Ideal.span_singleton_le_span_singleton, pow_succ]; exact ⟨πh, rfl⟩
    have hle' : (Ideal.span {πh^(M+1)} : Ideal u.adicCompletionIntegers).restrictScalars K
        ≤ (Ideal.span {πh^M} : Ideal u.adicCompletionIntegers).restrictScalars K :=
      Submodule.restrictScalars_mono K hle

    set N : Submodule K (u.adicCompletionIntegers ⧸
        (Ideal.span {πh^(M+1)} : Ideal u.adicCompletionIntegers).restrictScalars K) :=
      (Submodule.restrictScalars K (Ideal.span {πh^M} : Ideal u.adicCompletionIntegers)).map
        (Submodule.restrictScalars K (Ideal.span {πh^(M+1)} : Ideal _)).mkQ with hN_def

    haveI hquot : FiniteDimensional K
        ((u.adicCompletionIntegers ⧸
          (Ideal.span {πh^(M+1)} : Ideal _).restrictScalars K) ⧸ N) := by
      haveI := ih
      exact Module.Finite.equiv
        (Submodule.quotientQuotientEquivQuotient _ _ hle').symm

    haveI hN : FiniteDimensional K N := by
      set φ : u.adicCompletionIntegers →ₗ[K] (u.adicCompletionIntegers ⧸
          (Ideal.span {πh^(M+1)} : Ideal u.adicCompletionIntegers).restrictScalars K) :=
        (Submodule.restrictScalars K
            (Ideal.span {πh^(M+1)} : Ideal u.adicCompletionIntegers)).mkQ ∘ₗ
          LinearMap.mulLeft K (πh^M) with hφ_def
      have hrange : LinearMap.range φ = N := by
        rw [hφ_def, LinearMap.range_comp, range_mulLeft_eq_restrictScalars_span, hN_def]
      have hker : LinearMap.ker φ
          = (Ideal.span {πh} : Ideal u.adicCompletionIntegers).restrictScalars K := by
        simp only [hφ_def, LinearMap.ker_comp, Submodule.ker_mkQ]
        ext x
        simp only [Submodule.mem_comap, LinearMap.mulLeft_apply, Submodule.restrictScalars_mem,
          Ideal.mem_span_singleton]
        have hπM : (πh : u.adicCompletionIntegers)^M ≠ 0 := pow_ne_zero M hπh.ne_zero
        constructor
        · rintro ⟨c, hc⟩
          exact ⟨c, mul_left_cancel₀ hπM (by rw [hc, pow_succ, mul_assoc])⟩
        · rintro ⟨c, hc⟩
          exact ⟨c, by rw [hc, pow_succ, mul_assoc]⟩

      let e₁ : (u.adicCompletionIntegers ⧸
            (Ideal.span {πh} : Ideal u.adicCompletionIntegers).restrictScalars K)
          ≃ₗ[K] (u.adicCompletionIntegers ⧸ LinearMap.ker φ) :=
        Submodule.quotEquivOfEq _ _ hker.symm
      let e₂ : (u.adicCompletionIntegers ⧸ LinearMap.ker φ) ≃ₗ[K] LinearMap.range φ :=
        φ.quotKerEquivRange
      let e₃ : (LinearMap.range φ : Submodule K _) ≃ₗ[K] N := LinearEquiv.ofEq _ _ hrange
      haveI hCK : FiniteDimensional K (u.adicCompletionIntegers ⧸
          (Ideal.span {πh} : Ideal u.adicCompletionIntegers).restrictScalars K) := by
        haveI := hCot u πh hπh
        exact Module.Finite.equiv
          (Submodule.Quotient.restrictScalarsEquiv K
            (Ideal.span {πh} : Ideal u.adicCompletionIntegers)).symm
      exact Module.Finite.equiv ((e₁.trans e₂).trans e₃)
    exact Module.Finite.of_submodule_quotient N

theorem finiteDimensional_idealQuot_pow [u.FiniteResidue]
    (hCot : DVRCotangentFinite K L)
    (πh : u.adicCompletionIntegers) (hπh : Irreducible πh) (M : ℕ) :
    FiniteDimensional K
      (u.adicCompletionIntegers ⧸ (Ideal.span {πh^M} : Ideal u.adicCompletionIntegers)) := by
  haveI := finiteDimensional_restrictScalarsQuot_pow u hCot πh hπh M
  exact Module.Finite.equiv (Submodule.Quotient.restrictScalarsEquiv K _)

theorem DVRQuotPowKFinite_of_cotangent
    (hCot : DVRCotangentFinite K L) :
    DVRQuotientPowFinite K L := by
  intro u _ πh hπh M
  haveI := finiteDimensional_idealQuot_pow u hCot πh hπh M
  exact Module.Finite.equiv (quotPiPowEquivIdealQuot u πh M).symm

theorem commFinite_of_cotangent [∀ u : Place K L, u.FiniteResidue]
    (hCot : DVRCotangentFinite K L) :
    TateCommutatorFinite K L :=
  commFinite_of_DVRQuotPowKFinite
    (DVRQuotPowKFinite_of_cotangent hCot)

end DVRQuotDischarge
p2m_reactivate "FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.PlaceCompletionComparison"

end ModularCurve.TateResidue
p2m_reactivate "FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.PlaceCompletionComparison"
p2m_reactivate "FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.PlaceCompletionComparison"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.PlaceCompletionComparison"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.PlaceCompletionComparison"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.PlaceCompletionComparison"

section
section

set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 3200000
set_option linter.unusedSectionVars false

p2m_open "AlgebraicCurve FermatProofs.S_AlgebraicCurve_tateCommFinite.AlgebraicCurve AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_tateCommFinite.AlgebraicCurve.Place LinearMap FermatProofs.S_AlgebraicCurve_tateCommFinite.LinearMap Submodule FermatProofs.S_AlgebraicCurve_tateCommFinite.Submodule"
p2m_open "ModularCurve.TateResidue FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.TateResidue FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.PlaceCompletionComparison"
p2m_open "IsDedekindDomain FermatProofs.S_AlgebraicCurve_tateCommFinite.IsDedekindDomain IsDedekindDomain.HeightOneSpectrum FermatProofs.S_AlgebraicCurve_tateCommFinite.IsDedekindDomain.HeightOneSpectrum IsLocalRing FermatProofs.S_AlgebraicCurve_tateCommFinite.IsLocalRing"

noncomputable section

namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite"
namespace TateResidue
p2m_export "ModularCurve.TateResidue" "tateCommRestrict_apply tateComm_eq_of_commute adicIntegersKSubmod tateProj completionMulLeft TateCommutatorFinite"
p2m_open "ModularCurve.TateResidue ModularCurve"

section DVRCotangentDischarge

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (u : Place K L)

scoped instance instIsScalarTower_K_toValuationSubring_adicCompletionIntegers :
    IsScalarTower K u.toValuationSubring u.adicCompletionIntegers := by
  refine IsScalarTower.of_algebraMap_eq fun k => ?_
  apply Subtype.ext
  show algebraMap K u.adicCompletion k
    = (algebraMap u.toValuationSubring u.adicCompletionIntegers (algebraMap K _ k)).val
  rw [IsScalarTower.algebraMap_apply K L u.adicCompletion]
  rfl

theorem span_irreducible_eq_completionIdeal_pow_one
    (πh : u.adicCompletionIntegers) (hπh : Irreducible πh) :
    (Ideal.span {πh} : Ideal u.adicCompletionIntegers)
      = (u.heightOneSpectrum.completionIdeal L) ^ 1 := by
  rw [pow_one, ← hπh.maximalIdeal_eq]

def quotientEquivKAlg (n : ℕ) :
    (u.toValuationSubring ⧸ (IsLocalRing.maximalIdeal u.toValuationSubring) ^ n)
      ≃ₐ[K] (u.adicCompletionIntegers ⧸ (u.heightOneSpectrum.completionIdeal L) ^ n) :=
  { completionQuotientPowEquiv u n with
    commutes' := fun k => by
      show completionQuotientPowEquiv u n (algebraMap K _ k) = algebraMap K _ k
      rw [IsScalarTower.algebraMap_apply K u.toValuationSubring
          (u.toValuationSubring ⧸ (IsLocalRing.maximalIdeal u.toValuationSubring) ^ n),
        Ideal.Quotient.algebraMap_eq, completionQuotientPowEquiv_mk,
        IsScalarTower.algebraMap_apply K u.adicCompletionIntegers
          (u.adicCompletionIntegers ⧸ (u.heightOneSpectrum.completionIdeal L) ^ n),
        Ideal.Quotient.algebraMap_eq,
        IsScalarTower.algebraMap_apply K u.toValuationSubring u.adicCompletionIntegers] }

def quotSpanIrreducibleEquivResidueField (πh : u.adicCompletionIntegers) (hπh : Irreducible πh) :
    (u.adicCompletionIntegers ⧸ (Ideal.span {πh} : Ideal u.adicCompletionIntegers))
      ≃ₗ[K] u.ResidueField :=
  (Ideal.quotientEquivAlgOfEq K
      (span_irreducible_eq_completionIdeal_pow_one u πh hπh)).toLinearEquiv.trans
    ((quotientEquivKAlg u 1).symm.toLinearEquiv.trans
      (Ideal.quotientEquivAlgOfEq K
        (pow_one (IsLocalRing.maximalIdeal u.toValuationSubring))).toLinearEquiv)

theorem tateResidue_DVRCotangentKFinite : DVRCotangentFinite K L := by
  intro u _ πh hπh
  haveI : Module.Finite K u.ResidueField := FiniteResidue.finite
  exact Module.Finite.equiv (quotSpanIrreducibleEquivResidueField u πh hπh).symm

theorem tateCommutatorFinite_of_finiteResidue [∀ u : Place K L, u.FiniteResidue] :
    TateCommutatorFinite K L :=
  commFinite_of_cotangent tateResidue_DVRCotangentKFinite

end DVRCotangentDischarge
p2m_reactivate "FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.PlaceCompletionComparison"

end ModularCurve.TateResidue
p2m_reactivate "FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.PlaceCompletionComparison FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.TateResidue"
p2m_reactivate "FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.PlaceCompletionComparison"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.PlaceCompletionComparison FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.TateResidue"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.PlaceCompletionComparison FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.TateResidue"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.PlaceCompletionComparison FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.TateResidue"

theorem solution {K L : Type*} [Field K] [Field L] [Algebra K L]
    [∀ u : AlgebraicCurve.Place K L, u.FiniteResidue] :
    ModularCurve.TateResidue.TateCommutatorFinite K L :=
  ModularCurve.TateResidue.tateCommutatorFinite_of_finiteResidue
end S_AlgebraicCurve_tateCommFinite
end FermatProofs
end
section
attribute [-instance] AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
attribute [-simp] AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal

theorem AlgebraicCurve.tateCommFinite
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [∀ u : AlgebraicCurve.Place K L, u.FiniteResidue] :
    ModularCurve.TateResidue.TateCommutatorFinite K L := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicCurve_tateCommFinite.solution
end
section
namespace FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute
attribute [-instance] AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
attribute [-simp] AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal

set_option autoImplicit false

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 6400000
set_option maxHeartbeats 12800000

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Divisor HasPrincipalDivisors Pic0 IsCurveOver diagonalHom_apply HasCanonicalLocalResidueKStar kaehlerResidueTerm algebraMap_mem_adicCompletionIntegers_iff exists_sub_mem_adicCompletionIntegers kaehlerPullback localResidueOnCompletion completionTraceAtPlace tateCommFinite tateResidueTraceCompatible_of_isSeparable tateAgreement tateChainRule"
p2m_open "AlgebraicCurve"
end AlgebraicCurve
namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Divisor HasPrincipalDivisors Pic0 IsCurveOver diagonalHom_apply HasCanonicalLocalResidueKStar kaehlerResidueTerm algebraMap_mem_adicCompletionIntegers_iff exists_sub_mem_adicCompletionIntegers kaehlerPullback localResidueOnCompletion completionTraceAtPlace tateCommFinite tateResidueTraceCompatible_of_isSeparable tateAgreement tateChainRule"
namespace Place
p2m_export "AlgebraicCurve.Place" "ext FiniteResidue ord ord_one ord_mul ord_inv ord_coe_irreducible ord_zpow ord_unit_smul_zpow exists_unit_mul_zpow ne_top' toValuationSubring dCoord DCoordGenerates differentialCoeff uniformizer localResidue localResidue_eq_zero_of_ord_nonneg ramificationIndex ramificationIndex_pos exists_ord_eq_ramificationIndex ramificationIndex_dvd_ord irreducible_mk_comap adicCompletion adicCompletionIntegers"
p2m_open "AlgebraicCurve.Place AlgebraicCurve"
end AlgebraicCurve.Place
namespace IntermediateField
p2m_export "IntermediateField" "toAlgebra val isIntegral_iff ext comap mem_top"
p2m_open "IntermediateField"
end IntermediateField
namespace IsDedekindDomain
p2m_export "IsDedekindDomain" "HeightOneSpectrum"
p2m_open "IsDedekindDomain"
end IsDedekindDomain
namespace IsDedekindDomain
p2m_export "IsDedekindDomain" "HeightOneSpectrum"
namespace HeightOneSpectrum
p2m_export "IsDedekindDomain.HeightOneSpectrum" "comap adicCompletion adicCompletionIntegers"
p2m_open "IsDedekindDomain.HeightOneSpectrum IsDedekindDomain"
end IsDedekindDomain.HeightOneSpectrum
namespace IsLocalRing
p2m_open "IsLocalRing"
end IsLocalRing
namespace KaehlerDifferential
p2m_export "KaehlerDifferential" "D"
p2m_open "KaehlerDifferential"
end KaehlerDifferential
namespace LinearMap
p2m_export "LinearMap" "codRestrict inr ext isIntegral"
p2m_open "LinearMap"
end LinearMap
namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite ResidueTraceCompletion.ResidueCommutesWithCompletionTrace"
namespace ResidueTraceCompletion
p2m_export "ModularCurve.ResidueTraceCompletion" "ResidueCommutesWithCompletionTrace"
p2m_open "ModularCurve.ResidueTraceCompletion ModularCurve"
end ModularCurve.ResidueTraceCompletion
namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite ResidueTraceCompletion.ResidueCommutesWithCompletionTrace"
namespace TateResidue
p2m_export "ModularCurve.TateResidue" "TateCommutatorFinite TateResidueAgreement TateResidueChainRule TateResidueTraceCompatible"
p2m_open "ModularCurve.TateResidue ModularCurve"
end ModularCurve.TateResidue
namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite ResidueTraceCompletion.ResidueCommutesWithCompletionTrace"
namespace FiberLocalizedPolarApprox
p2m_open "ModularCurve"
end ModularCurve.FiberLocalizedPolarApprox
namespace Module
p2m_open "Module"
end Module
namespace MonoidWithZeroHom
p2m_export "MonoidWithZeroHom" "ext inr"
p2m_open "MonoidWithZeroHom"
end MonoidWithZeroHom
namespace NNReal
p2m_export "NNReal" "coe_eq_zero"
p2m_open "NNReal"
end NNReal
namespace Pointwise
p2m_open "Pointwise"
end Pointwise
namespace Polynomial
p2m_export "Polynomial" "ext_iff toSubring ext ring"
p2m_open "Polynomial"
end Polynomial
namespace Submodule
p2m_export "Submodule" "mem_comap mem_top coe_eq_zero ext comap"
p2m_open "Submodule"
end Submodule
namespace Valuation
p2m_export "Valuation" "ext map_sub IsRankOneDiscrete comap"
namespace IsRankOneDiscrete
p2m_open "Valuation.IsRankOneDiscrete Valuation"
end Valuation.IsRankOneDiscrete
namespace Valued
p2m_export "Valued" "v"
p2m_open "Valued"
end Valued
namespace WithZero
p2m_open "WithZero"
end WithZero
namespace WithZeroMulInt
p2m_open "WithZeroMulInt"
end WithZeroMulInt

section
section

set_option maxHeartbeats 6400000
set_option linter.unusedSectionVars false

p2m_open "LinearMap FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.LinearMap Submodule FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.Submodule"

noncomputable section

namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite ResidueTraceCompletion.ResidueCommutesWithCompletionTrace"
namespace TateResidue
p2m_export "ModularCurve.TateResidue" "TateCommutatorFinite TateResidueAgreement TateResidueChainRule TateResidueTraceCompatible"
p2m_open "ModularCurve.TateResidue ModularCurve"

section FinrankTrace

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

end FinrankTrace

section TateComm

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

end TateComm

section TateFactoring

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

end TateFactoring

end ModularCurve.TateResidue

end

end

end

section
section

noncomputable section

p2m_open "IsDedekindDomain FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.IsDedekindDomain WithZero FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.WithZero IsLocalRing FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.IsLocalRing"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Divisor HasPrincipalDivisors Pic0 IsCurveOver diagonalHom_apply HasCanonicalLocalResidueKStar kaehlerResidueTerm algebraMap_mem_adicCompletionIntegers_iff exists_sub_mem_adicCompletionIntegers kaehlerPullback localResidueOnCompletion completionTraceAtPlace tateCommFinite tateResidueTraceCompatible_of_isSeparable tateAgreement tateChainRule"
p2m_open "AlgebraicCurve"

variable (K F : Type*) [Field K] [Field F] [Algebra K F]

namespace Place
p2m_export "AlgebraicCurve.Place" "ext FiniteResidue ord ord_one ord_mul ord_inv ord_coe_irreducible ord_zpow ord_unit_smul_zpow exists_unit_mul_zpow ne_top' toValuationSubring dCoord DCoordGenerates differentialCoeff uniformizer localResidue localResidue_eq_zero_of_ord_nonneg ramificationIndex ramificationIndex_pos exists_ord_eq_ramificationIndex ramificationIndex_dvd_ord irreducible_mk_comap adicCompletion adicCompletionIntegers"
p2m_open "AlgebraicCurve.Place"

variable {K F}

variable (v : Place K F)

end Place

namespace Divisor
p2m_open "AlgebraicCurve.Divisor"

variable {K F}

end Divisor

namespace Pic0
p2m_open "AlgebraicCurve.Pic0"

variable {K F}

end Pic0

namespace Place
p2m_export "AlgebraicCurve.Place" "ext FiniteResidue ord ord_one ord_mul ord_inv ord_coe_irreducible ord_zpow ord_unit_smul_zpow exists_unit_mul_zpow ne_top' toValuationSubring dCoord DCoordGenerates differentialCoeff uniformizer localResidue localResidue_eq_zero_of_ord_nonneg ramificationIndex ramificationIndex_pos exists_ord_eq_ramificationIndex ramificationIndex_dvd_ord irreducible_mk_comap adicCompletion adicCompletionIntegers"
p2m_open "AlgebraicCurve.Place"

p2m_open_scoped "Pointwise FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.Pointwise"

variable {K F}
variable (σ : F ≃ₐ[K] F)

variable (v : Place K F)

end Place

namespace Divisor
p2m_open "AlgebraicCurve.Divisor"

p2m_open_scoped "Pointwise FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.Pointwise"

variable {K F}

end Divisor

namespace Pic0
p2m_open "AlgebraicCurve.Pic0"

p2m_open_scoped "Pointwise FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.Pointwise"

variable {K F}

end Pic0

namespace Place
p2m_export "AlgebraicCurve.Place" "ext FiniteResidue ord ord_one ord_mul ord_inv ord_coe_irreducible ord_zpow ord_unit_smul_zpow exists_unit_mul_zpow ne_top' toValuationSubring dCoord DCoordGenerates differentialCoeff uniformizer localResidue localResidue_eq_zero_of_ord_nonneg ramificationIndex ramificationIndex_pos exists_ord_eq_ramificationIndex ramificationIndex_dvd_ord irreducible_mk_comap adicCompletion adicCompletionIntegers"
p2m_open "AlgebraicCurve.Place"

variable {K F}
variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Algebra R F] [IsFractionRing R F]

end Place

end AlgebraicCurve

end
end

end

section
section

noncomputable section

p2m_open "IsDedekindDomain FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.IsDedekindDomain WithZero FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.WithZero IsLocalRing FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.IsLocalRing"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Divisor HasPrincipalDivisors Pic0 IsCurveOver diagonalHom_apply HasCanonicalLocalResidueKStar kaehlerResidueTerm algebraMap_mem_adicCompletionIntegers_iff exists_sub_mem_adicCompletionIntegers kaehlerPullback localResidueOnCompletion completionTraceAtPlace tateCommFinite tateResidueTraceCompatible_of_isSeparable tateAgreement tateChainRule"
p2m_open "AlgebraicCurve"

namespace Place
p2m_export "AlgebraicCurve.Place" "ext FiniteResidue ord ord_one ord_mul ord_inv ord_coe_irreducible ord_zpow ord_unit_smul_zpow exists_unit_mul_zpow ne_top' toValuationSubring dCoord DCoordGenerates differentialCoeff uniformizer localResidue localResidue_eq_zero_of_ord_nonneg ramificationIndex ramificationIndex_pos exists_ord_eq_ramificationIndex ramificationIndex_dvd_ord irreducible_mk_comap adicCompletion adicCompletionIntegers"
p2m_open "AlgebraicCurve.Place"

section SinglePlace

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F)

private theorem _root_.AlgebraicCurve.Place.ord_nonneg_of_mem {f : F} (hf : f ∈ v.toValuationSubring) : 0 ≤ v.ord f := by
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible v.toValuationSubring
  obtain ⟨n, u, hu⟩ :=
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      (x := (⟨f, hf⟩ : v.toValuationSubring)) (by simpa [Subtype.ext_iff] using hf0) hπ
  have hcoe : f = ((u : v.toValuationSubring) : F) * ((π : F) ^ (n : ℤ)) := by
    have h := congrArg (Subtype.val) hu
    push_cast at h
    rw [zpow_natCast]
    exact h
  rw [hcoe, v.ord_unit_smul_zpow u hπ (n : ℤ)]
  exact Int.natCast_nonneg n

p2m_export "AlgebraicCurve.Place" "ord_nonneg_of_mem"
private theorem _root_.AlgebraicCurve.Place.mem_of_ord_nonneg {f : F} (hf : f ≠ 0) (h : 0 ≤ v.ord f) :
    f ∈ v.toValuationSubring := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible v.toValuationSubring
  obtain ⟨u, hu⟩ := v.exists_unit_mul_zpow hf hπ
  rw [hu, show v.ord f = (((v.ord f).toNat : ℕ) : ℤ) from (Int.toNat_of_nonneg h).symm,
    zpow_natCast]
  exact mul_mem (u : v.toValuationSubring).2 (pow_mem (π : v.toValuationSubring).2 _)

p2m_export "AlgebraicCurve.Place" "mem_of_ord_nonneg"
private theorem _root_.AlgebraicCurve.Place.mem_iff_ord_nonneg {f : F} (hf : f ≠ 0) :
    f ∈ v.toValuationSubring ↔ 0 ≤ v.ord f :=
  ⟨v.ord_nonneg_of_mem, v.mem_of_ord_nonneg hf⟩

p2m_export "AlgebraicCurve.Place" "mem_iff_ord_nonneg"
theorem exists_ord_pos : ∃ f : F, f ≠ 0 ∧ 0 < v.ord f := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible v.toValuationSubring
  refine ⟨(π : F), ?_, ?_⟩
  · simpa [ne_eq, ZeroMemClass.coe_eq_zero] using hπ.ne_zero
  · rw [v.ord_coe_irreducible hπ]
    exact one_pos

end SinglePlace

section Restrict

variable {K F F' : Type*} [Field K] [Field F] [Field F']
  [Algebra K F'] [Algebra F F']

private theorem algebraMap_ne_zero {f : F} (hf : f ≠ 0) : algebraMap F F' f ≠ 0 := by
  simpa using hf

variable (w : Place K F')

private theorem _root_.AlgebraicCurve.Place.comap_algebraMap_ne_top [Algebra.IsIntegral F F'] :
    w.toValuationSubring.comap (algebraMap F F') ≠ ⊤ := by
  intro htop
  apply w.ne_top'

  have hF : ∀ f : F, algebraMap F F' f ∈ w.toValuationSubring := fun f =>
    ValuationSubring.mem_comap.mp (htop ▸ ValuationSubring.mem_top f)

  refine SetLike.ext fun x => ⟨fun _ => ValuationSubring.mem_top x, fun _ => ?_⟩
  letI : Algebra F w.toValuationSubring :=
    ((algebraMap F F').codRestrict w.toValuationSubring.toSubring hF).toAlgebra
  letI : IsScalarTower F w.toValuationSubring F' :=
    IsScalarTower.of_algebraMap_eq fun f => rfl
  have hx : _root_.IsIntegral w.toValuationSubring x :=
    (Algebra.IsIntegral.isIntegral (R := F) x).tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hx
  exact hy ▸ y.2

p2m_export "AlgebraicCurve.Place" "comap_algebraMap_ne_top"
variable {w} in

theorem mem_comap_iff_ord_nonneg {f : F} (hf : f ≠ 0) :
    f ∈ w.toValuationSubring.comap (algebraMap F F') ↔
      0 ≤ w.ord (algebraMap F F' f) := by
  rw [ValuationSubring.mem_comap]
  exact w.mem_iff_ord_nonneg (algebraMap_ne_zero hf)

variable {w} in

theorem isUnit_mk_comap_iff {f : F} (hf : f ≠ 0)
    (hmem : f ∈ w.toValuationSubring.comap (algebraMap F F')) :
    IsUnit (⟨f, hmem⟩ : w.toValuationSubring.comap (algebraMap F F')) ↔
      w.ord (algebraMap F F' f) = 0 := by
  constructor
  · rintro h
    obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp h
    have hb' : f * (b : F) = 1 := by
      simpa [Subtype.ext_iff] using hb
    have hbne : (b : F) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hb'
      exact zero_ne_one hb'
    have hsum : w.ord (algebraMap F F' f) + w.ord (algebraMap F F' (b : F)) = 0 := by
      rw [← w.ord_mul (algebraMap_ne_zero hf) (algebraMap_ne_zero hbne), ← map_mul, hb',
        map_one, w.ord_one]
    have h1 : 0 ≤ w.ord (algebraMap F F' f) := (mem_comap_iff_ord_nonneg hf).mp hmem
    have h2 : 0 ≤ w.ord (algebraMap F F' (b : F)) := (mem_comap_iff_ord_nonneg hbne).mp b.2
    omega
  · intro h0
    have hinv : f⁻¹ ∈ w.toValuationSubring.comap (algebraMap F F') :=
      (mem_comap_iff_ord_nonneg (inv_ne_zero hf)).mpr (by rw [map_inv₀, w.ord_inv]; omega)
    exact ⟨⟨⟨f, hmem⟩, ⟨f⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ hf),
      Subtype.ext (inv_mul_cancel₀ hf)⟩, rfl⟩

private theorem _root_.AlgebraicCurve.Place.exists_ord_algebraMap_pos [Algebra.IsIntegral F F'] :
    ∃ f : F, f ≠ 0 ∧ 0 < w.ord (algebraMap F F' f) := by
  have h := w.comap_algebraMap_ne_top (F := F)
  rw [ne_eq, SetLike.ext_iff, not_forall] at h
  obtain ⟨g, hg⟩ := h
  simp only [ValuationSubring.mem_top, iff_true] at hg
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hg (zero_mem _)
  refine ⟨g⁻¹, inv_ne_zero hg0, ?_⟩
  rw [map_inv₀, w.ord_inv]
  have := (mem_comap_iff_ord_nonneg hg0).not.mp hg
  omega

p2m_export "AlgebraicCurve.Place" "exists_ord_algebraMap_pos"
variable [Algebra.IsIntegral F F']

private theorem ramificationIndex_set_nonempty :
    {n : ℕ | 0 < n ∧ ∃ f : F, f ≠ 0 ∧ w.ord (algebraMap F F' f) = n}.Nonempty := by
  obtain ⟨f, hf0, hf⟩ := w.exists_ord_algebraMap_pos (F := F)
  exact ⟨(w.ord (algebraMap F F' f)).toNat, by omega, f, hf0, by omega⟩

theorem isPrincipalIdealRing_comap :
    IsPrincipalIdealRing (w.toValuationSubring.comap (algebraMap F F')) := by
  obtain ⟨g, hg0, hge⟩ := w.exists_ord_eq_ramificationIndex (F := F)
  have hepos : 0 < ramificationIndex (F := F) w := w.ramificationIndex_pos (F := F)
  have hgmem : g ∈ w.toValuationSubring.comap (algebraMap F F') :=
    (mem_comap_iff_ord_nonneg hg0).mpr (by omega)
  refine (IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨⟨g, hgmem⟩, irreducible_mk_comap w hg0 hgmem hge, ?_⟩).toIsPrincipalIdealRing
  rintro ⟨f, hmem⟩ hx
  have hf : f ≠ 0 := by simpa [Subtype.ext_iff] using hx

  obtain ⟨c, hc⟩ := w.ramificationIndex_dvd_ord (F := F) hf
  have hnonneg : 0 ≤ w.ord (algebraMap F F' f) := (mem_comap_iff_ord_nonneg hf).mp hmem
  have hcnonneg : 0 ≤ c := by
    by_contra hneg
    have hcle : c ≤ -1 := by omega
    have : (ramificationIndex (F := F) w : ℤ) * c ≤ (ramificationIndex (F := F) w : ℤ) * -1 :=
      mul_le_mul_of_nonneg_left hcle (by omega)
    omega
  set n : ℕ := c.toNat with hn
  have hcn : (n : ℤ) = c := Int.toNat_of_nonneg hcnonneg
  refine ⟨n, ?_⟩

  have hgn : g ^ n ≠ 0 := pow_ne_zero _ hg0
  have hdiv0 : f / g ^ n ≠ 0 := div_ne_zero hf hgn
  have hu0 : w.ord (algebraMap F F' (f / g ^ n)) = 0 := by
    have hkey : algebraMap F F' (f / g ^ n)
        = algebraMap F F' f * (algebraMap F F' g) ^ (-(n : ℤ)) := by
      rw [div_eq_mul_inv, map_mul, map_inv₀, map_pow, ← zpow_natCast (algebraMap F F' g) n,
        ← _root_.zpow_neg]
    rw [hkey, w.ord_mul (algebraMap_ne_zero hf) (zpow_ne_zero _ (algebraMap_ne_zero hg0)),
      w.ord_zpow, hge, hc, ← hcn]
    ring
  have humem : f / g ^ n ∈ w.toValuationSubring.comap (algebraMap F F') :=
    (mem_comap_iff_ord_nonneg hdiv0).mpr (le_of_eq hu0.symm)
  have hu : IsUnit (⟨f / g ^ n, humem⟩ : w.toValuationSubring.comap (algebraMap F F')) :=
    (isUnit_mk_comap_iff hdiv0 humem).mpr hu0
  refine ⟨hu.unit, ?_⟩
  refine Subtype.ext ?_
  have hcoe : ((hu.unit : w.toValuationSubring.comap (algebraMap F F')) : F) = f / g ^ n := by
    rw [IsUnit.unit_spec]
  push_cast
  rw [hcoe, mul_comm, div_mul_cancel₀]
  exact hgn

section RestrictDef

variable [Algebra K F] [IsScalarTower K F F']

end RestrictDef

end Restrict

end Place

end AlgebraicCurve

end
end

end

section
section

noncomputable section

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Divisor HasPrincipalDivisors Pic0 IsCurveOver diagonalHom_apply HasCanonicalLocalResidueKStar kaehlerResidueTerm algebraMap_mem_adicCompletionIntegers_iff exists_sub_mem_adicCompletionIntegers kaehlerPullback localResidueOnCompletion completionTraceAtPlace tateCommFinite tateResidueTraceCompatible_of_isSeparable tateAgreement tateChainRule"
p2m_open "AlgebraicCurve"

variable {K F F' : Type*} [Field K] [Field F] [Field F']
  [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
  [Algebra.IsIntegral F F'] [HasPrincipalDivisors K F']

namespace Place
p2m_export "AlgebraicCurve.Place" "ext FiniteResidue ord ord_one ord_mul ord_inv ord_coe_irreducible ord_zpow ord_unit_smul_zpow exists_unit_mul_zpow ne_top' toValuationSubring dCoord DCoordGenerates differentialCoeff uniformizer localResidue localResidue_eq_zero_of_ord_nonneg ramificationIndex ramificationIndex_pos exists_ord_eq_ramificationIndex ramificationIndex_dvd_ord irreducible_mk_comap adicCompletion adicCompletionIntegers"
p2m_open "AlgebraicCurve.Place"

end Place

namespace Divisor
p2m_open "AlgebraicCurve.Divisor"

end Divisor

namespace Divisor
p2m_open "AlgebraicCurve.Divisor"

end Divisor

end AlgebraicCurve

end
end

end

section
section

set_option synthInstance.maxHeartbeats 3200000
set_option maxHeartbeats 6400000

noncomputable section

p2m_open "IsDedekindDomain FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.IsDedekindDomain IsDedekindDomain.HeightOneSpectrum FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.IsDedekindDomain.HeightOneSpectrum IsLocalRing FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.IsLocalRing WithZero FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.WithZero MonoidWithZeroHom FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.MonoidWithZeroHom"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Divisor HasPrincipalDivisors Pic0 IsCurveOver diagonalHom_apply HasCanonicalLocalResidueKStar kaehlerResidueTerm algebraMap_mem_adicCompletionIntegers_iff exists_sub_mem_adicCompletionIntegers kaehlerPullback localResidueOnCompletion completionTraceAtPlace tateCommFinite tateResidueTraceCompatible_of_isSeparable tateAgreement tateChainRule"
namespace Place
p2m_export "AlgebraicCurve.Place" "ext FiniteResidue ord ord_one ord_mul ord_inv ord_coe_irreducible ord_zpow ord_unit_smul_zpow exists_unit_mul_zpow ne_top' toValuationSubring dCoord DCoordGenerates differentialCoeff uniformizer localResidue localResidue_eq_zero_of_ord_nonneg ramificationIndex ramificationIndex_pos exists_ord_eq_ramificationIndex ramificationIndex_dvd_ord irreducible_mk_comap adicCompletion adicCompletionIntegers"
p2m_open "AlgebraicCurve.Place AlgebraicCurve"

section AdicCompletion

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (V : Place K F)

end AdicCompletion

section Henselian

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (V : Place K F)

end Henselian

section WithValLevel

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
variable (F)
variable [Algebra F F'] [IsScalarTower K F F'] [Algebra.IsIntegral F F'] (W : Place K F')

end WithValLevel

section CompletionComap

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
variable (F)
variable [Algebra F F'] [IsScalarTower K F F'] [Algebra.IsIntegral F F'] (W : Place K F')

end CompletionComap

section Bridge

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
variable (F)
variable [Algebra F F'] [IsScalarTower K F F'] [Algebra.IsIntegral F F'] (W : Place K F')

end Bridge

end AlgebraicCurve.Place

end
end

end

section
section

set_option synthInstance.maxHeartbeats 3200000
set_option maxHeartbeats 6400000

noncomputable section

p2m_open "Polynomial FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.Polynomial IsLocalRing FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.IsLocalRing IsDedekindDomain FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.IsDedekindDomain"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Divisor HasPrincipalDivisors Pic0 IsCurveOver diagonalHom_apply HasCanonicalLocalResidueKStar kaehlerResidueTerm algebraMap_mem_adicCompletionIntegers_iff exists_sub_mem_adicCompletionIntegers kaehlerPullback localResidueOnCompletion completionTraceAtPlace tateCommFinite tateResidueTraceCompatible_of_isSeparable tateAgreement tateChainRule"
namespace Place
p2m_export "AlgebraicCurve.Place" "ext FiniteResidue ord ord_one ord_mul ord_inv ord_coe_irreducible ord_zpow ord_unit_smul_zpow exists_unit_mul_zpow ne_top' toValuationSubring dCoord DCoordGenerates differentialCoeff uniformizer localResidue localResidue_eq_zero_of_ord_nonneg ramificationIndex ramificationIndex_pos exists_ord_eq_ramificationIndex ramificationIndex_dvd_ord irreducible_mk_comap adicCompletion adicCompletionIntegers"
p2m_open "AlgebraicCurve.Place AlgebraicCurve"

section CompletionAlgebra

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
variable (F)
variable [Algebra F F'] [IsScalarTower K F F'] [Algebra.IsIntegral F F'] (W : Place K F')

end CompletionAlgebra

section IrreducibleValuation

p2m_open "WithZero FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.WithZero"

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (V : Place K F)

end IrreducibleValuation

section SpectralSetup

p2m_open_scoped "Valued FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.Valued NNReal FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.NNReal WithZero FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.WithZero"

p2m_open "WithZeroMulInt FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.WithZeroMulInt Valuation.IsRankOneDiscrete FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.Valuation.IsRankOneDiscrete"

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (V : Place K F)

end SpectralSetup

section AbsoluteValue

p2m_open_scoped "Valued FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.Valued NNReal FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.NNReal WithZero FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.WithZero"

p2m_open "WithZeroMulInt FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.WithZeroMulInt Valuation.IsRankOneDiscrete FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.Valuation.IsRankOneDiscrete"

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
variable (F)
variable [Algebra F F'] [IsScalarTower K F F'] [Algebra.IsIntegral F F'] (W : Place K F')

end AbsoluteValue

section IntegralClosure

p2m_open_scoped "Valued FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.Valued NNReal FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.NNReal WithZero FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.WithZero"

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
variable (F)
variable [Algebra F F'] [IsScalarTower K F F'] [Algebra.IsIntegral F F'] (W : Place K F')

end IntegralClosure

section ClosedAdjoin

p2m_open_scoped "Valued FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.Valued NNReal FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.NNReal WithZero FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.WithZero"

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
variable (F)
variable [Algebra F F'] [IsScalarTower K F F'] [Algebra.IsIntegral F F'] (W : Place K F')

end ClosedAdjoin

section Bridge

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
variable (F)
variable [Algebra F F'] [IsScalarTower K F F'] [Algebra.IsIntegral F F'] (W : Place K F')

end Bridge

end AlgebraicCurve.Place

end
end

end

section
section

set_option synthInstance.maxHeartbeats 3200000
set_option maxHeartbeats 6400000

noncomputable section

p2m_open "IsDedekindDomain FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.IsDedekindDomain IsDedekindDomain.HeightOneSpectrum FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.IsDedekindDomain.HeightOneSpectrum IsLocalRing FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.IsLocalRing WithZero FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.WithZero"

p2m_open_scoped "Valued FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.Valued WithZero FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.WithZero"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Divisor HasPrincipalDivisors Pic0 IsCurveOver diagonalHom_apply HasCanonicalLocalResidueKStar kaehlerResidueTerm algebraMap_mem_adicCompletionIntegers_iff exists_sub_mem_adicCompletionIntegers kaehlerPullback localResidueOnCompletion completionTraceAtPlace tateCommFinite tateResidueTraceCompatible_of_isSeparable tateAgreement tateChainRule"
namespace Place
p2m_export "AlgebraicCurve.Place" "ext FiniteResidue ord ord_one ord_mul ord_inv ord_coe_irreducible ord_zpow ord_unit_smul_zpow exists_unit_mul_zpow ne_top' toValuationSubring dCoord DCoordGenerates differentialCoeff uniformizer localResidue localResidue_eq_zero_of_ord_nonneg ramificationIndex ramificationIndex_pos exists_ord_eq_ramificationIndex ramificationIndex_dvd_ord irreducible_mk_comap adicCompletion adicCompletionIntegers"
p2m_open "AlgebraicCurve.Place AlgebraicCurve"

section FiniteDimensional

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
variable (F)
variable [Algebra F F'] [IsScalarTower K F F'] [Algebra.IsIntegral F F'] (W : Place K F')

end FiniteDimensional

section CompletionTrace

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
variable (F)
variable [Algebra F F'] [IsScalarTower K F F'] [Algebra.IsIntegral F F'] (W : Place K F')

end CompletionTrace

section ResidueCompletion

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (V : Place K F)

end ResidueCompletion

end AlgebraicCurve.Place

end
end

end

section
section

noncomputable section

p2m_open "KaehlerDifferential FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.KaehlerDifferential"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Divisor HasPrincipalDivisors Pic0 IsCurveOver diagonalHom_apply HasCanonicalLocalResidueKStar kaehlerResidueTerm algebraMap_mem_adicCompletionIntegers_iff exists_sub_mem_adicCompletionIntegers kaehlerPullback localResidueOnCompletion completionTraceAtPlace tateCommFinite tateResidueTraceCompatible_of_isSeparable tateAgreement tateChainRule"
p2m_open "AlgebraicCurve"

variable (K F : Type*) [Field K] [Field F] [Algebra K F]

namespace IsCurveOver
p2m_open "AlgebraicCurve.IsCurveOver"

variable {K F}

end IsCurveOver

namespace Place
p2m_export "AlgebraicCurve.Place" "ext FiniteResidue ord ord_one ord_mul ord_inv ord_coe_irreducible ord_zpow ord_unit_smul_zpow exists_unit_mul_zpow ne_top' toValuationSubring dCoord DCoordGenerates differentialCoeff uniformizer localResidue localResidue_eq_zero_of_ord_nonneg ramificationIndex ramificationIndex_pos exists_ord_eq_ramificationIndex ramificationIndex_dvd_ord irreducible_mk_comap adicCompletion adicCompletionIntegers"
p2m_open "AlgebraicCurve.Place"

variable {K F}
variable (v : Place K F)

end Place

variable {K F}

variable (K F)

end AlgebraicCurve

namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite ResidueTraceCompletion.ResidueCommutesWithCompletionTrace"
p2m_open "ModularCurve"

p2m_open "AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.AlgebraicCurve"

end ModularCurve

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Divisor HasPrincipalDivisors Pic0 IsCurveOver diagonalHom_apply HasCanonicalLocalResidueKStar kaehlerResidueTerm algebraMap_mem_adicCompletionIntegers_iff exists_sub_mem_adicCompletionIntegers kaehlerPullback localResidueOnCompletion completionTraceAtPlace tateCommFinite tateResidueTraceCompatible_of_isSeparable tateAgreement tateChainRule"
p2m_open "AlgebraicCurve"

variable (K F : Type*) [Field K] [Field F] [Algebra K F]

end AlgebraicCurve

namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite ResidueTraceCompletion.ResidueCommutesWithCompletionTrace"
p2m_open "ModularCurve"

end ModularCurve

end
end

end

section
section

noncomputable section

p2m_open "IsDedekindDomain FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.IsDedekindDomain WithZero FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.WithZero"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Divisor HasPrincipalDivisors Pic0 IsCurveOver diagonalHom_apply HasCanonicalLocalResidueKStar kaehlerResidueTerm algebraMap_mem_adicCompletionIntegers_iff exists_sub_mem_adicCompletionIntegers kaehlerPullback localResidueOnCompletion completionTraceAtPlace tateCommFinite tateResidueTraceCompatible_of_isSeparable tateAgreement tateChainRule"
p2m_open "AlgebraicCurve"

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

variable {D E : Divisor K F}

variable (K F)

end AlgebraicCurve

end

end

end

section
section

set_option linter.unusedSectionVars false

set_option synthInstance.maxHeartbeats 3200000
set_option maxHeartbeats 6400000

noncomputable section

p2m_open "IsDedekindDomain FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.IsDedekindDomain WithZero FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.WithZero Module FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.Module IsLocalRing FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.IsLocalRing Module.IsLocalRing"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Divisor HasPrincipalDivisors Pic0 IsCurveOver diagonalHom_apply HasCanonicalLocalResidueKStar kaehlerResidueTerm algebraMap_mem_adicCompletionIntegers_iff exists_sub_mem_adicCompletionIntegers kaehlerPullback localResidueOnCompletion completionTraceAtPlace tateCommFinite tateResidueTraceCompatible_of_isSeparable tateAgreement tateChainRule"
p2m_open "AlgebraicCurve"

section Helpers

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F]
variable [HasCanonicalLocalResidueKStar K E] [HasCanonicalLocalResidueKStar K F]

end Helpers

section ResidueObstruction

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F]
variable [HasCanonicalLocalResidueKStar K E] [HasCanonicalLocalResidueKStar K F]

namespace FiberKaehlerLocalDatum

end FiberKaehlerLocalDatum

end ResidueObstruction

section FiberKaehlerResidueObstruction

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [HasCanonicalLocalResidueKStar K F]
variable [∀ w : Place K F, w.DCoordGenerates] [Nontrivial Ω[F⁄K]]
variable {E : Type*} [Field E] [Algebra K E]
variable [HasCanonicalLocalResidueKStar K E]
variable [∀ v : Place K E, v.DCoordGenerates] [Nontrivial Ω[E⁄K]]
variable [Algebra E F] [IsScalarTower K E F] [Algebra.IsIntegral E F]

end FiberKaehlerResidueObstruction

section CompletedLocalResidue

variable (K F : Type*) [Field K] [Field F] [Algebra K F]
variable (E : Type*) [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]

variable {K F E}

variable (K F E)
variable [HasCanonicalLocalResidueKStar K E] [HasCanonicalLocalResidueKStar K F]
variable [Algebra.IsIntegral E F]

end CompletedLocalResidue

section CorrectedResidueIdentity

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [HasCanonicalLocalResidueKStar K F]
variable [∀ w : Place K F, w.DCoordGenerates] [Nontrivial Ω[F⁄K]]
variable {E : Type*} [Field E] [Algebra K E]
variable [HasCanonicalLocalResidueKStar K E]
variable [∀ v : Place K E, v.DCoordGenerates] [Nontrivial Ω[E⁄K]]
variable [Algebra E F] [IsScalarTower K E F] [Algebra.IsIntegral E F]

end CorrectedResidueIdentity

end AlgebraicCurve

namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite ResidueTraceCompletion.ResidueCommutesWithCompletionTrace"
p2m_open "ModularCurve"

p2m_open "AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.AlgebraicCurve Polynomial FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.Polynomial IntermediateField FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.IntermediateField"

attribute [local instance 2000] RatFunc.instAlgebraOfPolynomial

section ProductionNondegeneracy

end ProductionNondegeneracy

section ProductionNoGo

end ProductionNoGo

section CorrectedResidueTheorem

variable (N : ℕ) [NeZero N]

end CorrectedResidueTheorem

end ModularCurve

section AxiomAudit

end AxiomAudit

end

end

end

section
section

set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 3200000
set_option linter.unusedSectionVars false

p2m_open "AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.ModularCurve.FiberLocalizedPolarApprox AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.AlgebraicCurve.Place IsDedekindDomain FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.IsDedekindDomain"

noncomputable section

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Divisor HasPrincipalDivisors Pic0 IsCurveOver diagonalHom_apply HasCanonicalLocalResidueKStar kaehlerResidueTerm algebraMap_mem_adicCompletionIntegers_iff exists_sub_mem_adicCompletionIntegers kaehlerPullback localResidueOnCompletion completionTraceAtPlace tateCommFinite tateResidueTraceCompatible_of_isSeparable tateAgreement tateChainRule"
p2m_open "AlgebraicCurve"

section LocalResidueCompletion

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

variable [HasCanonicalLocalResidueKStar K E]

theorem localResidueOnCompletion_spec (v : Place K E) (xh : v.adicCompletion)
    {x : E} (hx : algebraMap E v.adicCompletion x - xh ∈ v.adicCompletionIntegers) :
    localResidueOnCompletion v xh = v.localResidue x := by
  unfold localResidueOnCompletion
  set x₀ := (exists_sub_mem_adicCompletionIntegers v xh).choose
  have hx₀ := (exists_sub_mem_adicCompletionIntegers v xh).choose_spec
  have heq : algebraMap E v.adicCompletion (x₀ - x)
      = (algebraMap E v.adicCompletion x₀ - xh) - (algebraMap E v.adicCompletion x - xh) := by
    rw [map_sub]; ring
  have hdiff : algebraMap E v.adicCompletion (x₀ - x) ∈ v.adicCompletionIntegers :=
    heq ▸ sub_mem hx₀ hx
  have hov : x₀ - x ∈ v.toValuationSubring :=
    (algebraMap_mem_adicCompletionIntegers_iff v _).mp hdiff
  have hzero : v.localResidue (x₀ - x) = 0 :=
    v.localResidue_eq_zero_of_ord_nonneg (Or.inr (v.ord_nonneg_of_mem hov))
  rw [map_sub, sub_eq_zero] at hzero
  exact hzero

theorem localResidueOnCompletion_algebraMap (v : Place K E) (x : E) :
    localResidueOnCompletion v (algebraMap E v.adicCompletion x)
      = v.localResidue x :=
  localResidueOnCompletion_spec v _
    (by rw [sub_self]; exact zero_mem _)

end LocalResidueCompletion

section CompletionTraceAt

variable {K : Type*} [Field K] {F : Type*} [Field F] [Algebra K F]
variable {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F] [HasPrincipalDivisors K E] [HasPrincipalDivisors K F]

end CompletionTraceAt

section LocalPowerBasis

variable (K F : Type*) [Field K] [Field F] [Algebra K F]
variable (E : Type*) [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [HasCanonicalLocalResidueKStar K E] [HasCanonicalLocalResidueKStar K F]
variable [Algebra.IsIntegral E F]

end LocalPowerBasis

section CompletionTraceSum

variable (K F : Type*) [Field K] [Field F] [Algebra K F]
variable (E : Type*) [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F]

end CompletionTraceSum

section EffectiveBaseDescent

variable (K F : Type*) [Field K] [Field F] [Algebra K F]
variable (E : Type*) [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F]

end EffectiveBaseDescent

section MainReduction

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [HasCanonicalLocalResidueKStar K E] [HasCanonicalLocalResidueKStar K F]
variable [Algebra.IsIntegral E F] [FiniteDimensional E F]

end MainReduction

end AlgebraicCurve

end
end

end

section
section

set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 3200000
set_option linter.unusedSectionVars false

p2m_open "AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.AlgebraicCurve AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.AlgebraicCurve.Place LinearMap FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.LinearMap Submodule FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.Submodule"
p2m_open "ModularCurve.TateResidue FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.ModularCurve.TateResidue"

noncomputable section

namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite ResidueTraceCompletion.ResidueCommutesWithCompletionTrace"
namespace TateResidue
p2m_export "ModularCurve.TateResidue" "TateCommutatorFinite TateResidueAgreement TateResidueChainRule TateResidueTraceCompatible"
p2m_open "ModularCurve.TateResidue ModularCurve"

section TateProj

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (u : Place K L)

end TateProj

section TateResDef

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (u : Place K L)

end TateResDef

section TateAtoms

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

variable [HasCanonicalLocalResidueKStar K L]

variable (F E : Type*) [Field F] [Algebra K F] [Field E] [Algebra K E]
variable [Algebra E F] [IsScalarTower K E F] [Algebra.IsIntegral E F]
variable [HasCanonicalLocalResidueKStar K F] [HasCanonicalLocalResidueKStar K E]

end TateAtoms

end ModularCurve.TateResidue

end

end

end

section
section

set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 3200000
set_option linter.unusedSectionVars false

p2m_open "AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.AlgebraicCurve AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.ModularCurve.FiberLocalizedPolarApprox"
p2m_open "ModularCurve.ResidueTraceCompletion FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.ModularCurve.ResidueTraceCompletion ModularCurve.TateResidue FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.ModularCurve.TateResidue"

noncomputable section

namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite ResidueTraceCompletion.ResidueCommutesWithCompletionTrace"
namespace TateResidue
p2m_export "ModularCurve.TateResidue" "TateCommutatorFinite TateResidueAgreement TateResidueChainRule TateResidueTraceCompatible"
p2m_open "ModularCurve.TateResidue ModularCurve"

section Wire

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F]
variable [HasCanonicalLocalResidueKStar K E] [HasCanonicalLocalResidueKStar K F]

theorem residueTraceCompletionCommute_of_tate
    [Nontrivial Ω[F⁄K]] [∀ w : Place K F, w.DCoordGenerates]
    [∀ u : Place K E, u.FiniteResidue]
    (hfinF : TateCommutatorFinite K F) (hfinE : TateCommutatorFinite K E)
    (hAF : TateResidueAgreement K F hfinF) (hAE : TateResidueAgreement K E hfinE)
    (hC : TateResidueChainRule K F E hfinF)
    (hT : TateResidueTraceCompatible K F E hfinF hfinE) :
    ResidueCommutesWithCompletionTrace K F E := by
  intro _ _ _ _ _ v _ w _ hw g

  unfold kaehlerResidueTerm
  rw [diagonalHom_apply]

  rw [← localResidueOnCompletion_algebraMap w
    (g * w.differentialCoeff (kaehlerPullback K F E v.dCoord))]

  haveI := hfinF w (algebraMap F w.adicCompletion
    (g * w.differentialCoeff (kaehlerPullback K F E v.dCoord)))
    (algebraMap F w.adicCompletion w.uniformizer)
  rw [← hAF w (algebraMap F w.adicCompletion
    (g * w.differentialCoeff (kaehlerPullback K F E v.dCoord)))]

  rw [map_mul]
  haveI := hfinF w (algebraMap F w.adicCompletion g)
    (algebraMap F w.adicCompletion (algebraMap E F v.uniformizer))
  rw [← hC v w hw (algebraMap F w.adicCompletion g)]

  haveI := hfinE v (completionTraceAtPlace v w hw g)
    (algebraMap E v.adicCompletion v.uniformizer)
  rw [hT v w hw g]

  rw [hAE v (completionTraceAtPlace v w hw g)]

end Wire

end ModularCurve.TateResidue

end

end

end

theorem solution
    {K F E : Type*} [Field K] [Field F] [Algebra K F]
    [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
    [Algebra.IsIntegral E F]
    [∀ u : AlgebraicCurve.Place K E, u.FiniteResidue]
    [AlgebraicCurve.IsCurveOver K F] [AlgebraicCurve.IsCurveOver K E] [PerfectField K]
    [Nontrivial Ω[F⁄K]] [∀ w : AlgebraicCurve.Place K F, w.DCoordGenerates]
    [Algebra.IsSeparable E F] :
    ModularCurve.ResidueTraceCompletion.ResidueCommutesWithCompletionTrace K F E :=
  let hF : ModularCurve.TateResidue.TateCommutatorFinite K F := AlgebraicCurve.tateCommFinite
  let hE : ModularCurve.TateResidue.TateCommutatorFinite K E := AlgebraicCurve.tateCommFinite
  ModularCurve.TateResidue.residueTraceCompletionCommute_of_tate hF hE
    (AlgebraicCurve.tateAgreement hF) (AlgebraicCurve.tateAgreement hE)
    (AlgebraicCurve.tateChainRule hF) (AlgebraicCurve.tateResidueTraceCompatible_of_isSeparable hF hE)
end S_AlgebraicCurve_residueTraceCompletionCommute
end FermatProofs
end
section
attribute [-instance] AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
attribute [-simp] AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal

theorem AlgebraicCurve.residueTraceCompletionCommute
    {K F E : Type*} [Field K] [Field F] [Algebra K F]
    [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
    [Algebra.IsIntegral E F]
    [∀ u : AlgebraicCurve.Place K E, u.FiniteResidue]
    [AlgebraicCurve.IsCurveOver K F] [AlgebraicCurve.IsCurveOver K E] [PerfectField K]
    [Nontrivial Ω[F⁄K]] [∀ w : AlgebraicCurve.Place K F, w.DCoordGenerates]
    [Algebra.IsSeparable E F] :
    ModularCurve.ResidueTraceCompletion.ResidueCommutesWithCompletionTrace K F E := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.solution
end
