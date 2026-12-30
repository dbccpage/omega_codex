import Gln.ForMathlib.Valuation.Extension.Basic
import Gln.ForMathlib.LinearAlgebra.Subspace.EchelonBasis
import Gln.ForMathlib.Curve.Extension.Integral
import Gln.ForMathlib.Curve.Reduction.Basic
import Gln.ForMathlib.Valuation.LocalAt
import Gln.ForMathlib.Valuation.Inertia.Basic
later_mathlib

open FunctionField IsLocalRing Module Polynomial

noncomputable section

namespace ValuationSubring

variable {F L : Type*} [Field F] [Field L] [Algebra F L] (O : ValuationSubring F)

variable {O} {U : ValuationSubring L} {x y : L}

theorem valuation_algebraMap_le_iff (hU : U.LiesOver O) {a b : F} :
    U.valuation (algebraMap F L a) ≤ U.valuation (algebraMap F L b) ↔
      O.valuation a ≤ O.valuation b := by
  obtain rfl : U.comap (algebraMap F L) = O := hU
  exact (U.isEquiv_valuation_comap (algebraMap F L) a b).symm

theorem valuation_algebraMap_lt_one_iff (hU : U.LiesOver O) {a : F} :
    U.valuation (algebraMap F L a) < 1 ↔ O.valuation a < 1 := by
  obtain rfl : U.comap (algebraMap F L) = O := hU
  exact (U.valuation_comap_lt_one_iff _).symm

theorem valuation_mul_lt_one (hx : x ∈ U) (hy : U.valuation y < 1) : U.valuation (x * y) < 1 := by
  rw [map_mul]
  exact Right.mul_lt_one_of_le_of_lt ((U.valuation_le_one_iff x).2 hx) hy

theorem LiesOver.algebraMap_mem (hU : U.LiesOver O) (a : O) : algebraMap O L a ∈ U :=
  mem_comap.1 (Eq.ge hU a.2)

theorem exists_valuation_pow_eq (U : ValuationSubring L) (hx : IsAlgebraic F x) :
    ∃ n > 0, ∃ a : F, U.valuation x ^ n = U.valuation (algebraMap F L a) :=
  let ⟨n, a, pos, _, eq⟩ := U.valuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic hx
  ⟨n, pos, a, eq⟩

theorem liesOver_of_valuation_lt_one (subset : ∀ a : O, algebraMap O L a ∈ U)
    (lt_one : ∀ a ∈ maximalIdeal O, U.valuation (algebraMap O L a) < 1) : U.LiesOver O :=
  SetLike.ext <| map_mem_iff_of_dominates (φ := algebraMap F L) (ψ := .id F)
    (fun a ha ↦ subset ⟨a, ha⟩) fun a small ↦
      lt_one ⟨a, O.mem_of_valuation_le_one a small.le⟩ ((O.valuation_lt_one_iff _).2 small)

theorem exists_liesOver_le {V : ValuationSubring L} (hV : ∀ a ∈ O, algebraMap F L a ∈ V) :
    ∃ U ≤ V, U.LiesOver O := by
  obtain ⟨A, subset, lt_one⟩ := exists_composite_valuation_lt_one (algebraMap O L) fun a ↦ hV a a.2
  exact ⟨V.composite A, V.composite_le A, liesOver_of_valuation_lt_one subset lt_one⟩

section IntegralClosure

variable (hU : U.LiesOver O)
include hU

theorem integralClosure_subset : (integralClosure O L : Set L) ⊆ U :=
  fun _ hx ↦ isIntegral_iff_forall_mem_valuationSubring.1 hx U
    hU.algebraMap_mem

def toResidueField : integralClosure O L →+* ResidueField U :=
  (residue U).comp ((algebraMap _ L).codRestrict U fun b ↦ integralClosure_subset hU b.2)

theorem mem_ker_toResidueField {b : integralClosure O L} :
    b ∈ RingHom.ker (toResidueField hU) ↔ U.valuation b < 1 :=
  (residue_eq_zero_iff _).trans (U.valuation_lt_one_iff _)

theorem isMaximal_ker_toResidueField : (RingHom.ker (toResidueField hU)).IsMaximal := by
  have := RingHom.ker_isPrime (toResidueField hU)
  have below : (RingHom.ker (toResidueField hU)).under O = maximalIdeal O := by
    ext a
    rw [O.valuation_lt_one_iff, ← valuation_algebraMap_lt_one_iff hU]
    exact mem_ker_toResidueField hU
  exact Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := O) _ (below ▸ inferInstance)

variable [Algebra.IsAlgebraic F L]

theorem mem_iff_exists_notMem_ker :
    x ∈ U ↔ ∃ b ∉ RingHom.ker (toResidueField hU), IsIntegral O (x * b) := by
  simp only [mem_ker_toResidueField, not_lt]
  constructor
  · intro hx
    obtain rfl : U.comap (algebraMap F L) = O := hU
    obtain ⟨b, unit, hb, hxb⟩ := U.exists_isIntegral_mul_of_isAlgebraic (K := F) hx
    exact ⟨⟨b, hb⟩, unit.ge, hxb⟩
  · rintro ⟨b, large, hxb⟩
    apply U.mem_of_valuation_le_one
    calc U.valuation x ≤ U.valuation (x * b) := by grw [map_mul, ← large, mul_one]
      _ ≤ 1 := U.valuation_le_one ⟨_, integralClosure_subset hU hxb⟩

theorem eq_of_ker_toResidueField_le {V : ValuationSubring L} (hV : V.LiesOver O)
    (le : RingHom.ker (toResidueField hU) ≤ RingHom.ker (toResidueField hV)) : U = V := by
  ext x
  rw [mem_iff_exists_notMem_ker hU, mem_iff_exists_notMem_ker hV,
    (isMaximal_ker_toResidueField hU).eq_of_le (RingHom.ker_ne_top _) le]

theorem toResidueField_surjective : Function.Surjective (toResidueField hU) := by
  refine residue_surjective.forall.2 fun y ↦ ?_
  obtain ⟨s, notMem, hys⟩ := (mem_iff_exists_notMem_ker hU).1 y.2
  obtain ⟨t, m, hm : toResidueField hU m = 0, sum_eq⟩ :=
    (isMaximal_ker_toResidueField hU).exists_inv notMem
  have inverse : toResidueField hU t * toResidueField hU s = 1 := by
    rw [← RingHom.map_one (toResidueField hU), ← sum_eq, RingHom.map_add,
      RingHom.map_mul, hm, add_zero]
  have mul_eq : toResidueField hU ⟨y * s, hys⟩ = residue U y * toResidueField hU s :=
    (residue U).map_mul y ⟨s, integralClosure_subset hU s.2⟩
  exact ⟨t * ⟨y * s, hys⟩, by rw [map_mul, mul_eq, mul_left_comm, inverse, mul_one]⟩

end IntegralClosure

theorem isIntegral_of_forall_liesOver (hx : ∀ U : ValuationSubring L, U.LiesOver O → x ∈ U) :
    IsIntegral O x := by
  refine isIntegral_iff_forall_mem_valuationSubring.2 fun V hV ↦ ?_
  obtain ⟨U, le, hU⟩ := exists_liesOver_le (O := O) fun a ha ↦ hV ⟨a, ha⟩
  exact le (hx U hU)

variable (O) in
theorem forall_coeff_minpoly_mem_iff (hx : IsIntegral F x) :
    (∀ i, (minpoly F x).coeff i ∈ O) ↔ ∀ U : ValuationSubring L, U.LiesOver O → x ∈ U := by
  constructor
  · rintro integral U rfl
    exact U.mem_of_root_of_valuation_leadingCoeff_eq_one integral
      (by simp [minpoly.monic hx]) (minpoly.aeval F x)
  · intro regular
    simp [minpoly.isIntegrallyClosed_eq_field_fractions' F
      (O.isIntegral_of_forall_liesOver regular)]

theorem exists_forall_toResidueField_eq [Algebra.IsAlgebraic F L] {σ : Type*} [Finite σ]
    {U : σ → ValuationSubring L} (injective : U.Injective) (hU : ∀ s, (U s).LiesOver O)
    (r : ∀ s, ResidueField (U s)) : ∃ b, ∀ s, toResidueField (hU s) b = r s := by
  have maximal (s : σ) := isMaximal_ker_toResidueField (hU s)
  have coprime : Pairwise fun s t ↦
      IsCoprime (RingHom.ker (toResidueField (hU s))) (RingHom.ker (toResidueField (hU t))) :=
    fun s t ne ↦ Ideal.isCoprime_of_isMaximal fun eq ↦
      injective.ne ne (eq_of_ker_toResidueField_le _ _ eq.le)
  choose b hb using fun s ↦ toResidueField_surjective (hU s) (r s)
  obtain ⟨x, hx⟩ := Ideal.exists_forall_sub_mem_ideal coprime b
  exact ⟨x, fun s ↦ ((RingHom.sub_mem_ker_iff _).1 (hx s)).trans (hb s)⟩

end ValuationSubring
