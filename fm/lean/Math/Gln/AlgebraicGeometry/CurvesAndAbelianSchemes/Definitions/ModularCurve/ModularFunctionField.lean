import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModularCurve.ModularCurveX0

set_option autoImplicit false

noncomputable section

open HahnSeries

namespace ModularCurve

section JExpansion

variable (K : Type*) [CommRing K]

def jExpansionOverField : LaurentSeries K :=
  HahnSeries.single (-1 : ℤ) 1 * HahnSeries.ofPowerSeries ℤ K (jNum.map (Int.castRingHom K))

def jExpansionAtQPowOverField (N : ℕ) [NeZero N] : LaurentSeries K := qExpand K N (jExpansionOverField K)

@[simp]
theorem jExpansionAtQPowOverField_one : jExpansionAtQPowOverField K 1 = jExpansionOverField K := qExpand_one_apply _

theorem jExpansionOverField_rat : jExpansionOverField ℚ = jq := rfl

variable {K} in

theorem map_jExpansionOverField {K' : Type*} [CommRing K'] (f : K →+* K') :
    (jExpansionOverField K).map f = jExpansionOverField K' := by
  have hmul : ∀ x y : LaurentSeries K, (x * y).map f = x.map f * y.map f :=
    fun x y => HahnSeries.map_mul f.toNonUnitalRingHom
  have hsingle : (HahnSeries.single (-1 : ℤ) (1 : K)).map f = HahnSeries.single (-1 : ℤ) 1 := by
    ext g
    rw [HahnSeries.map_coeff, HahnSeries.coeff_single, HahnSeries.coeff_single, apply_ite f,
      map_one, map_zero]
  have hseries : ∀ u : PowerSeries K,
      (HahnSeries.ofPowerSeries ℤ K u).map f = HahnSeries.ofPowerSeries ℤ K' (u.map f) := by
    intro u
    ext k
    rw [HahnSeries.map_coeff]
    rcases le_or_gt 0 k with hk | hk
    · lift k to ℕ using hk
      rw [HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.ofPowerSeries_apply_coeff,
        PowerSeries.coeff_map]
    · rw [ofPowerSeries_coeff_of_neg _ hk, ofPowerSeries_coeff_of_neg _ hk, map_zero]
  rw [jExpansionOverField, jExpansionOverField, hmul, hsingle, hseries,
    show (jNum.map (Int.castRingHom K)).map f = jNum.map (Int.castRingHom K') from by
      rw [show PowerSeries.map f (PowerSeries.map (Int.castRingHom K) jNum)
            = PowerSeries.map (f.comp (Int.castRingHom K)) jNum from
          (congrFun (congrArg DFunLike.coe (PowerSeries.map_comp (Int.castRingHom K) f)) jNum).symm,
        RingHom.ext_int (f.comp (Int.castRingHom K)) (Int.castRingHom K')]]

theorem jExpansionOverField_eq_map_intCast : jExpansionOverField K = (jExpansionOverField ℤ).map (Int.castRingHom K) :=
  (map_jExpansionOverField (Int.castRingHom K)).symm

end JExpansion

section FunctionField

variable (K : Type*) [Field K]

def modularFunctionFieldC (N : ℕ) [NeZero N] :
    IntermediateField K (LaurentSeries K) :=
  IntermediateField.adjoin K {jExpansionOverField K, jExpansionAtQPowOverField K N}

theorem jExpansionOverField_mem (N : ℕ) [NeZero N] : jExpansionOverField K ∈ modularFunctionFieldC K N :=
  IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)

theorem jExpansionAtQPowOverField_mem (N : ℕ) [NeZero N] : jExpansionAtQPowOverField K N ∈ modularFunctionFieldC K N :=
  IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ rfl)

theorem modularFunctionFieldC_rat (N : ℕ) [NeZero N] :
    modularFunctionFieldC ℚ N = modularFunctionField N := rfl

theorem modularFunctionFieldC_one :
    modularFunctionFieldC K 1 = IntermediateField.adjoin K {jExpansionOverField K} := by
  unfold modularFunctionFieldC
  rw [jExpansionAtQPowOverField_one, Set.pair_eq_singleton]

end FunctionField

end ModularCurve

end
