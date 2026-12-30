import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModularCurve.ModularCurveX0

noncomputable section

open PowerSeries HahnSeries IntermediateField

namespace ModularCurve

section LaurentMap

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

def laurentMap (f : R →+* S) : LaurentSeries R →+* LaurentSeries S where
  toFun x := x.map f
  map_one' := HahnSeries.map_one (R := R) (S := S) f.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul (R := R) (S := S) f.toNonUnitalRingHom
  map_zero' := by
    ext k
    show f ((0 : LaurentSeries R).coeff k) = (0 : LaurentSeries S).coeff k
    rw [HahnSeries.coeff_zero, HahnSeries.coeff_zero, map_zero]
  map_add' x y := by
    ext k
    show f ((x + y).coeff k) = (x.map f + y.map f).coeff k
    rw [HahnSeries.coeff_add, HahnSeries.coeff_add, map_add]
    rfl

@[simp]
theorem laurentMap_coeff (f : R →+* S) (x : LaurentSeries R) (k : ℤ) :
    (laurentMap f x).coeff k = f (x.coeff k) := rfl

@[simp]
theorem laurentMap_single (f : R →+* S) (k : ℤ) (r : R) :
    laurentMap f (HahnSeries.single k r) = HahnSeries.single k (f r) := by
  ext g
  rw [laurentMap_coeff, HahnSeries.coeff_single, HahnSeries.coeff_single, apply_ite f,
    map_zero]

theorem laurentMap_ofPowerSeries (f : R →+* S) (p : PowerSeries R) :
    laurentMap f (HahnSeries.ofPowerSeries ℤ R p) =
      HahnSeries.ofPowerSeries ℤ S (p.map f) := by
  ext k
  rw [laurentMap_coeff]
  rcases le_or_gt 0 k with hk | hk
  · lift k to ℕ using hk
    rw [HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_map]
  · rw [ofPowerSeries_coeff_of_neg _ hk, ofPowerSeries_coeff_of_neg _ hk, map_zero]

theorem laurentMap_qExpand (f : R →+* S) (N : ℕ) [NeZero N] (x : LaurentSeries R) :
    laurentMap f (qExpand R N x) = qExpand S N (laurentMap f x) := by
  ext k
  rw [laurentMap_coeff]
  by_cases hk : (N : ℤ) ∣ k
  · obtain ⟨m, rfl⟩ := hk
    rw [qExpand_coeff_mul, qExpand_coeff_mul, laurentMap_coeff]
  · rw [qExpand_coeff_of_not_dvd N x hk, qExpand_coeff_of_not_dvd N _ hk, map_zero]

theorem laurentMap_injective {f : R →+* S} (hf : Function.Injective f) :
    Function.Injective (laurentMap f) := by
  intro x y hxy
  ext k
  exact hf (by simpa using congrArg (fun z => z.coeff k) hxy)

theorem laurentMap_laurentMap (f : R →+* S) (g : S →+* T) (x : LaurentSeries R) :
    laurentMap g (laurentMap f x) = laurentMap (g.comp f) x := by
  ext k
  simp

end LaurentMap

section IntegralJ

def jExpansionInt : LaurentSeries ℤ :=
  HahnSeries.single (-1 : ℤ) 1 * HahnSeries.ofPowerSeries ℤ ℤ jNum

theorem laurentMap_jExpansionInt : laurentMap (Int.castRingHom ℚ) jExpansionInt = jq := by
  rw [jExpansionInt, map_mul, laurentMap_single, laurentMap_ofPowerSeries, jq, jNumeratorSeriesRat, map_one]

def jExpansionAtQPowInt (N : ℕ) [NeZero N] : LaurentSeries ℤ := qExpand ℤ N jExpansionInt

theorem laurentMap_jExpansionAtQPowInt (N : ℕ) [NeZero N] :
    laurentMap (Int.castRingHom ℚ) (jExpansionAtQPowInt N) = jExpansionLevel N := by
  rw [jExpansionAtQPowInt, laurentMap_qExpand, laurentMap_jExpansionInt, jExpansionLevel]

theorem coeff_jExpansionInt_cast (k : ℤ) : ((jExpansionInt.coeff k : ℤ) : ℚ) = jq.coeff k := by
  rw [← laurentMap_jExpansionInt, laurentMap_coeff]
  rfl

theorem coeff_jExpansionInt_neg_one : jExpansionInt.coeff (-1 : ℤ) = 1 :=
  Int.cast_injective (α := ℚ) (by rw [coeff_jExpansionInt_cast, coeff_jQExpansion_neg_one, Int.cast_one])

theorem coeff_jExpansionInt_of_lt {k : ℤ} (hk : k < -1) : jExpansionInt.coeff k = 0 :=
  Int.cast_injective (α := ℚ) (by rw [coeff_jExpansionInt_cast, coeff_jQExpansion_of_lt hk, Int.cast_zero])

theorem coeff_jExpansionInt_pow_self (b : ℕ) : (jExpansionInt ^ b).coeff (-(b : ℤ)) = 1 := by
  refine Int.cast_injective (α := ℚ) ?_
  have h : ((jExpansionInt ^ b).coeff (-(b : ℤ)) : ℚ) = (jq ^ b).coeff (-(b : ℤ)) := by
    rw [← laurentMap_jExpansionInt, ← map_pow, laurentMap_coeff]; rfl
  rw [h, coeff_jQExpansion_pow_self, Int.cast_one]

theorem coeff_jExpansionInt_pow_of_lt {b : ℕ} {m : ℤ} (hm : m < -(b : ℤ)) :
    (jExpansionInt ^ b).coeff m = 0 := by
  refine Int.cast_injective (α := ℚ) ?_
  have h : ((jExpansionInt ^ b).coeff m : ℚ) = (jq ^ b).coeff m := by
    rw [← laurentMap_jExpansionInt, ← map_pow, laurentMap_coeff]; rfl
  rw [h, coeff_jQExpansion_pow_of_lt hm, Int.cast_zero]

end IntegralJ

section BivariateReductionMod

def reduceBivariateMod (ℓ : ℕ) :
    Polynomial (Polynomial ℤ) →+* Polynomial (Polynomial (ZMod ℓ)) :=
  Polynomial.mapRingHom (Polynomial.mapRingHom (Int.castRingHom (ZMod ℓ)))

@[simp] theorem reduceBivariateMod_X (ℓ : ℕ) :
    reduceBivariateMod ℓ Polynomial.X = Polynomial.X := by
  simp [reduceBivariateMod, Polynomial.coe_mapRingHom]

@[simp] theorem reduceBivariateMod_C_X (ℓ : ℕ) :
    reduceBivariateMod ℓ (Polynomial.C Polynomial.X) = Polynomial.C Polynomial.X := by
  simp [reduceBivariateMod, Polynomial.coe_mapRingHom]

end BivariateReductionMod

def KroneckerCongruence (ℓ : ℕ) [NeZero ℓ] (data : ModularPolynomialData ℓ) : Prop :=
  reduceBivariateMod ℓ data.Φ =
    (Polynomial.C Polynomial.X ^ ℓ - Polynomial.X) *
      (Polynomial.C Polynomial.X - Polynomial.X ^ ℓ)

section IntegralEquation

def evalAtJInt : Polynomial ℤ →+* LaurentSeries ℤ :=
  Polynomial.eval₂RingHom (Int.castRingHom (LaurentSeries ℤ)) jExpansionInt

@[simp]
theorem evalAtJInt_X : evalAtJInt Polynomial.X = jExpansionInt :=
  Polynomial.eval₂_X _ _

theorem laurentMap_comp_evalAtJInt :
    (laurentMap (Int.castRingHom ℚ)).comp evalAtJInt = evalAtJ := by
  refine Polynomial.ringHom_ext' (Subsingleton.elim _ _) ?_
  rw [RingHom.comp_apply, evalAtJInt_X, laurentMap_jExpansionInt, evalAtJ_X]

end IntegralEquation

section ModEquation

variable (ℓ : ℕ)

def jExpansionZMod : LaurentSeries (ZMod ℓ) := laurentMap (Int.castRingHom (ZMod ℓ)) jExpansionInt

def jExpansionAtQPowZMod (N : ℕ) [NeZero N] : LaurentSeries (ZMod ℓ) := qExpand (ZMod ℓ) N (jExpansionZMod ℓ)

@[simp]
theorem jExpansionAtQPowZMod_one : jExpansionAtQPowZMod ℓ 1 = jExpansionZMod ℓ := qExpand_one_apply _

theorem laurentMap_jExpansionAtQPowInt_mod (N : ℕ) [NeZero N] :
    laurentMap (Int.castRingHom (ZMod ℓ)) (jExpansionAtQPowInt N) = jExpansionAtQPowZMod ℓ N := by
  rw [jExpansionAtQPowInt, laurentMap_qExpand, jExpansionAtQPowZMod, jExpansionZMod]

theorem coeff_jExpansionZMod (k : ℤ) : (jExpansionZMod ℓ).coeff k = (jExpansionInt.coeff k : ZMod ℓ) := rfl

theorem coeff_jExpansionZMod_neg_one : (jExpansionZMod ℓ).coeff (-1 : ℤ) = 1 := by
  rw [coeff_jExpansionZMod, coeff_jExpansionInt_neg_one, Int.cast_one]

theorem coeff_jExpansionZMod_of_lt {k : ℤ} (hk : k < -1) : (jExpansionZMod ℓ).coeff k = 0 := by
  rw [coeff_jExpansionZMod, coeff_jExpansionInt_of_lt hk, Int.cast_zero]

theorem coeff_jExpansionZMod_pow_self (b : ℕ) : ((jExpansionZMod ℓ) ^ b).coeff (-(b : ℤ)) = 1 := by
  have h : ((jExpansionZMod ℓ) ^ b).coeff (-(b : ℤ)) = ((jExpansionInt ^ b).coeff (-(b : ℤ)) : ZMod ℓ) := by
    rw [jExpansionZMod, ← map_pow, laurentMap_coeff]; rfl
  rw [h, coeff_jExpansionInt_pow_self, Int.cast_one]

theorem coeff_jExpansionZMod_pow_of_lt {b : ℕ} {m : ℤ} (hm : m < -(b : ℤ)) :
    ((jExpansionZMod ℓ) ^ b).coeff m = 0 := by
  have h : ((jExpansionZMod ℓ) ^ b).coeff m = ((jExpansionInt ^ b).coeff m : ZMod ℓ) := by
    rw [jExpansionZMod, ← map_pow, laurentMap_coeff]; rfl
  rw [h, coeff_jExpansionInt_pow_of_lt hm, Int.cast_zero]

def evalAtJMod : Polynomial (ZMod ℓ) →+* LaurentSeries (ZMod ℓ) :=
  Polynomial.eval₂RingHom (algebraMap (ZMod ℓ) (LaurentSeries (ZMod ℓ))) (jExpansionZMod ℓ)

@[simp]
theorem evalAtJMod_X : evalAtJMod ℓ Polynomial.X = jExpansionZMod ℓ :=
  Polynomial.eval₂_X _ _

theorem evalAtJMod_comp_map :
    (evalAtJMod ℓ).comp (Polynomial.mapRingHom (Int.castRingHom (ZMod ℓ))) =
      (laurentMap (Int.castRingHom (ZMod ℓ))).comp evalAtJInt := by
  refine Polynomial.ringHom_ext' (Subsingleton.elim _ _) ?_
  rw [RingHom.comp_apply, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X,
    evalAtJMod_X, evalAtJInt_X, jExpansionZMod]

end ModEquation

section ModFunctionField

variable (ℓ : ℕ) [Fact ℓ.Prime]

def modularFunctionFieldMod (N : ℕ) [NeZero N] :
    IntermediateField (ZMod ℓ) (LaurentSeries (ZMod ℓ)) :=
  IntermediateField.adjoin (ZMod ℓ) {jExpansionZMod ℓ, jExpansionAtQPowZMod ℓ N}

theorem jExpansionZMod_mem (N : ℕ) [NeZero N] : jExpansionZMod ℓ ∈ modularFunctionFieldMod ℓ N :=
  IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)

theorem jExpansionAtQPowZMod_mem (N : ℕ) [NeZero N] : jExpansionAtQPowZMod ℓ N ∈ modularFunctionFieldMod ℓ N :=
  IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ rfl)

end ModFunctionField

end ModularCurve
