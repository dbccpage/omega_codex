import Gln.GaussianModel.AbcAndZeta.WittVanishing.Gluing.PartitionOfUnity
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open Real NumberField IsDedekindDomain

namespace WittVanishing.OrderWithModulus

variable {F : Type} [Field F] [NumberField F]

theorem modulusSize_criticalValues_two_le :
    ∀ v, ((criticalValues F 2).modulusSize v - v.valueGroupStep)⁺ ≤ v.differentSize ℚ
  | .infinite _ => by simp
  | .finite v => by
    by_cases zero : v.differentExponent ℚ = 0 <;>
      simp [modulusSize, criticalValues, criticalValueExponent, zero, add_one_mul,
        Place.valueGroupStep_nonneg, mul_nonneg]

theorem exists_isNear_abs_sub_le [HasBasesInIntervals F] (R : OrderWithModulus F)
    (w : Place F → F) : ∃ A : F, absLogHeight₁ A ≤ R.minkowskiThreshold ∧
      ∀ v, R.modulusSize v ≠ 0 → v.abs (w v) ≤ 1 →
        R.IsNear 0 A v ∧ v.abs (w v - A) ≤ exp (-v.valueGroupStep) := by
  choose! β hβ using fun (v : HeightOneSpectrum (𝓞 F)) (hw : v.valuation F (w (.finite v)) ≤ 1) ↦
    v.exists_valuation_sub_lt_of_integer hw 1
  obtain ⟨y, hy, congruent⟩ := R.exists_sub_mem β
  have nonneg : 0 ≤ R.minkowskiThreshold := by linarith [R.one_le_minkowskiThreshold]
  obtain ⟨z, close⟩ := R.strong_approximation (r := fun v ↦ v.arch * R.minkowskiThreshold)
    (by fun_prop) (by simp) (placeAverage_arch_mul _).ge (.range .finite) y
  have near (v) : (Place.finite v).abs (z - y) ≤ exp (-R.modulusSize (.finite v)) := by
    simpa using close (.finite v)
  obtain ⟨A, hA, rfl⟩ : ∃ A ∈ R.logHouseBall R.minkowskiThreshold, A = z :=
    exists_mem_houseBall_of_forall_isNear nonneg fun
      | .infinite w => .of_abs_le (by simpa using close (.infinite w))
      | .finite v => ⟨y, hy, near v⟩
  have abs_le (v : Place F) : v.abs A ≤ exp (v.arch * R.minkowskiThreshold) :=
    Size.abs_le_of_mem_houseBall ⟨trivial, hA.2⟩ v
  refine ⟨A, by simpa using absLogHeight₁_le_placeAverage (fun _ ↦ by positivity) abs_le, ?_⟩
  rintro (_ | v) ne hw
  · exact absurd rfl ne
  replace ne : R.exponent v ≠ 0 := Nat.cast_ne_zero.1 (left_ne_zero_of_mul ne)
  have sub_mem : A - y ∈ v.asIdeal := Ideal.pow_le_self ne (abs_le_iff_mem.1 (near v))
  have mem : A - β v ∈ v.asIdeal := by simpa using add_mem sub_mem (congruent v ne)
  have β_near : v.valuation F (β v - w (.finite v)) < 1 :=
    hβ v ((Place.abs_finite_le_one_iff v).1 hw)
  have lt : (Place.finite v).abs (w (.finite v) - A) < (Place.finite v).abs 1 := by
    rw [map_one, Place.abs_finite_lt_one_iff, Valuation.map_sub_swap]
    simpa using Valuation.map_add_lt _ ((v.valuation_lt_one_iff_mem _).2 mem) β_near
  exact ⟨⟨y, hy, near v⟩, by simpa using Place.abs_le_exp_neg_valueGroupStep_mul_of_lt v lt⟩

end WittVanishing.OrderWithModulus
