import Gln.ForMathlib.Height.House
import Gln.ForMathlib.NumberField.Approximation.Strong
import Gln.GaussianModel.AbcAndZeta.WittVanishing.CriticalValue.Defs
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open NumberField IsDedekindDomain Function Real

noncomputable section

namespace WittVanishing

variable (F : Type) [Field F] [NumberField F]

structure OrderWithModulus extends Subring (𝓞 F) where
  exponent : HeightOneSpectrum (𝓞 F) → ℕ
  finite : HasFiniteSupport fun v ↦ (exponent v : ℝ)
  mem_of_forall : ∀ z, (∀ v, ∃ y ∈ toSubring, z - y ∈ v.asIdeal ^ exponent v) → z ∈ toSubring
  exists_sub_mem : ∀ β : HeightOneSpectrum (𝓞 F) → 𝓞 F,
    ∃ y ∈ toSubring, ∀ v, exponent v ≠ 0 → y - β v ∈ v.asIdeal

variable {F}

namespace OrderWithModulus

variable (R : OrderWithModulus F)

def modulusSize : Place F → ℝ := Place.divisorSize (R.exponent ·)

@[simp] theorem modulusSize_infinite (w) : R.modulusSize (.infinite w) = 0 := rfl

theorem modulusSize_nonneg : ∀ v, 0 ≤ R.modulusSize v := Place.divisorSize_nonneg (by simp)

theorem modulusSize_mem : ∀ v, R.modulusSize v ∈ v.valueGroup :=
  Place.divisorSize_mem (R.exponent ·)

@[fun_prop]
theorem hasFiniteSupport_modulusSize : HasFiniteSupport R.modulusSize :=
  Place.hasFiniteSupport_divisorSize R.finite

def minkowskiThreshold : ℝ := logDegreeRootDiscr F + placeAverage R.modulusSize

theorem logDegreeRootDiscr_le_minkowskiThreshold : logDegreeRootDiscr F ≤ R.minkowskiThreshold :=
  le_add_of_nonneg_right (placeAverage_nonneg R.modulusSize_nonneg)

theorem one_le_minkowskiThreshold : 1 ≤ R.minkowskiThreshold :=
  (one_le_logDegreeRootDiscr F).trans R.logDegreeRootDiscr_le_minkowskiThreshold

section Box

variable [HasBasesInIntervals F] {r : Place F → ℝ} (finite : r.HasFiniteSupport)
  (mem : ∀ v, r v ∈ v.valueGroup)
include finite mem

theorem exists_ne_zero_abs_le (volume : R.minkowskiThreshold ≤ placeAverage r) :
    ∃ c ≠ 0, ∀ v : Place F, v.abs c ≤ exp (r v - R.modulusSize v) := by
  refine exists_ne_zero_abs_le_exp
    (by fun_prop) (fun v ↦ sub_mem (mem v) (R.modulusSize_mem v)) ?_
  rwa [placeAverage_sub, le_sub_iff_add_le]

theorem strong_approximation (volume : R.minkowskiThreshold ≤ placeAverage r) (S : Set (Place F))
    (q : F) : ∃ c, ∀ v : Place F,
      v.abs (c - S.indicator (fun _ ↦ q) v) ≤ exp (r v - R.modulusSize v) := by
  refine exists_abs_sub_le_exp (by fun_prop) (fun v ↦ sub_mem (mem v) (R.modulusSize_mem v)) ?_
    ((Set.toFinite {q, 0}).subset (by grind [Set.indicator]))
  rwa [placeAverage_sub, le_sub_iff_add_le]

end Box

def IsNear (τ : ℝ) (z : F) : Place F → Prop
  | .infinite w => w z ≤ exp τ
  | .finite v =>
    ∃ y ∈ R.toSubring, (Place.finite v).abs (z - y) ≤ exp (-R.modulusSize (.finite v))

variable {R} {τ : ℝ} {z : F}

theorem IsNear.of_abs_le :
    ∀ {v : Place F}, v.abs z ≤ exp (v.arch * τ - R.modulusSize v) → R.IsNear τ z v
  | .infinite _, le => by simpa using! le
  | .finite _, le => ⟨0, zero_mem _, by simpa using le⟩

theorem IsNear.of_mem {y : 𝓞 F} (hy : y ∈ R.toSubring) :
    ∀ {v : Place F}, v.abs y ≤ exp (v.arch * τ) → R.IsNear τ y v
  | .infinite _, le => by simpa using! le
  | .finite _, _ => ⟨y, hy, by simp [exp_nonneg]⟩

theorem abs_le_iff_mem {v : HeightOneSpectrum (𝓞 F)} {y : 𝓞 F} :
    (Place.finite v).abs y ≤ exp (-R.modulusSize (.finite v)) ↔ y ∈ v.asIdeal ^ R.exponent v := by
  rw [← v.intValuation_le_pow_iff_mem, ← v.valuation_of_algebraMap (K := F),
    ← Place.abs_finite_le_exp_mul_valueGroupStep_iff, Int.cast_neg, neg_mul]
  rfl

theorem exists_mem_houseBall_of_forall_isNear (hτ : 0 ≤ τ) (near : ∀ v, R.IsNear τ z v) :
    ∃ y ∈ R.logHouseBall τ, (y : F) = z := by
  have integral : IsIntegral ℤ z := Place.isIntegral_iff_abs_finite_le_one.2 fun v ↦ by
    obtain ⟨y, -, close⟩ := near (.finite v)
    grw [← sub_add_cancel z y, Place.isNonarchimedean_abs_finite v _ _, close,
      Place.abs_finite_le_one_of_isIntegral v y.isIntegral_coe, ← R.modulusSize_nonneg]
    simp
  obtain ⟨c, rfl⟩ : ∃ c : 𝓞 F, c = z := ⟨⟨z, integral⟩, rfl⟩
  have mem : c ∈ R.toSubring := R.mem_of_forall c fun v ↦
    (near (.finite v)).imp fun y ↦ .imp_right fun close ↦ abs_le_iff_mem.1 close
  exact ⟨c, ⟨mem, (logHouse_le_iff hτ).2 (near <| .infinite ·)⟩, rfl⟩

variable (R) in
theorem exists_ne_zero_mul_mem [HasBasesInIntervals F] :
    ∃ m ≠ 0, logHouse m ≤ R.minkowskiThreshold ∧ ∀ x, m * x ∈ R.toSubring := by
  set φ := R.minkowskiThreshold
  obtain ⟨c, ne, small⟩ : ∃ c ≠ 0, ∀ v : Place F, v.abs c ≤ exp (v.arch * φ - R.modulusSize v) :=
    R.exists_ne_zero_abs_le (by fun_prop) (by simp) (placeAverage_arch_mul φ).ge
  obtain ⟨m, ⟨-, size_le⟩, rfl⟩ : ∃ m ∈ R.logHouseBall φ, m = c :=
    exists_mem_houseBall_of_forall_isNear (zero_le_one.trans R.one_le_minkowskiThreshold)
      fun v ↦ .of_abs_le (small v)
  have mem (v : HeightOneSpectrum (𝓞 F)) : m ∈ v.asIdeal ^ R.exponent v :=
    abs_le_iff_mem.1 (by simpa using small (.finite v))
  refine ⟨m, by simpa using ne, size_le, fun x ↦ R.mem_of_forall _ fun v ↦ ⟨0, zero_mem _, ?_⟩⟩
  exact sub_mem (Ideal.mul_mem_right x _ (mem v)) (zero_mem _)

variable (F)

def top : OrderWithModulus F :=
  ⟨⊤, 0, by simpa using hasFiniteSupport_zero, fun _ _ => trivial, fun _ ↦ ⟨0, trivial, by simp⟩⟩

theorem modulusSize_top : (top F).modulusSize = fun _ ↦ 0 := by
  ext (_ | _) <;> simp [modulusSize, top]

variable {F} in
theorem isNear_top {v : Place F} (le : v.abs z ≤ exp (v.arch * τ)) : (top F).IsNear τ z v :=
  .of_abs_le (by simpa [modulusSize_top])

theorem minkowskiThreshold_top : (top F).minkowskiThreshold = logDegreeRootDiscr F := by
  simp [minkowskiThreshold, modulusSize_top]

open MvPolynomial in
variable {F} in
theorem exists_isCriticalValue_sub_mem (n : ℕ) (β : HeightOneSpectrum (𝓞 F) → 𝓞 F) :
    ∃ y, IsCriticalValue n y ∧
      ∀ v, criticalValueExponent n (v.differentExponent ℚ) ≠ 0 → y - β v ∈ v.asIdeal := by
  let e (v : HeightOneSpectrum (𝓞 F)) := criticalValueExponent n (v.differentExponent ℚ)
  let q (v : HeightOneSpectrum (𝓞 F)) := Ideal.absNorm v.asIdeal ^ e v
  obtain ⟨y, near⟩ : ∃ y, ∀ v, y - β v ^ q v ∈ v.asIdeal ^ e v := by
    simpa only [← HeightOneSpectrum.intValuation_le_pow_iff_mem,
      ← HeightOneSpectrum.valuation_of_algebraMap (K := F)] using!
        HeightOneSpectrum.exists_integer_valuation_sub_le F (n := (-e ·))
          ((HeightOneSpectrum.hasFiniteSupport_differentExponent ℚ F).subset
            fun v ↦ by simp +contextual [e, criticalValueExponent])
          fun v ↦ β v ^ q v
  refine ⟨y, isCriticalValue_of_locally_intCoeffsToOrder fun v ↦ ?_, fun v ne ↦ ?_⟩
  ·
    let I := v.asIdeal.comap (MvPolynomial.eval id)
    have le : v.asIdeal ≤ I.comap C := fun a ↦ by simp [I]
    have congruent : C (β v) ≡ X (β v) [SMOD I] := SModEq.sub_mem.2 (by simp [I])
    have powers : C (β v) ^ q v ≡ X (β v) ^ q v [SMOD I ^ (e v + 1)] :=
      congruent.pow_pow_add_one (by simpa using le (Ideal.absNorm_mem _)) _
    have constant : C (y - β v ^ q v) ∈ I ^ e v :=
      Ideal.le_comap_pow C _ (Ideal.pow_right_mono le _ (near v))
    have close : C y - X (β v) ^ q v ∈ I ^ e v := by
      simpa using add_mem constant (Ideal.pow_le_pow_right (by omega) (SModEq.sub_mem.1 powers))
    exact ⟨_, pow_mem X_mem_intCoeffsToOrder _, close⟩
  · simpa [q] using add_mem (Ideal.pow_le_self ne (near v)) (v.pow_absNorm_pow_sub_mem (β v) (e v))

def criticalValues (n : ℕ) : OrderWithModulus F where
  toSubring := (intCoeffsToOrder F n).comap MvPolynomial.C
  exponent v := criticalValueExponent n (v.differentExponent ℚ)
  finite := (HeightOneSpectrum.hasFiniteSupport_differentExponent ℚ F).subset
    fun v ↦ by simp +contextual [criticalValueExponent]
  mem_of_forall _ := isCriticalValue_of_forall_sub_mem
  exists_sub_mem := exists_isCriticalValue_sub_mem n

theorem minkowskiThreshold_criticalValues_le (n : ℕ) :
    (criticalValues F n).minkowskiThreshold ≤ logDegreeRootDiscr F + n ^ 2 * logRootDiscr F := by
  rw [minkowskiThreshold, modulusSize, placeAverage_divisorSize, logRootDiscr_eq_primeAverage,
    ← primeAverage_const_mul, add_le_add_iff_left]
  exact primeAverage_mono (fun _ ↦ mod_cast criticalValueExponent_le _) (criticalValues F n).finite

end OrderWithModulus

end WittVanishing
