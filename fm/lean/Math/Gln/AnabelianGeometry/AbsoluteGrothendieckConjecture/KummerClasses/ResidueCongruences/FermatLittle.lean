import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.IntermediateStatements
namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.ResidueCongruences
open NumberField IsDedekindDomain
noncomputable section
variable {K : Type} [Field K] [NumberField K] (R : HeightOneSpectrum (𝓞 K))

lemma valuation_units_ne_zero (y : Kˣ) : R.valuation K (y : K) ≠ 0 := by simp

lemma valuation_units_eq_exp_neg_ord (y : Kˣ) : R.valuation K (y : K) = WithZero.exp (- ord R y) := by
  unfold ord; rw [neg_neg, WithZero.exp_log (valuation_units_ne_zero R y)]

lemma valuation_units_eq_one_iff_ord_eq_zero (y : Kˣ) : R.valuation K (y : K) = 1 ↔ ord R y = 0 := by
  rw [valuation_units_eq_exp_neg_ord]
  constructor
  · intro h
    have := congrArg WithZero.log h
    rw [WithZero.log_exp, WithZero.log_one] at this; omega
  · intro h; rw [h, neg_zero, WithZero.exp_zero]

lemma ord_units_mul (y z : Kˣ) : ord R (y * z) = ord R y + ord R z := by
  unfold ord; rw [Units.val_mul, map_mul, WithZero.log_mul (valuation_units_ne_zero R y) (valuation_units_ne_zero R z)]; ring

lemma ord_units_pow (y : Kˣ) (n : ℕ) : ord R (y ^ n) = n * ord R y := by
  unfold ord; rw [Units.val_pow_eq_pow_val, map_pow, WithZero.log_pow, nsmul_eq_mul]; ring

lemma ord_units_one : ord R (1 : Kˣ) = 0 := by simp [ord]

lemma ord_units_prod {ι : Type} (S : Finset ι) (f : ι → Kˣ) :
    ord R (∏ s ∈ S, f s) = ∑ s ∈ S, ord R (f s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [ord_units_one]
  | insert a S ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ord_units_mul, ih]

lemma int_eq_zero_of_forall_pnat_dvd (a : ℤ) (h : ∀ M : ℕ+, ((M : ℕ) : ℤ) ∣ a) : a = 0 := by
  have h1 := Int.natCast_dvd.mp (h ⟨a.natAbs + 1, Nat.succ_pos _⟩)
  change (a.natAbs + 1) ∣ a.natAbs at h1
  by_contra ha
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr ha) h1
  omega

lemma valuation_ringOfIntegers_le_one (a : 𝓞 K) : R.valuation K (a : K) ≤ 1 := R.valuation_le_one a

lemma valuation_ringOfIntegers_eq_one_of_not_mem (a : 𝓞 K) (ha : a ∉ R.asIdeal) : R.valuation K (a : K) = 1 :=
  le_antisymm (valuation_ringOfIntegers_le_one R a) (not_lt.mp fun h => ha ((R.valuation_lt_one_iff_mem (K := K) a).mp h))

lemma valuation_pow_sub_pow_lt_one₇ (w b : K) (hw : R.valuation K w ≤ 1) (hb : R.valuation K b ≤ 1)
    (h : R.valuation K (w - b) < 1) (n : ℕ) : R.valuation K (w ^ n - b ^ n) < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : w ^ (n + 1) - b ^ (n + 1) = w ^ n * (w - b) + (w ^ n - b ^ n) * b := by ring
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (by rw [map_pow]; exact pow_le_one' hw n)) h
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hb) ih

lemma absNorm_asIdeal_ne_zero : Ideal.absNorm R.asIdeal ≠ 0 := by
  rw [Ne, Ideal.absNorm_eq_zero_iff]; exact R.ne_bot

lemma two_le_absNorm_asIdeal : 2 ≤ Ideal.absNorm R.asIdeal := by
  have h0 := absNorm_asIdeal_ne_zero R
  have h1 : Ideal.absNorm R.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact R.isPrime.ne_top
  omega

lemma card_quotient_asIdeal_eq_absNorm : Nat.card (𝓞 K ⧸ R.asIdeal) = Ideal.absNorm R.asIdeal := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]

lemma fermat_int (b : 𝓞 K) (hb : b ∉ R.asIdeal) :
    b ^ (Ideal.absNorm R.asIdeal - 1) - 1 ∈ R.asIdeal := by
  have hmax : R.asIdeal.IsMaximal := R.isMaximal
  have : Finite (𝓞 K ⧸ R.asIdeal) :=
    Nat.finite_of_card_ne_zero (by rw [card_quotient_asIdeal_eq_absNorm]; exact absNorm_asIdeal_ne_zero R)
  letI := Fintype.ofFinite (𝓞 K ⧸ R.asIdeal)
  letI : Field (𝓞 K ⧸ R.asIdeal) := Ideal.Quotient.field R.asIdeal
  have hne : Ideal.Quotient.mk R.asIdeal b ≠ 0 := by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  have h := FiniteField.pow_card_sub_one_eq_one (K := 𝓞 K ⧸ R.asIdeal) (Ideal.Quotient.mk R.asIdeal b) hne
  rw [← Nat.card_eq_fintype_card, card_quotient_asIdeal_eq_absNorm] at h
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, h, map_one, sub_self]
end
end AbsoluteGrothendieck.DegreeOnePrimeRigidity.ResidueCongruences
