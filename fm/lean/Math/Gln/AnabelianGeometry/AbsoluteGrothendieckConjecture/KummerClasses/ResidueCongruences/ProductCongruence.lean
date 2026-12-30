import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.ResidueCongruences.FermatLittle
namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.ResidueCongruences
open NumberField IsDedekindDomain
noncomputable section
variable {K : Type} [Field K] [NumberField K] (R : HeightOneSpectrum (𝓞 K))

lemma valuation_fermat_pow_absNorm_sub_one_lt_one (w : K) (hw : R.valuation K w = 1) :
    R.valuation K (w ^ (Ideal.absNorm R.asIdeal - 1) - 1) < 1 := by
  obtain ⟨b, hb⟩ := R.exists_valuation_sub_lt_of_integer (K := K) hw.le 1
  rw [Units.val_one] at hb
  have hbR : b ∉ R.asIdeal := fun hm => by
    have h1 := (R.valuation_lt_one_iff_mem (K := K) b).mpr hm
    have e : w = algebraMap (𝓞 K) K b - (algebraMap (𝓞 K) K b - w) := by ring
    have h2 : R.valuation K w < 1 := by
      rw [e]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 hb)
    rw [hw] at h2; exact lt_irrefl _ h2
  have h3 := (R.valuation_lt_one_iff_mem (K := K) _).mpr (fermat_int R b hbR)
  have h4 := valuation_pow_sub_pow_lt_one₇ R w (algebraMap (𝓞 K) K b) hw.le (R.valuation_le_one b)
    (by rw [Valuation.map_sub_swap]; exact hb) (Ideal.absNorm R.asIdeal - 1)
  have e : w ^ (Ideal.absNorm R.asIdeal - 1) - 1 = (w ^ (Ideal.absNorm R.asIdeal - 1) -
      (algebraMap (𝓞 K) K b) ^ (Ideal.absNorm R.asIdeal - 1)) +
      algebraMap (𝓞 K) K (b ^ (Ideal.absNorm R.asIdeal - 1) - 1) := by
    rw [map_sub, map_pow, map_one]; ring
  rw [e]; exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h4 h3)

lemma valuation_prod_integers_le_one {ι : Type} (S : Finset ι) (a : ι → 𝓞 K) :
    R.valuation K (∏ s ∈ S, (a s : K)) ≤ 1 := by
  rw [map_prod]; exact Finset.prod_le_one' fun s _ => valuation_ringOfIntegers_le_one R (a s)

lemma valuation_prod_eq_one_of_not_mem {ι : Type} (S : Finset ι) (a : ι → 𝓞 K) (h : ∀ s, a s ∉ R.asIdeal) :
    R.valuation K (∏ s ∈ S, (a s : K)) = 1 := by
  rw [map_prod]; exact Finset.prod_eq_one fun s _ => valuation_ringOfIntegers_eq_one_of_not_mem R (a s) (h s)

lemma valuation_prod_sub_prod_lt_one {ι : Type} (S : Finset ι) (u : ι → K) (a : ι → 𝓞 K)
    (h : ∀ s, R.valuation K (u s - a s) < 1) :
    R.valuation K (∏ s ∈ S, u s - ∏ s ∈ S, (a s : K)) < 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    have hU : R.valuation K (∏ s ∈ S, u s) ≤ 1 := by
      have e : ∏ s ∈ S, u s = ∏ s ∈ S, (a s : K) + (∏ s ∈ S, u s - ∏ s ∈ S, (a s : K)) := by
        ring
      rw [e]; exact le_trans (Valuation.map_add _ _ _) (max_le (valuation_prod_integers_le_one R S a) ih.le)
    have e : u i * ∏ s ∈ S, u s - (a i : K) * ∏ s ∈ S, (a s : K) =
        (u i - a i) * ∏ s ∈ S, u s + (a i : K) * (∏ s ∈ S, u s - ∏ s ∈ S, (a s : K)) := by ring
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hU) (h i)
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (valuation_ringOfIntegers_le_one R (a i))) ih
end
end AbsoluteGrothendieck.DegreeOnePrimeRigidity.ResidueCongruences
