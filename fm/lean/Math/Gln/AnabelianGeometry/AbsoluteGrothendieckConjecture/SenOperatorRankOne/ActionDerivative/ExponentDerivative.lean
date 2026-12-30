import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.BinomialComposition.Composition
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.BinomialSeries.Properties
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LogSubstitutionIsometryKey.SubstitutionGaussNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.MultiplicativeFormalGroup.Basic

namespace AbsoluteGrothendieck.SenOperatorRankOne.BinomialExponentDerivative

open MvPowerSeries Finsupp Filter Topology AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Comp AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K]

def binomialSeriesFinOne (x : K) : MvPowerSeries (Fin 1) K := fun I => (binomialPolynomial K (I 0)).eval x

def binomialSeriesExponentDeriv : MvPowerSeries (Fin 1) K := fun I => (binomialPolynomial K (I 0)).derivative.eval 1

def hasCoeffwiseDerivAtOne (F : K → MvPowerSeries (Fin 1) K) (D : MvPowerSeries (Fin 1) K) : Prop :=
  ∀ I, HasDerivAt (fun x => coeff I (F x)) (coeff I D) 1

theorem hasCoeffwiseDerivAtOne_mul {F H : K → MvPowerSeries (Fin 1) K} {D E : MvPowerSeries (Fin 1) K}
    (hF : hasCoeffwiseDerivAtOne F D) (hH : hasCoeffwiseDerivAtOne H E) :
    hasCoeffwiseDerivAtOne (fun x => F x * H x) (D * H 1 + F 1 * E) := by
  intro I
  have e : (fun x => coeff I (F x * H x)) =
      fun x => ∑ q ∈ Finset.HasAntidiagonal.antidiagonal I, coeff q.1 (F x) * coeff q.2 (H x) :=
    funext fun x => coeff_mul _ _ _
  rw [e, map_add, coeff_mul, coeff_mul, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun (q : (Fin 1 →₀ ℕ) × (Fin 1 →₀ ℕ)) _ => (hF q.1).fun_mul (hH q.2)

theorem binomialSeriesFinOne_coeff (x : K) (n : ℕ) :
    coeff (single 0 n) (binomialSeriesFinOne x) = (binomialPolynomial K n).eval x := by
  show (binomialPolynomial K ((single (0 : Fin 1) n) 0)).eval x = _
  rw [single_eq_same]

theorem binomialSeriesExponentDeriv_coeff (n : ℕ) :
    coeff (single 0 n) (binomialSeriesExponentDeriv (K := K)) = (binomialPolynomial K n).derivative.eval 1 := by
  show ((binomialPolynomial K ((single (0 : Fin 1) n) 0)).derivative).eval 1 = _
  rw [single_eq_same]

theorem binomialSeriesFinOne_const (x : K) : constantCoeff (binomialSeriesFinOne x) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, ← single_zero (0 : Fin 1), binomialSeriesFinOne_coeff]
  simp [binomialPolynomial]

theorem Bm1_const (x : K) : constantCoeff (binomialSeriesFinOne x - 1) = 0 := by
  rw [map_sub, binomialSeriesFinOne_const, map_one, sub_self]

theorem binomialSeriesExponentDeriv_const : coeff (single 0 0) (binomialSeriesExponentDeriv (K := K)) = 0 := by
  rw [binomialSeriesExponentDeriv_coeff]
  simp [binomialPolynomial]

section Iota

variable {p : ℕ} [Fact p.Prime]

theorem binomialSeriesFinOne_iota (ι : ℤ_[p] →+* K) (b : ℤ_[p]) : binomialSeriesFinOne (ι b) = padicBinomialSeries₂ ι b := by
  refine finOne_ext_coeff_single fun n => ?_
  rw [binomialSeriesFinOne_coeff, coeff_single_padicBinomialSeries, map_choose_eq_eval_binomialPolynomial]

theorem binomialSeriesFinOne_one (ι : ℤ_[p] →+* K) : binomialSeriesFinOne (1 : K) = 1 + X 0 := by
  rw [← map_one ι, binomialSeriesFinOne_iota, binomialSeries_one_eq_one_add_X]

end Iota

theorem hasCoeffwiseDerivAtOne_B : hasCoeffwiseDerivAtOne (fun x : K => binomialSeriesFinOne x - 1) binomialSeriesExponentDeriv := by
  intro I
  rw [finOne_eq_single I]
  simp only [map_sub, binomialSeriesFinOne_coeff, binomialSeriesExponentDeriv_coeff]
  exact (Polynomial.hasDerivAt _ 1).sub_const _

theorem hasCoeffwiseDerivAtOne_pow {p : ℕ} [Fact p.Prime] (ι : ℤ_[p] →+* K) (j : ℕ) :
    hasCoeffwiseDerivAtOne (fun x : K => (binomialSeriesFinOne x - 1) ^ j) (binomialSeriesExponentDeriv * pderiv (R := K) 0 (X 0 ^ j)) := by
  induction j with
  | zero =>
    intro I
    simp only [pow_zero, pderiv_one, mul_zero, map_zero]
    exact hasDerivAt_const _ _
  | succ j ih =>
    have h := hasCoeffwiseDerivAtOne_mul ih hasCoeffwiseDerivAtOne_B
    have hB1 : binomialSeriesFinOne (1 : K) - 1 = X 0 := by rw [binomialSeriesFinOne_one ι]; ring
    have e : binomialSeriesExponentDeriv * pderiv (R := K) 0 (X 0 ^ (j + 1)) =
        binomialSeriesExponentDeriv * pderiv (R := K) 0 (X 0 ^ j) * (binomialSeriesFinOne (1 : K) - 1) +
          (binomialSeriesFinOne (1 : K) - 1) ^ j * binomialSeriesExponentDeriv := by
      rw [hB1, pow_succ, Derivation.leibniz, pderiv_X_self, smul_eq_mul, smul_eq_mul]
      ring
    rw [e]
    simpa only [pow_succ] using h

theorem coeff_single_pow_eq_zero_of_lt {g : MvPowerSeries (Fin 1) K} (hg : constantCoeff g = 0) :
    ∀ j n : ℕ, n < j → coeff (single 0 n) (g ^ j) = 0
  | 0, n, h => absurd h (Nat.not_lt_zero n)
  | j + 1, n, h => by
    rw [pow_succ, coeff_single_mul_eq_sum_antidiagonal]
    refine Finset.sum_eq_zero fun q hq => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    by_cases h2 : q.2 = 0
    · rw [h2, single_zero, coeff_zero_eq_constantCoeff_apply, hg, mul_zero]
    · rw [coeff_single_pow_eq_zero_of_lt hg j q.1 (by omega), zero_mul]

theorem coeff_single_subst_eq_sum_range {g : MvPowerSeries (Fin 1) K} (hg : constantCoeff g = 0)
    (f : MvPowerSeries (Fin 1) K) (n : ℕ) :
    coeff (single 0 n) (subst (fun _ : Fin 1 => g) f) =
      ∑ j ∈ Finset.range (n + 1), coeff (single 0 j) f * coeff (single 0 n) (g ^ j) := by
  rw [AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.coeff_subst_fin_one_eq_finsum hg,
    finsum_eq_sum_of_support_subset (s := (Finset.range (n + 1)).map
      ⟨fun j => single (0 : Fin 1) j, single_injective 0⟩)]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Function.Embedding.coeFn_mk, single_eq_same, smul_eq_mul]
  · intro d hd
    rw [Function.mem_support] at hd
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Finset.mem_range,
      Function.Embedding.coeFn_mk]
    refine ⟨d 0, ?_, (finOne_eq_single d).symm⟩
    by_contra h
    exact hd (by rw [coeff_single_pow_eq_zero_of_lt hg _ _ (by omega), smul_zero])

theorem sum_pderiv (f : MvPowerSeries (Fin 1) K) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1),
        coeff (single 0 j) f * coeff (single 0 n) (binomialSeriesExponentDeriv * pderiv (R := K) 0 (X 0 ^ j)) =
      coeff (single 0 n) (binomialSeriesExponentDeriv * pderiv (R := K) 0 f) := by
  classical
  set P : MvPowerSeries (Fin 1) K :=
    ∑ j ∈ Finset.range (n + 1), coeff (single 0 j) f • X 0 ^ j with hP
  have h1 : ∑ j ∈ Finset.range (n + 1),
        coeff (single 0 j) f * coeff (single 0 n) (binomialSeriesExponentDeriv * pderiv (R := K) 0 (X 0 ^ j)) =
      coeff (single 0 n) (binomialSeriesExponentDeriv * pderiv (R := K) 0 P) := by
    rw [hP, map_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(pderiv (R := K) 0).map_smul, mul_smul_comm, coeff_smul]
  have hPc : ∀ m, m ≤ n → coeff (single 0 m) P = coeff (single 0 m) f := by
    intro m hm
    rw [hP, map_sum]
    simp only [coeff_smul, coeff_X_pow]
    rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hb
      rw [if_neg, mul_zero]
      intro h
      exact hb (single_injective 0 h).symm
    · intro h
      exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hm)) h
  have h2 : coeff (single 0 n) (binomialSeriesExponentDeriv * pderiv (R := K) 0 (f - P)) = 0 := by
    rw [coeff_single_mul_eq_sum_antidiagonal]
    refine Finset.sum_eq_zero fun q hq => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    by_cases h0 : q.1 = 0
    · rw [h0, binomialSeriesExponentDeriv_const, zero_mul]
    · rw [coeff_pderiv, single_eq_same, ← single_add, map_sub, hPc _ (by omega), sub_self,
        zero_mul, mul_zero]
  rw [h1]
  rw [map_sub, mul_sub, map_sub, sub_eq_zero] at h2
  exact h2.symm

end

end AbsoluteGrothendieck.SenOperatorRankOne.BinomialExponentDerivative
