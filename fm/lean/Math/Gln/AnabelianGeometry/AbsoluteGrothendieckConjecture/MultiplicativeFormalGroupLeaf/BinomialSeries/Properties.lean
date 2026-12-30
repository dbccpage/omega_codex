import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.BinomialSeries.Defs

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄

open MvPowerSeries Finsupp Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime]

section General

variable {R : Type} [CommRing R]

theorem finOne_eq_single (I : Fin 1 →₀ ℕ) : I = single 0 (I 0) := by
  refine Finsupp.ext fun j => ?_
  rw [Fin.fin_one_eq_zero j, single_eq_same]

theorem finOne_ext_coeff_single {f g : MvPowerSeries (Fin 1) R}
    (h : ∀ n : ℕ, coeff (single 0 n) f = coeff (single 0 n) g) : f = g := by
  ext I
  rw [finOne_eq_single I]
  exact h _

theorem coeff_single_mul_eq_sum_antidiagonal (f g : MvPowerSeries (Fin 1) R) (n : ℕ) :
    coeff (single 0 n) (f * g) =
      ∑ ij ∈ antidiagonal n, coeff (single 0 ij.1) f * coeff (single 0 ij.2) g := by
  classical
  rw [coeff_mul]
  refine Finset.sum_nbij' (fun q => (q.1 0, q.2 0)) (fun q => (single 0 q.1, single 0 q.2))
    ?_ ?_ ?_ ?_ ?_
  · intro q hq
    rw [HasAntidiagonal.mem_antidiagonal] at hq ⊢
    have := congrArg (fun I : Fin 1 →₀ ℕ => I 0) hq
    simpa using this
  · intro q hq
    rw [HasAntidiagonal.mem_antidiagonal] at hq ⊢
    rw [← single_add, hq]
  · intro q _
    exact Prod.ext (finOne_eq_single _).symm (finOne_eq_single _).symm
  · intro q _
    simp
  · intro q _
    simp only
    rw [← finOne_eq_single, ← finOne_eq_single]

theorem coeff_single_zero_X_mul (f : MvPowerSeries (Fin 1) R) :
    coeff (single 0 0) (X 0 * f) = 0 := by
  rw [single_zero, coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_X, zero_mul]

theorem binomialSeries_coeff_X_mul_succ (f : MvPowerSeries (Fin 1) R) (m : ℕ) :
    coeff (single 0 (m + 1)) (X 0 * f) = coeff (single 0 m) f := by
  rw [mul_comm, X_def, single_add, coeff_add_mul_monomial, mul_one]

theorem coeff_one_add_X_mul_pderiv₂ (f : MvPowerSeries (Fin 1) R) (n : ℕ) :
    coeff (single 0 n) ((1 + X 0) * pderiv (R := R) 0 f) =
      coeff (single 0 (n + 1)) f * (n + 1) + n * coeff (single 0 n) f := by
  rw [add_mul, one_mul, map_add, coeff_pderiv, single_eq_same, ← single_add]
  rcases n with _ | m
  · rw [coeff_single_zero_X_mul]
    simp
  · rw [binomialSeries_coeff_X_mul_succ, coeff_pderiv, single_eq_same, ← single_add]
    push_cast
    ring

end General

section Bin

variable {Cp : Type} [CommRing Cp]

theorem coeff_single_padicBinomialSeries (ι : ℤ_[p] →+* Cp) (a : ℤ_[p]) (n : ℕ) :
    coeff (single 0 n) (padicBinomialSeries₂ ι a) = ι (Ring.choose a n) := by
  rw [coeff_padicBinomialSeries, single_eq_same]

theorem constantCoeff_padicBinomialSeries (ι : ℤ_[p] →+* Cp) (a : ℤ_[p]) : constantCoeff (padicBinomialSeries₂ ι a) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_padicBinomialSeries, Finsupp.coe_zero, Pi.zero_apply,
    Ring.choose_zero_right, map_one]

theorem padicBinomialSeries_zero (ι : ℤ_[p] →+* Cp) : padicBinomialSeries₂ ι 0 = 1 := by
  classical
  refine finOne_ext_coeff_single fun n => ?_
  rw [coeff_single_padicBinomialSeries, Ring.choose_zero_ite, coeff_one]
  rcases n with _ | n <;> simp

theorem binomialSeries_one_eq_one_add_X (ι : ℤ_[p] →+* Cp) : padicBinomialSeries₂ ι 1 = 1 + X 0 := by
  classical
  refine finOne_ext_coeff_single fun n => ?_
  have h1 : Ring.choose (1 : ℤ_[p]) n = (Nat.choose 1 n : ℤ_[p]) := by
    rw [← Ring.choose_natCast, Nat.cast_one]
  rw [coeff_single_padicBinomialSeries, h1, map_natCast, map_add, coeff_one, coeff_X]
  have hs : (0 : Fin 1 →₀ ℕ) ≠ single 0 1 := by simp [eq_comm]
  rcases n with _ | _ | n
  · simp [hs]
  · simp
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem padicBinomialSeries_add (ι : ℤ_[p] →+* Cp) (a b : ℤ_[p]) :
    padicBinomialSeries₂ ι (a + b) = padicBinomialSeries₂ ι a * padicBinomialSeries₂ ι b := by
  refine finOne_ext_coeff_single fun n => ?_
  rw [coeff_single_mul_eq_sum_antidiagonal, coeff_single_padicBinomialSeries, Ring.add_choose_eq n (Commute.all a b), map_sum]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [coeff_single_padicBinomialSeries, coeff_single_padicBinomialSeries, map_mul]

theorem padicBinomialSeries_natCast (ι : ℤ_[p] →+* Cp) (n : ℕ) : padicBinomialSeries₂ ι (n : ℤ_[p]) = (1 + X 0) ^ n := by
  induction n with
  | zero => rw [Nat.cast_zero, padicBinomialSeries_zero, pow_zero]
  | succ n ih => rw [Nat.cast_succ, padicBinomialSeries_add, ih, binomialSeries_one_eq_one_add_X, pow_succ]

theorem padicBinomialSeries_mul_neg (ι : ℤ_[p] →+* Cp) (a : ℤ_[p]) : padicBinomialSeries₂ ι a * padicBinomialSeries₂ ι (-a) = 1 := by
  rw [← padicBinomialSeries_add, add_neg_cancel, padicBinomialSeries_zero]

theorem succ_mul_ringChoose_succ (a : ℤ_[p]) (n : ℕ) :
    ((n + 1 : ℕ) : ℤ_[p]) * Ring.choose a (n + 1) = (a - n) * Ring.choose a n := by
  have h := Ring.choose_smul_choose a (Nat.le_add_right n 1)
  rw [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
    nsmul_eq_mul] at h
  rw [h, mul_comm]

theorem one_add_X_mul_pderiv_padicBinomialSeries (ι : ℤ_[p] →+* Cp) (a : ℤ_[p]) :
    (1 + X 0) * pderiv (R := Cp) 0 (padicBinomialSeries₂ ι a) = C (ι a) * padicBinomialSeries₂ ι a := by
  refine finOne_ext_coeff_single fun n => ?_
  have h := congrArg ι (succ_mul_ringChoose_succ a n)
  simp only [map_mul, map_sub, map_natCast] at h
  rw [coeff_one_add_X_mul_pderiv₂, coeff_C_mul]
  simp only [coeff_single_padicBinomialSeries]
  push_cast at h ⊢
  linear_combination h

end Bin

theorem norm_coeff_padicBinomialSeries_le_one {Cq : Type} [NormedCommRing Cq] (ι : ℤ_[p] →+* Cq) (hι : ∀ x, ‖ι x‖ ≤ 1)
    (a : ℤ_[p]) : ∀ I, ‖coeff I (padicBinomialSeries₂ ι a)‖ ≤ 1 := fun I => by
  rw [coeff_padicBinomialSeries]
  exact hι _

theorem eq_of_one_add_X_mul_pderiv_eq_of_constantCoeff_eq {K : Type} [Field K] [CharZero K] (c : K)
    (f g : MvPowerSeries (Fin 1) K) (h0 : constantCoeff f = constantCoeff g)
    (hf : (1 + X 0) * pderiv (R := K) 0 f = C c * f) (hg : (1 + X 0) * pderiv (R := K) 0 g = C c * g) :
    f = g := by
  refine finOne_ext_coeff_single fun n => ?_
  induction n with
  | zero =>
    rw [single_zero, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply]
    exact h0
  | succ n ih =>
    have ef := congrArg (coeff (single 0 n)) hf
    have eg := congrArg (coeff (single 0 n)) hg
    rw [coeff_one_add_X_mul_pderiv₂, coeff_C_mul] at ef eg
    have hn : ((n : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    apply mul_right_cancel₀ hn
    linear_combination ef - eg + (c - n) * ih

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄
