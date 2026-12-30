import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Cocycle.MatrixIntegrality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.GammaModules.MaximalIdealPowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Leibniz.BinomialQuotient

namespace AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt
  AbsoluteGrothendieck.SenDataFromTilt.Arch AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {R : ℕ}

def lowCoeffsNormLe (L : ℕ) (η : ℝ) (g : MvPowerSeries (Fin 1) ℤ_[p]) : Prop :=
  ∀ m : Fin 1 →₀ ℕ, m 0 < L → ‖coeff m g‖ ≤ η

def lowCoeffsNearConst (L : ℕ) (η : ℝ) (c : ℤ_[p]) (g : MvPowerSeries (Fin 1) ℤ_[p]) : Prop :=
  lowCoeffsNormLe L η (g - MvPowerSeries.C c)

theorem lowCoeffsNormLe_add {L : ℕ} {η : ℝ} {g h : MvPowerSeries (Fin 1) ℤ_[p]}
    (hg : lowCoeffsNormLe L η g) (hh : lowCoeffsNormLe L η h) : lowCoeffsNormLe L η (g + h) :=
  fun m hm => by
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hg m hm) (hh m hm))

theorem lowCoeffsNormLe_mono {L : ℕ} {η η' : ℝ} {g : MvPowerSeries (Fin 1) ℤ_[p]}
    (hg : lowCoeffsNormLe L η g) (h : η ≤ η') : lowCoeffsNormLe L η' g := fun m hm => (hg m hm).trans h

theorem lowCoeffsNormLe_C_mul {L : ℕ} {η : ℝ} {g : MvPowerSeries (Fin 1) ℤ_[p]} (c : ℤ_[p])
    (hg : lowCoeffsNormLe L η g) : lowCoeffsNormLe L η (MvPowerSeries.C c * g) := fun m hm => by
  rw [coeff_C_mul, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one c)).trans (hg m hm)

theorem lowCoeffsNormLe_mul {L : ℕ} {η : ℝ} (hη : 0 ≤ η) {g h : MvPowerSeries (Fin 1) ℤ_[p]}
    (hg : lowCoeffsNormLe L η g) (hh : lowCoeffsNormLe L η h) : lowCoeffsNormLe L (η * η) (g * h) := by
  intro m hm
  rw [coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hη hη) fun x hx => ?_
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have h1 : x.1 0 ≤ m 0 := by rw [← hx']; simp
  have h2 : x.2 0 ≤ m 0 := by rw [← hx']; simp
  rw [norm_mul]
  exact mul_le_mul (hg _ (by omega)) (hh _ (by omega)) (norm_nonneg _) hη

theorem lowCoeffsNearConst_mul {L : ℕ} {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) {c : ℤ_[p]}
    {g h : MvPowerSeries (Fin 1) ℤ_[p]} (hg : lowCoeffsNearConst L η c g) (hh : lowCoeffsNearConst L η 1 h) :
    lowCoeffsNearConst L η c (g * h) := by
  have e : g * h - MvPowerSeries.C c = (g - MvPowerSeries.C c) * (h - MvPowerSeries.C 1) +
      (g - MvPowerSeries.C c) + MvPowerSeries.C c * (h - MvPowerSeries.C 1) := by
    rw [map_one]; ring
  unfold lowCoeffsNearConst
  rw [e]
  exact lowCoeffsNormLe_add (lowCoeffsNormLe_add (lowCoeffsNormLe_mono (lowCoeffsNormLe_mul hη0 hg hh)
    (by nlinarith)) hg) (lowCoeffsNormLe_C_mul c hh)

theorem lowCoeffsNearConst_pow {L : ℕ} {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    {h : MvPowerSeries (Fin 1) ℤ_[p]} (hh : lowCoeffsNearConst L η 1 h) (k : ℕ) :
    lowCoeffsNearConst L η 1 (h ^ k) := by
  induction k with
  | zero =>
    intro m _
    rw [pow_zero, map_one, sub_self, map_zero, norm_zero]
    exact hη0
  | succ k ih => rw [pow_succ]; exact lowCoeffsNearConst_mul hη0 hη1 ih hh

def binomialSubOneDivX (a : ℤ_[p]) : MvPowerSeries (Fin 1) ℤ_[p] := fun m => Ring.choose a (m 0 + 1)

theorem binomialSubOneDivX_coeff (a : ℤ_[p]) (m : Fin 1 →₀ ℕ) :
    coeff m (binomialSubOneDivX a) = Ring.choose a (m 0 + 1) := rfl

theorem X_mul_binomialSubOneDivX (a : ℤ_[p]) : MvPowerSeries.X 0 * binomialSubOneDivX a = binomialSeriesSubOne a := by
  ext m
  rw [X_def, coeff_monomial_mul]
  unfold binomialSeriesSubOne
  rw [map_sub, coeff_padicBinomialSeries, coeff_one, RingHom.id_apply]
  by_cases h : m 0 = 0
  · have hm : m = 0 := Finsupp.ext fun t => by fin_cases t; exact h
    subst hm
    simp
  · have hle : Finsupp.single (0 : Fin 1) 1 ≤ m := by
      intro t; fin_cases t; simp; omega
    have hne : m ≠ 0 := fun h' => h (by rw [h']; rfl)
    rw [if_pos hle, one_mul, if_neg hne, sub_zero, binomialSubOneDivX_coeff]
    rw [Finsupp.tsub_apply, Finsupp.single_eq_same, Nat.sub_add_cancel (by omega)]

theorem coeff_single_add_X_pow_mul (f : MvPowerSeries (Fin 1) ℤ_[p]) (k d : ℕ) :
    coeff (Finsupp.single (0 : Fin 1) (k + d)) (MvPowerSeries.X 0 ^ k * f) =
      coeff (Finsupp.single (0 : Fin 1) d) f := by
  have e : Finsupp.single (0 : Fin 1) (k + d) - Finsupp.single 0 k = Finsupp.single 0 d := by
    refine Finsupp.ext fun t => ?_; fin_cases t; simp
  rw [X_pow_eq, coeff_monomial_mul, if_pos (by intro t; fin_cases t; simp), one_mul, e]

theorem cocycleMatrixPadicCoeff_add_eq_coeff (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)) (σ : padicInertiaSubgroup p)
    (i j : Fin R) (k d : ℕ) :
    cocycleMatrixPadicCoeff U σ i j (k + d) k =
      coeff (Finsupp.single (0 : Fin 1) d) (U σ i j * binomialSubOneDivX (cyclotomicCharValue p σ) ^ k) := by
  unfold cocycleMatrixPadicCoeff
  rw [← X_mul_binomialSubOneDivX, mul_pow, mul_left_comm]
  exact coeff_single_add_X_pow_mul _ k d

theorem binomialSubOneDivX_near (a : ℤ_[p]) (L : ℕ) :
    lowCoeffsNearConst L (‖a - 1‖ * ((L : ℝ) + 1) ^ 2) 1 (binomialSubOneDivX a) := by
  intro m hm
  have hL1 : (1 : ℝ) ≤ ((L : ℝ) + 1) ^ 2 := by nlinarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
  rw [map_sub, coeff_C]
  by_cases h : m 0 = 0
  · have hm : m = 0 := Finsupp.ext fun t => by fin_cases t; exact h
    subst hm
    rw [if_pos rfl, binomialSubOneDivX_coeff]
    simp only [Finsupp.coe_zero, Pi.zero_apply, zero_add, Ring.choose_one_right]
    exact le_mul_of_one_le_right (norm_nonneg _) hL1
  · have hne : m ≠ 0 := fun h' => h (by rw [h']; rfl)
    rw [if_neg hne, sub_zero, binomialSubOneDivX_coeff]
    have hb := norm_choose_le_norm_sub_one_mul_sq a (m 0 + 1) (by omega)
    rw [AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.iota_norm, AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.iota_norm] at hb
    refine hb.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have : ((m 0 + 1 : ℕ) : ℝ) ≤ (L : ℝ) + 1 := by
      have : m 0 + 1 ≤ L + 1 := by omega
      exact_mod_cast this
    have h0 : (0 : ℝ) ≤ ((m 0 + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith

theorem one_apply_eq_C_ite (i j : Fin R) :
    (1 : Matrix (Fin R) (Fin R) (padicIntSeries p)) i j =
      MvPowerSeries.C (if i = j then (1 : ℤ_[p]) else 0) := by
  rw [Matrix.one_apply]
  split_ifs <;> simp

theorem eventually_lowCoeffsNearConst {H0 : Subgroup (padicInertiaSubgroup p)} {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)}
    (hG : isSenGaloisData p R H0 U) (N L : ℕ) (hNL : L ≤ N) :
    ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), σ ∈ H0 → ∀ i j,
      lowCoeffsNearConst L ((p : ℝ) ^ (-((N - L : ℕ) : ℤ))) (if i = j then 1 else 0) (U σ i j) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  filter_upwards [hG.2.2.2.1 N] with σ hσ hσH i j m hm
  have h1 := AbsoluteGrothendieck.SenOperatorRankOne.A.padicSeriesMaxIdeal_pow_le p N (hσ hσH i j) m
  rw [one_apply_eq_C_ite] at h1
  refine h1.trans (zpow_le_zpow_right₀ hp1 ?_)
  have : m 0 ≤ N := by omega
  have e1 : ((N - m 0 : ℕ) : ℤ) = (N : ℤ) - (m 0 : ℤ) := by push_cast [Nat.cast_sub this]; ring
  have e2 : ((N - L : ℕ) : ℤ) = (N : ℤ) - (L : ℤ) := by push_cast [Nat.cast_sub hNL]; ring
  rw [e1, e2]
  omega

theorem norm_cocycleMatrixPadicCoeff_sub_le {L : ℕ} {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)} {σ : padicInertiaSubgroup p}
    (hU : ∀ i j, lowCoeffsNearConst L η (if i = j then 1 else 0) (U σ i j))
    (hQ : lowCoeffsNearConst L η 1 (binomialSubOneDivX (cyclotomicCharValue p σ))) (i j : Fin R) (k d : ℕ) (hd : d < L) :
    ‖cocycleMatrixPadicCoeff U σ i j (k + d) k - (if i = j ∧ d = 0 then 1 else 0)‖ ≤ η := by
  have h := lowCoeffsNearConst_mul hη0 hη1 (hU i j) (lowCoeffsNearConst_pow hη0 hη1 hQ k)
    (Finsupp.single 0 d) (by simpa using hd)
  rw [map_sub, coeff_C, ← cocycleMatrixPadicCoeff_add_eq_coeff] at h
  convert h using 2
  by_cases hij : i = j <;> by_cases hd0 : d = 0 <;> simp [hij, hd0]

end

end AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator
