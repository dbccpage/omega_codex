import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.HeightsConstantTerms
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Convolution.GodementBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator Pointwise

noncomputable section
namespace GeneralLinearForms.GodementJacquet.DiagonalGrowthBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem abs_le_of_sub_le_of_abs_sum_le {m : ℕ} (m0 : 0 < m) (x : Fin m → ℝ) (B S : ℝ) (hx : ∀ i j, x i - x j ≤ B) (hS : |∑ i, x i| ≤ S) (j : Fin m) :
    |x j| ≤ B + S := by
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast m0
  have hB : 0 ≤ B := by simpa using hx j j
  have hS0 : 0 ≤ S := (abs_nonneg _).trans hS
  obtain ⟨s1, s2⟩ := abs_le.1 hS
  have h1 : ∑ i : Fin m, (x j - x i) ≤ m * B := by
    refine (Finset.sum_le_sum fun i _ => hx j i).trans_eq ?_
    simp
  have h2 : ∑ i : Fin m, (x i - x j) ≤ m * B := by
    refine (Finset.sum_le_sum fun i _ => hx i j).trans_eq ?_
    simp
  rw [Finset.sum_sub_distrib] at h1 h2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1 h2
  rw [abs_le]
  constructor
  · by_contra hc
    rw [not_le] at hc
    nlinarith
  · by_contra hc
    rw [not_le] at hc
    nlinarith

theorem fin_bd {E c G A0 Cd Cc HK tT tg U φn : ℝ} {d m r r' : ℕ} (d0 : 0 < d) (E0 : 0 ≤ E) (G0 : 0 ≤ G) (hCd : 0 ≤ Cd) (hCc : 0 ≤ Cc)
    (hHK : 0 ≤ HK) (hT0 : 0 ≤ tT) (hT : tT ≤ 3 * Real.exp (m * G + c + A0)) (hg0 : 0 ≤ tg) (hg : tg ≤ tT * HK) (U0 : 0 ≤ U)
    (hU : U ≤ E * Real.exp ((2 * c - G) / d)) (hφ : φn ≤ Cd * U ^ ((r + r') * m * d) * (Cc * tT ^ r)) :
    φn * tg ^ r' ≤ Cd * ((E * Real.exp (2 * c / d)) ^ ((r + r') * m * d) * Real.exp (((r + r' : ℕ) : ℝ) * c)) * Cc * HK ^ r' *
      (3 ^ (r + r') * Real.exp (((r + r' : ℕ) : ℝ) * A0)) := by
  have rb := GeneralLinearForms.Proofs₂.GodementConvolutionBound.real_bd (E := E) (c := c) (G := G) (r := ((r + r' : ℕ) : ℝ)) (d := d) (m := m) (q := r + r') d0 E0 G0
    (by rw [abs_of_nonneg (Nat.cast_nonneg _)])
  rw [abs_of_nonneg (Nat.cast_nonneg _)] at rb
  set P := (r + r') * m * d
  set s := r + r' with hs
  set X := E * Real.exp ((2 * c - G) / d)
  have hX0 : 0 ≤ X := by positivity
  have e1 : (3 * Real.exp (m * G + c + A0)) ^ s = 3 ^ s * Real.exp ((s : ℝ) * A0) * Real.exp ((s : ℝ) * (m * G + c)) := by
    rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]; congr 2; ring
  calc φn * tg ^ r' ≤ (Cd * X ^ P * (Cc * tT ^ r)) * (tT * HK) ^ r' := by
        refine mul_le_mul (hφ.trans ?_) (pow_le_pow_left₀ hg0 hg _) (by positivity) (by positivity)
        gcongr
    _ = Cd * X ^ P * Cc * HK ^ r' * tT ^ s := by rw [hs, pow_add, mul_pow]; ring
    _ ≤ Cd * X ^ P * Cc * HK ^ r' * (3 * Real.exp (m * G + c + A0)) ^ s := by gcongr
    _ = Cd * (X ^ P * Real.exp ((s : ℝ) * (m * G + c))) * Cc * HK ^ r' * (3 ^ s * Real.exp ((s : ℝ) * A0)) := by rw [e1]; ring
    _ ≤ _ := by gcongr

section
variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem logNormDet_map_mul₂ (L : IdeleLogNormProperties k) (g h : G k m) : lnd (g * h) = lnd g + lnd h := by
  unfold lnd; rw [map_mul, L.mul]

theorem logNormDet_rational_eq_zero₂ (L : IdeleLogNormProperties k) (γ : GL (Fin m) k) : lnd (rat γ : G k m) = 0 := by
  unfold lnd rat; rw [Matrix.GeneralLinearGroup.map_det]; exact L.rat _

theorem ideleLogNorm_prod (L : IdeleLogNormProperties k) {ι : Type} (s : Finset ι) (t : ι → (Ad k)ˣ) : ln (∏ i ∈ s, t i) = ∑ i ∈ s, ln (t i) := by
  induction s using Finset.induction_on with
  | empty =>
    have := L.mul 1 1
    rw [mul_one] at this
    simpa using this
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, L.mul, ih]

theorem logNormDet_diagonal_real (L : IdeleLogNormProperties k) (hm : ReductionTheory.MatApi (Ad k) m) (x : Fin m → ℝ) : lnd (dg (fun i => zr k (x i)) : G k m) = ∑ i, x i := by
  unfold lnd; rw [hm.dg.2.1, ideleLogNorm_prod L]; exact Finset.sum_congr rfl fun i _ => (L.zr (x i)).1

theorem exists_hh_le_of_isCompact (Ht : AdelicHeightRules k m) {K : Set (G k m)} (cK : IsCompact K) : ∃ H : ℝ, 1 ≤ H ∧ ∀ y ∈ K, hh y ≤ H := by
  obtain ⟨H, hH⟩ := (cK.image Ht.cont).bddAbove
  exact ⟨max 1 H, le_max_left _ _, fun y hy => (hH ⟨y, hy, rfl⟩).trans (le_max_right _ _)⟩

variable [AdeleTopologyProperties k]

theorem part1 (Ht : AdelicHeightRules k m) {α : G k m → ℝ} (ca : Continuous α) (sa : HasCompactSupport α) (pa : ∀ y, 0 ≤ α y) {F : G k m → ℂ}
    {r : ℕ} {C : ℝ} (hF : ∀ g, ‖F g‖ ≤ C * hh g ^ r) : ∃ C1, 0 ≤ C1 ∧ ∀ g, ‖cv α F g‖ ≤ C1 * hh g ^ r := by
  have hi : Integrable (fun y => α y * hh y ^ r) (Measure.haar : Measure (G k m)) :=
    (ca.mul (Ht.cont.pow r)).integrable_of_hasCompactSupport sa.mul_right
  have h0 : ∀ g : G k m, 0 ≤ hh g := fun g => zero_le_one.trans (Ht.one g).1
  refine ⟨|C| * ∫ y, α y * hh y ^ r ∂Measure.haar, mul_nonneg (abs_nonneg _) (integral_nonneg fun y => mul_nonneg (pa y) (pow_nonneg (h0 y) r)),
    fun g => ?_⟩
  refine (norm_integral_le_of_norm_le (hi.const_mul (|C| * hh g ^ r)) (Eventually.of_forall fun y => ?_)).trans_eq ?_
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pa y)]
    calc α y * ‖F (g * y)‖ ≤ α y * (|C| * (hh g * hh y) ^ r) := by
          refine mul_le_mul_of_nonneg_left ((hF _).trans ?_) (pa y)
          exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (h0 _) ((Ht.one g).2.2.2 y) r) (pow_nonneg (h0 _) r) (abs_nonneg _)
      _ = _ := by rw [mul_pow]; ring
  · rw [integral_const_mul]; ring

theorem lintegral_compact_translate_le (Ht : AdelicHeightRules k m) {F : G k m → ℂ} {r : ℕ} {C : ℝ} (hF : ∀ g, ‖F g‖ ≤ C * hh g ^ r) {K : Set (G k m)} (cK : IsCompact K)
    {H : ℝ} (H0 : 0 ≤ H) (hH : ∀ y ∈ K, hh y ≤ H) (t : G k m) :
    ∫⁻ y in K, ‖F (t * y)‖ₑ ∂Measure.haar ≤ ENNReal.ofReal (|C| * H ^ r * ((Measure.haar : Measure (G k m)) K).toReal * hh t ^ r) := by
  have h0 : ∀ g : G k m, 0 ≤ hh g := fun g => zero_le_one.trans (Ht.one g).1
  have hv : (Measure.haar : Measure (G k m)) K ≠ ⊤ := cK.measure_lt_top.ne
  refine (setLIntegral_mono' (g := fun _ => ENNReal.ofReal (|C| * H ^ r * hh t ^ r)) cK.isClosed.measurableSet fun y hy => ?_).trans_eq ?_
  · rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ((hF _).trans ?_)
    calc C * hh (t * y) ^ r ≤ |C| * (hh t * H) ^ r := by
          refine mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (h0 _) (((Ht.one t).2.2.2 y).trans ?_) r) (pow_nonneg (h0 _) r) (abs_nonneg _)
          exact mul_le_mul_of_nonneg_left (hH y hy) (h0 t)
      _ = _ := by rw [mul_pow]; ring
  · rw [setLIntegral_const, ← ENNReal.ofReal_toReal hv, ← ENNReal.ofReal_mul (by
      have := pow_nonneg (h0 t) r
      positivity), ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    congr 1; ring
end

end GeneralLinearForms.GodementJacquet.DiagonalGrowthBound
