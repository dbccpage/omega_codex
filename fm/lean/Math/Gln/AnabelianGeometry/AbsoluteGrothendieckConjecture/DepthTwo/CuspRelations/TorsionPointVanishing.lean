import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.EvaluationOfMinors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.PadicLogarithm.LogMul
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.PadicLogarithm.Convergence

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SenOperatorDepthTwo.D AbsoluteGrothendieck.SenOperatorDepthTwo.E MvPowerSeries
  Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem coeff_logOneAddX {h : ℕ} (i : Fin h) (M : Fin h →₀ ℕ) :
    coeff M (logOneAddXPadicComplex p i) = if M = Finsupp.single i (M i) ∧ 0 < M i then
      (-1 : ℂ_[p]) ^ (M i + 1) / (M i : ℂ_[p]) else 0 := rfl

theorem finsupp_eq_single_apply_iff {h : ℕ} (i : Fin h) (t : Fin h →₀ ℕ) :
    t = Finsupp.single i (t i) ↔ ∀ m, m ≠ i → t m = 0 := by
  constructor
  · intro ht m hm
    rw [ht, Finsupp.single_apply, if_neg (Ne.symm hm)]
  · intro ht
    ext m
    by_cases hm : m = i
    · subst hm
      rw [Finsupp.single_eq_same]
    · rw [Finsupp.single_apply, if_neg (Ne.symm hm), ht m hm]

theorem smul_mem_tateAlgebraEqualRadius {h : ℕ} {r : ℝ} (a : ℂ_[p]) {f : MvPowerSeries (Fin h) ℂ_[p]}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h r) : a • f ∈ tateAlgebraEqualRadius ℂ_[p] h r := by
  rw [MvPowerSeries.smul_eq_C_mul]
  exact (tateAlgebraEqualRadius ℂ_[p] h r).mul_mem (MvPowerSeries.isRestricted_C _ _) hf

theorem logOneAddX_mem_tateAlgebra {h : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (i : Fin h) :
    logOneAddXPadicComplex p i ∈ tateAlgebraEqualRadius ℂ_[p] h r := by
  show IsRestricted (fun _ : Fin h => r) (logOneAddXPadicComplex p i)
  unfold IsRestricted
  set G : (Fin h →₀ ℕ) → ℝ := fun t =>
    ‖coeff t (logOneAddXPadicComplex p i)‖ * t.prod ((fun _ : Fin h => r) · ^ ·) with hG
  have hval : ∀ n : ℕ, G (Finsupp.single i n) = ‖logOneAddCoeff p n‖ * r ^ n := by
    intro n
    simp only [hG, coeff_logOneAddX, Finsupp.single_eq_same, true_and, logOneAddCoeff]
    rw [Finsupp.prod_single_index (by simp)]
    rcases n with _ | n <;> simp
  have hg : Tendsto (fun n : ℕ => G (Finsupp.single i n)) cofinite (𝓝 0) := by
    rw [Nat.cofinite_eq_atTop]
    refine squeeze_zero (fun n => by rw [hval]; exact mul_nonneg (norm_nonneg _) (pow_nonneg hr0 n))
      (fun n => ?_) (tendsto_self_mul_const_pow_of_lt_one hr0 hr1)
    rw [hval]
    exact mul_le_mul_of_nonneg_right (norm_logOneAddCoeff_le n) (pow_nonneg hr0 n)
  rw [Filter.tendsto_def] at hg ⊢
  intro s hs
  have h1 := hg s hs
  rw [Filter.mem_cofinite] at h1 ⊢
  refine (h1.image (Finsupp.single i)).subset fun t ht => ?_
  have h0 : G t ≠ 0 := fun h0 => ht (show G t ∈ s by rw [h0]; exact mem_of_mem_nhds hs)
  have hc : coeff t (logOneAddXPadicComplex p i) ≠ 0 := fun hc => h0 (by rw [hG]; simp only; rw [hc, norm_zero, zero_mul])
  rw [coeff_logOneAddX] at hc
  have ht' : t = Finsupp.single i (t i) := by
    by_contra hne
    exact hc (if_neg fun hh => hne hh.1)
  refine ⟨t i, ?_, ht'.symm⟩
  show G (Finsupp.single i (t i)) ∉ s
  rw [← ht']
  exact ht

theorem evalCpPowerSeries_logOneAddX {h : ℕ} (i : Fin h) (z : Fin h → ℂ_[p]) (hz : ‖z i‖ < 1) :
    evalCpPowerSeries p z (logOneAddXPadicComplex p i) = padicLogSeries p (1 + z i) := by
  rw [padicLogSeries_eq (p := p) (by rwa [add_sub_cancel_left])]
  unfold evalCpPowerSeries
  have hs : Function.support (fun M : Fin h →₀ ℕ => coeff M (logOneAddXPadicComplex p i) * ∏ k, z k ^ M k) ⊆
      Set.range (Finsupp.single i) := by
    intro M hM
    have hc : coeff M (logOneAddXPadicComplex p i) ≠ 0 := fun hc => hM (by simp only; rw [hc, zero_mul])
    rw [coeff_logOneAddX] at hc
    by_contra hne
    exact hc (if_neg fun hh => hne ⟨M i, hh.1.symm⟩)
  rw [← (Finsupp.single_injective i).tsum_eq hs]
  refine tsum_congr fun n => ?_
  rw [add_sub_cancel_left]
  congr 1
  · simp only [coeff_logOneAddX, Finsupp.single_eq_same, true_and, logOneAddCoeff]
    rcases n with _ | n <;> simp
  · rw [Finset.prod_eq_single i (fun b _ hb => by rw [Finsupp.single_apply, if_neg (Ne.symm hb),
      pow_zero]) (fun hi => absurd (Finset.mem_univ i) hi), Finsupp.single_eq_same]

theorem log_tors (k : ℕ) {t : ℂ_[p]} (ht : (1 + t) ^ (p ^ k) = 1) :
    padicLogSeries p (1 + t) = 0 := by
  have hlt : ∀ w : ℂ_[p], (1 + w) ^ (p ^ k) = 1 → ‖w‖ < 1 := fun w hw =>
    (torsion_norm_le_levelRadius_of_one_add_pow_eq_one p k w hw).trans_lt (torsionRadius_lt_one (p := p) k)
  have hpow : ∀ n : ℕ, ‖(1 + t) ^ n - 1‖ < 1 := fun n => hlt _ (by
    have e : (1 : ℂ_[p]) + ((1 + t) ^ n - 1) = (1 + t) ^ n := by ring
    rw [e, ← pow_mul, mul_comm, pow_mul, ht, one_pow])
  have hlog1 : padicLogSeries p 1 = 0 := by simp [padicLogSeries]
  have hmul : ∀ n : ℕ, padicLogSeries p ((1 + t) ^ n) = n * padicLogSeries p (1 + t) := by
    intro n
    induction n with
    | zero => simp [hlog1]
    | succ n ih =>
      rw [pow_succ, LogMul_thm (p := p) _ _ (hpow n) (by simpa using hpow 1), ih]
      push_cast
      ring
  have h1 := hmul (p ^ k)
  rw [ht, hlog1] at h1
  have hp0 : ((p ^ k : ℕ) : ℂ_[p]) ≠ 0 := by
    exact_mod_cast pow_ne_zero k (Fact.out : p.Prime).ne_zero
  exact (mul_eq_zero.mp h1.symm).resolve_left hp0

theorem invariantDerivation_logOneAddX_of_ne {h : ℕ} {i m : Fin h} (hmi : m ≠ i) : invariantDerivationPadicComplex p m (logOneAddXPadicComplex p i) = 0 := by
  have hd : powerSeriesPartialDeriv m (logOneAddXPadicComplex p i) = 0 := by
    ext M
    rw [powerSeriesPartialDeriv, coeff_pderiv, map_zero, coeff_logOneAddX, if_neg, zero_mul]
    rintro ⟨h1, -⟩
    have h2 := DFunLike.congr_fun h1 m
    simp [Finsupp.single_apply, Ne.symm hmi] at h2
  rw [invariantDerivationPadicComplex, hd, mul_zero]

theorem coeff_partialDeriv_logOneAddX {h : ℕ} (i : Fin h) (M : Fin h →₀ ℕ) :
    coeff M (powerSeriesPartialDeriv i (logOneAddXPadicComplex p i)) =
      if M = Finsupp.single i (M i) then (-1 : ℂ_[p]) ^ (M i) else 0 := by
  rw [powerSeriesPartialDeriv, coeff_pderiv, coeff_logOneAddX]
  have hi : (M + Finsupp.single i 1 : Fin h →₀ ℕ) i = M i + 1 := by simp
  have hiff : M + Finsupp.single i 1 = Finsupp.single i ((M + Finsupp.single i 1 : Fin h →₀ ℕ) i) ↔
      M = Finsupp.single i (M i) := by
    rw [finsupp_eq_single_apply_iff, finsupp_eq_single_apply_iff]
    refine forall_congr' fun m => imp_congr_right fun hm => ?_
    simp [Finsupp.single_apply, Ne.symm hm]
  by_cases hM : M = Finsupp.single i (M i)
  · rw [if_pos ⟨hiff.2 hM, by rw [hi]; omega⟩, if_pos hM, hi]
    have hne : ((M i : ℂ_[p]) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (M i)
    push_cast
    rw [div_mul_cancel₀ _ hne]
    ring
  · rw [if_neg fun hh => hM (hiff.1 hh.1), if_neg hM, zero_mul]

theorem invariantDerivation_logOneAddX_self {h : ℕ} (i : Fin h) : invariantDerivationPadicComplex p i (logOneAddXPadicComplex p i) = 1 := by
  ext M
  have hX : (X i : MvPowerSeries (Fin h) ℂ_[p]) = monomial (Finsupp.single i 1) 1 := rfl
  rw [invariantDerivationPadicComplex, add_mul, one_mul, map_add, hX, coeff_monomial_mul, coeff_partialDeriv_logOneAddX,
    coeff_partialDeriv_logOneAddX, coeff_one]
  have hsub : ∀ m, m ≠ i → (M - Finsupp.single i 1 : Fin h →₀ ℕ) m = M m := fun m hm => by
    simp [Finsupp.single_apply, Ne.symm hm]
  by_cases h0 : M = 0
  · subst h0
    simp
  rw [if_neg h0]
  by_cases hM : M = Finsupp.single i (M i)
  · have hMi : 1 ≤ M i := by
      rcases Nat.eq_zero_or_pos (M i) with h1 | h1
      · exact absurd (hM.trans (by rw [h1, Finsupp.single_zero])) h0
      · exact h1
    have hle : Finsupp.single i 1 ≤ M := Finsupp.single_le_iff.2 hMi
    have hM' : M - Finsupp.single i 1 = Finsupp.single i ((M - Finsupp.single i 1 : Fin h →₀ ℕ) i) := by
      rw [finsupp_eq_single_apply_iff] at hM ⊢
      intro m hm
      rw [hsub m hm]
      exact hM m hm
    have hMi' : (M - Finsupp.single i 1 : Fin h →₀ ℕ) i = M i - 1 := by simp
    rw [if_pos hM, if_pos hle, if_pos hM', hMi', one_mul]
    obtain ⟨n, hn⟩ : ∃ n, M i = n + 1 := ⟨M i - 1, by omega⟩
    rw [hn, Nat.add_sub_cancel]
    ring
  · rw [if_neg hM]
    split_ifs with hle hM'
    · exfalso
      apply hM
      rw [finsupp_eq_single_apply_iff] at hM' ⊢
      intro m hm
      rw [← hsub m hm]
      exact hM' m hm
    · simp
    · simp

theorem directionalDerivation_logOneAddX {h : ℕ} (y : Fin h → ℂ_[p]) (i : Fin h) :
    directionalDerivation p y (logOneAddXPadicComplex p i) = y i • 1 := by
  unfold directionalDerivation
  rw [Finset.sum_eq_single i (fun m _ hm => by rw [invariantDerivation_logOneAddX_of_ne p hm, smul_zero])
    (fun hi => absurd (Finset.mem_univ i) hi), invariantDerivation_logOneAddX_self]

theorem directionalDerivation_finset_sum {h : ℕ} (y : Fin h → ℂ_[p]) {ι : Type*} (s : Finset ι)
    (g : ι → MvPowerSeries (Fin h) ℂ_[p]) :
    directionalDerivation p y (∑ i ∈ s, g i) = ∑ i ∈ s, directionalDerivation p y (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, directionalDerivation_zero₂]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, directionalDerivation_add₂, ih]

theorem directionalDerivation_smul {h : ℕ} (y : Fin h → ℂ_[p]) (a : ℂ_[p])
    (g : MvPowerSeries (Fin h) ℂ_[p]) : directionalDerivation p y (a • g) = a • directionalDerivation p y g := by
  unfold directionalDerivation invariantDerivationPadicComplex
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [(powerSeriesPartialDeriv m).map_smul, mul_smul_comm, smul_comm]

theorem evalCpPowerSeries_smul {h : ℕ} (z : Fin h → ℂ_[p]) (a : ℂ_[p])
    (f : MvPowerSeries (Fin h) ℂ_[p]) : evalCpPowerSeries p z (a • f) = a * evalCpPowerSeries p z f := by
  unfold evalCpPowerSeries
  rw [← tsum_mul_left]
  exact tsum_congr fun M => by rw [coeff_smul, mul_assoc]

theorem evalCpPowerSeries_sum {h : ℕ} {z : Fin h → ℂ_[p]} {r : ℝ} (hz : ∀ k, ‖z k‖ ≤ r) {ι : Type*}
    (s : Finset ι) (f : ι → MvPowerSeries (Fin h) ℂ_[p])
    (hf : ∀ i ∈ s, f i ∈ tateAlgebraEqualRadius ℂ_[p] h r) :
    (∑ i ∈ s, f i) ∈ tateAlgebraEqualRadius ℂ_[p] h r ∧
      evalCpPowerSeries p z (∑ i ∈ s, f i) = ∑ i ∈ s, evalCpPowerSeries p z (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact ⟨(tateAlgebraEqualRadius ℂ_[p] h r).zero_mem, evalCpPowerSeries_zero p z⟩
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨(tateAlgebraEqualRadius ℂ_[p] h r).add_mem h1 h2.1, by rw [evalCpPowerSeries_add p hz h1 h2.1, h2.2]⟩

theorem ev_sum2 {h : ℕ} {z : Fin h → ℂ_[p]} {r : ℝ} (hz : ∀ k, ‖z k‖ ≤ r)
    (g : Fin h → Fin h → MvPowerSeries (Fin h) ℂ_[p]) (hg : ∀ i j, g i j ∈ tateAlgebraEqualRadius ℂ_[p] h r) :
    evalCpPowerSeries p z (∑ i, ∑ j, g i j) = ∑ i, ∑ j, evalCpPowerSeries p z (g i j) := by
  rw [(evalCpPowerSeries_sum p hz (s := Finset.univ) (f := fun i => ∑ j, g i j)
    fun i _ => (evalCpPowerSeries_sum p hz (s := Finset.univ) (f := g i) fun j _ => hg i j).1).2]
  exact Finset.sum_congr rfl fun i _ =>
    (evalCpPowerSeries_sum p hz (s := Finset.univ) (f := g i) fun j _ => hg i j).2

theorem logDerivationVanishesAtTorsion_holds : logDerivationVanishesAtTorsion p := by
  intro h k P y f hf hyP z hz
  have hr : 0 < torsionPointRadius p k := torsionRadius_pos (p := p) k
  have hr1 : torsionPointRadius p k < 1 := torsionRadius_lt_one (p := p) k
  have hzr : ∀ l, ‖z l‖ ≤ torsionPointRadius p k := fun l => torsion_norm_le_levelRadius_of_one_add_pow_eq_one p k (z l) (hz l)
  have hL : ∀ i, logOneAddXPadicComplex p i ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k) := fun i =>
    logOneAddX_mem_tateAlgebra p hr.le hr1 i
  have hV : ∀ j, invariantDerivationPadicComplex p j f ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k) := fun j =>
    (tateAlgebraEqualRadius ℂ_[p] h _).mul_mem
      ((tateAlgebraEqualRadius ℂ_[p] h _).add_mem (tateAlgebraEqualRadius ℂ_[p] h _).one_mem (tate_X p _ j))
      (tate_d p hr j hf)
  have hDV : ∀ j, directionalDerivation p y (invariantDerivationPadicComplex p j f) ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k) := fun j =>
    directionalDerivation_mem_tateAlgebra₂ p hr y (hV j)
  have h1m : ∀ i, y i • (1 : MvPowerSeries (Fin h) ℂ_[p]) ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k) :=
    fun i => smul_mem_tateAlgebraEqualRadius p _ (tateAlgebraEqualRadius ℂ_[p] h _).one_mem
  have hL0 : ∀ i, evalCpPowerSeries p z (logOneAddXPadicComplex p i) = 0 := fun i => by
    rw [evalCpPowerSeries_logOneAddX p i z ((hzr i).trans_lt hr1)]
    exact log_tors p k (hz i)
  constructor
  · unfold logDerivation
    rw [ev_sum2 p hzr (fun i j => P i j • (logOneAddXPadicComplex p i * invariantDerivationPadicComplex p j f))
      fun i j => smul_mem_tateAlgebraEqualRadius p _ ((tateAlgebraEqualRadius ℂ_[p] h _).mul_mem (hL i) (hV j))]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    rw [evalCpPowerSeries_smul, evalCpPowerSeries_mul p hzr (hL i) (hV j), hL0 i, zero_mul, mul_zero]
  · have hE : directionalDerivation p y (logDerivation p P f) = ∑ i, ∑ j, P i j •
        (logOneAddXPadicComplex p i * directionalDerivation p y (invariantDerivationPadicComplex p j f) + invariantDerivationPadicComplex p j f * (y i • 1)) := by
      unfold logDerivation
      rw [directionalDerivation_finset_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [directionalDerivation_finset_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [directionalDerivation_smul, directionalDerivation_leibniz, directionalDerivation_logOneAddX]
    have hinner : ∀ i j, evalCpPowerSeries p z (P i j •
        (logOneAddXPadicComplex p i * directionalDerivation p y (invariantDerivationPadicComplex p j f) + invariantDerivationPadicComplex p j f * (y i • 1))) =
        y i * P i j * evalCpPowerSeries p z (invariantDerivationPadicComplex p j f) := fun i j => by
      rw [evalCpPowerSeries_smul, evalCpPowerSeries_add p hzr ((tateAlgebraEqualRadius ℂ_[p] h _).mul_mem (hL i) (hDV j))
          ((tateAlgebraEqualRadius ℂ_[p] h _).mul_mem (hV j) (h1m i)),
        evalCpPowerSeries_mul p hzr (hL i) (hDV j), evalCpPowerSeries_mul p hzr (hV j) (h1m i), hL0 i,
        evalCpPowerSeries_smul, evalCpPowerSeries_one]
      ring
    rw [hE, ev_sum2 p hzr (fun i j => P i j •
        (logOneAddXPadicComplex p i * directionalDerivation p y (invariantDerivationPadicComplex p j f) + invariantDerivationPadicComplex p j f * (y i • 1)))
      fun i j => smul_mem_tateAlgebraEqualRadius p _ ((tateAlgebraEqualRadius ℂ_[p] h _).add_mem
        ((tateAlgebraEqualRadius ℂ_[p] h _).mul_mem (hL i) (hDV j))
        ((tateAlgebraEqualRadius ℂ_[p] h _).mul_mem (hV j) (h1m i)))]
    simp only [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.sum_mul, hyP j, zero_mul]

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Core
