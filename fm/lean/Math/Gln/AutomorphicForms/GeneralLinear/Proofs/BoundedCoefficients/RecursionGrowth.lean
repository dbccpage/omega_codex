import Gln.AutomorphicForms.GeneralLinear.Proofs.FiniteTemperedness.TorusGrowth
import Gln.AutomorphicForms.GeneralLinear.BoundedCoefficients.OneFinitePlace

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.BoundedCoefficients_s42
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.ShiftSequenceGrowth GeneralLinearForms.Proofs₂.FiniteTemperedness_rec GeneralLinearForms.Proofs₂.FiniteTemperedness_42
open GeneralLinearForms.Proofs₂.TorusLaurentExpansion hiding ex upper_embedding_diagonal_eq

theorem main : FiniteTemperedness.St_rec → FiniteTemperedness.RecurrenceSequenceGrowth → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef3 → MirabolicExpansion.St_co1 → EisensteinSums.MirabolicCoefficientProperties → GammaMultiplicativity.UniformWhittakerSupportBound → BoundedCoefficients.St_42 := by
  intro hr hg hb hc hm ho h1 hco hw k _ _ _ v m h ϖ t r hl hr0
  obtain ⟨d, hd⟩ := hr k v (m + 1) ϖ t hl
  obtain ⟨d', hd'⟩ := hr k v m ϖ t hl
  obtain ⟨C, hC⟩ := hw k v (m + 1) 1 ϖ t one_ne_zero hl.1 hl.2.1
  obtain ⟨ι, T, x, a, hx, -, hT⟩ := MaximalCompactMean.compactMean_eq_finite_mean_of_level (m := m) ho hb hc v hl.2.1
  let N : ℕ := m * (m * C.natAbs)
  let D : ℕ := N + ∑ i : Fin m, d * d' * (i.val + 1)
  obtain ⟨C₀, hC₀⟩ := hg D
  have hq := q_gt v
  refine ⟨-N, D, max C₀ 0 * (max 1 r ^ 2) ^ D, fun φ hφ w hw => ?_⟩
  obtain ⟨w1, w2⟩ := ms hc hm h1 hco hw
  have lo : ∀ (l : Fin m → ℤ), ∀ κ ∈ KO v m, w (up m.le_succ (dg (fun a => ϖ ^ l a) * κ)) ≠ 0 → ∀ a, -((m * C.natAbs : ℕ) : ℤ) ≤ l a := fun l κ hκ h0 a => by
    rw [map_mul, upper_embedding_diagonal_zpow hm] at h0
    have := ex_ge l (-|C|) (fun i j e => (neg_le_neg (le_abs_self C)).trans (hC w w1 (fun κ hκ e => w2 κ ⟨hκ, e⟩) _ _ (upperLeftEmbedding_mem_maximalCompact hc hm v hκ) h0 i j e)) a
    have := mul_nonneg (Int.natCast_nonneg a.val) (abs_nonneg C)
    push_cast; linarith
  refine ⟨fun l κ hκ h0 => ?_, fun φ' hφ' w' hw' he j => ?_⟩
  · have := Finset.card_nsmul_le_sum Finset.univ l _ fun a _ => lo l κ hκ h0 a
    simpa [N] using this
  obtain ⟨-, w2'⟩ := ms hc hm h1 hco hw'
  let F : (Fin m → ℤ) → ℂ := fun l => (q v : ℂ) ^ twoRhoPairing l * GammaMultiplicativity.mK v fun κ => w (up m.le_succ (dg (fun a => ϖ ^ l a) * κ)) * w' (dg (fun a => ϖ ^ l a) * κ)
  have hF : ∀ l, F l = (q v : ℂ) ^ twoRhoPairing l * ∑ c ∈ T, a c * (w (up m.le_succ (dg (fun a => ϖ ^ l a) * x c)) * w' (dg (fun a => ϖ ^ l a) * x c)) := fun l => by
    simp only [F]
    rw [hT _ fun κ hκ g => by rw [← mul_assoc, w2' κ hκ, map_mul, w2 _ (MaximalCompactMean.up_Kl hc hm v hκ)]]
  have rel : Rel F (AdaptedFunctions.cf v ϖ w w') := fun j => ⟨by
    refine ((Set.finite_Icc (fun _ => -((m * C.natAbs : ℕ) : ℤ)) fun _ => j + N).preimage Subtype.val_injective.injOn).subset fun l hl => ?_
    have l1 : ∀ a, -((m * C.natAbs : ℕ) : ℤ) ≤ l.1 a := by
      by_contra hn
      exact hl (mul_eq_zero_of_right _ (compactMean_eq_zero hc v fun κ hκ => mul_eq_zero_of_left (by_contra fun h0 => hn (lo _ κ hκ h0)) _))
    refine ⟨l1, fun a => ?_⟩
    have := Finset.single_le_sum (f := fun a => l.1 a + ((m * C.natAbs : ℕ) : ℤ)) (fun a _ => by have := l1 a; omega) (Finset.mem_univ a)
    rw [Finset.sum_add_distrib, l.2] at this
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Nat.cast_mul] at this
    show l.1 a ≤ j + N
    omega, rfl⟩
  have ex1 : ∀ i : Fin m, ∃ P : ℂ[X], P.Monic ∧ P.natDegree = d * d' ∧ ∀ l ∈ {l : Fin m → ℤ | ex l i.succ ≤ ex l i.castSucc}, aeval (ShiftOperator (dr m (i.val + 1))) P F l = 0 := fun i => by
    obtain ⟨p, p1, p2, p3⟩ := hd _ φ hφ (i.val + 1) (by omega) (by omega)
    obtain ⟨p', p1', p2', p3'⟩ := hd' _ φ' hφ' (i.val + 1) (by omega) (by omega)
    obtain ⟨P, P1, P2, P3⟩ := exists_recurrence_mul p p' p1 p1' ((q v : ℂ) ^ twoRhoPairing (dr m (i.val + 1)))
    refine ⟨P, P1, by rw [P2, p2, p2'], fun l hl => ?_⟩
    have l1 : ∀ a b : Fin (m + 1), a.val + 1 = i.val + 1 → b.val = i.val + 1 → ex l b ≤ ex l a := fun a b e1 e2 => by
      rwa [show a = i.castSucc from Fin.ext (by simpa using e1), show b = i.succ from Fin.ext e2]
    have z : ∀ c ∈ T, _ := fun c hc' => congrFun (P3 _ _ (line hm ϖ p2 (p3 1 (Or.inl rfl) w hw _ (upperLeftEmbedding_mem_maximalCompact hc hm v (hx c hc'))) _ l1)
      (line hm ϖ p2' (p3' (-1) (Or.inr rfl) w' hw' _ (hx c hc')) l fun a b e1 e2 => by simpa [ex] using l1 a.castSucc b.castSucc e1 e2)) 0
    have rh : ∀ j : ℕ, (q v : ℂ) ^ twoRhoPairing (l + j • dr m (i.val + 1)) = (q v : ℂ) ^ twoRhoPairing l * ((q v : ℂ) ^ twoRhoPairing (dr m (i.val + 1))) ^ j := fun j => by
      rw [← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ (by exact_mod_cast (by linarith : q v ≠ 0))]
      congr 1
      simp only [twoRhoPairing, Finset.sum_mul, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply]
      exact Finset.sum_congr rfl fun _ _ => by rw [nsmul_eq_mul]; ring
    rw [aeval_shiftOperator_apply]
    simp only [hF, rh, map_mul, upper_embedding_diagonal_zpow hm, ex_add l (show i.val + 1 ≤ m from i.2), Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun c hc' => ?_
    have := z c hc'
    rw [ev_sh P le_rfl, Pi.zero_apply] at this
    rw [← mul_zero ((q v : ℂ) ^ twoRhoPairing l * a c), ← this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [zero_add]; ring
  choose P P1 P2 P3 using ex1
  have mo : (∏ i : Fin m, expand ℂ (i.val + 1) (P i)).Monic := monic_prod_of_monic _ _ fun i _ => (P1 i).expand i.val.succ_pos
  have dQ : (X ^ N * ∏ i : Fin m, expand ℂ (i.val + 1) (P i)).natDegree = D := by
    rw [(monic_X_pow N).natDegree_mul mo, natDegree_X_pow, natDegree_prod_of_monic _ _ fun i _ => (P1 i).expand i.val.succ_pos]
    simp only [natDegree_expand, P2, D]
  have := hC₀ r (AdaptedFunctions.cf v ϖ w w') (-N) _ hr0 ((monic_X_pow N).mul mo) dQ (fun j hj => by
    have := multi rel (fun i : Fin m => dr m (i.val + 1)) (fun i => i.val + 1) (fun i => sum_indicator_direction_eq i.2) _ (fun a b l hl => by
      have := ex_add l (show b.val + 1 ≤ m from b.2) 1
      rw [one_smul, one_smul] at this
      have hl : ex l a.succ ≤ ex l a.castSucc := hl
      show ex _ _ ≤ ex _ _
      simp only [this, dr, Pi.add_apply, Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> omega) P P3 Finset.univ (j + N • 1) fun l hl => by
      by_contra hn
      have := fun a => ex_ge (-l) 1 (fun i j e => by
        obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last (x := i) (by rintro rfl; have := j.2; simp at e; omega)
        obtain rfl : j = i.succ := Fin.ext e.symm
        have : ¬ ex l i.succ ≤ ex l i.castSucc := fun h => hn ⟨i, Finset.mem_univ _, h⟩
        have n1 : ∀ a, ex (-l) a = -ex l a := fun a => by simp only [ex]; split_ifs <;> simp
        rw [n1, n1]; omega) a
      have : ∑ a, l a < 0 := Finset.sum_neg (fun a _ => by have := this a; have := a.2; simp only [Pi.neg_apply] at *; omega) ⟨⟨0, h⟩, Finset.mem_univ _⟩
      simp at hl; omega
    have e := aeval_shiftOperator_apply (1 : ℤ) (X ^ N * ∏ i : Fin m, expand ℂ (i.val + 1) (P i)) (AdaptedFunctions.cf v ϖ w w') j
    rw [dQ, map_mul, aeval_X_pow, shiftOperator_pow] at e
    simp only [nsmul_one] at e this
    exact e.symm.trans this) he j
  have sq : ∀ (y : ℝ) (i : ℕ), (y * r ^ i) ^ 2 = y ^ 2 * r ^ (2 * i) := fun y i => by ring
  simp only [sq] at this
  refine this.trans ?_
  rw [mul_right_comm _ ((max 1 r ^ 2) ^ D), mul_assoc _ ((max 1 r ^ 2) ^ D), mul_comm ((max 1 r ^ 2) ^ D), Finset.sum_mul]
  refine mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity) (by positivity)
  rw [pow_mul]
  exact (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ hr0.le (le_max_right 1 r) 2) i).trans (pow_le_pow_right₀ (one_le_pow₀ (le_max_left 1 r)) (Finset.mem_range.1 hi).le)

end GeneralLinearForms.Proofs₂.BoundedCoefficients_s42
