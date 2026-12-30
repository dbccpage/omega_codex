import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.SmallSeriesIdeals

namespace AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Comp AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries Filter Topology Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {h : ℕ}

abbrev padicIntToPadic (p : ℕ) [Fact p.Prime] : ℤ_[p] →+* ℚ_[p] := PadicInt.Coe.ringHom

theorem padicIntToPadic_inj : Function.Injective (padicIntToPadic p) := fun _ _ hh => Subtype.ext hh

theorem padicBinomialPow_add_eq_mul (j : Fin h) (a b : ℤ_[p]) :
    onePlusXPadicPow p j (a + b) = onePlusXPadicPow p j a * onePlusXPadicPow p j b := by
  apply mvPowerSeries_map_injective padicIntToPadic_inj
  rw [map_mul, map_padicBinomialPow_eq_subst, map_padicBinomialPow_eq_subst, map_padicBinomialPow_eq_subst]
  exact binomialPowerOver_add _ j a b

theorem padicBinomialPow_natCast (j : Fin h) (n : ℕ) : onePlusXPadicPow p j (n : ℤ_[p]) = (1 + X j) ^ n := by
  apply mvPowerSeries_map_injective padicIntToPadic_inj
  rw [map_padicBinomialPow_eq_subst, padicBinomialSeries_natCast_eq_pow, map_pow, map_add, map_one, map_X,
    subst_pow (hasSubst_const_X j), subst_add (hasSubst_const_X j), subst_X (hasSubst_const_X j),
    mvPowerSeries_subst_one (hasSubst_const_X j)]

theorem padicBinomialPow_zero_eq_one (j : Fin h) : onePlusXPadicPow p j 0 = 1 := by
  simpa using padicBinomialPow_natCast (p := p) j 0

theorem padicBinomialPow_one_eq_one_add_X (j : Fin h) : onePlusXPadicPow p j 1 = 1 + X j := by
  simpa using padicBinomialPow_natCast (p := p) j 1

theorem padicBinomialPow_p_pow_mul (j : Fin h) (K : ℕ) (b : ℤ_[p]) :
    onePlusXPadicPow p j ((p : ℤ_[p]) ^ K * b) =
      subst (fun _ : Fin 1 => ((1 + X j) ^ (p ^ K) - 1 : padicIntMvPowerSeries p h)) (padicBinomialSeries₂ (RingHom.id ℤ_[p]) b) := by
  have hQ : constantCoeff ((1 + X j) ^ (p ^ K) - 1 : padicIntMvPowerSeries p h) = 0 := by simp
  apply mvPowerSeries_map_injective padicIntToPadic_inj
  rw [map_padicBinomialPow_eq_subst, MvPowerSeries.map_subst (hasSubst_one_of hQ)]
  have hb : MvPowerSeries.map (padicIntToPadic p) (padicBinomialSeries₂ (RingHom.id ℤ_[p]) b) = padicBinomialSeries₂ (padicIntToPadic p) b := by
    ext I; simp [coeff_map, coeff_padicBinomialSeries]
  rw [hb, mul_comm, ← subst_padicBinomialSeries]
  have e1 : padicBinomialSeries₂ (padicIntToPadic p) ((p : ℤ_[p]) ^ K) = (1 + X 0) ^ (p ^ K) := by
    rw [show ((p : ℤ_[p]) ^ K) = ((p ^ K : ℕ) : ℤ_[p]) by push_cast; rfl, padicBinomialSeries_natCast_eq_pow]
  rw [e1, subst_comp_subst_apply (hasSubst_one_of (by simp)) (hasSubst_const_X j)]
  congr 1
  funext _
  rw [map_sub, map_pow, map_add, map_one, map_X, subst_sub (hasSubst_const_X j),
    subst_pow (hasSubst_const_X j), subst_add (hasSubst_const_X j), subst_X (hasSubst_const_X j),
    mvPowerSeries_subst_one (hasSubst_const_X j)]

theorem smallSeriesIdeal_ppow (j : Fin h) (K : ℕ) :
    ((1 + X j) ^ (p ^ K) - 1 : padicIntMvPowerSeries p h) ∈ smallSeriesIdeal p (K + 1) 0 := by
  induction K with
  | zero => simpa using smallSeriesIdeal_shift (smallSeriesIdeal_X (p := p) j)
  | succ K ih =>
    set Q : padicIntMvPowerSeries p h := (1 + X j) ^ (p ^ K) - 1 with hQ
    have e : ((1 + X j) ^ (p ^ (K + 1)) - 1 : padicIntMvPowerSeries p h) = (1 + Q) ^ p - 1 := by
      rw [hQ, pow_succ, pow_mul]; ring
    have e2 : (1 + Q) ^ p - 1 =
        ∑ m ∈ Finset.range p, Q ^ (m + 1) * ((p.choose (m + 1) : ℕ) : padicIntMvPowerSeries p h) := by
      rw [add_comm, add_pow, Finset.sum_range_succ']
      simp
    rw [e, e2]
    refine Ideal.sum_mem _ fun m hm => ?_
    rw [Finset.mem_range] at hm
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    rcases lt_or_ge (m + 1) p with hlt | hge
    · have hdvd : p ∣ p.choose (m + 1) :=
        (Fact.out : p.Prime).dvd_choose_self (by omega) hlt
      obtain ⟨c, hc⟩ := hdvd
      rw [hc, Nat.cast_mul, show ((p : ℕ) : padicIntMvPowerSeries p h) = C (p : ℤ_[p]) by simp,
        mul_comm (C (p : ℤ_[p])) (c : padicIntMvPowerSeries p h), ← mul_assoc]
      have h1 : Q ^ (m + 1) ∈ smallSeriesIdeal p (K + 1) 0 := by
        rw [pow_succ]
        exact Ideal.mul_mem_left _ _ ih
      have := smallSeriesIdeal_mul (Ideal.mul_mem_right (c : padicIntMvPowerSeries p h) _ h1) (smallSeriesIdeal_p (p := p) (h := h))
      simpa using this
    · have hmp : m + 1 = p := by omega
      rw [hmp, Nat.choose_self, Nat.cast_one, mul_one]
      have := smallSeriesIdeal_pow ih p
      refine smallSeriesIdeal_mono ?_ (le_refl _) (by simpa using this)
      nlinarith

theorem smallSeriesIdeal_subst {m K : ℕ} (Q : Fin m → padicIntMvPowerSeries p h) (hQ0 : ∀ k, constantCoeff (Q k) = 0)
    (hQ : ∀ k, Q k ∈ smallSeriesIdeal p K 0) (G : MvPowerSeries (Fin m) ℤ_[p]) (hG : constantCoeff G = 0) :
    subst Q G ∈ smallSeriesIdeal p K 0 := by
  intro L
  have e := coeff_mul_subst 1 G Q hQ0 L
  simp only [one_mul] at e
  have hterm : ∀ N ∈ exponentBoxIic L.degree,
      coeff N G * coeff L (∏ k, Q k ^ N k) ∈ {z : ℤ_[p] | ‖z‖ ≤ (p : ℝ) ^ ((L.degree : ℤ) - 0 - K)} := by
    intro N _
    show ‖coeff N G * coeff L (∏ k, Q k ^ N k)‖ ≤ _
    by_cases hN : N = 0
    · rw [hN, coeff_zero_eq_constantCoeff_apply, hG, zero_mul, norm_zero]
      exact natCast_prime_zpow_nonneg _
    · obtain ⟨k, hk⟩ : ∃ k, N k ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hN (Finsupp.ext hc)
      have hmem : ∏ l, Q l ^ N l ∈ smallSeriesIdeal p K 0 := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
        refine Ideal.mul_mem_right _ _ ?_
        obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hk
        rw [hn, pow_succ]
        exact Ideal.mul_mem_left _ _ (hQ k)
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans (hmem L).2
  refine ⟨fun hL => absurd hL (Nat.not_lt_zero _), ?_⟩
  rw [e]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (natCast_prime_zpow_nonneg _) hterm

theorem padicBinomialPow_sub_one_mem_smallSeriesIdeal (j : Fin h) (K : ℕ) (b : ℤ_[p]) :
    onePlusXPadicPow p j ((p : ℤ_[p]) ^ K * b) - 1 ∈ smallSeriesIdeal p (K + 1) 0 := by
  have hQ0 : constantCoeff ((1 + X j) ^ (p ^ K) - 1 : padicIntMvPowerSeries p h) = 0 := by simp
  have hs := hasSubst_one_of hQ0
  have e : subst (fun _ : Fin 1 => ((1 + X j) ^ (p ^ K) - 1 : padicIntMvPowerSeries p h))
      (padicBinomialSeries₂ (RingHom.id ℤ_[p]) b) - 1 = subst (fun _ : Fin 1 => ((1 + X j) ^ (p ^ K) - 1 : padicIntMvPowerSeries p h))
      (padicBinomialSeries₂ (RingHom.id ℤ_[p]) b - 1) := by
    rw [subst_sub hs, mvPowerSeries_subst_one hs]
  rw [padicBinomialPow_p_pow_mul, e]
  exact smallSeriesIdeal_subst _ (fun _ => hQ0) (fun _ => smallSeriesIdeal_ppow j K) _
    (by rw [map_sub, ← coeff_zero_eq_constantCoeff_apply, coeff_padicBinomialSeries]; simp)

theorem padicBinomialPow_sub_ite_mem_smallSeriesIdeal (j : Fin h) (K : ℕ) (c : ℤ_[p]) (δ : Bool)
    (hc : (p : ℤ_[p]) ^ K ∣ c - (if δ then 1 else 0)) :
    onePlusXPadicPow p j c - (if δ then 1 + X j else 1) ∈ smallSeriesIdeal p (K + 1) 0 := by
  obtain ⟨b, hb⟩ := hc
  have hcb : c = (if δ then 1 else 0) + (p : ℤ_[p]) ^ K * b := by rw [← hb]; ring
  rw [hcb, padicBinomialPow_add_eq_mul]
  cases δ with
  | false =>
    simp only [Bool.false_eq_true, if_false, padicBinomialPow_zero_eq_one, one_mul]
    exact padicBinomialPow_sub_one_mem_smallSeriesIdeal j K b
  | true =>
    simp only [if_true, padicBinomialPow_one_eq_one_add_X]
    rw [show (1 + X j) * onePlusXPadicPow p j ((p : ℤ_[p]) ^ K * b) - (1 + X j) =
      (1 + X j) * (onePlusXPadicPow p j ((p : ℤ_[p]) ^ K * b) - 1) by ring]
    exact Ideal.mul_mem_left _ _ (padicBinomialPow_sub_one_mem_smallSeriesIdeal j K b)

theorem galoisSubstSeries_sub_X_mem_smallSeriesIdeal (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]) (σ : padicInertiaSubgroup p) (K : ℕ)
    (k : Fin h) (ha : ∀ j, (p : ℤ_[p]) ^ K ∣ a σ k j - (1 : Matrix (Fin h) (Fin h) ℤ_[p]) k j) :
    galoisSubstSeries p a σ k - X k ∈ smallSeriesIdeal p K 1 := by
  classical
  have hmem : galoisSubstSeries p a σ k - X k ∈ smallSeriesIdeal p (K + 1) 0 := by
    have e : galoisSubstSeries p a σ k - X k =
        (∏ j, onePlusXPadicPow p j (a σ k j)) - ∏ j, (if j = k then 1 + X j else 1 : padicIntMvPowerSeries p h) := by
      unfold galoisSubstSeries
      rw [Finset.prod_ite_eq' Finset.univ k (fun j => (1 + X j : padicIntMvPowerSeries p h))]
      simp only [Finset.mem_univ, if_true]
      ring
    rw [e, ← Ideal.Quotient.eq, map_prod, map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Ideal.Quotient.eq]
    have := padicBinomialPow_sub_ite_mem_smallSeriesIdeal (p := p) j K (a σ k j) (decide (j = k)) ?_
    · by_cases hjk : j = k
      · simpa [hjk] using this
      · simpa [hjk] using this
    · by_cases hjk : j = k
      · simpa [hjk, Matrix.one_apply] using ha j
      · have := ha j
        rw [Matrix.one_apply, if_neg (Ne.symm hjk)] at this
        simpa [hjk] using this
  refine smallSeriesIdeal_unshift hmem fun L hL => ?_
  have h0 : L = 0 := (Finsupp.degree_eq_zero_iff L).1 (by omega)
  rw [h0, coeff_zero_eq_constantCoeff_apply, map_sub, galoisSubstSeries_const]
  simp

theorem twistedSubstEntryCoeff_near {R : ℕ} (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (σ : padicInertiaSubgroup p) (K : ℕ)
    (hU : ∀ i j, U σ i j - (1 : Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) i j ∈ smallSeriesIdeal p K 0)
    (hP : ∀ k, galoisSubstSeries p a σ k - X k ∈ smallSeriesIdeal p K 1) (x y : Fin R × (Fin h →₀ ℕ)) :
    ‖twistedSubstEntryCoeff p a U σ x.1 y.1 x.2 y.2 - (if x = y then 1 else 0)‖ ≤
      (p : ℝ) ^ ((x.2.degree : ℤ) - y.2.degree - K) := by
  classical
  have hδ : (if x = y then (1 : ℤ_[p]) else 0) =
      coeff x.2 ((1 : Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) x.1 y.1 * ∏ k, (X k : padicIntMvPowerSeries p h) ^ y.2 k) := by
    rw [Matrix.one_apply]
    have hX : (∏ k, (X k : padicIntMvPowerSeries p h) ^ y.2 k) = monomial y.2 1 := by
      rw [← Finsupp.prod_fintype y.2 (fun k e => (X k : padicIntMvPowerSeries p h) ^ e) (fun _ => pow_zero _)]
      rw [MvPowerSeries.monomial_one_eq]
    rw [hX]
    by_cases h1 : x.1 = y.1
    · rw [if_pos h1, one_mul, coeff_monomial]
      by_cases h2 : x.2 = y.2
      · rw [if_pos h2, if_pos (Prod.ext h1 h2)]
      · rw [if_neg h2, if_neg (fun hh => h2 (congrArg Prod.snd hh))]
    · rw [if_neg h1, zero_mul, map_zero, if_neg (fun hh => h1 (congrArg Prod.fst hh))]
  unfold twistedSubstEntryCoeff
  rw [hδ, ← map_sub]
  have hPz0 : ∀ k, galoisSubstSeries p a σ k ∈ smallSeriesIdeal p 0 1 := fun k => smallSeriesIdeal_const0 (galoisSubstSeries_const a σ k)
  have hdiff := smallSeriesIdeal_prod_sub (galoisSubstSeries p a σ) X hP hPz0 (fun k => smallSeriesIdeal_X k) y.2 Finset.univ
  rw [← Finsupp.degree_eq_sum] at hdiff
  have hprod := smallSeriesIdeal_prod_pow (galoisSubstSeries p a σ) hPz0 y.2 Finset.univ
  rw [← Finsupp.degree_eq_sum] at hprod
  have e : U σ x.1 y.1 * ∏ k, galoisSubstSeries p a σ k ^ y.2 k -
      (1 : Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) x.1 y.1 * ∏ k, (X k : padicIntMvPowerSeries p h) ^ y.2 k =
      (U σ x.1 y.1 - (1 : Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) x.1 y.1) *
          ∏ k, galoisSubstSeries p a σ k ^ y.2 k +
        (1 : Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) x.1 y.1 *
          ((∏ k, galoisSubstSeries p a σ k ^ y.2 k) - ∏ k, (X k : padicIntMvPowerSeries p h) ^ y.2 k) := by ring
  have hmem : U σ x.1 y.1 * ∏ k, galoisSubstSeries p a σ k ^ y.2 k -
      (1 : Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) x.1 y.1 * ∏ k, (X k : padicIntMvPowerSeries p h) ^ y.2 k ∈
        smallSeriesIdeal p K y.2.degree := by
    rw [e]
    refine add_mem ?_ (Ideal.mul_mem_left _ _ hdiff)
    have := smallSeriesIdeal_mul (hU x.1 y.1) hprod
    simpa using this
  exact (hmem x.2).2

end

end AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator
