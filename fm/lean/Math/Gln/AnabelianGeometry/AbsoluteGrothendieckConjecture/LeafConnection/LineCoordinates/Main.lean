import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LineCoordinates.GenericRadius

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.LineCoordinates
open PowerSeries Filter Topology AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]

theorem c1_bd_recip {d e : PowerSeries CC} (hb : coeffBoundedAtRadius 1 d ‖coeff 0 d‖) (h : e * d = 1) (n : ℕ) :
    ‖coeff n e‖ * ‖coeff 0 d‖ ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hm : (n, 0) ∈ Finset.HasAntidiagonal.antidiagonal n := Finset.HasAntidiagonal.mem_antidiagonal.2 rfl
  have e1 := coeff_mul n e d
  rw [h, ← Finset.add_sum_erase _ _ hm, ← sub_eq_iff_eq_add, sub_eq_add_neg] at e1
  rw [← norm_mul, ← e1, ← mul_one ‖_‖]
  refine c1_add_le zero_le_one (by simpa using c1_bd_one (CC := CC) 1 n) ?_
  rw [norm_neg]
  refine c1_sum_le _ _ zero_le_one zero_le_one fun x hx => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hx
  have h3 := Finset.HasAntidiagonal.mem_antidiagonal.1 h2
  have h4 : x.1 < n := by
    by_contra hc
    exact h1 (Prod.ext (by simp only; omega) (by simp only; omega))
  have := hb x.2
  rw [one_pow, mul_one] at this
  rw [mul_one, norm_mul]
  exact (mul_le_mul_of_nonneg_left this (norm_nonneg _)).trans (ih _ h4)

variable [CharZero CC] {h : ℕ} {io : ℂ_[p] →+* CC} {β : Fin (0 + 1) → (Fin h → ℤ_[p]) → CC}
  {l li : PowerSeries CC}

omit [CharZero CC] in
theorem c1_max (hL : Lin io β) : ∃ a0, β 0 a0 ≠ 0 ∧ ∀ a, ‖β 0 a‖ ≤ ‖β 0 a0‖ := by
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (hL.2 0).1
  have hne : (Finset.univ : Finset (Fin h)).Nonempty := by
    by_contra hc
    exact hb (by rw [(hL.2 0).2 b, Finset.not_nonempty_iff_eq_empty.1 hc]; rfl)
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image _ (fun k => ‖β 0 (Pi.single k 1)‖) hne
  have key : ∀ a, ‖β 0 a‖ ≤ ‖β 0 (Pi.single k 1)‖ := fun a => by
    rw [(hL.2 0).2 a, ← mul_one ‖∑ _, _‖]
    refine c1_sum_le _ _ zero_le_one (norm_nonneg _) fun j hj => ?_
    rw [mul_one, norm_mul, hL.1]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hk j hj)
    rw [GaussFieldAbelConverse.zc, RingHom.comp_apply, AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicComplex_norm_algebraMap]
    exact (a j).norm_le_one
  exact ⟨_, norm_pos_iff.1 ((norm_pos_iff.2 hb).trans_le (key b)), key⟩

theorem exists_coeffBoundedAtRadius_logInverse (hL : Lin io β) (L : isLineLogarithm β l li) :
    ∃ a0, β 0 a0 ≠ 0 ∧ coeffBoundedAtRadius ((p : ℝ)⁻¹ / ‖β 0 a0‖) li 1 := by
  obtain ⟨a0, h0, hm⟩ := c1_max hL
  have hp := c1_p_one (p := p)
  have hn := norm_pos_iff.2 h0
  refine ⟨a0, h0, fun n => ?_⟩
  have := c1_cl L (z := ((p : CC) / β 0 a0) • X) (by simp) (fun a => by
    rw [← rescale_eq_subst, rescale_expSeries]
    refine coeffBoundedAtRadius_one_expSeries hL (le_trans ?_ inv_prime_le_expConvergenceRadius₃)
    rw [norm_mul, norm_div, c1_norm_p hL, div_mul_eq_mul_div, div_le_iff₀ hn]
    exact mul_le_mul_of_nonneg_left (hm a) (by positivity)) n
  rwa [← rescale_eq_subst, coeff_rescale, one_pow, mul_one, norm_mul, norm_pow, norm_div, c1_norm_p hL,
    mul_comm] at this

omit [IsUltrametricDist CC] in
theorem c1_X_le {ρ K : ℝ} (n : ℕ) (h : BoundedOnClosedDisc ρ (X ^ n : PowerSeries CC) K) : ρ ^ n ≤ K := by
  simpa using h.2 n

theorem oneVariableExpSumBound_logInverse_pow (L : isLineLogarithm β l li) {r ρ : ℝ} (R : isLogarithmDiscRadius β l li r ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, oneVariableExpSumBound β r (li ^ n) (C * ρ ^ n) := by
  obtain ⟨C, h0, hC⟩ := R.down
  refine ⟨C, h0, fun n => ?_⟩
  have := hC _ _ (c1_le_pow R.pos.le (c1_le_X R.pos.le) n)
  rwa [subst_pow (HasSubst.of_constantCoeff_zero' L.zero'), subst_X (HasSubst.of_constantCoeff_zero' L.zero')] at this

theorem c1_cmp (L : isLineLogarithm β l li) {r ρ η : ℝ} (R : isLogarithmDiscRadius β l li r ρ)
    (h : ∀ (f : PowerSeries CC) (K : ℝ), 0 ≤ K → oneVariableExpSumBound β r f K → BoundedOnClosedDisc η (f.subst l) K) : η ≤ ρ := by
  obtain ⟨C, h0, hC⟩ := oneVariableExpSumBound_logInverse_pow L R
  have := R.pos
  refine c1_pow_le (C := C) R.pos fun n => c1_X_le (CC := CC) n ?_
  have := h _ _ (by positivity) (hC n)
  rwa [subst_pow (HasSubst.of_constantCoeff_zero' L.zero), L.le] at this

theorem c1_op (L : isLineLogarithm β l li) {r η : ℝ} (h0 : 0 < η) (h1 : η < 1) (hl : BoundedOnClosedDisc η l r) (f : PowerSeries CC)
    (K : ℝ) (hK : 0 ≤ K) (hf : oneVariableExpSumBound β r f K) : BoundedOnClosedDisc η (f.subst l) K := by
  obtain ⟨T, g, rfl, hg⟩ := oneVariableExpSumBound_decomposition hf
  rw [c1_subst_sum L.zero, ← polydiscBound_substFirstVariableAlgHom_iff (fun _ => η), map_sum]
  refine gaussLe_sum (fun _ => h0.le) _ _ hK fun a ha => ?_
  rw [polydiscBound_substFirstVariableAlgHom_iff, subst_mul (HasSubst.of_constantCoeff_zero' L.zero), ← one_mul K]
  exact c1_le_mul h0.le (c1_e_le L _ h0 h1) (c1_le_subst h0.le L.zero hl (hg a ha))

theorem boundedOnClosedDisc_logInverse_subst_prime_mul (hL : Lin io β) (L : isLineLogarithm β l li) {r ρ ρ' : ℝ} (hr : 0 ≤ r) (R : isLogarithmDiscRadius β l li r ρ)
    (R' : isLogarithmDiscRadius β l li (p * r) ρ') : BoundedOnClosedDisc ρ' (li.subst (C (p : CC) * l)) ρ := by
  obtain ⟨C0, h0, hC⟩ := oneVariableExpSumBound_logInverse_pow L R
  have := R.pos
  have hu : ∀ n : ℕ, BoundedOnClosedDisc ρ' ((li.subst (C (p : CC) * l)) ^ n) (C0 * ρ ^ n) := fun n => by
    have := R'.up _ _ (by positivity) (oneVariableExpSumBound_rescale_prime hL hr (hC n))
    rwa [c1_subst_rescale L.zero, subst_pow (HasSubst.of_constantCoeff_zero' (by simp [L.zero]))] at this
  have h1 : IsRestricted ρ' (li.subst (C (p : CC) * l)) := by simpa using (c1_le_iff.1 (hu 1)).1
  exact c1_le_iff.2 ⟨h1, c1_bd_of_pow R'.pos R.pos h1 fun n => (hu n).2⟩

end

theorem c1_main (p : ℕ) [Fact p.Prime] (hD : OneVariableClosedDisc p) (_hI : IndependenceStatement p) : LineCoordinatesExist p := by
  intro CC _ _ _ _ _ io h β hL
  have hp := c1_p_one (p := p)
  obtain ⟨l, l0, l1, lb, lint, lcl⟩ := c1_curve hL
  obtain ⟨li, li0, e1', e2⟩ := c1_inv l0 l1
  have L : isLineLogarithm β l li := ⟨l0, li0, e1', e2, fun η h0 h1 => by
    rw [isRestricted_iff']
    have := (tendsto_self_mul_const_pow_of_lt_one h0.le h1).const_mul ‖coeff 1 l‖
    rw [mul_zero] at this
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) this
    rw [← mul_assoc, mul_comm ‖coeff 1 l‖]
    exact mul_le_mul_of_nonneg_right (lb n).2 (by positivity), lint, lcl⟩
  choose! ρ R using fun r (hr : Gen1 (β 0) r) => c1_rad hD hL L hr
  obtain ⟨a0, ha0, hli⟩ := exists_coeffBoundedAtRadius_logInverse hL L
  have hn := norm_pos_iff.2 ha0
  have hl1 := norm_pos_iff.2 l1
  have hd : ∀ n, coeff n (derivative (R := CC) l) = coeff (n + 1) l * ((n + 1 : ℕ) : CC) := fun n => by
    rw [coeff_derivative]; push_cast; rfl
  have hd0 : coeff 0 (derivative (R := CC) l) = coeff 1 l := by rw [hd]; simp
  have hdd : (derivative (R := CC) l)⁻¹ * derivative (R := CC) l = 1 :=
    PowerSeries.inv_mul_cancel _ (by rw [← coeff_zero_eq_constantCoeff_apply, hd0]; exact l1)
  have hz : ∀ i : Fin (0 + 1), i = 0 := fun i => Subsingleton.elim (α := Fin 1) i 0
  have hpl : constantCoeff (C (p : CC) * l) = 0 := by simp [l0]
  have hr0 : ∀ r : Fin (0 + 1) → ℝ, r = fun _ => r 0 := fun r => funext fun i => by rw [hz i]
  refine ⟨{
    l := fun _ => l
    l_zero := fun _ => l0
    l_one := fun _ => l1
    l_conv := fun _ η h0 h1 => ?_
    l_big := fun i B hB => ?_
    dd := fun _ => (derivative (R := CC) l)⁻¹
    invDerivMul := fun _ => hdd
    invDerivLe := fun _ n => ?_
    coordSeriesIntegral := fun i => by rw [hz i]; exact lint
    cl := fun i => by rw [hz i]; exact lcl
    pp := fun _ => li.subst (C (p : CC) * l)
    discMulBySeriesIntegral := fun _ => ⟨by rw [c1_cc_subst hpl, li0], fun n => ?_⟩
    discMulBySeriesLog := fun _ => by rw [← c1_assoc li0 hpl, e1', subst_X (HasSubst.of_constantCoeff_zero' hpl)]
    ρ := fun _ => ρ
    ρ_pos := fun i r hr => by rw [hz i] at hr; exact ⟨(R r hr).pos, (R r hr).lt, (R r hr).nrm⟩
    ρ_mono := fun i r r' hr hr' hrr => ?_
    ρ_one := fun i η h1 => ?_
    ρ_zero := fun i η h0 => ?_
    discMulBySeriesLe := fun i r hr hr' => by rw [hz i] at hr hr'; exact boundedOnClosedDisc_logInverse_subst_prime_mul hL L hr.1.le (R _ hr) (R _ hr')
    up := fun r hr F K hK hF => ?_
    down := fun r hr => ?_ }⟩
  · obtain ⟨K, -, hK⟩ := exists_coeffBoundedAtRadius_of_isRestricted (L.conv η h0 h1)
    exact ⟨K, c1_le_iff.2 ⟨L.conv η h0 h1, hK⟩⟩
  · rw [hz i] at hB
    have h1 := c1_c1_subst li0 l
    rw [e1', coeff_one_X] at h1
    have h2 := hli 1
    rw [pow_one, (eq_inv_of_mul_eq_one_right h1.symm), norm_inv, ← mul_div_assoc, div_le_one hn,
      mul_inv_le_iff₀ (by positivity), mul_comm] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left (hB a0) (by positivity))
  · have := c1_bd_recip (fun n => by rw [hd0, hd, one_pow, mul_one]; exact (lb _).1) hdd n
    rwa [hd0, ← le_div_iff₀ hl1, one_div] at this
  · have := c1_cl L hpl (fun a n => by
      rw [← c1_subst_rescale l0, rescale_expSeries, ← c1_beta_p hL]
      simpa [e1] using lint (p • a) n) n
    simpa using this
  · rw [hz i] at hr hr'
    exact c1_cmp L (R _ hr') fun f K hK hf => (R _ hr).up f K hK (oneVariableExpSumBound_mono_radius hr.1.le hrr hf)
  · rcases le_or_gt η 0 with h0 | h0
    · exact ⟨0, fun r hr _ => by rw [hz i] at hr; exact h0.trans (R _ hr).pos.le⟩
    obtain ⟨K, -, hK⟩ := exists_coeffBoundedAtRadius_of_isRestricted (L.conv η h0 h1)
    refine ⟨K, fun r hr hKr => ?_⟩
    rw [hz i] at hr
    exact c1_cmp L (R _ hr) (c1_op L h0 h1 (c1_le_iff.2 ⟨L.conv η h0 h1, c1_bd_mono hK hKr⟩))
  · have hσ : 0 < (p : ℝ)⁻¹ / ‖β 0 a0‖ := by positivity
    generalize (p : ℝ)⁻¹ / ‖β 0 a0‖ = σ at hσ hli
    refine ⟨min (σ / 2) (η * σ), by positivity, fun r hr hr1 => ?_⟩
    rw [hz i] at hr
    have h1 : r < σ := (hr1.trans (min_le_left _ _)).trans_lt (half_lt_self hσ)
    have h2 : BoundedOnClosedDisc r li η := c1_le_iff.2 ⟨isRestricted_of_coeffBoundedAtRadius hli hr.1.le h1,
      c1_bd_mono (c1_bd_small hli li0 hr.1.le hσ h1.le)
        (by rw [one_mul, div_le_iff₀ hσ]; exact hr1.trans (min_le_right _ _))⟩
    have h3 := (R _ hr).up _ _ h0.le (oneVariableExpSumBound_of_boundedOnClosedDisc hL h2)
    rw [e2] at h3
    simpa using h3.2 1
  · obtain ⟨f, rfl⟩ := exists_substFirstVariableAlgHom_eq F
    rw [coordinateSubst_substFirstVariableAlgHom (u := fun _ => l) l0, polydiscBound_substFirstVariableAlgHom_iff]
    rw [hr0 r] at hF
    exact (R _ (hr 0)).up f K hK hF
  · obtain ⟨C0, -, hC⟩ := (R _ (hr 0)).down
    refine ⟨C0, fun G K hG => ?_⟩
    obtain ⟨g, rfl⟩ := exists_substFirstVariableAlgHom_eq G
    rw [polydiscBound_substFirstVariableAlgHom_iff] at hG
    refine ⟨substFirstVariableAlgHom (g.subst li), by rw [coordinateSubst_substFirstVariableAlgHom (u := fun _ => l) l0, c1_cancel li0 l0 e2], ?_⟩
    rw [hr0 r]
    exact hC g K hG

end AbsoluteGrothendieck.LeafAlmostInvariantDescent.LineCoordinates
