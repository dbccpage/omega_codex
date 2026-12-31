import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.KummerCocycle.CoboundaryOnKernel

noncomputable section

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData Filter Topology

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.Ch

variable {p : ℕ} [hp : Fact (Nat.Prime p)]

theorem exists_approx_coboundary_on_cyclotomicCharKer (hT1C : tateSenTraceCp p) (V : Subgroup (padicInertiaSubgroup p)) (f : padicInertiaSubgroup p → ℂ_[p]) (r : ℝ)
    (hcoc : ∀ σ ∈ V ⊓ cyclotomicCharKer p, ∀ τ ∈ V ⊓ cyclotomicCharKer p, f (σ * τ) = f σ + σ • f τ)
    (hr : ∀ σ ∈ V ⊓ cyclotomicCharKer p, ‖f σ‖ ≤ r)
    (H1 : Subgroup (padicInertiaSubgroup p)) (hH1 : IsOpen (H1 : Set (padicInertiaSubgroup p)))
    (hle : H1 ≤ V) (hN : ∀ g ∈ V, ∀ h ∈ H1, g * h * g⁻¹ ∈ H1)
    (hs : ∀ σ ∈ H1 ⊓ cyclotomicCharKer p, ‖f σ‖ ≤ r / p) :
    ∃ y : ℂ_[p], ‖y‖ ≤ Real.sqrt p * r ∧
      ∀ σ ∈ V ⊓ cyclotomicCharKer p, ‖f σ - (y - σ • y)‖ ≤ Real.sqrt p * (r / p) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hr 1 (one_mem _))
  obtain ⟨α, hαfix, hαn, Q, hQ, huniq, hsum⟩ :=
    hT1C (1 / 2) (by norm_num) H1 V hH1 hle hN
  have hαn' : ‖α‖ ≤ Real.sqrt p := by rwa [Real.sqrt_eq_rpow]
  have hQH : ∀ q ∈ Q, q ∈ V ⊓ cyclotomicCharKer p := hQ
  have hex : ∀ g : padicInertiaSubgroup p, ∃ q : padicInertiaSubgroup p, g ∈ V ⊓ cyclotomicCharKer p → q ∈ Q ∧ q⁻¹ * g ∈ H1 := by
    intro g
    by_cases hg : g ∈ V ⊓ cyclotomicCharKer p
    · obtain ⟨q, hq, -⟩ := huniq g hg
      exact ⟨q, fun _ => hq⟩
    · exact ⟨1, fun h => absurd h hg⟩
  choose sel hsel using hex
  refine ⟨∑ q ∈ Q, q • α * f q, ?_, ?_⟩
  · refine a_sum_le _ _ (mul_nonneg (Real.sqrt_nonneg _) hr0) fun q hq => ?_
    rw [norm_mul, a_isom]
    exact mul_le_mul hαn' (hr q (hQH q hq)) (norm_nonneg _) (Real.sqrt_nonneg _)
  intro σ hσ
  have hσq : ∀ q ∈ Q, σ * q ∈ V ⊓ cyclotomicCharKer p := fun q hq => mul_mem hσ (hQH q hq)
  have hsum1 : ∑ q ∈ Q, (σ * q) • α = 1 := by
    have := congrArg (fun z => σ • z) hsum
    simp only [a_smul_sum, a_smul_one] at this
    rw [← this]
    exact Finset.sum_congr rfl fun q _ => a_mul_smul σ q α
  have hσy : σ • (∑ q ∈ Q, q • α * f q) =
      ∑ q ∈ Q, (σ * q) • α * f (σ * q) - f σ := by
    rw [a_smul_sum]
    have e : ∀ q ∈ Q, σ • (q • α * f q) = (σ * q) • α * f (σ * q) - (σ * q) • α * f σ := by
      intro q hq
      rw [a_smul_mul, ← a_mul_smul, hcoc σ hσ q (hQH q hq)]
      ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul]
  have hin : ∀ q ∈ Q, sel (σ * q) ∈ Q := fun q hq => ((hsel _) (hσq q hq)).1
  have hh : ∀ q ∈ Q, (sel (σ * q))⁻¹ * (σ * q) ∈ H1 := fun q hq => ((hsel _) (hσq q hq)).2
  have hreidx : ∑ q ∈ Q, sel (σ * q) • α * f (sel (σ * q)) = ∑ q ∈ Q, q • α * f q := by
    refine Finset.sum_nbij (fun q => sel (σ * q)) hin ?_ ?_ (fun _ _ => rfl)
    · intro q1 hq1 q2 hq2 he
      simp only at he
      have h1 := hh q1 hq1
      have h2 := hh q2 hq2
      rw [he] at h1
      have h12 : q2⁻¹ * q1 ∈ H1 := by
        have e : q2⁻¹ * q1 = ((sel (σ * q2))⁻¹ * (σ * q2))⁻¹ * ((sel (σ * q2))⁻¹ * (σ * q1)) := by
          group
        rw [e]
        exact H1.mul_mem (H1.inv_mem h2) h1
      have hu := huniq q1 (hQH q1 hq1)
      exact hu.unique ⟨hq1, by rw [inv_mul_cancel]; exact H1.one_mem⟩ ⟨hq2, h12⟩
    · intro q' hq'
      have hg : σ⁻¹ * q' ∈ V ⊓ cyclotomicCharKer p := mul_mem (inv_mem hσ) (hQH q' hq')
      obtain ⟨hqQ, hqH⟩ := hsel _ hg
      refine ⟨sel (σ⁻¹ * q'), hqQ, ?_⟩
      have hu := huniq (σ * sel (σ⁻¹ * q')) (hσq _ hqQ)
      refine hu.unique ⟨hin _ hqQ, hh _ hqQ⟩ ⟨hq', ?_⟩
      have e : q'⁻¹ * (σ * sel (σ⁻¹ * q')) = ((sel (σ⁻¹ * q'))⁻¹ * (σ⁻¹ * q'))⁻¹ := by group
      rw [e]
      exact H1.inv_mem hqH
  have hterm : ∀ q ∈ Q, (σ * q) • α * f (σ * q) =
      sel (σ * q) • α * f (sel (σ * q)) +
        sel (σ * q) • α * sel (σ * q) • f ((sel (σ * q))⁻¹ * (σ * q)) := by
    intro q hq
    set q' := sel (σ * q) with hq'
    set h := q'⁻¹ * (σ * q) with hhd
    have hqh : σ * q = q' * h := by rw [hhd]; group
    have hq'H : q' ∈ V ⊓ cyclotomicCharKer p := hQH q' (hin q hq)
    have hhH : h ∈ V ⊓ cyclotomicCharKer p := mul_mem (inv_mem hq'H) (hσq q hq)
    have hα : (σ * q) • α = q' • α := by
      rw [hqh, a_mul_smul]
      exact congrArg (fun z => q' • z) (hαfix h ⟨hh q hq, hhH.2⟩)
    rw [hα, hqh, hcoc q' hq'H h hhH]
    ring
  rw [hσy, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, hreidx]
  have e : f σ - (∑ q ∈ Q, q • α * f q - (∑ q ∈ Q, q • α * f q +
      ∑ q ∈ Q, sel (σ * q) • α * sel (σ * q) • f ((sel (σ * q))⁻¹ * (σ * q)) - f σ)) =
      ∑ q ∈ Q, sel (σ * q) • α * sel (σ * q) • f ((sel (σ * q))⁻¹ * (σ * q)) := by ring
  rw [e]
  refine a_sum_le _ _ (mul_nonneg (Real.sqrt_nonneg _) (div_nonneg hr0 hp0.le))
    fun q hq => ?_
  rw [norm_mul, a_isom, a_isom]
  have hq'H : sel (σ * q) ∈ V ⊓ cyclotomicCharKer p := hQH _ (hin q hq)
  have hhH : (sel (σ * q))⁻¹ * (σ * q) ∈ V ⊓ cyclotomicCharKer p := mul_mem (inv_mem hq'H) (hσq q hq)
  exact mul_le_mul hαn' (hs _ ⟨hh q hq, hhH.2⟩) (norm_nonneg _) (Real.sqrt_nonneg _)


theorem cocycle_eq_coboundary_on_cyclotomicCharKer (hT1C : tateSenTraceCp p) (V : Subgroup (padicInertiaSubgroup p)) (hV : IsOpen (V : Set (padicInertiaSubgroup p)))
    (c : padicInertiaSubgroup p → ℂ_[p]) (hc : ContinuousOn c V)
    (hco : ∀ σ ∈ V ⊓ cyclotomicCharKer p, ∀ τ ∈ V ⊓ cyclotomicCharKer p, c (σ * τ) = c σ + σ • c τ) :
    ∃ x0 : ℂ_[p], ∀ σ ∈ V ⊓ cyclotomicCharKer p, c σ = x0 - σ • x0 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  set s := Real.sqrt p with hsd
  have hs1 : 1 < s := by rw [hsd, Real.lt_sqrt zero_le_one]; simpa using hp1
  set q := s⁻¹ with hqd
  have hq0 : 0 < q := inv_pos.2 (by linarith)
  have hq1 : q < 1 := inv_lt_one_of_one_lt₀ hs1
  obtain ⟨B0, hB0⟩ := (V.isClosed_of_isOpen hV).isCompact.exists_bound_of_continuousOn hc
  set B : ℝ := max B0 1 with hB
  have hBp : 0 < B := lt_max_of_lt_right one_pos
  set f : ℂ_[p] → padicInertiaSubgroup p → ℂ_[p] := fun Y σ => c σ - (Y - σ • Y) with hfd
  have hcoc : ∀ Y, ∀ σ ∈ V ⊓ cyclotomicCharKer p, ∀ τ ∈ V ⊓ cyclotomicCharKer p,
      f Y (σ * τ) = f Y σ + σ • f Y τ := by
    intro Y σ hσ τ hτ
    simp only [hfd]
    rw [hco σ hσ τ hτ, a_smul_sub, a_smul_sub, a_mul_smul]
    ring
  have e1 : ∀ Y : ℂ_[p], (1 : padicInertiaSubgroup p) • Y = Y := fun Y => one_smul (padicAbsGaloisGroup p) Y
  have hnear : ∀ Y, ∀ ε : ℝ, 0 < ε → ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), ‖f Y σ‖ ≤ ε := by
    intro Y ε hε
    have h1 : ContinuousAt (f Y) 1 := (hc.continuousAt (hV.mem_nhds V.one_mem)).sub
      (continuous_const.sub (sub_orbit_cont (padicInertiaSubgroup p) Y)).continuousAt
    have h2 : f Y 1 = 0 := by
      have := hcoc Y 1 (one_mem _) 1 (one_mem _)
      rw [mul_one, e1] at this
      linear_combination -this
    filter_upwards [Metric.tendsto_nhds.1 h1 ε hε] with σ hσ
    rw [h2, dist_zero_right] at hσ
    exact hσ.le
  set P : ℕ → ℂ_[p] → Prop := fun j Y => ∀ σ ∈ V ⊓ cyclotomicCharKer p, ‖f Y σ‖ ≤ B * q ^ j with hPd
  have h0 : P 0 0 := by
    intro σ hσ
    simp only [hfd, sub_self, a_smul_zero, sub_zero, pow_zero, mul_one]
    exact (hB0 σ hσ.1).trans (le_max_left _ _)
  have hstep : ∀ j Y, P j Y → ∃ Y', ‖Y' - Y‖ ≤ s * B * q ^ j ∧ P (j + 1) Y' := by
    intro j Y hY
    obtain ⟨H1, hH1, hN, hsub⟩ := exists_open_normal_subgroup_inertia_subset _ (hnear Y (B * q ^ j / p) (by positivity))
    obtain ⟨y, hy, hyσ⟩ := exists_approx_coboundary_on_cyclotomicCharKer hT1C V (f Y) (B * q ^ j) (hcoc Y) hY (H1 ⊓ V)
      (hH1.inter hV) inf_le_right
      (fun g hg h hh => ⟨hN g h hh.1, V.mul_mem (V.mul_mem hg hh.2) (V.inv_mem hg)⟩)
      (fun σ hσ => hsub hσ.1.1)
    refine ⟨Y + y, by rw [add_sub_cancel_left, mul_assoc]; exact hy, fun σ hσ => ?_⟩
    have e : f (Y + y) σ = f Y σ - (y - σ • y) := by
      simp only [hfd]; rw [a_smul_add]; ring
    rw [e, pow_succ, ← mul_assoc]
    have := hyσ σ hσ
    rwa [a_sqrt_mul] at this
  obtain ⟨sq, hsq⟩ := a_seq P (fun j => s * B * q ^ j) 0 h0 hstep
  have hcau : CauchySeq sq := by
    refine cauchySeq_of_le_geometric q (s * B) hq1 fun n => ?_
    rw [dist_comm, dist_eq_norm]
    exact (hsq n).2
  obtain ⟨x0, hx0⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨x0, fun σ hσ => ?_⟩
  have hcf : Continuous fun Y : ℂ_[p] => f Y σ := by
    simp only [hfd]
    exact continuous_const.sub (continuous_id.sub (galoisExtendCompletion_continuous (σ : padicAbsGaloisGroup p)))
  have ht : Tendsto (fun j => ‖f (sq j) σ‖) atTop (𝓝 ‖f x0 σ‖) :=
    ((hcf.tendsto x0).comp hx0).norm
  have ht0 : Tendsto (fun j => ‖f (sq j) σ‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) (fun j => (hsq j).1 σ hσ)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul B)
  have h0' := norm_eq_zero.1 (tendsto_nhds_unique ht ht0)
  simp only [hfd] at h0'
  exact sub_eq_zero.1 h0'

end AbsoluteGrothendieck.GaussFieldAbelConverse.Ch
