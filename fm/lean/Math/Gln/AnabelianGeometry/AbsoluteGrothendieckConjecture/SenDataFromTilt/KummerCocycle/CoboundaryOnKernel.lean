import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.KummerCocycle.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.KummerModule.Derivative

noncomputable section

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt Filter Topology

namespace AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData

variable {p : ℕ} [hp : Fact (Nat.Prime p)]

theorem a_isom (σ : padicInertiaSubgroup p) (x : ℂ_[p]) : ‖σ • x‖ = ‖x‖ :=
  norm_padicAbsGalois_smul (σ : padicAbsGaloisGroup p) x

theorem a_smul_sub (σ : padicInertiaSubgroup p) (x y : ℂ_[p]) : σ • (x - y) = σ • x - σ • y :=
  map_sub (galoisExtendCompletion (σ : padicAbsGaloisGroup p)) x y

theorem a_smul_add (σ : padicInertiaSubgroup p) (x y : ℂ_[p]) : σ • (x + y) = σ • x + σ • y :=
  map_add (galoisExtendCompletion (σ : padicAbsGaloisGroup p)) x y

theorem a_smul_mul (σ : padicInertiaSubgroup p) (x y : ℂ_[p]) : σ • (x * y) = σ • x * σ • y :=
  map_mul (galoisExtendCompletion (σ : padicAbsGaloisGroup p)) x y

theorem a_smul_one (σ : padicInertiaSubgroup p) : σ • (1 : ℂ_[p]) = 1 :=
  map_one (galoisExtendCompletion (σ : padicAbsGaloisGroup p))

theorem a_smul_zero (σ : padicInertiaSubgroup p) : σ • (0 : ℂ_[p]) = 0 :=
  map_zero (galoisExtendCompletion (σ : padicAbsGaloisGroup p))

theorem a_mul_smul (σ τ : padicInertiaSubgroup p) (x : ℂ_[p]) : (σ * τ) • x = σ • (τ • x) := by
  show ((σ * τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • x = (σ : padicAbsGaloisGroup p) • ((τ : padicAbsGaloisGroup p) • x)
  rw [Subgroup.coe_mul]
  exact mul_smul _ _ _

theorem a_smul_ι (σ : padicInertiaSubgroup p) (a : ℤ_[p]) : σ • (rankOneBaseCp p).ι a = (rankOneBaseCp p).ι a :=
  AbsoluteGrothendieck.LeafBundles.LeafBundleExample.ι_fix (rankOneBaseCp p) σ a

theorem a_smul_sum (σ : padicInertiaSubgroup p) {ι : Type} (s : Finset ι) (f : ι → ℂ_[p]) :
    σ • (∑ i ∈ s, f i) = ∑ i ∈ s, σ • f i :=
  map_sum (galoisExtendCompletion (σ : padicAbsGaloisGroup p)) f s

theorem a_sum_le {ι : Type} (s : Finset ι) (f : ι → ℂ_[p]) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact h a (Finset.mem_insert_self a s)
    · exact ih fun i hi => h i (Finset.mem_insert_of_mem hi)

theorem a_sqrt_mul (x : ℝ) : Real.sqrt p * (x / p) = x * (Real.sqrt p)⁻¹ := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hs : Real.sqrt p ≠ 0 := (Real.sqrt_pos.2 hp0).ne'
  have e : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp0.le
  calc Real.sqrt p * (x / p) = Real.sqrt p * (x / (Real.sqrt p * Real.sqrt p)) := by rw [e]
    _ = x * (Real.sqrt p)⁻¹ := by field_simp

theorem exists_coboundary_approx (hT1C : tateSenTraceCp p) (f : padicInertiaSubgroup p → ℂ_[p]) (r : ℝ)
    (hcoc : ∀ σ ∈ cyclotomicCharKer p, ∀ τ ∈ cyclotomicCharKer p, f (σ * τ) = f σ + σ • f τ)
    (hr : ∀ σ ∈ cyclotomicCharKer p, ‖f σ‖ ≤ r)
    (H1 : Subgroup (padicInertiaSubgroup p)) (hH1 : IsOpen (H1 : Set (padicInertiaSubgroup p)))
    (hN : ∀ g : padicInertiaSubgroup p, ∀ h ∈ H1, g * h * g⁻¹ ∈ H1)
    (hs : ∀ σ ∈ H1 ⊓ cyclotomicCharKer p, ‖f σ‖ ≤ r / p) :
    ∃ y : ℂ_[p], ‖y‖ ≤ Real.sqrt p * r ∧
      ∀ σ ∈ cyclotomicCharKer p, ‖f σ - (y - σ • y)‖ ≤ Real.sqrt p * (r / p) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hr 1 (one_mem _))
  obtain ⟨α, hαfix, hαn, Q, hQ, huniq, hsum⟩ :=
    hT1C (1 / 2) (by norm_num) H1 ⊤ hH1 le_top (fun g _ h hh => hN g h hh)
  have hαn' : ‖α‖ ≤ Real.sqrt p := by rwa [Real.sqrt_eq_rpow]
  have hQH : ∀ q ∈ Q, q ∈ cyclotomicCharKer p := fun q hq => (hQ q hq).2
  have hex : ∀ g : padicInertiaSubgroup p, ∃ q : padicInertiaSubgroup p, g ∈ cyclotomicCharKer p → q ∈ Q ∧ q⁻¹ * g ∈ H1 := by
    intro g
    by_cases hg : g ∈ cyclotomicCharKer p
    · obtain ⟨q, hq, -⟩ := huniq g ⟨trivial, hg⟩
      exact ⟨q, fun _ => hq⟩
    · exact ⟨1, fun h => absurd h hg⟩
  choose sel hsel using hex
  refine ⟨∑ q ∈ Q, q • α * f q, ?_, ?_⟩
  · refine a_sum_le _ _ (mul_nonneg (Real.sqrt_nonneg _) hr0) fun q hq => ?_
    rw [norm_mul, a_isom]
    exact mul_le_mul hαn' (hr q (hQH q hq)) (norm_nonneg _) (Real.sqrt_nonneg _)
  intro σ hσ
  have hσq : ∀ q ∈ Q, σ * q ∈ cyclotomicCharKer p := fun q hq => mul_mem hσ (hQH q hq)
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
      have hu := huniq q1 ⟨trivial, hQH q1 hq1⟩
      exact hu.unique ⟨hq1, by rw [inv_mul_cancel]; exact H1.one_mem⟩ ⟨hq2, h12⟩
    · intro q' hq'
      have hg : σ⁻¹ * q' ∈ cyclotomicCharKer p := mul_mem (inv_mem hσ) (hQH q' hq')
      obtain ⟨hqQ, hqH⟩ := hsel _ hg
      refine ⟨sel (σ⁻¹ * q'), hqQ, ?_⟩
      have hu := huniq (σ * sel (σ⁻¹ * q')) ⟨trivial, hσq _ hqQ⟩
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
    have hq'H : q' ∈ cyclotomicCharKer p := hQH q' (hin q hq)
    have hhH : h ∈ cyclotomicCharKer p := mul_mem (inv_mem hq'H) (hσq q hq)
    have hα : (σ * q) • α = q' • α := by
      rw [hqh, a_mul_smul]
      exact congrArg (fun z => q' • z) (hαfix h ⟨hh q hq, hhH⟩)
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
  have hq'H : sel (σ * q) ∈ cyclotomicCharKer p := hQH _ (hin q hq)
  have hhH : (sel (σ * q))⁻¹ * (σ * q) ∈ cyclotomicCharKer p := mul_mem (inv_mem hq'H) (hσq q hq)
  exact mul_le_mul hαn' (hs _ ⟨hh q hq, hhH⟩) (norm_nonneg _) (Real.sqrt_nonneg _)

theorem a_seq (P : ℕ → ℂ_[p] → Prop) (B : ℕ → ℝ) (y0 : ℂ_[p]) (h0 : P 0 y0)
    (hs : ∀ j Y, P j Y → ∃ Y', ‖Y' - Y‖ ≤ B j ∧ P (j + 1) Y') :
    ∃ s : ℕ → ℂ_[p], ∀ j, P j (s j) ∧ ‖s (j + 1) - s j‖ ≤ B j := by
  choose F hF using hs
  let g : (j : ℕ) → {Y : ℂ_[p] // P j Y} := fun j =>
    Nat.rec ⟨y0, h0⟩ (fun j Y => ⟨F j Y.1 Y.2, (hF j Y.1 Y.2).2⟩) j
  exact ⟨fun j => (g j).1, fun j => ⟨(g j).2, (hF j (g j).1 (g j).2).1⟩⟩

theorem exists_open_normal_subgroup_inertia_subset (S : Set (padicInertiaSubgroup p)) (hS : S ∈ 𝓝 (1 : padicInertiaSubgroup p)) :
    ∃ H1 : Subgroup (padicInertiaSubgroup p), IsOpen (H1 : Set (padicInertiaSubgroup p)) ∧
      (∀ g : padicInertiaSubgroup p, ∀ h ∈ H1, g * h * g⁻¹ ∈ H1) ∧ (H1 : Set (padicInertiaSubgroup p)) ⊆ S := by
  obtain ⟨U, hUS, hU, h1U⟩ := mem_nhds_iff.1 hS
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU h1U
  exact ⟨N.toSubgroup, N.isOpen', fun g h hh => N.isNormal'.conj_mem h hh g,
    fun x hx => hUS (hN hx)⟩

theorem cocycle_coboundary_on_ker_chi (hT1C : tateSenTraceCp p) : cocycleCoboundaryOnKerChi p := by
  intro c hc hsm
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  set s := Real.sqrt p with hsd
  have hs1 : 1 < s := by rw [hsd, Real.lt_sqrt zero_le_one]; simpa using hp1
  set q := s⁻¹ with hqd
  have hq0 : 0 < q := inv_pos.2 (by linarith)
  have hq1 : q < 1 := inv_lt_one_of_one_lt₀ hs1
  set f : ℂ_[p] → padicInertiaSubgroup p → ℂ_[p] := fun Y σ => (rankOneBaseCp p).ι (c σ) - (Y - σ • Y) with hfd
  have hchi : ∀ σ ∈ cyclotomicCharKer p, inertiaCyclotomicCharVal p σ = 1 := by
    intro σ hσ
    have : inertiaCyclotomicChar p σ = 1 := hσ
    rw [inertiaCyclotomicCharVal, this, Units.val_one]
  have hcoc : ∀ Y, ∀ σ ∈ cyclotomicCharKer p, ∀ τ ∈ cyclotomicCharKer p, f Y (σ * τ) = f Y σ + σ • f Y τ := by
    intro Y σ hσ τ _
    simp only [hfd]
    rw [hc, map_add, map_mul, hchi σ hσ, map_one, one_mul, a_smul_sub, a_smul_sub,
      a_smul_ι σ (c τ), a_mul_smul]
    ring
  have hnear : ∀ Y, ∀ ε : ℝ, 0 < ε → ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), ‖f Y σ‖ ≤ ε := by
    intro Y ε hε
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp1)
    have hcont : Tendsto (fun σ : padicInertiaSubgroup p => σ • Y) (𝓝 1) (𝓝 Y) := by
      have h : Tendsto (fun σ : padicInertiaSubgroup p => (σ : padicAbsGaloisGroup p) • Y) (𝓝 1)
          (𝓝 (((1 : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • Y)) :=
        ((continuous_padicAbsGalois_orbit Y).comp continuous_subtype_val).tendsto 1
      have e1 : ((1 : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • Y = Y := by
        rw [OneMemClass.coe_one]; exact one_smul _ Y
      exact h.mono_right (le_of_eq (congrArg 𝓝 e1))
    filter_upwards [hsm k, Metric.tendsto_nhds.1 hcont ε hε] with σ hσ hd
    simp only [hfd]
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [AbsoluteGrothendieck.SenOperatorRankOne.Inst.norm_rankOneBaseCp_coe]
      have := (PadicInt.norm_le_pow_iff_mem_span_pow (c σ) k).2 (Ideal.mem_span_singleton.2 hσ)
      refine this.trans (le_of_lt ?_)
      rw [zpow_neg, zpow_natCast, ← inv_pow]
      exact hk
    · rw [norm_neg, ← dist_eq_norm, dist_comm]; exact hd.le
  set P : ℕ → ℂ_[p] → Prop := fun j Y => ∀ σ ∈ cyclotomicCharKer p, ‖f Y σ‖ ≤ q ^ j with hPd
  have h0 : P 0 0 := by
    intro σ _
    simp only [hfd, sub_self, a_smul_zero, sub_zero, pow_zero]
    rw [AbsoluteGrothendieck.SenOperatorRankOne.Inst.norm_rankOneBaseCp_coe]
    exact PadicInt.norm_le_one _
  have hstep : ∀ j Y, P j Y → ∃ Y', ‖Y' - Y‖ ≤ s * q ^ j ∧ P (j + 1) Y' := by
    intro j Y hY
    obtain ⟨H1, hH1, hN, hsub⟩ := exists_open_normal_subgroup_inertia_subset _ (hnear Y (q ^ j / p)
      (div_pos (pow_pos hq0 j) hp0))
    obtain ⟨y, hy, hyσ⟩ := exists_coboundary_approx hT1C (f Y) (q ^ j) (hcoc Y) hY H1 hH1 hN
      (fun σ hσ => hsub hσ.1)
    refine ⟨Y + y, by simpa using hy, fun σ hσ => ?_⟩
    have e : f (Y + y) σ = f Y σ - (y - σ • y) := by
      simp only [hfd]; rw [a_smul_add]; ring
    rw [e, pow_succ]
    have := hyσ σ hσ
    rwa [a_sqrt_mul] at this
  obtain ⟨sq, hsq⟩ := a_seq P (fun j => s * q ^ j) 0 h0 hstep
  have hcau : CauchySeq sq := by
    refine cauchySeq_of_le_geometric q s hq1 fun n => ?_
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
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1)
  have h0' := norm_eq_zero.1 (tendsto_nhds_unique ht ht0)
  simp only [hfd] at h0'
  exact sub_eq_zero.1 h0'

end AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData
