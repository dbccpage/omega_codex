import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.CochainBounds.Part02

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.LogDerivativeLimits

open AbsoluteGrothendieck.GaussFields.HyodoTheorem

variable {p : ℕ} [Fact p.Prime]

theorem tendsto_prime_rpow_sub_natCast_zero (c : ℝ) :
    Filter.Tendsto (fun k : ℕ => (p : ℝ) ^ (c - k)) Filter.atTop (nhds 0) := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h0 : (0 : ℝ) < p := by linarith
  have he : (fun k : ℕ => (p : ℝ) ^ (c - k)) = fun k => (p : ℝ) ^ c * ((p : ℝ)⁻¹) ^ k := by
    ext k
    rw [Real.rpow_sub h0, Real.rpow_natCast, inv_pow, div_eq_mul_inv]
  rw [he]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 h0.le)
    (inv_lt_one_of_one_lt₀ hp)).const_mul ((p : ℝ) ^ c)

theorem tendsto_prime_rpow_neg_natCast_zero :
    Filter.Tendsto (fun k : ℕ => (p : ℝ) ^ (-(k : ℝ))) Filter.atTop (nhds 0) := by
  simpa using tendsto_prime_rpow_sub_natCast_zero (p := p) 0

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
  [CharZero CC] [IsAlgClosed CC]

theorem exists_kummerIndependenceAt {S : gaussFieldSetting p CC} {ε : ℕ → CC} {r : Fin S.g → ℕ → CC}
    {κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]} {D : Fin S.g → CC → CC} (hS : kummerDerivationHypotheses S ε r κ D) :
    ∃ c : ℝ, HyodoKummerIndependenceAt S c := by
  obtain ⟨-, -, -, -, -, -, hR, hAx, -, -⟩ := hS
  obtain ⟨m0, -, hR0⟩ := hR
  exact ⟨_, hyodoKummerIndependenceOfInputs_thm p CC S m0 hR0 fun ε r κ h => (hAx ε r κ h).1⟩

theorem zp_sub_sum_logDerivApproximant_eq_coboundary {S : gaussFieldSetting p CC} {ε : ℕ → CC} {r : Fin S.g → ℕ → CC}
    {κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]} {D : Fin S.g → CC → CC} {h : ℕ}
    {P : Fin h → isometricAutFixing S.FF → ℤ_[p]} {f : Fin h → ℕ → CC} {rf : Fin h → ℕ → ℕ → CC}
    {ka : Fin h → ℕ → isometricAutFixing S.FF → ℤ_[p]} {w : Fin S.g → Fin h → CC}
    (hS : kummerDerivationHypotheses S ε r κ D) (hd : isKummerApproxData S ε P f rf ka w) (i : Fin h) (k : ℕ) :
    ∃ u : CC, ∀ σ : isometricAutFixing S.FF,
      S.zp (ka i k σ) - ∑ j, logDerivApproximant D f i k j * S.zp (κ j σ) = σ.1 u - u := by
  obtain ⟨hK, hD, -, -, -, -, -, -, -, lieTransportOfStructure₃⟩ := hS
  obtain ⟨hf, hne, hro, hku, -⟩ := hd.1 i k
  exact lieTransportOfStructure₃ ε r κ D (f i k) (rf i k) (ka i k) hK hD hf hne hro hku

theorem logDerivApproximant_close {S : gaussFieldSetting p CC} {ε : ℕ → CC} {r : Fin S.g → ℕ → CC}
    {κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]} {D : Fin S.g → CC → CC} {h : ℕ}
    {P : Fin h → isometricAutFixing S.FF → ℤ_[p]} {f : Fin h → ℕ → CC} {rf : Fin h → ℕ → ℕ → CC}
    {ka : Fin h → ℕ → isometricAutFixing S.FF → ℤ_[p]} {w : Fin S.g → Fin h → CC}
    (hS : kummerDerivationHypotheses S ε r κ D) (hd : isKummerApproxData S ε P f rf ka w) {c : ℝ}
    (hB : HyodoKummerIndependenceAt S c) (i : Fin h) {k k' : ℕ} (hk : k ≤ k') (j : Fin S.g) :
    ‖logDerivApproximant D f i k' j - logDerivApproximant D f i k j‖ ≤ (p : ℝ) ^ (c - k) := by
  have hK := hS.1
  have hD := hS.2.1
  have hf : ∀ i k, f i k ∈ S.FF := fun i k => (hd.1 i k).1
  obtain ⟨u, hu⟩ := zp_sub_sum_logDerivApproximant_eq_coboundary hS hd i k
  obtain ⟨u', hu'⟩ := zp_sub_sum_logDerivApproximant_eq_coboundary hS hd i k'
  refine hB ε r κ hK (fun j => logDerivApproximant D f i k' j - logDerivApproximant D f i k j) (u - u') k
    (fun j => S.FF.sub_mem (logDerivApproximant_mem hD hf i k' j) (logDerivApproximant_mem hD hf i k j)) ?_ j
  intro σ
  have e1 := hu σ
  have e2 := hu' σ
  have hcong : PadicInt.toZModPow k (ka i k' σ) = PadicInt.toZModPow k (ka i k σ) := by
    rw [← (hd.1 i k).2.2.2.2 σ]
    exact (toZModPow_mono hk ((hd.1 i k').2.2.2.2 σ)).symm
  have heq : ∑ j, (logDerivApproximant D f i k' j - logDerivApproximant D f i k j) * S.zp (κ j σ) -
      (σ.1 (u - u') - (u - u')) = S.zp (ka i k' σ) - S.zp (ka i k σ) := by
    rw [map_sub]
    simp only [sub_mul, Finset.sum_sub_distrib]
    linear_combination e1 - e2
  rw [heq]
  exact norm_zp_sub_le_of_toZModPow_eq S k hcong

theorem logDerivLimitExists_thm_at (S : gaussFieldSetting p CC) (ε : ℕ → CC) (r : Fin S.g → ℕ → CC)
    (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]) (D : Fin S.g → CC → CC) {h : ℕ}
    (P : Fin h → isometricAutFixing S.FF → ℤ_[p]) (f : Fin h → ℕ → CC) (rf : Fin h → ℕ → ℕ → CC)
    (ka : Fin h → ℕ → isometricAutFixing S.FF → ℤ_[p]) (w : Fin S.g → Fin h → CC) :
    logDerivLimitExistsAt S ε r κ D P f rf ka w := by
  intro hS hd
  obtain ⟨c, hB⟩ := exists_kummerIndependenceAt hS
  have hD := hS.2.1
  have hcl := hS.2.2.2.2.2.1
  have hf : ∀ i k, f i k ∈ S.FF := fun i k => (hd.1 i k).1
  have hex : ∀ i j, ∃ a : CC, a ∈ S.FF ∧
      Filter.Tendsto (fun k => logDerivApproximant D f i k j) Filter.atTop (nhds a) := by
    intro i j
    have hc : CauchySeq (fun k => logDerivApproximant D f i k j) := by
      rw [Metric.cauchySeq_iff']
      intro e he
      obtain ⟨N, hN⟩ := ((tendsto_prime_rpow_sub_natCast_zero (p := p) c).eventually (gt_mem_nhds he)).exists_forall_of_atTop
      refine ⟨N, fun n hn => ?_⟩
      rw [dist_eq_norm]
      exact (logDerivApproximant_close hS hd hB i hn j).trans_lt (hN N le_rfl)
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
    exact ⟨a, mem_gaussField_of_tendsto hcl (fun k => logDerivApproximant_mem hD hf i k j) ha, ha⟩
  choose la hmem hla using hex
  exact ⟨la, hmem, hla⟩

theorem logDerivLimitExists_thm : logDerivLimitExists := by
  intro p _ CC _ _ _ _ _ S ε r κ D h P f rf ka w
  exact logDerivLimitExists_thm_at S ε r κ D P f rf ka w

end AbsoluteGrothendieck.GaussFields.LogDerivativeLimits

end
