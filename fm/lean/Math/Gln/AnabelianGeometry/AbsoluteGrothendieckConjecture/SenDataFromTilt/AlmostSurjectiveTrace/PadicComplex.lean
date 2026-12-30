import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.AlmostSurjectiveTrace.Tilt

namespace AbsoluteGrothendieck.SenDataFromTilt.AlmostSurjectiveTrace₂

open AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

noncomputable section

variable (p : ℕ) [Fact p.Prime]

section C

variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]

theorem tilt_sharp_zero₂ (TD : CyclotomicTiltData p Cb) : TD.sharp 0 = 0 :=
  norm_eq_zero.1 (by rw [TD.sharp_norm, norm_zero])

theorem norm_sharp_sum_sub_sum_sharp_le₂ (TD : CyclotomicTiltData p Cb) {ι : Type*} (s : Finset ι) (f : ι → Cb)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ‖TD.sharp (∑ i ∈ s, f i) - ∑ i ∈ s, TD.sharp (f i)‖ ≤ (p : ℝ)⁻¹ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, tilt_sharp_zero₂, sub_zero, norm_zero]
    positivity
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hS : ‖∑ i ∈ s, f i‖ ≤ 1 :=
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
        (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have h1 := TD.sharp_add (f a) (∑ i ∈ s, f i) (hf a (Finset.mem_insert_self a s)) hS
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have e : TD.sharp (f a + ∑ i ∈ s, f i) - (TD.sharp (f a) + ∑ i ∈ s, TD.sharp (f i)) =
        (TD.sharp (f a + ∑ i ∈ s, f i) - TD.sharp (f a) - TD.sharp (∑ i ∈ s, f i)) +
          (TD.sharp (∑ i ∈ s, f i) - ∑ i ∈ s, TD.sharp (f i)) := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)

theorem tilt_eps_pow_prime_pow (TD : CyclotomicTiltData p Cb) (n : ℕ) : TD.eps n ^ (p ^ n) = TD.eps 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', pow_mul, TD.eps_pow, ih]

theorem tateSenTraceCp_of_tiltData (_hp : 3 ≤ p) (TD : CyclotomicTiltData p Cb) : tateSenTraceCp p := by
  intro c1 hc1 H1 H2 hH1 h12 _
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  set s : ℝ := max (p : ℝ)⁻¹ ((p : ℝ) ^ (-c1)) with hs_def
  have hs1 : s < 1 :=
    max_lt (inv_lt_one_of_one_lt₀ hp1) (Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith))
  have hs0 : 0 < s := lt_of_lt_of_le (inv_pos.2 hp0) (le_max_left _ _)
  have hA : 0 < ‖TD.eps 0 - 1‖ := by rw [TD.norm_eps_sub_one]; exact Real.rpow_pos_of_pos hp0 _
  have hA1 : ‖TD.eps 0 - 1‖ < 1 := by
    rw [TD.norm_eps_sub_one]
    apply Real.rpow_lt_one_of_one_lt_of_neg hp1
    have h3 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have := div_pos hp0 h3
    linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hA hs1
  set t : Cb := TD.eps n - 1 with ht_def
  set r : ℝ := ‖t‖ with hr_def
  have hrpow : r ^ (p ^ n) = ‖TD.eps 0 - 1‖ := by
    rw [hr_def, ← norm_pow, ht_def, sub_pow_char_pow, one_pow, tilt_eps_pow_prime_pow]
  have hrs : s < r := by
    by_contra! h
    have hpn : n ≤ p ^ n := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
    have e1 : r ^ (p ^ n) ≤ s ^ (p ^ n) := pow_le_pow_left₀ (norm_nonneg _) h _
    have e2 : s ^ (p ^ n) ≤ s ^ n := pow_le_pow_of_le_one hs0.le hs1.le hpn
    linarith
  have hr0 : 0 < r := hs0.trans hrs
  have hr1 : r < 1 := by
    by_contra! h
    have : 1 ≤ r ^ (p ^ n) := one_le_pow₀ h
    linarith
  have htfix : ∀ σ ∈ cyclotomicCharKer p, σ • t = t := by
    intro σ hσ
    have hc : inertiaCyclotomicChar p σ = 1 := MonoidHom.mem_ker.1 hσ
    have he := TD.eps_act σ n 1 (by rw [hc]; simp)
    rw [ht_def, smul_sub, smul_one, he, pow_one]
  obtain ⟨αb, hαfix, hαn, Q, hQ, hu, hsum⟩ :=
    T1b_B p TD r⁻¹ ((one_lt_inv₀ hr0).2 hr1) H1 H2 hH1 h12
  set β : Cb := t * αb with hβ_def
  have hβ : ‖β‖ ≤ 1 := by
    rw [hβ_def, norm_mul]
    calc r * ‖αb‖ ≤ r * r⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hr0.ne'
  have hβsum : ∑ q ∈ Q, q • β = t := by
    have e : ∀ q ∈ Q, q • β = t * q • αb := fun q hq => by
      rw [hβ_def, smul_mul', htfix q (Subgroup.mem_inf.1 (hQ q hq)).2]
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, hsum, mul_one]
  have hzfix : ∀ σ ∈ H1, σ ∈ H2 ⊓ cyclotomicCharKer p → σ • TD.sharp β = TD.sharp β := by
    intro σ h1 hm
    have h0 := (Subgroup.mem_inf.1 hm).2
    rw [← TD.sharp_equiv, hβ_def, smul_mul', htfix σ h0,
      hαfix σ (Subgroup.mem_inf.2 ⟨h1, h0⟩)]
  have hadd := norm_sharp_sum_sub_sum_sharp_le₂ p TD Q (fun q => q • β) (fun q _ => by rw [TD.isom]; exact hβ)
  rw [hβsum] at hadd
  have hy_eq : ∑ q ∈ Q, TD.sharp (q • β) = ∑ q ∈ Q, q • TD.sharp β :=
    Finset.sum_congr rfl (fun q _ => TD.sharp_equiv q β)
  rw [hy_eq] at hadd
  have hyr : r ≤ ‖∑ q ∈ Q, q • TD.sharp β‖ := by
    by_contra! h
    have e : ‖TD.sharp t‖ ≤ max (p : ℝ)⁻¹ ‖∑ q ∈ Q, q • TD.sharp β‖ := by
      have e2 : TD.sharp t = (TD.sharp t - ∑ q ∈ Q, q • TD.sharp β) + ∑ q ∈ Q, q • TD.sharp β := by
        ring
      rw [e2]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max hadd le_rfl)
    rw [TD.sharp_norm] at e
    have : max (p : ℝ)⁻¹ ‖∑ q ∈ Q, q • TD.sharp β‖ < r :=
      max_lt ((le_max_left _ _).trans_lt hrs) h
    linarith
  have hy0 : ∑ q ∈ Q, q • TD.sharp β ≠ 0 := by
    intro h
    rw [h, norm_zero] at hyr
    linarith
  obtain ⟨hfix, hsum1⟩ := sum_translates_normalized_eq_one (H2 ⊓ cyclotomicCharKer p) H1 Q hQ hu _ hzfix hy0
  refine ⟨_, ?_, ?_, Q, hQ, hu, hsum1⟩
  · intro σ hσ
    obtain ⟨h1, h0⟩ := Subgroup.mem_inf.1 hσ
    exact hfix σ h1 (Subgroup.mem_inf.2 ⟨h12 h1, h0⟩)
  · rw [norm_mul, norm_inv, TD.sharp_norm]
    have hpc : 0 < (p : ℝ) ^ c1 := Real.rpow_pos_of_pos hp0 _
    have hlt : ((p : ℝ) ^ c1)⁻¹ < r := by
      rw [← Real.rpow_neg hp0.le]
      exact (le_max_right _ _).trans_lt hrs
    calc ‖β‖ * ‖∑ q ∈ Q, q • TD.sharp β‖⁻¹ ≤ 1 * r⁻¹ :=
          mul_le_mul hβ (inv_anti₀ hr0 hyr) (inv_nonneg.2 (norm_nonneg _)) zero_le_one
      _ = r⁻¹ := one_mul _
      _ ≤ (p : ℝ) ^ c1 := inv_le_of_inv_le₀ hpc hlt.le

end C

end

end AbsoluteGrothendieck.SenDataFromTilt.AlmostSurjectiveTrace₂
