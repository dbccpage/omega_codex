import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.Tilt.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.ResidueField.TeichmullerLifting

namespace AbsoluteGrothendieck.SenDataFromTilt.CyclotomicKernelFixedField₂

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem ultrametric_norm_sub_le_max {F : Type*} [SeminormedAddCommGroup F] [IsUltrametricDist F] (a b : F) :
    ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg, ← norm_neg b]; exact IsUltrametricDist.norm_add_le_max _ _

section Tilt

variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb] (TP : AbsoluteGrothendieck.SenDataFromTilt.T1.PreTiltData p Cb)

theorem preTilt_sharp_zero : TP.sharp 0 = 0 := by
  have h := TP.sharp_norm 0
  rw [norm_zero] at h
  exact norm_eq_zero.1 h

theorem inv_prime_cast_le_one : (p : ℝ)⁻¹ ≤ 1 := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  exact inv_le_one_of_one_le₀ hp1

theorem inv_prime_cast_pos : (0 : ℝ) < (p : ℝ)⁻¹ := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  exact inv_pos.2 hp0

theorem tilt_norm_sub_le_one {a b : Cb} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a - b‖ ≤ 1 :=
  (ultrametric_norm_sub_le_max a b).trans (max_le ha hb)

theorem norm_sub_le_inv_of_norm_sharp_sub_sharp_le {a b : Cb} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (h : ‖TP.sharp a - TP.sharp b‖ ≤ (p : ℝ)⁻¹) : ‖a - b‖ ≤ (p : ℝ)⁻¹ := by
  have hab := tilt_norm_sub_le_one ha hb
  have h1 := TP.sharp_add (a - b) b hab hb
  rw [sub_add_cancel] at h1
  have e : TP.sharp (a - b) =
      (TP.sharp a - TP.sharp b) - (TP.sharp a - TP.sharp (a - b) - TP.sharp b) := by ring
  rw [← TP.sharp_norm, e]
  exact (ultrametric_norm_sub_le_max _ _).trans (max_le h h1)

theorem norm_sharp_sum_range_sub_sum_le (n : ℕ) (a : ℕ → Cb) (ha : ∀ i, ‖a i‖ ≤ 1) :
    ‖TP.sharp (∑ i ∈ Finset.range n, a i) - ∑ i ∈ Finset.range n, TP.sharp (a i)‖ ≤ (p : ℝ)⁻¹ := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, preTilt_sharp_zero TP, sub_zero, norm_zero]
    exact (inv_prime_cast_pos (p := p)).le
  | succ n ih =>
    have hS : ‖∑ i ∈ Finset.range n, a i‖ ≤ 1 :=
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ha i
    have h1 := TP.sharp_add _ _ hS (ha n)
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have e : TP.sharp (∑ i ∈ Finset.range n, a i + a n) -
        (∑ i ∈ Finset.range n, TP.sharp (a i) + TP.sharp (a n)) =
        (TP.sharp (∑ i ∈ Finset.range n, a i + a n) - TP.sharp (∑ i ∈ Finset.range n, a i) -
          TP.sharp (a n)) +
        (TP.sharp (∑ i ∈ Finset.range n, a i) - ∑ i ∈ Finset.range n, TP.sharp (a i)) := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 ih)

theorem preTiltData_norm_eps (m : ℕ) : ‖TP.eps m‖ = 1 := by
  rw [← TP.sharp_norm]
  have h := (TP.eps_sharp m).1
  have h1 : ‖TP.sharp (TP.eps m)‖ ^ (p ^ m) = 1 := by rw [← norm_pow, h, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _)
    (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)).1 h1

theorem isPrimitiveRoot_sharp_eps (m : ℕ) (hm : 1 ≤ m) : IsPrimitiveRoot (TP.sharp (TP.eps m)) (p ^ m) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have h := TP.eps_sharp (n + 1)
  have hnot : ¬ TP.sharp (TP.eps (n + 1)) ^ p ^ n = 1 := by
    have := h.2 (Nat.succ_pos n)
    simpa using this
  have ho := orderOf_eq_prime_pow hnot h.1
  rw [← ho]
  exact IsPrimitiveRoot.orderOf _

theorem isFixedBySubgroup_iterateFrobeniusEquiv_symm (n : ℕ) (x : Cb) (hx : isFixedBySubgroup p (cyclotomicCharKer p) x) :
    isFixedBySubgroup p (cyclotomicCharKer p) ((iterateFrobeniusEquiv Cb p n).symm x) := by
  intro σ hσ
  set y := (iterateFrobeniusEquiv Cb p n).symm x with hy
  have hyx : y ^ (p ^ n) = x := by
    have := (iterateFrobeniusEquiv Cb p n).apply_symm_apply x
    rwa [iterateFrobeniusEquiv_apply] at this
  apply (iterateFrobeniusEquiv Cb p n).injective
  show (σ • y) ^ p ^ n = y ^ p ^ n
  rw [← smul_pow', hyx]
  exact hx σ hσ

theorem dvd_prime_pow_totient_sub_one_and_not_dvd (N : ℕ) (hN : 0 < N) (hpN : ¬ p ∣ N) :
    N ∣ p ^ Nat.totient N - 1 ∧ 0 < p ^ Nat.totient N - 1 ∧ ¬ p ∣ p ^ Nat.totient N - 1 := by
  have hp := (Fact.out : p.Prime)
  have hcop : p.Coprime N := (Nat.Prime.coprime_iff_not_dvd hp).2 hpN
  have ht : 0 < Nat.totient N := Nat.totient_pos.2 hN
  have h2 : p ≤ p ^ Nat.totient N := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ Nat.totient N := Nat.pow_le_pow_right hp.pos ht
  have h1 : 1 ≤ p ^ Nat.totient N := le_trans hp.one_lt.le h2
  refine ⟨?_, ?_, ?_⟩
  · exact (Nat.modEq_iff_dvd' h1).1 (Nat.ModEq.pow_totient hcop).symm
  · have := hp.two_le; omega
  · intro hd
    have hdp : p ∣ p ^ Nat.totient N := dvd_pow_self p ht.ne'
    have : p ∣ p ^ Nat.totient N - (p ^ Nat.totient N - 1) := Nat.dvd_sub hdp hd
    rw [Nat.sub_sub_self h1] at this
    exact hp.one_lt.ne' (Nat.dvd_one.1 this)

theorem eq_one_of_pow_eq_one_of_norm_sub_one_lt (u : Cb) (N : ℕ) (hN : 0 < N) (hpN : ¬ p ∣ N) (hu : u ^ N = 1)
    (h1 : ‖u - 1‖ < 1) : u = 1 := by
  obtain ⟨hNQ, hQ0, -⟩ := dvd_prime_pow_totient_sub_one_and_not_dvd N hN hpN
  set q := p ^ Nat.totient N with hqdef
  have hqQ : q = (q - 1) + 1 := by omega
  have huQ : u ^ (q - 1) = 1 := by
    obtain ⟨d, hd⟩ := hNQ
    rw [hd, pow_mul, hu, one_pow]
  have huq : u ^ q = u := by rw [hqQ, pow_succ, huQ, one_mul]
  have e : (u - 1) ^ q = u - 1 := by rw [hqdef, sub_pow_char_pow, one_pow, ← hqdef, huq]
  have hr : ‖u - 1‖ ^ (q - 1) * ‖u - 1‖ = 1 * ‖u - 1‖ := by
    rw [← pow_succ, ← hqQ, ← norm_pow, e, one_mul]
  by_contra hne
  have h0 : ‖u - 1‖ ≠ 0 := by
    intro h; exact hne (sub_eq_zero.1 (norm_eq_zero.1 h))
  have h2 := mul_right_cancel₀ h0 hr
  have h3 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hQ0.ne').1 h2
  linarith

theorem exists_norm_sharp_sub_teichmuller_le (c : ℂ_[p]) (hc : c = 0 ∨ ∃ N : ℕ, 0 < N ∧ ¬ p ∣ N ∧ c ^ N = 1) :
    ∃ w : Cb, (w = 0 ∨ w ∈ primeToPRootsOfUnity p) ∧ ‖w‖ ≤ 1 ∧ ‖TP.sharp w - c‖ ≤ (p : ℝ)⁻¹ := by
  rcases hc with rfl | ⟨N, hN, hpN, hcN⟩
  · exact ⟨0, Or.inl rfl, by simp, by
      rw [preTilt_sharp_zero TP, sub_zero, norm_zero]; exact (inv_prime_cast_pos (p := p)).le⟩
  have hp := (Fact.out : p.Prime)
  obtain ⟨hNQ, hQ0, hpQ⟩ := dvd_prime_pow_totient_sub_one_and_not_dvd N hN hpN
  set q := p ^ Nat.totient N with hqdef
  set Q := q - 1 with hQdef
  have hqQ : q = Q + 1 := by omega
  have hq1 : 1 < q := by omega
  have hcnorm : ‖c‖ = 1 := by
    have h1 : ‖c‖ ^ N = 1 := by rw [← norm_pow, hcN, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN.ne').1 h1
  have hcQ : c ^ Q = 1 := by
    obtain ⟨d, hd⟩ := hNQ
    rw [hd, pow_mul, hcN, one_pow]
  have hcq : c ^ q = c := by rw [hqQ, pow_succ, hcQ, one_mul]
  have hcqk : ∀ k, c ^ (q ^ k) = c := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_mul, ih, hcq]
  obtain ⟨x, hx1, hxc⟩ := TP.sharp_lift c hcnorm.le
  have hxn : ‖x‖ = 1 := by
    refine le_antisymm hx1 ?_
    rw [← TP.sharp_norm]
    by_contra hlt
    push Not at hlt
    have : ‖c‖ < 1 := by
      have e : c = TP.sharp x - (TP.sharp x - c) := by ring
      rw [e]
      exact lt_of_le_of_lt (ultrametric_norm_sub_le_max _ _)
        (max_lt hlt (lt_of_le_of_lt hxc (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))))
    linarith
  have hxQ : ‖x ^ Q - 1‖ ≤ (p : ℝ)⁻¹ := by
    apply norm_sub_le_inv_of_norm_sharp_sub_sharp_le TP (by rw [norm_pow, hxn, one_pow]) (by rw [norm_one])
    rw [map_pow, map_one, ← hcQ]
    refine (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Res.norm_pow_sub_pow_le_of_norm_le_one ?_ hcnorm.le Q).trans hxc
    rw [TP.sharp_norm]; exact hx1
  set s : ℕ → Cb := fun k => x ^ (q ^ k) with hs
  have hsn : ∀ k, ‖s k‖ = 1 := fun k => by simp only [hs, norm_pow, hxn, one_pow]
  have hstep : ∀ k, s (k + 1) = s k ^ q := fun k => by simp only [hs, pow_succ, pow_mul]
  have hdiff : ∀ k, ‖s (k + 1) - s k‖ ≤ ((p : ℝ)⁻¹) ^ (q ^ k) := by
    intro k
    have e : s (k + 1) - s k = s k * ((x ^ Q - 1) ^ (q ^ k)) := by
      have hqk : q ^ k = p ^ (Nat.totient N * k) := by rw [hqdef, pow_mul]
      rw [hqk, sub_pow_char_pow, one_pow, ← hqk]
      simp only [hs]
      rw [pow_succ, mul_comm (q ^ k) q, hqQ, add_mul, one_mul, pow_add, ← pow_mul, mul_comm Q]
      ring
    rw [e, norm_mul, hsn, one_mul, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hxQ _
  have hgeo : ∀ k, dist (s k) (s (k + 1)) ≤ 1 * ((p : ℝ)⁻¹) ^ k := by
    intro k
    rw [dist_comm, dist_eq_norm, one_mul]
    refine (hdiff k).trans ?_
    exact pow_le_pow_of_le_one (inv_prime_cast_pos (p := p)).le (inv_prime_cast_le_one (p := p))
      (Nat.lt_pow_self hq1).le
  have hcau : CauchySeq s := cauchySeq_of_le_geometric _ _
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)) hgeo
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcau
  have hwq : w ^ q = w := by
    have h1 : Tendsto (fun k => s k ^ q) atTop (𝓝 (w ^ q)) := hw.pow q
    have h2 : Tendsto (fun k => s (k + 1)) atTop (𝓝 w) := (tendsto_add_atTop_iff_nat 1).2 hw
    simp only [hstep] at h2
    exact tendsto_nhds_unique h1 h2
  have hwn : ‖w‖ = 1 := by
    have h1 : Tendsto (fun k => ‖s k‖) atTop (𝓝 ‖w‖) := hw.norm
    simp only [hsn] at h1
    exact (tendsto_nhds_unique tendsto_const_nhds h1).symm
  have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hwn; exact zero_ne_one hwn
  have hwQ : w ^ Q = 1 := by
    have : w ^ Q * w = 1 * w := by rw [← pow_succ, ← hqQ, hwq, one_mul]
    exact mul_right_cancel₀ hw0 this
  refine ⟨w, Or.inr ⟨Q, hQ0, hpQ, hwQ⟩, hwn.le, ?_⟩
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.1 hw _ (inv_prime_cast_pos (p := p))
  have hdk : ‖w - s k‖ ≤ (p : ℝ)⁻¹ := by
    have := hk k le_rfl
    rw [dist_comm, dist_eq_norm] at this
    exact this.le
  have hsk : ‖TP.sharp (s k) - c‖ ≤ (p : ℝ)⁻¹ := by
    have e : TP.sharp (s k) = TP.sharp x ^ (q ^ k) := by simp only [hs, map_pow]
    rw [e]
    conv_lhs => rw [← hcqk k]
    refine (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Res.norm_pow_sub_pow_le_of_norm_le_one ?_ hcnorm.le _).trans hxc
    rw [TP.sharp_norm]; exact hx1
  have h1 := TP.sharp_add (w - s k) (s k) (hdk.trans (inv_prime_cast_le_one (p := p))) (hsn k).le
  rw [sub_add_cancel] at h1
  have h2 : ‖TP.sharp (w - s k)‖ ≤ (p : ℝ)⁻¹ := by rw [TP.sharp_norm]; exact hdk
  have e : TP.sharp w - c = (TP.sharp w - TP.sharp (w - s k) - TP.sharp (s k)) +
      TP.sharp (w - s k) + (TP.sharp (s k) - c) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hsk)
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)

end Tilt

end

end AbsoluteGrothendieck.SenDataFromTilt.CyclotomicKernelFixedField₂
