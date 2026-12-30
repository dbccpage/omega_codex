import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part13

noncomputable section
namespace ProPGrothendieck.CurveTowers.F
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ}

theorem s0_nat (hc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (n : ℕ) : v (n : F) = ‖(n : ℚ_[p])‖ := by
  rw [← map_natCast (algebraMap (Qb p) F), hc, ← map_natCast (algebraMap ℚ_[p] (Qb p)), PadicAlgCl.norm_extends]

theorem s0_disc {ρ : ℝ} (h : 0 ≤ ρ) : ∃ r, 0 ≤ r ∧ r < 1 ∧ ∀ n : ℤ, ρ ^ n < 1 → ρ ^ n ≤ r := by
  have key : ∀ σ : ℝ, 1 < σ → ∀ n : ℤ, σ ^ n < 1 → σ ^ n ≤ σ⁻¹ := fun σ hσ n hn => by
    rw [← zpow_neg_one]
    exact zpow_le_zpow_right₀ hσ.le (by have := (zpow_lt_one_iff_right₀ hσ).1 hn; omega)
  rcases h.eq_or_lt with rfl | h0
  · refine ⟨0, le_rfl, one_pos, fun n hn => ?_⟩
    by_cases h1 : n = 0
    · simp [h1] at hn
    · simp [zero_zpow n h1]
  rcases lt_trichotomy ρ 1 with h1 | rfl | h1
  · refine ⟨ρ, h, h1, fun n hn => ?_⟩
    simpa using key ρ⁻¹ ((one_lt_inv₀ h0).2 h1) (-n) (by simpa using hn)
  · exact ⟨0, le_rfl, one_pos, fun n hn => by simp at hn⟩
  · exact ⟨ρ⁻¹, by positivity, inv_lt_one_of_one_lt₀ h1, key ρ h1⟩

theorem s0_exp (hv : IsNonarchimedean v) (hc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {s : F}
    (h : IsSmoothWithCoordinate v D L s) (a : F) (ha : a ∈ L) : ∃ b : Fin p → L, v (a - ∑ i, s ^ i.1 * (b i).1 ^ p) ≤ v a * v (p : F) := by
  classical
  have hp1 : v (p : F) < 1 := by rw [s0_nat hc]; exact Padic.norm_p_lt_one
  have hp0 : 0 < v (p : F) := by rw [s0_nat hc]; exact norm_pos_iff.2 (Nat.cast_ne_zero.2 hp.out.ne_zero)
  obtain ⟨⟨hs, hs1, hs2⟩, h2, -⟩ := h
  obtain ⟨N, ϖ, hN, hA, hϖ, hx⟩ := h2 {⟨a, ha⟩, ⟨s, hs⟩}
  have haN : a ∈ N := hA ⟨a, ha⟩ (by simp)
  have hsN : s ∈ N := hA ⟨s, hs⟩ (by simp)
  obtain ⟨r, r0, r1, hr⟩ := s0_disc (norm_nonneg ϖ)
  have bd : ∀ (x : F) (b : Fin p → L), v (x - ∑ i, s ^ i.1 * (b i).1 ^ p) ≤ v x → ∀ j, v (b j) ^ p ≤ v x := fun x b hb j => by
    refine (s0_one hv hp1 L.toSubfield hs hs1 hs2 (fun i => (b i).1) (fun i => (b i).2) j).trans ?_
    have := s0_sub hv x (x - ∑ i, s ^ i.1 * (b i).1 ^ p)
    rw [sub_sub_cancel] at this
    exact this.trans (max_le le_rfl hb)
  have step : ∀ x ∈ N, ∃ b : Fin p → L, x - ∑ i, s ^ i.1 * (b i).1 ^ p ∈ N ∧ v (x - ∑ i, s ^ i.1 * (b i).1 ^ p) ≤ r * v x := by
    intro x hxN
    by_cases x0 : x = 0
    · exact ⟨0, by simp [x0, hp.out.ne_zero]⟩
    obtain ⟨n, hn⟩ := (hx x hxN).1 x0
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (ϖ ^ n) hp.out.pos
    have hw : algebraMap _ F d ^ p ∈ N := by rw [← map_pow, hd, map_zpow₀]; exact zpow_mem hϖ n
    have hw1 : v (algebraMap _ F d ^ p) = v x := by rw [← map_pow, hd, hc, norm_zpow, hn]
    generalize hu : algebraMap (Qb p) F d = u at hw hw1
    have huL : u ∈ L := hu ▸ L.algebraMap_mem d
    have xp := v.pos x0
    have w0 : u ^ p ≠ 0 := fun h => by rw [h, map_zero] at hw1; exact xp.ne hw1
    obtain ⟨b, hb⟩ := (hx (x / u ^ p) (div_mem hxN hw)).2 (by rw [map_div₀, hw1, div_self xp.ne'])
    have hm : x / u ^ p - ∑ i, s ^ i.1 * (b i).1 ^ p ∈ N :=
      sub_mem (div_mem hxN hw) (sum_mem fun i _ => mul_mem (pow_mem hsN _) (pow_mem (b i).2 _))
    have e : x - ∑ i : Fin p, s ^ i.1 * (u * (b i).1) ^ p = (x / u ^ p - ∑ i, s ^ i.1 * (b i).1 ^ p) * u ^ p := by
      rw [sub_mul, div_mul_cancel₀ _ w0, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    refine ⟨fun i => ⟨u * b i, mul_mem huL (hN (b i).2)⟩, ?_⟩
    simp only [e]
    refine ⟨mul_mem hm hw, ?_⟩
    rw [map_mul, hw1]
    refine mul_le_mul_of_nonneg_right ?_ xp.le
    by_cases e0 : x / u ^ p - ∑ i, s ^ i.1 * (b i).1 ^ p = 0
    · rw [e0, map_zero]; exact r0
    obtain ⟨m, hm⟩ := (hx _ hm).1 e0
    rw [hm] at hb ⊢
    exact hr m hb
  have iter : ∀ k : ℕ, ∀ x ∈ N, ∃ b : Fin p → L, v (x - ∑ i, s ^ i.1 * (b i).1 ^ p) ≤ max (r ^ k) (v (p : F)) * v x := by
    intro k
    induction k with
    | zero => exact fun x _ => ⟨0, by simp [hp.out.ne_zero, max_eq_left hp1.le]⟩
    | succ k ih =>
      intro x hxN
      obtain ⟨c, hc1, hc2⟩ := step x hxN
      obtain ⟨b, hb⟩ := ih _ hc1
      have x0 := v.nonneg x
      have hc3 := hc2.trans (mul_le_of_le_one_left x0 r1.le)
      have m1 : max (r ^ k) (v (p : F)) ≤ 1 := max_le (pow_le_one₀ r0 r1.le) hp1.le
      have hb3 := bd _ b (hb.trans (mul_le_of_le_one_left (v.nonneg _) m1))
      refine ⟨b + c, ?_⟩
      have e : x - ∑ i : Fin p, s ^ i.1 * ((b + c) i).1 ^ p = (x - ∑ i, s ^ i.1 * (c i).1 ^ p - ∑ i, s ^ i.1 * (b i).1 ^ p) -
          ∑ i : Fin p, s ^ i.1 * (((b i).1 + (c i).1) ^ p - (b i).1 ^ p - (c i).1 ^ p) := by
        simp only [mul_sub, Finset.sum_sub_distrib, Pi.add_apply, IntermediateField.coe_add]; ring
      rw [e]
      refine (s0_sub hv _ _).trans (max_le (hb.trans ?_) (s0_sum hv _ _ (by positivity) fun i _ => ?_))
      · refine (mul_le_mul_of_nonneg_left hc2 (by positivity)).trans ?_
        rw [← mul_assoc, max_mul_of_nonneg _ _ r0, pow_succ]
        gcongr
        exact mul_le_of_le_one_right hp0.le r1.le
      · rw [map_mul, map_pow]
        refine (mul_le_of_le_one_left (v.nonneg _) (pow_le_one₀ (v.nonneg _) hs1)).trans
          ((s0_add_pow hv _ _ ((hb3 i).trans hc3) (bd x c hc3 i)).trans ?_)
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) x0
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hp0 r1
  obtain ⟨b, hb⟩ := iter k a haN
  exact ⟨b, by rwa [max_eq_right hk.le, mul_comm] at hb⟩

theorem s0_der (hv : IsNonarchimedean v) (hc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {s : F}
    (h : IsSmoothWithCoordinate v D L s) (a : F) (ha : a ∈ L) (a1 : v a ≤ 1) : ResidueNotPthPower v L a ↔ v (D a) = v (D s) := by
  have hp1 : v (p : F) < 1 := by rw [s0_nat hc]; exact Padic.norm_p_lt_one
  obtain ⟨b, hb⟩ := s0_exp hv hc h a ha
  obtain ⟨⟨hs, hs1, hs2⟩, -, -, d0, hD⟩ := h
  have dp := v.pos d0
  have sm : ∀ x ∈ L, v x < 1 → v (D x) < v (D s) := fun x hx h1 => (hD x hx).2.trans_lt (mul_lt_of_lt_one_left dp h1)
  have pw : ∀ x ∈ L, v x ≤ 1 → v (D (x ^ p)) < v (D s) := fun x hx h1 => by
    rw [D.leibniz_pow, nsmul_eq_mul, smul_eq_mul, map_mul, map_mul, map_pow]
    calc _ ≤ v (p : F) * (1 * (1 * v (D s))) := by
          gcongr
          · exact pow_le_one₀ (v.nonneg _) h1
          · exact (hD x hx).2.trans (by gcongr)
      _ < _ := by rw [one_mul, one_mul]; exact mul_lt_of_lt_one_left dp hp1
  have one := s0_one hv hp1 L.toSubfield hs hs1 hs2
  constructor
  · rintro ⟨-, -, h3⟩
    refine le_antisymm ((hD a ha).2.trans (mul_le_of_le_one_left dp.le a1)) (not_lt.1 fun hlt => ?_)
    have hb' := hb.trans_lt (mul_lt_one_of_nonneg_of_lt_one_right a1 (v.nonneg _) hp1)
    have hL : a - ∑ i, s ^ i.1 * (b i).1 ^ p ∈ L := sub_mem ha (sum_mem fun i _ => mul_mem (pow_mem hs _) (pow_mem (b i).2 _))
    have hb1 : ∀ j, v (b j) ≤ 1 := fun j => by
      refine (pow_le_one_iff_of_nonneg (v.nonneg _) hp.out.ne_zero).1 ((one (fun i => (b i).1) (fun i => (b i).2) j).trans ?_)
      have := s0_sub hv a (a - ∑ i, s ^ i.1 * (b i).1 ^ p)
      rw [sub_sub_cancel] at this
      exact this.trans (max_le a1 hb'.le)
    choose c hc' using fun i : Fin p => IsAlgClosed.exists_pow_nat_eq ((i.1 : ℕ) : Qb p) hp.out.pos
    have hc2 : ∀ i, algebraMap _ F (c i) ^ p = (i.1 : F) := fun i => by rw [← map_pow, hc', map_natCast]
    have e : (∑ i : Fin p, s ^ i.1 * (algebraMap _ F (c i) * (b i).1) ^ p) * D s =
        s * (D a - D (a - ∑ i, s ^ i.1 * (b i).1 ^ p) - ∑ i : Fin p, s ^ i.1 * D ((b i).1 ^ p)) := by
      rw [map_sub, sub_sub_cancel, map_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow, hc2, D.leibniz, D.leibniz_pow s, nsmul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      rcases i with ⟨_ | i, hi⟩
      · simp
      · simp only [Nat.add_sub_cancel]; ring
    have lt : v (∑ i : Fin p, s ^ i.1 * (algebraMap _ F (c i) * (b i).1) ^ p) < 1 := by
      rw [← mul_lt_iff_lt_one_left dp, ← map_mul, e, map_mul]
      refine (mul_le_of_le_one_left (v.nonneg _) hs1).trans_lt ((s0_sub hv _ _).trans_lt (max_lt ((s0_sub hv _ _).trans_lt (max_lt hlt (sm _ hL hb')))
        (valuation_sum_lt hv _ _ dp fun i _ => ?_)))
      rw [map_mul, map_pow]
      exact (mul_le_of_le_one_left (v.nonneg _) (pow_le_one₀ (v.nonneg _) hs1)).trans_lt (pw _ (b i).2 (hb1 i))
    let z : Fin p := ⟨0, hp.out.pos⟩
    refine absurd (h3 _ (b z).2) (not_le.2 ?_)
    have e2 : a - (b z).1 ^ p = (a - ∑ i, s ^ i.1 * (b i).1 ^ p) + ∑ i ∈ Finset.univ.erase z, s ^ i.1 * (b i).1 ^ p := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)]; simp only [z, pow_zero]; ring
    rw [e2]
    refine (hv _ _).trans_lt (max_lt hb' (valuation_sum_lt hv _ _ one_pos fun i hi => ?_))
    have := (one (fun i => algebraMap _ F (c i) * (b i).1) (fun i => mul_mem (L.algebraMap_mem _) (b i).2) i).trans_lt lt
    have i0 : 0 < i.1 := Nat.pos_of_ne_zero fun h => Finset.ne_of_mem_erase hi (Fin.ext h)
    rw [← map_pow, mul_pow, hc2, map_mul, s0_nat hc, Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd hp.out).2 (Nat.not_dvd_of_pos_of_lt i0 i.2)), one_mul] at this
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left (v.nonneg _) (pow_le_one₀ (v.nonneg _) hs1)).trans_lt this
  · refine fun h => ⟨ha, a1, fun x hx => not_lt.1 fun hlt => ?_⟩
    have x1 : v x ≤ 1 := by
      refine (pow_le_one_iff_of_nonneg (v.nonneg _) hp.out.ne_zero).1 ?_
      have := s0_sub hv a (a - x ^ p)
      rw [sub_sub_cancel, map_pow] at this
      exact this.trans (max_le a1 hlt.le)
    have := (hv _ _).trans_lt (max_lt (sm _ (sub_mem ha (pow_mem hx p)) hlt) (pw x hx x1))
    rw [← map_add, sub_add_cancel, h] at this
    exact lt_irrefl _ this

theorem s0_holds : S0 := by
  classical
  intro p hp F _ _ v D L _ hv hc s h
  have hp1 : v (p : F) < 1 := by rw [s0_nat hc]; exact Padic.norm_p_lt_one
  refine ⟨fun b j => s0_one hv hp1 L.toSubfield h.1.1 h.1.2.1 h.1.2.2 (fun i => (b i).1) (fun i => (b i).2) j,
    fun a ha => ⟨s0_exp hv hc h a ha, s0_der hv hc h a ha, fun hr => ?_⟩⟩
  have e := (s0_der hv hc h a ha hr.2.1).1 hr
  obtain ⟨⟨hs, hs1, hs2⟩, h2, h3, d0, hD⟩ := h
  refine ⟨hr, fun A => ?_, h3, fun h => d0 (by rwa [h, map_zero, eq_comm, v.eq_zero] at e), by rwa [e]⟩
  obtain ⟨N, ϖ, hN, hA, hϖ, hx⟩ := h2 (insert ⟨a, ha⟩ (insert ⟨s, hs⟩ A))
  exact ⟨N, ϖ, hN, fun x hx => hA x (by simp [hx]), hϖ, fun x hxN => ⟨(hx x hxN).1,
    s0_chg hv hp1 N (hA ⟨s, hs⟩ (by simp)) hs1 (fun b hb => hs2 b (hN hb)) (hA ⟨a, ha⟩ (by simp)) hr.2.1 (fun b hb => hr.2.2 b (hN hb))
      (fun y hy => (hx y hy).2) x hxN⟩⟩
end ProPGrothendieck.CurveTowers.F
