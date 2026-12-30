import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.Statement

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants

noncomputable section

open MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt

theorem dvd_mul_choose (p e k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ p ^ e) (hp : 1 ≤ p ^ e) :
    p ^ e ∣ k * (p ^ e).choose k := by
  obtain ⟨n, hn⟩ : ∃ n, p ^ e = n + 1 := ⟨p ^ e - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [hn, mul_comm, ← Nat.add_one_mul_choose_eq]
  exact Dvd.intro _ rfl

theorem rpow_neg_padicValNat_choose_le (p : ℕ) (hp : p.Prime) (e k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ p ^ e) :
    (p : ℝ) ^ (-(padicValNat p ((p ^ e).choose k) : ℝ)) ≤ (k : ℝ) * ((p : ℝ) ^ e)⁻¹ := by
  have := Fact.mk hp
  have hpe : 1 ≤ p ^ e := Nat.one_le_pow _ _ hp.pos
  have hc : (p ^ e).choose k ≠ 0 := (Nat.choose_pos hk).ne'
  have hk0 : k ≠ 0 := by omega
  have hd := dvd_mul_choose p e k hk1 hk hpe
  have hle : e ≤ padicValNat p (k * (p ^ e).choose k) :=
    (padicValNat_dvd_iff_le (Nat.mul_ne_zero hk0 hc)).mp hd
  rw [padicValNat.mul hk0 hc] at hle
  have hpk : p ^ padicValNat p k ≤ k := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  set vc := padicValNat p ((p ^ e).choose k)
  set vk := padicValNat p k
  have key : (p : ℝ) ^ e ≤ (k : ℝ) * (p : ℝ) ^ vc := by
    have : p ^ e ≤ k * p ^ vc :=
      calc p ^ e ≤ p ^ (vk + vc) := Nat.pow_le_pow_right hp.pos hle
        _ = p ^ vk * p ^ vc := pow_add _ _ _
        _ ≤ k * p ^ vc := Nat.mul_le_mul_right _ hpk
    exact_mod_cast this
  rw [Real.rpow_neg hp0.le, Real.rpow_natCast]
  have h1 : (0 : ℝ) < (p : ℝ) ^ vc := by positivity
  have h2 : (0 : ℝ) < (p : ℝ) ^ e := by positivity
  calc ((p : ℝ) ^ vc)⁻¹ = ((p : ℝ) ^ vc)⁻¹ * (p : ℝ) ^ e * ((p : ℝ) ^ e)⁻¹ := by
        field_simp
    _ ≤ ((p : ℝ) ^ vc)⁻¹ * ((k : ℝ) * (p : ℝ) ^ vc) * ((p : ℝ) ^ e)⁻¹ := by gcongr
    _ = (k : ℝ) * ((p : ℝ) ^ e)⁻¹ := by field_simp

theorem frobeniusPowerBinomialBound_thm : FrobeniusPowerBinomialBound := by
  intro p hp ε h0 h1 b
  obtain ⟨M, hM⟩ := (tendsto_self_mul_const_pow_of_lt_one h0 h1).bddAbove_range
  have hM' : ∀ k : ℕ, (k : ℝ) * ε ^ k ≤ M := fun k => hM ⟨k, rfl⟩
  have hM0 : 0 ≤ M := le_trans (by simp) (hM' 0)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt (M * (p : ℝ) ^ b) hp1
  refine ⟨e, fun k hk1 hk => ?_⟩
  have h := rpow_neg_padicValNat_choose_le p hp e k hk1 hk
  have hpe : (0 : ℝ) < (p : ℝ) ^ e := by positivity
  have hpb : (0 : ℝ) < (p : ℝ) ^ b := Real.rpow_pos_of_pos hp0 b
  calc _ ≤ (k : ℝ) * ((p : ℝ) ^ e)⁻¹ * ε ^ k := mul_le_mul_of_nonneg_right h (pow_nonneg h0 k)
    _ = ((k : ℝ) * ε ^ k) * ((p : ℝ) ^ e)⁻¹ := by ring
    _ ≤ M * ((p : ℝ) ^ e)⁻¹ := mul_le_mul_of_nonneg_right (hM' k) (by positivity)
    _ ≤ (p : ℝ) ^ (-b) := by
        rw [Real.rpow_neg hp0.le]
        have : M * (p : ℝ) ^ b ≤ (p : ℝ) ^ e := he.le
        calc M * ((p : ℝ) ^ e)⁻¹ = (M * (p : ℝ) ^ b) * ((p : ℝ) ^ e)⁻¹ * ((p : ℝ) ^ b)⁻¹ := by
              field_simp
          _ ≤ (p : ℝ) ^ e * ((p : ℝ) ^ e)⁻¹ * ((p : ℝ) ^ b)⁻¹ := by gcongr
          _ = ((p : ℝ) ^ b)⁻¹ := by field_simp

section Coeff

variable {Cp : Type} [NontriviallyNormedField Cp] [IsUltrametricDist Cp] {σ : Type}

theorem norm_natCast_le_rpow_neg_padicValNat {p : ℕ} [Fact p.Prime] (hp : ‖(p : Cp)‖ = (p : ℝ)⁻¹) (n : ℕ) :
    ‖(n : Cp)‖ ≤ (p : ℝ) ^ (-(padicValNat p n : ℝ)) := by
  set v := padicValNat p n
  obtain ⟨m, hm⟩ : p ^ v ∣ n := pow_padicValNat_dvd
  have h1 : (n : Cp) = (p : Cp) ^ v * m := by rw [hm]; push_cast; ring
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [h1, norm_mul, norm_pow, hp, Real.rpow_neg hp0.le, Real.rpow_natCast, inv_pow]
  calc ((p : ℝ) ^ v)⁻¹ * ‖(m : Cp)‖ ≤ ((p : ℝ) ^ v)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_natCast_le_one Cp m) (by positivity)
    _ = _ := mul_one _

theorem norm_coeff_mul_le_mul₂ {F G : MvPowerSeries σ Cp} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hF : ∀ I, ‖coeff I F‖ ≤ a) (hG : ∀ I, ‖coeff I G‖ ≤ b) :
    ∀ I, ‖coeff I (F * G)‖ ≤ a * b := by
  classical
  intro I
  rw [coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg ha hb) fun x _ => ?_
  rw [norm_mul]
  exact mul_le_mul (hF _) (hG _) (norm_nonneg _) ha

theorem norm_coeff_pow_le_pow {F : MvPowerSeries σ Cp} {a : ℝ} (ha : 0 ≤ a)
    (hF : ∀ I, ‖coeff I F‖ ≤ a) : ∀ k : ℕ, ∀ I, ‖coeff I (F ^ k)‖ ≤ a ^ k := by
  classical
  intro k
  induction k with
  | zero => intro I; rw [pow_zero, pow_zero, coeff_one]; split_ifs <;> simp
  | succ k ih => rw [pow_succ, pow_succ]; exact norm_coeff_mul_le_mul₂ (pow_nonneg ha k) ha ih hF

theorem norm_coeff_C_le (c : Cp) : ∀ I, ‖coeff I (C c : MvPowerSeries σ Cp)‖ ≤ ‖c‖ := by
  classical
  intro I
  rw [coeff_C]
  split_ifs <;> simp

theorem norm_coeff_sum_le {ι : Type} (s : Finset ι) (F : ι → MvPowerSeries σ Cp) {a : ℝ} (ha : 0 ≤ a)
    (hF : ∀ i ∈ s, ∀ I, ‖coeff I (F i)‖ ≤ a) : ∀ I, ‖coeff I (∑ i ∈ s, F i)‖ ≤ a := by
  intro I
  rw [map_sum]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ha fun i hi => hF i hi I

theorem norm_coeff_add_pow_sub_pow_le (q : ℕ) (F0 W : MvPowerSeries σ Cp) (ε B : ℝ) (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (hF0 : ∀ I, ‖coeff I F0‖ ≤ 1) (hW : ∀ I, ‖coeff I W‖ ≤ ε)
    (hbin : ∀ k, 1 ≤ k → k ≤ q → ‖((q.choose k : ℕ) : Cp)‖ * ε ^ k ≤ B) :
    ∀ I, ‖coeff I ((F0 + W) ^ q - F0 ^ q)‖ ≤ B := by
  have hexp : (F0 + W) ^ q - F0 ^ q = ∑ i ∈ Finset.range q,
      W ^ (i + 1) * F0 ^ (q - (i + 1)) * ((q.choose (i + 1) : ℕ) : MvPowerSeries σ Cp) := by
    rw [add_comm, add_pow, Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      add_sub_cancel_right]
  rw [hexp]
  refine norm_coeff_sum_le _ _ hB fun i hi I => ?_
  have hc : ((q.choose (i + 1) : ℕ) : MvPowerSeries σ Cp) = C ((q.choose (i + 1) : ℕ) : Cp) :=
    (map_natCast C _).symm
  rw [hc]
  have hF0' : ∀ I, ‖coeff I (F0 ^ (q - (i + 1)))‖ ≤ 1 := fun I => by
    simpa using norm_coeff_pow_le_pow zero_le_one hF0 (q - (i + 1)) I
  have h1 := norm_coeff_mul_le_mul₂ (pow_nonneg hε _) zero_le_one (norm_coeff_pow_le_pow hε hW (i + 1)) hF0'
  have h2 := norm_coeff_mul_le_mul₂ (mul_nonneg (pow_nonneg hε _) zero_le_one) (norm_nonneg _) h1
    (norm_coeff_C_le ((q.choose (i + 1) : ℕ) : Cp))
  refine (h2 I).trans ?_
  have := hbin (i + 1) (by omega) (by simp at hi; omega)
  calc ε ^ (i + 1) * 1 * ‖((q.choose (i + 1) : ℕ) : Cp)‖
      = ‖((q.choose (i + 1) : ℕ) : Cp)‖ * ε ^ (i + 1) := by ring
    _ ≤ B := this

end Coeff

section Scale

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem almostInvariantPowerScaling_thm {S : W4Base p Cp G} (D : LeafData S) (H : Subgroup G) :
    almostInvariantPowerScaling D H := by
  classical
  intro ε hε b
  have hpr : p.Prime := Fact.out
  obtain ⟨e, he⟩ := frobeniusPowerBinomialBound_thm p hpr (max ε 0) (le_max_right _ _) (max_lt hε zero_lt_one) b
  refine ⟨e, fun κ hκ hκ1 f f0 hf hinv => ?_⟩
  set q := p ^ e with hq
  set ε0 := max ε 0 with hε0
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hpr.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hnp : ‖(p : Cp)‖ = (p : ℝ)⁻¹ := S.norm_p
  have hκpos : 0 < ‖κ‖ := norm_pos_iff.mpr hκ
  have hκq : 0 < ‖κ‖ ^ q := pow_pos hκpos q
  have hκq1 : ‖κ‖ ^ q ≤ 1 := pow_le_one₀ (norm_nonneg _) hκ1
  obtain ⟨N, hN1, hN2⟩ := exists_nat_pow_near (one_le_inv_iff₀.mpr ⟨hκq, hκq1⟩) hp1
  set c : Cp := κ ^ q / (p : Cp) ^ N with hc
  have hnc : ‖c‖ = ‖κ‖ ^ q * (p : ℝ) ^ N := by
    rw [hc, norm_div, norm_pow, norm_pow, hnp, inv_pow, div_inv_eq_mul]
  have hc1 : ‖c‖ ≤ 1 := by
    rw [hnc]
    calc ‖κ‖ ^ q * (p : ℝ) ^ N ≤ ‖κ‖ ^ q * (‖κ‖ ^ q)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hκq.ne'
  have hc2 : (p : ℝ)⁻¹ < ‖c‖ := by
    rw [hnc]
    have h3 := mul_lt_mul_of_pos_left hN2 hκq
    rw [mul_inv_cancel₀ hκq.ne', pow_succ, ← mul_assoc] at h3
    calc (p : ℝ)⁻¹ = 1 * (p : ℝ)⁻¹ := by ring
      _ < ‖κ‖ ^ q * (p : ℝ) ^ N * p * (p : ℝ)⁻¹ := by gcongr
      _ = ‖κ‖ ^ q * (p : ℝ) ^ N := by field_simp
  have hf0 : ∀ I, ‖coeff I (f0 : MvPowerSeries (Fin S.g) Cp)‖ ≤ 1 := fun I => f0.2 I
  have hgcb : ∀ I, ‖coeff I (C c * (f0 : MvPowerSeries (Fin S.g) Cp) ^ q)‖ ≤ 1 := by
    intro I
    have h1 : ∀ I, ‖coeff I ((f0 : MvPowerSeries (Fin S.g) Cp) ^ q)‖ ≤ 1 := fun I => by
      simpa using norm_coeff_pow_le_pow zero_le_one hf0 q I
    have := norm_coeff_mul_le_mul₂ (norm_nonneg c) zero_le_one (norm_coeff_C_le c) h1 I
    linarith
  let g : S.integralPowerSeries := ⟨C c * (f0 : MvPowerSeries (Fin S.g) Cp) ^ q, hgcb⟩
  have key : (p : S.integralPowerSeries) ^ N * g = f ^ q := by
    apply Subtype.ext
    push_cast
    show (p : MvPowerSeries (Fin S.g) Cp) ^ N * (C c * (f0 : MvPowerSeries (Fin S.g) Cp) ^ q) =
      (f : MvPowerSeries (Fin S.g) Cp) ^ q
    rw [hf, mul_pow, ← mul_assoc, ← map_pow C κ q, ← map_natCast (C (σ := Fin S.g)) p,
      ← map_pow, ← map_mul]
    congr 2
    have hpC : (p : Cp) ≠ 0 := Nat.cast_ne_zero.mpr hpr.ne_zero
    rw [hc]
    field_simp
  refine ⟨c, hc2, hc1, g, rfl, fun σ hσH I => ?_⟩
  have hσ : (p : S.integralPowerSeries) ^ N * D.actR σ g = (D.actR σ f) ^ q := by
    have := congrArg (D.actR σ) key
    simpa [map_mul, map_pow, map_natCast] using this
  have h1 := congrArg (fun x : S.integralPowerSeries => (x : MvPowerSeries (Fin S.g) Cp)) hσ
  have h2 := congrArg (fun x : S.integralPowerSeries => (x : MvPowerSeries (Fin S.g) Cp)) key
  push_cast at h1 h2
  have hdiff : C ((p : Cp) ^ N) * ((D.actR σ g : MvPowerSeries (Fin S.g) Cp) - (g : MvPowerSeries (Fin S.g) Cp)) =
      (D.actR σ f : MvPowerSeries (Fin S.g) Cp) ^ q - (f : MvPowerSeries (Fin S.g) Cp) ^ q := by
    rw [map_pow, map_natCast, mul_sub, h1, h2]
  set w' := (D.actR σ f : MvPowerSeries (Fin S.g) Cp) - (f : MvPowerSeries (Fin S.g) Cp) with hw'
  have hσf : (D.actR σ f : MvPowerSeries (Fin S.g) Cp) =
      C κ * ((f0 : MvPowerSeries (Fin S.g) Cp) + C κ⁻¹ * w') := by
    rw [mul_add, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hκ, map_one, one_mul, ← hf, hw']
    ring
  have hW : ∀ I, ‖coeff I (C κ⁻¹ * w')‖ ≤ ε0 := by
    intro I
    rw [coeff_C_mul, norm_mul, norm_inv]
    have := hinv σ hσH I
    calc ‖κ‖⁻¹ * ‖coeff I w'‖ ≤ ‖κ‖⁻¹ * (ε0 * ‖κ‖) := by
          gcongr
          exact this.trans (by gcongr; exact le_max_left _ _)
      _ = ε0 := by field_simp
  have hbin : ∀ k, 1 ≤ k → k ≤ q → ‖((q.choose k : ℕ) : Cp)‖ * ε0 ^ k ≤ (p : ℝ) ^ (-b) :=
    fun k hk1 hk => (mul_le_mul_of_nonneg_right (norm_natCast_le_rpow_neg_padicValNat hnp _)
      (pow_nonneg (le_max_right _ _) k)).trans (he k hk1 hk)
  have hcb := norm_coeff_add_pow_sub_pow_le q (f0 : MvPowerSeries (Fin S.g) Cp) (C κ⁻¹ * w') ε0 ((p : ℝ) ^ (-b))
    (le_max_right _ _) (by positivity) hf0 hW hbin
  have hexp : (D.actR σ f : MvPowerSeries (Fin S.g) Cp) ^ q - (f : MvPowerSeries (Fin S.g) Cp) ^ q =
      C (κ ^ q) * (((f0 : MvPowerSeries (Fin S.g) Cp) + C κ⁻¹ * w') ^ q -
        (f0 : MvPowerSeries (Fin S.g) Cp) ^ q) := by
    conv_lhs => rw [hσf, hf]
    rw [mul_pow, mul_pow, map_pow]
    ring
  have e1 := congrArg (coeff I) hdiff
  rw [coeff_C_mul, hexp, coeff_C_mul] at e1
  have e2 := congrArg norm e1
  rw [norm_mul, norm_mul, norm_pow, norm_pow, hnp] at e2
  calc ‖coeff I ((D.actR σ g : MvPowerSeries (Fin S.g) Cp) - (g : MvPowerSeries (Fin S.g) Cp))‖
      = (p : ℝ) ^ N * (((p : ℝ)⁻¹) ^ N * ‖coeff I ((D.actR σ g : MvPowerSeries (Fin S.g) Cp) - (g : MvPowerSeries (Fin S.g) Cp))‖) := by
        rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hp0.ne', one_pow, one_mul]
    _ = (p : ℝ) ^ N * (‖κ‖ ^ q * ‖coeff I (((f0 : MvPowerSeries (Fin S.g) Cp) + C κ⁻¹ * w') ^ q -
        (f0 : MvPowerSeries (Fin S.g) Cp) ^ q)‖) := by rw [e2]
    _ = ‖c‖ * ‖coeff I (((f0 : MvPowerSeries (Fin S.g) Cp) + C κ⁻¹ * w') ^ q -
        (f0 : MvPowerSeries (Fin S.g) Cp) ^ q)‖ := by rw [hnc]; ring
    _ ≤ 1 * (p : ℝ) ^ (-b) := mul_le_mul hc1 (hcb I) (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

end Scale

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants
