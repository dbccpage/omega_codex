import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.PairingTailMeanProof

def ser (a : ℕ+ → ℂ) (t : ℝ) : ℂ := ∑' m : ℕ+, a m * ((m : ℕ) : ℂ) ^ (-(t * I))

theorem norm_ser_term (a : ℕ+ → ℂ) (t : ℝ) (m : ℕ+) : ‖a m * ((m : ℕ) : ℂ) ^ (-(t * I))‖ = ‖a m‖ := by
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos m.pos]
  simp

def da (a : ℕ+ → ℂ) (m : ℕ+) : ℂ := a m * (-(Real.log (m : ℕ) : ℂ) * I)

theorem norm_derivCoeff_eq_mul_log (a : ℕ+ → ℂ) (m : ℕ+) : ‖da a m‖ = ‖a m‖ * Real.log (m : ℕ) := by
  rw [da, norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_of_nonneg (Real.log_natCast_nonneg _)]

theorem ser_deriv (a : ℕ+ → ℂ) (h1 : Summable fun m => ‖a m‖) (h2 : Summable fun m => ‖da a m‖) :
    ∀ t, HasDerivAt (ser a) (ser (da a) t) t := by
  intro t
  have hd : ∀ (m : ℕ+) (s : ℝ), HasDerivAt (fun s : ℝ => a m * ((m : ℕ) : ℂ) ^ (-(s * I)))
      (da a m * ((m : ℕ) : ℂ) ^ (-(s * I))) s := by
    intro m s
    have h0 : HasDerivAt (fun z : ℂ => -(z * I)) (-I) (s : ℂ) := (hasDerivAt_mul_const I).fun_neg
    have h := (h0.const_cpow (c := ((m : ℕ) : ℂ)) (Or.inl (Nat.cast_ne_zero.2 m.ne_zero))).comp_ofReal.const_mul (a m)
    refine h.congr_deriv ?_
    rw [da, ← Complex.natCast_log]
    ring
  exact hasDerivAt_tsum h2 hd (fun m s => (norm_ser_term _ s m).le) (y₀ := t)
    (Summable.of_norm (h1.congr fun m => (norm_ser_term a t m).symm)) t

theorem ser_cont (a : ℕ+ → ℂ) (h1 : Summable fun m => ‖a m‖) : Continuous (ser a) :=
  continuous_tsum (fun m => by
    refine continuous_const.mul ?_
    exact Continuous.const_cpow (by fun_prop) (Or.inl (Nat.cast_ne_zero.2 m.ne_zero))) h1
    fun m t => (norm_ser_term a t m).le

theorem series_mean (hG : ArtinGalois.A9.Gallagher) (hS : ArtinGalois.A9.Spaced) (hSS : ArtinGalois.A9.ShortSum)
    (ϑ C : ℝ) (r : ℕ) (hϑ : 0 < ϑ) (hϑ1 : ϑ ≤ 1) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (d : ℕ+ → ℝ) (G : ℂ → ℂ) (κ Q T L Y : ℝ),
      (∀ m, 0 ≤ d m) → 1 ≤ T → 1 ≤ L → 2 / ϑ ≤ L → 2 * L ≤ Real.log Y →
      AnalyticOnNhd ℂ G {z | -ϑ ≤ z.re} →
      (∀ z : ℂ, 0 < z.re → HasSum (fun m : ℕ+ => (d m : ℂ) * ((m : ℕ) : ℂ) ^ (-z)) (G z / z ^ r)) →
      (∀ z : ℂ, -ϑ ≤ z.re → ‖G z‖ ≤ Q * (1 + ‖z‖) ^ C) → (∀ z : ℂ, ‖z‖ ≤ 1 / L → ‖G z‖ ≤ κ) → 0 ≤ Q →
      Q * T ^ (C + 1) * Real.exp (-ϑ * Real.log Y) ≤ κ / T →
      ∀ a : ℕ+ → ℂ, (∀ m, ‖a m‖ ≤ d m * ((m : ℕ) : ℝ) ^ (-(2 / L))) → (∀ m, a m ≠ 0 → Real.log Y ≤ Real.log (m : ℕ)) →
      ∀ (θ : ℝ) (k₀ : ℤ),
        ∑ k ∈ Finset.Icc k₀ (k₀ + ⌈7 * T⌉₊), ‖ser a ((k : ℝ) + θ)‖ ^ 2 ≤ K * κ ^ 2 * L ^ (2 * r + 3) := by
  obtain ⟨Kg, hKg⟩ := hG
  obtain ⟨Ks, hKs⟩ := hSS ϑ C r hϑ hϑ1 hC
  set K' : ℝ := |Ks| * (1 + 5 ^ (C + 1) * 3) with hK'
  set c₁ : ℝ := K' * 2 * (r + 1).factorial * 3 with hc₁
  refine ⟨3 * (|Kg| * 81 * (c₁ ^ 2 / 2)), by positivity, ?_⟩
  intro d G κ Q T L Y hd hT hL hLϑ hLY hGa hds hQ hκ hQ0 hsmall a ha hsupp θ k₀
  have hκ0 : 0 ≤ κ := (norm_nonneg (G 0)).trans (hκ 0 (by rw [norm_zero]; positivity))
  have hsd : ∀ x : ℝ, 0 < x → Summable fun m : ℕ+ => d m * ((m : ℕ) : ℝ) ^ (-x) := by
    intro x hx
    refine (hds (x : ℂ) (by simpa using hx)).summable.norm.congr fun m => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hd m), Complex.norm_natCast_cpow_of_pos m.pos]
    simp
  set u : ℕ+ → ℝ := fun m => d m * ((m : ℕ) : ℝ) ^ (-(2 / L)) * (1 + Real.log (m : ℕ)) with hu
  have hau : ∀ m, ‖a m‖ ≤ u m ∧ ‖da a m‖ ≤ u m := by
    intro m
    have h0 := Real.log_natCast_nonneg (m : ℕ)
    have h1 : 0 ≤ d m * ((m : ℕ) : ℝ) ^ (-(2 / L)) := mul_nonneg (hd m) (by positivity)
    refine ⟨(ha m).trans (le_mul_of_one_le_right h1 (by linarith)), ?_⟩
    rw [norm_derivCoeff_eq_mul_log]
    exact mul_le_mul (ha m) (by linarith) h0 h1
  have hu_s : Summable u := by
    refine ((hsd (1 / L) (by positivity)).mul_left (1 + L)).of_nonneg_of_le (fun m => ?_) fun m => ?_
    · exact (norm_nonneg _).trans (hau m).1
    · have hm : (1 : ℝ) ≤ (m : ℕ) := Nat.one_le_cast.2 m.pos
      have hlog : Real.log (m : ℕ) ≤ L * ((m : ℕ) : ℝ) ^ (1 / L) := by
        refine (Real.log_le_rpow_div (Nat.cast_nonneg _) (ε := 1 / L) (by positivity)).trans (le_of_eq ?_)
        field_simp
      have hone : (1 : ℝ) ≤ ((m : ℕ) : ℝ) ^ (1 / L) := Real.one_le_rpow hm (by positivity)
      calc u m ≤ d m * ((m : ℕ) : ℝ) ^ (-(2 / L)) * ((1 + L) * ((m : ℕ) : ℝ) ^ (1 / L)) :=
            mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (hd m) (by positivity))
        _ = (1 + L) * (d m * (((m : ℕ) : ℝ) ^ (-(2 / L)) * ((m : ℕ) : ℝ) ^ (1 / L))) := by ring
        _ = _ := by
          rw [← Real.rpow_add (by linarith)]
          congr 3
          ring
  have hsa : Summable fun m => ‖a m‖ := hu_s.of_nonneg_of_le (fun _ => norm_nonneg _) fun m => (hau m).1
  have hsb : Summable fun m => ‖da a m‖ := hu_s.of_nonneg_of_le (fun _ => norm_nonneg _) fun m => (hau m).2
  set n : ℕ := ⌈7 * T⌉₊ with hn
  set Tg : ℝ := (n : ℝ) + 1 with hTg
  have hn1 : 7 * T ≤ n := Nat.le_ceil _
  have hn2 : (n : ℝ) < 7 * T + 1 := Nat.ceil_lt_add_one (by positivity)
  set M : ℝ := c₁ * (κ * L ^ (r + 1) / T) with hM
  have key : ∀ b : ℕ+ → ℂ, (∀ m, ‖b m‖ ≤ u m) → (∀ m, b m ≠ 0 → a m ≠ 0) → Summable (fun m => ‖b m‖) →
      ∀ t₀ : ℝ, ∫ t in t₀..(t₀ + Tg), ‖ser b t‖ ^ 2 ≤ |Kg| * 81 * (c₁ ^ 2 / 2) * κ ^ 2 * L ^ (2 * r + 3) := by
    intro b hb hb0 hbs t₀
    refine (hKg b Tg t₀ (by linarith) hbs).trans ?_
    have hwin : ∀ y : ℝ, (∑' m : ℕ+, if y < Real.log (m : ℕ) ∧ Real.log (m : ℕ) ≤ y + 1 / Tg then ‖b m‖ else 0) ≤
        Set.indicator (Set.Ioi (0 : ℝ)) (fun y => M * Real.exp (-(1 / L) * y)) y := by
      intro y
      by_cases hy : y + 1 / Tg < Real.log Y
      · have hz : (fun m : ℕ+ => if y < Real.log (m : ℕ) ∧ Real.log (m : ℕ) ≤ y + 1 / Tg then ‖b m‖ else 0) = 0 := by
          funext m
          split_ifs with h
          · by_contra hne
            have := hsupp m (hb0 m (by simpa using hne))
            linarith [h.2]
          · rfl
        rw [hz, show (∑' m : ℕ+, (0 : ℕ+ → ℝ) m) = 0 from tsum_zero]
        exact Set.indicator_nonneg (fun y _ => by positivity) y
      · have hTg1 : 1 / Tg ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
        have hyL : L ≤ y := by linarith [not_lt.1 hy]
        rw [Set.indicator_of_mem (show y ∈ Set.Ioi (0 : ℝ) by simp; linarith)]
        set x := Real.exp y with hx
        have hsum := hKs d G κ Q (Tg / 2) x hd (by linarith) (Real.exp_le_exp.2 (hLϑ.trans hyL)) hGa hds hQ (by
          intro z hz
          refine hκ z (hz.trans ?_)
          rw [hx, Real.log_exp]
          exact one_div_le_one_div_of_le (by linarith) hyL)
        rw [hx, Real.log_exp] at hsum
        have hfin : {m : ℕ+ | ((m : ℕ) : ℝ) ≤ Real.exp y + Real.exp y / (Tg / 2)}.Finite :=
          ((Set.finite_Iic ⌊Real.exp y + Real.exp y / (Tg / 2)⌋₊).preimage PNat.coe_injective.injOn).subset
            fun m hm => Nat.le_floor hm
        have hs2 : Summable fun m : ℕ+ => if x < (m : ℕ) ∧ ((m : ℕ) : ℝ) ≤ x + x / (Tg / 2) then d m else 0 :=
          summable_of_ne_finset_zero (s := hfin.toFinset) fun m hm => if_neg fun h => hm (hfin.mem_toFinset.2 h.2)
        set A : ℝ := Real.exp (-(2 / L) * y) * (2 + y) with hA
        have hstep : ∀ m : ℕ+, (if y < Real.log (m : ℕ) ∧ Real.log (m : ℕ) ≤ y + 1 / Tg then ‖b m‖ else 0) ≤
            A * (if x < (m : ℕ) ∧ ((m : ℕ) : ℝ) ≤ x + x / (Tg / 2) then d m else 0) := by
          intro m
          have hA0 : 0 ≤ A := mul_nonneg (Real.exp_pos _).le (by linarith)
          have hm0 : (0 : ℝ) < (m : ℕ) := Nat.cast_pos.2 m.pos
          split_ifs with h1 h2 h2
          · refine (hb m).trans ?_
            have e1 : ((m : ℕ) : ℝ) ^ (-(2 / L)) ≤ Real.exp (-(2 / L) * y) := by
              rw [Real.rpow_def_of_pos hm0, Real.exp_le_exp, mul_comm]
              exact mul_le_mul_of_nonpos_left h1.1.le (by simp; positivity)
            calc u m ≤ d m * Real.exp (-(2 / L) * y) * (2 + y) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left e1 (hd m)) (by linarith [h1.2])
                    (by linarith [Real.log_natCast_nonneg (m : ℕ)]) (mul_nonneg (hd m) (Real.exp_pos _).le)
              _ = A * d m := by rw [hA]; ring
          · exfalso
            refine h2 ⟨by rw [hx, ← Real.exp_log hm0]; exact Real.exp_lt_exp.2 h1.1, ?_⟩
            have e := Real.exp_le_exp.2 h1.2
            rw [Real.exp_log hm0, Real.exp_add] at e
            have hT0 : (0 : ℝ) ≤ 1 / Tg := by positivity
            have e2 := (abs_le.1 (Real.abs_exp_sub_one_le (x := 1 / Tg) (by rw [abs_of_nonneg hT0]; exact hTg1))).2
            rw [abs_of_nonneg hT0] at e2
            refine e.trans ((mul_le_mul_of_nonneg_left (b := Real.exp (1 / Tg)) (c := 1 + 2 * (1 / Tg)) (by linarith)
              (Real.exp_pos y).le).trans (le_of_eq ?_))
            rw [hx]
            field_simp
          · exact mul_nonneg hA0 (hd m)
          · simp
        refine (Summable.tsum_le_tsum hstep ((hbs.indicator {m : ℕ+ | y < Real.log (m : ℕ) ∧ Real.log (m : ℕ) ≤ y + 1 / Tg}).congr
          fun m => by simp [Set.indicator_apply]) (hs2.mul_left A)).trans ?_
        rw [tsum_mul_left]
        refine (mul_le_mul_of_nonneg_left hsum (mul_nonneg (Real.exp_pos _).le (by linarith))).trans ?_
        have hy1 : (1 : ℝ) ≤ (1 + y) ^ r := one_le_pow₀ (by linarith)
        have hb1 : κ * y ^ r / (Tg / 2) ≤ κ / T * (1 + y) ^ r := by
          rw [div_mul_eq_mul_div]
          gcongr <;> linarith
        have hb2 : Q * (Tg / 2) ^ (C + 1) * Real.exp y ^ (-ϑ) ≤ 5 ^ (C + 1) * 3 * (κ / T) * (1 + y) ^ r := by
          have e1 : (Tg / 2) ^ (C + 1) ≤ 5 ^ (C + 1) * T ^ (C + 1) := by
            rw [← Real.mul_rpow (by norm_num) (by linarith)]
            exact Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
          have e2 : Real.exp y ^ (-ϑ) ≤ 3 * Real.exp (-ϑ * Real.log Y) := by
            rw [← Real.exp_mul]
            calc Real.exp (y * -ϑ) ≤ Real.exp (1 + -ϑ * Real.log Y) := by
                  refine Real.exp_le_exp.2 ?_
                  nlinarith [not_lt.1 hy, hTg1, hϑ, hϑ1]
              _ ≤ _ := by
                rw [Real.exp_add]
                exact mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos _).le
          calc _ ≤ Q * (5 ^ (C + 1) * T ^ (C + 1)) * (3 * Real.exp (-ϑ * Real.log Y)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left e1 hQ0) e2 (by positivity) (by positivity)
            _ = 5 ^ (C + 1) * 3 * (Q * T ^ (C + 1) * Real.exp (-ϑ * Real.log Y)) := by ring
            _ ≤ 5 ^ (C + 1) * 3 * (κ / T) := mul_le_mul_of_nonneg_left hsmall (by positivity)
            _ ≤ _ := le_mul_of_one_le_right (by positivity) hy1
        have hb3 : Ks * (κ * y ^ r / (Tg / 2) + Q * (Tg / 2) ^ (C + 1) * Real.exp y ^ (-ϑ)) ≤ K' * (κ / T) * (1 + y) ^ r := by
          have h0 : 0 ≤ κ * y ^ r / (Tg / 2) + Q * (Tg / 2) ^ (C + 1) * Real.exp y ^ (-ϑ) := by
            have : 0 ≤ y := by linarith
            positivity
          calc _ ≤ |Ks| * (κ * y ^ r / (Tg / 2) + Q * (Tg / 2) ^ (C + 1) * Real.exp y ^ (-ϑ)) :=
                mul_le_mul_of_nonneg_right (le_abs_self _) h0
            _ ≤ |Ks| * (κ / T * (1 + y) ^ r + 5 ^ (C + 1) * 3 * (κ / T) * (1 + y) ^ r) :=
                mul_le_mul_of_nonneg_left (add_le_add hb1 hb2) (abs_nonneg _)
            _ = _ := by rw [hK']; ring
        have hfac : (1 + y) ^ (r + 1) ≤ (r + 1).factorial * L ^ (r + 1) * (3 * Real.exp (1 / L * y)) := by
          have h := Real.pow_div_factorial_le_exp ((1 + y) / L) (by positivity [show 0 ≤ y by linarith]) (r + 1)
          rw [div_pow, div_div, div_le_iff₀ (by positivity)] at h
          refine h.trans ?_
          have : Real.exp ((1 + y) / L) ≤ 3 * Real.exp (1 / L * y) := by
            rw [show (1 + y) / L = 1 / L + 1 / L * y by ring, Real.exp_add]
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            calc Real.exp (1 / L) ≤ Real.exp 1 := Real.exp_le_exp.2 ((div_le_one (by linarith)).2 hL)
              _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
          calc _ ≤ 3 * Real.exp (1 / L * y) * (L ^ (r + 1) * (r + 1).factorial) :=
                mul_le_mul_of_nonneg_right this (by positivity)
            _ = _ := by ring
        have hy0 : 0 ≤ y := by linarith
        calc A * _ ≤ A * (K' * (κ / T) * (1 + y) ^ r) :=
              mul_le_mul_of_nonneg_left hb3 (mul_nonneg (Real.exp_pos _).le (by linarith))
          _ ≤ Real.exp (-(2 / L) * y) * (2 * (1 + y)) * (K' * (κ / T) * (1 + y) ^ r) := by
              rw [hA]
              gcongr
              linarith
          _ = Real.exp (-(2 / L) * y) * (2 * K' * (κ / T)) * (1 + y) ^ (r + 1) := by ring
          _ ≤ Real.exp (-(2 / L) * y) * (2 * K' * (κ / T)) * ((r + 1).factorial * L ^ (r + 1) * (3 * Real.exp (1 / L * y))) :=
              mul_le_mul_of_nonneg_left hfac (by positivity)
          _ = M * (Real.exp (-(2 / L) * y) * Real.exp (1 / L * y)) := by rw [hM, hc₁]; ring
          _ = _ := by rw [← Real.exp_add]; congr 2; ring
    have hnn : ∀ y : ℝ, 0 ≤ ∑' m : ℕ+, if y < Real.log (m : ℕ) ∧ Real.log (m : ℕ) ≤ y + 1 / Tg then ‖b m‖ else 0 :=
      fun y => tsum_nonneg fun m => by split_ifs <;> simp
    have hneg : -(2 / L) < 0 := by simp; positivity
    have hg : Integrable (Set.indicator (Set.Ioi (0 : ℝ)) fun y => M ^ 2 * Real.exp (-(2 / L) * y)) :=
      IntegrableOn.integrable_indicator ((exp_neg_integrableOn_Ioi 0 (show 0 < 2 / L by positivity)).const_mul (M ^ 2)) measurableSet_Ioi
    have hint : ∫ y : ℝ, (∑' m : ℕ+, if y < Real.log (m : ℕ) ∧ Real.log (m : ℕ) ≤ y + 1 / Tg then ‖b m‖ else 0) ^ 2 ≤
        M ^ 2 * (L / 2) := by
      refine (integral_mono_of_nonneg (ae_of_all _ fun y => sq_nonneg _) hg (ae_of_all _ fun y => ?_)).trans (le_of_eq ?_)
      · refine (pow_le_pow_left₀ (hnn y) (hwin y) 2).trans (le_of_eq ?_)
        by_cases hy : y ∈ Set.Ioi (0 : ℝ)
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, mul_pow, ← Real.exp_nat_mul]
          congr 2
          push_cast
          ring
        · simp [Set.indicator_of_notMem hy]
      · rw [integral_indicator measurableSet_Ioi, integral_const_mul, integral_exp_mul_Ioi hneg 0]
        simp
    calc _ ≤ |Kg| * Tg ^ 2 * (∫ y : ℝ, (∑' m : ℕ+, if y < Real.log (m : ℕ) ∧ Real.log (m : ℕ) ≤ y + 1 / Tg then ‖b m‖ else 0) ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
            (integral_nonneg fun y => sq_nonneg _)
      _ ≤ |Kg| * (9 * T) ^ 2 * (M ^ 2 * (L / 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 2) (abs_nonneg _))
            hint (integral_nonneg fun y => sq_nonneg _) (by positivity)
      _ = _ := by
          rw [hM]
          field_simp
          ring
  have hder := ser_deriv a hsa hsb
  have hca := ser_cont a hsa
  have hcb := ser_cont (da a) hsb
  have hderiv : deriv (ser a) = ser (da a) := funext fun t => (hder t).deriv
  have hcd : ContDiff ℝ 1 (ser a) :=
    contDiff_one_iff_deriv.2 ⟨fun t => (hder t).differentiableAt, hderiv ▸ hcb⟩
  refine (hS (ser a) θ k₀ (k₀ + n) (by omega) hcd).trans ?_
  rw [show ((k₀ + (n : ℤ) : ℤ) : ℝ) + θ + 1 / 2 = ((k₀ : ℝ) + θ - 1 / 2) + Tg by rw [hTg]; push_cast; ring, hderiv,
    intervalIntegral.integral_add ((by fun_prop : Continuous fun t => 2 * ‖ser a t‖ ^ 2).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun t => ‖ser (da a) t‖ ^ 2).intervalIntegrable _ _), intervalIntegral.integral_const_mul]
  have h1 := key a (fun m => (hau m).1) (fun m h => h) hsa ((k₀ : ℝ) + θ - 1 / 2)
  have h2 := key (da a) (fun m => (hau m).2) (fun m h h0 => h (by simp [da, h0])) hsb ((k₀ : ℝ) + θ - 1 / 2)
  linarith

end ArtinGaloisProofs.PairingTailMeanProof
