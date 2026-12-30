import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetLines.CurveOnIntervals

open Filter Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)
set_option backward.isDefEq.respectTransparency false
namespace Li
open PP HarderNarasimhan PeriodBoundJetGap.Gap.Crv
variable {p : ℕ} [Fact p.Prime] {W : LeveledPartitionPartyModel (Kb p)} {ν : ℕ}
theorem cast_ne {c : ℕ} (h0 : 0 < c) (h : c < p) : (c : Kb p) ≠ 0 := fun e =>
  (Nat.le_of_dvd h0 ((CharP.cast_eq_zero_iff _ p c).1 e)).not_gt h
theorem win (T : OneLevelFiltrationLaws W) (F : OnePoint (ZMod p) → W.M.F) (l : ℝ≥0) {u : ℝ} {i : ℕ} (u0 : 10 ≤ u) (ul : u ≤ l) (hν : l * u ^ 12 ≤ ν) (νp : ν < p)
    (hi : i * u ^ 7 ≤ l) (cv : ∀ (N : Finset _) s, 3 ≤ N.card → dist (hR p N (fun v => l • F v) s) (((N.card : ℝ≥0) * l) • F s) ≤ 2 * l)
    (tl : ∀ v (r : ℝ≥0), 0 < r → dist (F v) ((F v).clip r) ≤ 4 * u / r) : LineIntervalCondition (fun s => F (s : ZMod p)) ν i (16 / u) := by
  have up : 0 < u := by linarith
  have l0 : (0 : ℝ) < l := by linarith
  have pw : ∀ i j, i < j → 10 * u ^ i ≤ u ^ j := fun i j h =>
    le_trans (by rw [pow_succ' u i]; gcongr) (pow_le_pow_right₀ (by linarith) h)
  obtain ⟨k, k₁, k₂⟩ : ∃ k : ℕ, u ≤ k ∧ k ≤ 2 * u := ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one up.le).le.trans (by linarith)⟩
  have q1 : 1 ≤ l * u ^ 2 := by nlinarith
  obtain ⟨R, R₁, R₂⟩ : ∃ R : ℕ, l * u ^ 2 ≤ R ∧ R ≤ 2 * (l * u ^ 2) := ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)⟩
  have k0 : (0 : ℝ) < k := by linarith
  have kR : (k : ℝ) * R ≤ 4 * (l * u ^ 3) := (mul_le_mul k₂ R₂ (by linarith) (by linarith)).trans_eq (by ring)
  have kk : (k : ℝ) ≤ k * R := le_mul_of_one_le_right k0.le (by linarith)
  have n3 := mul_le_mul_of_nonneg_left (pw 3 12 (by norm_num)) l0.le
  have n0 : 0 < l * u ^ 3 := by positivity
  have kp : k < p := lt_of_le_of_lt (by exact_mod_cast (show (k : ℝ) ≤ ν by linarith)) νp
  have ip : i < p := lt_of_le_of_lt (by
    exact_mod_cast ((le_mul_of_one_le_right i.cast_nonneg (one_le_pow₀ (by linarith))).trans hi).trans
      ((le_mul_of_one_le_right l0.le (one_le_pow₀ (by linarith))).trans hν)) νp
  have hK : ∀ c : ℕ, 0 < c → c ≤ ν → (c : Kb p) ≠ 0 := fun c a b => cast_ne a (b.trans_lt νp)
  have hk : ∀ v w : Fin k, ((v : ℕ) : Kb p) = (w : ℕ) → v = w := fun v w e =>
    Fin.ext (CharP.natCast_injOn_Iio (Kb p) p (v.2.trans kp) (w.2.trans kp) e)
  let nd : Fin k ↪ OnePoint (ZMod p) := ⟨fun v => ((-(v + 1) : ℤ) : ZMod p), fun v w e => hk v w (by
    simpa using congrArg (algebraMap (ZMod p) (Kb p)) (OnePoint.coe_injective e))⟩
  set D := dat hk (fun v => l • F (nd v)) R
  have RR : D.RR = k * R := by simp [D, Data.RR, dat]
  have e := fun s => hInf_eq_fib p ((Finset.univ.map nd).map (rat p)) (fun v => Function.extend nd D.z 0 (Function.invFun (rat p) v))
    (rat p s) D (fun v => rat p (nd v)) (fun v => by simp) (fun v => (lin_eq (fun _ => rfl) v _).trans (by simp))
    fun v => by rw [Function.leftInverse_invFun (rat p).injective, nd.injective.extend_apply]
  have e' : ∀ s : ℤ, pt (rat (K := Kb p) p (s : ZMod p)) = ((s : Kb p), 1) := fun s => Prod.ext (map_intCast (algebraMap (ZMod p) (Kb p)) s) rfl
  have x := exact T hK (D := D) (fun _ => rfl) (i := i) (fun r a b => ((Fact.out : p.Prime).dvd_factorial.1
    ((CharP.cast_eq_zero_iff _ p _).1 b)).not_gt (a.trans ip)) (by rw [RR]; exact_mod_cast (show 2 * ((k : ℝ) * R) ≤ ν by linarith)) fun s c => by
      rw [← Fil.law_Ici, ← Fil.law_Ici, ← e', ← e, hInf_law p _ _ _ (rat p OnePoint.infty), e]; rfl
  rw [show 16 / u = 2 / u + 2 * (7 / u) by ring]
  refine line_of_dist_smul_le hK T (z := fun s => D.hn.fib (s, 1)) (c := k * l) (by exact_mod_cast mul_pos k0 l0) (fun B _ _ _ N s n => (x B N s n).trans ?_) fun s => ?_
  · rw [Real.sqrt_le_left (by positivity), RR]
    push_cast
    have a : (2 * ((k : ℝ) * R) + 1 + 2 * k) / (ν + 1) ≤ 20 / u ^ 9 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc _ ≤ 20 * (l * u ^ 3) * u ^ 9 := by gcongr; linarith
        _ = 20 * (l * u ^ 12) := by ring
        _ ≤ _ := by linarith
    have b : (i : ℝ) ≤ l / u ^ 7 := (le_div_iff₀ (by positivity)).2 hi
    calc _ ≤ 4 * (k * (2 * (l * u ^ 2))) * (2 * (k * (2 * (l * u ^ 2))) * (2 * (20 / u ^ 9)) + 2 * (k * (l / u ^ 7))) := by gcongr
      _ = (k * l * (2 / u)) ^ 2 * (324 / u ^ 3) := by field_simp; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2
        (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) u0 3)))
  have b1 := HeightLimitLattices.Nm.hR_lip (Finset.univ.map nd) (Function.extend nd D.z 0) (fun v => l • F v) (s : ZMod p)
    (c := 1 + l * (4 / u)) fun v hv => by
      obtain ⟨v, -, rfl⟩ := Finset.mem_map.1 hv
      rw [nd.injective.extend_apply]
      have R0 : (0 : ℝ) < R := by linarith
      have b0 : dist (F (nd v)) ((F (nd v)).clip (R / l)) ≤ 4 / u := (tl _ _ (by exact_mod_cast div_pos R0 l0)).trans (by
        push_cast
        rw [div_le_div_iff₀ (by positivity) up, ← mul_div_assoc, le_div_iff₀ l0]; linarith)
      have b1 := HCone.dist_smul l (F (nd v)) ((F (nd v)).clip (R / l))
      rw [← Fil.smul_clip (NNReal.coe_pos.1 l0).ne', mul_div_cancel₀ _ (NNReal.coe_pos.1 l0).ne'] at b1
      have b3 : dist ((l • F (nd v)).clip R) (D.z v) ≤ 1 * √W.M.mass := Fil.dist_round one_pos _
      rw [W.mass, Real.sqrt_one] at b3
      have b4 := dist_triangle (l • F (nd v)) ((l • F (nd v)).clip R) (D.z v)
      rw [dist_comm]
      linarith [mul_le_mul_of_nonneg_left b0 l0.le]
  have b2 := cv (Finset.univ.map nd) (s : ZMod p) (by simpa using (by exact_mod_cast (show (3 : ℝ) ≤ k by linarith) : 3 ≤ k))
  rw [Finset.card_map, Finset.card_fin] at b1 b2
  rw [hR, e, e'] at b1
  refine (dist_triangle _ _ _).trans ((add_le_add b1 b2).trans ?_)
  push_cast
  have c₁ : (k : ℝ) * 1 ≤ k * (l / u) := by gcongr; exact (one_le_div up).2 ul
  have c₂ : (l : ℝ) * 1 ≤ l * (k / u) := by gcongr; exact (one_le_div up).2 k₁
  simp only [div_eq_mul_inv] at *
  linarith
theorem card_Wd {t : ℝ} (h : Real.log p ≤ t) : ((AbuttingWindows p).card : ℝ) ≤ 12 * t + 1 := by
  have t0 : 0 ≤ t := (Real.log_natCast_nonneg p).trans h
  have : AbuttingWindows p ⊆ (Finset.range (⌊12 * t⌋₊ + 1)).image fun i => 2 * (34 / 31 : ℝ) ^ i := fun l a => by
    obtain ⟨a, b⟩ := Finset.mem_filter.1 a
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 a
    refine Finset.mem_image_of_mem _ (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor ?_)))
    have c : (0 : ℝ) < (34 / 31) ^ i := by positivity
    have d := Real.log_le_log c (show _ ≤ (p : ℝ) by linarith)
    have f := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos (x := 34 / 31) (by norm_num)) i.cast_nonneg
    rw [Real.log_pow] at d
    linarith [(i.cast_nonneg : (0 : ℝ) ≤ i)]
  have := (Finset.card_le_card this).trans (Finset.card_image_le.trans_eq (Finset.card_range _))
  exact (Nat.cast_le.2 this).trans (by push_cast; linarith [Nat.floor_le (show 0 ≤ 12 * t by positivity)])
theorem unif2 {R : Type} [CommRing R] [Fintype R] {E E' : NameSampleSpace → R} (u : JetTheory.Unif (pair E E')) (s : R) [f : Fintype (Fin 2 → R)] :
    JetTheory.Unif (fun ω α => ![fun ω => E ω + s * E' ω, E'] α ω) ∧ JetTheory.Unif fun ω α => ![E', E] α ω := by
  constructor
  · convert u.comp (balanced_equiv (Δ := Fin 2 → R) ⟨fun x => ![x.1 + s * x.2, x.2], fun y => (y 0 - s * y 1, y 1), fun x => by simp,
      fun y => by ext i; fin_cases i <;> simp⟩) using 1
    ext ω α; fin_cases α <;> rfl
  · convert u.comp (balanced_equiv (Δ := Fin 2 → R) ⟨fun x => ![x.2, x.1], fun y => (y 1, y 0), fun x => by simp,
      fun y => by ext i; fin_cases i <;> simp⟩) using 1
    ext ω α; fin_cases α <;> rfl
end Li

end JetModuleSystems.U
