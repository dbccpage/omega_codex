import Gln.GaussianModel.FiniteCovers.Companions.Boxes.RandomisingGate
import Gln.GaussianModel.FiniteCovers.Companions.Boxes.MinimalWeightPrice

noncomputable section
namespace FiniteCoverTheory.FrobeniusIntegralMatrices.Box
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions Filter Topology Matrix MeasureTheory Set Real
open Integers (HoldsForMostPlaces window placesOver PrimePlace)
open SlidingFunctions.Cells (Nearly onBand)
open GaussianFoundations.SlidingFunctions.Box

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {T : SlidingFunctions.Tower D Z} {ℓ : ℕ} [Fact ℓ.Prime]
  (B : Box T ℓ) {p : Nat.Primes} {ε δ h P : ℝ}

theorem coe_ringHom (x : ℤ_[ℓ]) : PadicInt.Coe.ringHom x = x := rfl

theorem mem_level_of_act {σ} (h : B.act σ = 1) (k) : σ ∈ B.level k := (Arithmetic.mem_level _).2 (congrArg _ h)

theorem eventually_of_root {Q : ℕ → Prop} (p : 0 < P) (h : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, √n ≤ -1 + m * P → -1 + m * P < √n + 1 → Q m) : ∀ᶠ m in atTop, Q m := by
  have far := tendsto_atTop_add_const_left _ (-1) (tendsto_natCast_atTop_atTop.atTop_mul_const p)
  filter_upwards [(tendsto_nat_floor_atTop.comp far).eventually (eventually_pow h 2), far.eventually_ge_atTop 0] with m h l
  rw [Nat.cast_pow, sqrt_sq (Nat.cast_nonneg _)] at h
  exact h m (Nat.floor_le l) (Nat.lt_floor_add_one _)

theorem nearly_defect {Y : Z → L.SubspaceFlag} (b : BddFlags Y) (p : 0 < δ) (u) (l : defect T Y h (-1 + Z.pos u) P ≤ δ * 2⁻¹ * ε) : Nearly (onBand Z (-1)) ε fun x =>
    Nearly (window D 1 P) 2⁻¹ fun ω => rampDist ω.2 (D.thick h (Z.pos (x * u)) ω) (Y (x * u)) (Y (x * u * T.θ ω)) ≤ δ :=
  ((Nearly.of_integral (BddReal.integrable (by fun_prop)) (.of_forall fun _ => integral_nonneg fun _ => rampDist_nonneg ..) (by positivity) l).mul u).imp
    fun _ k => .of_integral (BddReal.integrable (by fun_prop)) (.of_forall fun _ => rampDist_nonneg ..) p k

variable [Values T] [HasLieCurves T]

theorem eventually_near (good : ∀ u ∈ T.inertia p, B.M.ρ u = 1 ∧ B.act (T.galois u) = 1) (pε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∀ᵐ v ∂placesOver D p,
    Rigid.Small B.E (B.r * √p ^ (B.a * m)) (B.M.val B.x (T.θ (p, v) ^ m)) →
      ‖(B.φ (B.M.val B.x (T.θ (p, v) ^ m)) - B.val B.y (T.galois (T.θ (p, v) ^ m)) : ℚ_[ℓ])‖ ≤ ε := by
  obtain ⟨c, pc, cheap⟩ := B.exists_minimal_weight
  have q : 0 < c / 4 := by positivity
  obtain ⟨δ, pδ, thick⟩ := B.thick q
  obtain ⟨A, often⟩ := cheap (δ * 2⁻¹ * (c / 4)) (by positivity) fun A => (A * 4 + 1) * 36
  obtain ⟨N, cheap, thick, pos, big⟩ := (often.and_eventually ((eventually_pow thick (A * 4 + 1)).and ((eventually_gt_atTop 0).and (eventually_cast_ge gauss4)))).exists
  have := NeZero.of_pos pos
  have one : (1 : ℝ) ≤ N := mod_cast pos
  obtain ⟨J, moved⟩ := B.le_moved N (N ^ A) q
  obtain ⟨k, small⟩ := (((Rigid.tendsto_base_pow (ℓ := ℓ)).const_div_atTop (ℓ ^ J)).eventually_le_const pε).exists
  obtain ⟨η, pη, moved⟩ := moved k
  replace cheap := cheap ((N ^ (A * 4 + 1) : ℕ) ^ 36 / N ^ A) (by
    rw [Nat.cast_pow, ← pow_mul]; exact ⟨(one_le_div (by positivity)).2 (by gcongr; omega), div_le_self (by positivity) (one_le_pow₀ one)⟩) k
  replace thick := thick (N ^ A) (one_le_pow₀ one) (by grw [big]; simp [pow_succ _ (A * 4), pow_mul]) N k p fun u i => ⟨(good u i).1, B.mem_level_of_act (good u i).2 k⟩
  refine eventually_of_root (Integers.log_prime_pos p) ?_
  filter_upwards [cheap, thick, moved, B.fixes N k (N ^ A) 2 q, B.effect_vector k (2 + B.a * 2) pη, eventually_le_exp B.r 2 B.a, tendsto_root.eventually_ge_atTop 2]
    with n ⟨cheap, P, hP, knows⟩ thick moved fixes effect size two m low high
  filter_upwards [thick m (by linarith) P hP] with v thick s
  obtain ⟨b, e⟩ := B.int s.mem s.integral
  have pos : Z.pos (T.θ (p, v) ^ m) = m * log p := by simp [T.pos_θ]
  have few := nearly_defect (B.bddFlags_Y measurable_id') pδ (T.θ (p, v) ^ m) (cheap _ (by rwa [pos]) _ le_rfl)
  refine le_of_not_gt fun large => knows ((thick.and few).mono_ae (by linarith) (ae_restrict_of_forall_mem (band_measurableSet ..) fun x i ⟨thick, few⟩ r => ?_))
  obtain ⟨a, l⟩ := thick c r few
  have mem : Z.pos (x * T.θ (p, v) ^ m) ∈ Icc (√n / 2) (2 * √n) := by rw [Z.pos_mul, pos]; constructor <;> linarith [i.1, i.2]
  have near : |Z.pos x⁻¹| ≤ 1 := by rw [Z.pos_inv, abs_le]; constructor <;> linarith [i.1, i.2]
  obtain ⟨short, effect⟩ := effect _ (mem.2.trans (by gcongr; simp)) 1 (by simp; positivity)
  replace effect := effect _ near
  simp only [inv_mul_cancel_left, one_smul ℤ (fracPow k _)] at effect
  have pp := Integers.prime_pos p
  have := (moved _ short _ near _ (small.trans (by simpa [e, PadicInt.norm_def] using large.le)) (effect (s.mono (by
    rw [pow_mul']; exact (size _ (by positivity) (by rw [log_pow, log_sqrt pp.le]; linarith)).trans (by gcongr; simp))) b e) (x * T.θ (p, v) ^ m) v a).2
  linarith [fixes _ mem 1 (by simp)]

theorem eq_zero_of_tendsto {Δ : ℕ → ℚ_[ℓ]} {Q : Polynomial ℤ} (u : ¬(ℓ : ℤ) ∣ Q.coeff 0) (h : ∀ m, ∑ i ∈ .range (Q.natDegree + 1), Q.coeff i * Δ (m + i) = 0)
    (t : ∀ j : ℕ, ∀ᶠ m in atTop, ‖Δ m‖ ≤ 1 / (j + 1)) (m) : Δ m = 0 := norm_le_zero_iff.1 <| ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun j => by
  obtain ⟨M, l⟩ := (t j).exists_forall_of_atTop
  induction M with
  | zero => exact l m m.zero_le
  | succ M ih =>
    refine ih fun m k => ?_
    have := congrArg norm (eq_neg_of_add_eq_zero_right ((Finset.sum_range_succ' ..).symm.trans (h m)))
    rw [norm_mul, (Padic.norm_int_le_one _).eq_of_not_lt (mt Padic.norm_intCast_lt_one_iff.1 u), one_mul, norm_neg] at this
    exact this.trans_le (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ =>
      (norm_mul_le_of_le (Padic.norm_int_le_one _) (l _ (by omega))).trans_eq (one_mul _))

theorem exact (good : ∀ u ∈ T.inertia p, B.M.ρ u = 1 ∧ B.act (T.galois u) = 1) {Q : Polynomial ℤ} (u : ¬(ℓ : ℤ) ∣ Q.coeff 0) :
    ∀ᵐ v ∂placesOver D p, letI θ := T.θ (p, v); (∀ m > 0, Rigid.Small B.E (B.r * √p ^ (B.a * m)) (B.M.val B.x (θ ^ m))) →
      Obeys (B.M.val B.x) θ Q → Obeys (B.val B.y) (T.galois θ) Q → ∀ m : ℕ, (B.φ (B.M.val B.x (θ ^ m)) : ℚ_[ℓ]) = B.val B.y (T.galois (θ ^ m)) := by
  choose M h using fun j : ℕ => (B.eventually_near good (j.one_div_pos_of_nat (α := ℝ))).exists_forall_of_atTop
  filter_upwards [ae_all_iff.2 fun j => ae_all_iff.2 fun m => ae_all_iff.2 (h j m)] with v h small a b m
  refine sub_eq_zero.1 (eq_zero_of_tendsto (Δ := fun m => (B.φ (B.M.val B.x (T.θ (p, v) ^ m)) : ℚ_[ℓ]) - (B.val B.y (T.galois (T.θ (p, v) ^ m)) : ℚ_[ℓ])) u (fun m => ?_)
    (fun j => (eventually_gt_atTop (M j)).mono fun m l => h j m l.le (small m (by omega))) m)
  have x := congr((B.φ $(a (T.θ (p, v) ^ m)) : ℚ_[ℓ]))
  have y := congrArg (PadicInt.Coe.ringHom) (b (T.galois (T.θ (p, v)) ^ m))
  simp only [map_sum, ← zsmul_eq_mul, map_zsmul] at x y
  simp only [mul_sub, Finset.sum_sub_distrib, pow_add]
  exact (congrArg₂ _ (by simpa using x) (by simpa [coe_ringHom] using y)).trans (sub_zero 0)

end FiniteCoverTheory.FrobeniusIntegralMatrices.Box
