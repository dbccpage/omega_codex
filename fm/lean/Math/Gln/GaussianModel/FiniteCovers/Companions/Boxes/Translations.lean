import Gln.GaussianModel.FiniteCovers.Companions.Boxes.CompositumAverages
import Gln.GaussianModel.FiniteCovers.Companions.PolynomialCoefficients

noncomputable section
namespace FiniteCoverTheory.FrobeniusIntegralMatrices.Box
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions Filter Topology Matrix MeasureTheory Set Real
open Integers (HoldsForMostPlaces window placesOver PrimePlace)
open SlidingFunctions.Cells (Nearly onBand)

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {T : SlidingFunctions.Tower D Z} {ℓ : ℕ} [Fact ℓ.Prime]
  (B : Box T ℓ) {N k n : ℕ}

theorem adic_off_comp_read {α : Type} (f : ZMod (ℓ ^ k) → α) : (B.adic k).Off fun u => f ((B.pushControl k).read u) :=
  (Boxes.Register.off_read (B.disjoint_digits_adic_digits k).symm).comp f

theorem commute_control (e : Fin B.M.D → ℤ) (f) :
    Commute (Rigid.push B.M.D n fun x => ((B.pushControl k).read (x ∘ .inr)).val • e) (control ((B.adic k).move f)) := by
  have o := Rigid.off_box (d := B.M.D) (n := n) (B.adic_off_comp_read (k := k) fun u l => (((u.val • e) l : ℤ) : ZMod (ℓ ^ (2 * n)))).finitary
  have r (γ x) : (Rigid.box ℓ B.M.D n).read (pull (control γ) x) = (Rigid.box ℓ B.M.D n).read x :=
    (Boxes.Register.read_eq ..).2 <| Sum.forall.2 ⟨by simp, by simp⟩
  refine gate_ext fun x => funext fun i => ?_
  by_cases m : i ∈ Rigid.digits B.M.D (-n) n
  · refine ((Rigid.box ℓ B.M.D n).read_eq _ _).1 ?_ m
    rw [pull_mul, pull_mul, r, Boxes.Register.read_move o, Boxes.Register.read_move o, r, control_inr, (B.adic_off_comp_read fun u => u).move]
  · rw [pull_mul, pull_mul, Rigid.push_apply _ _ m]
    obtain i | i := i
    · rw [control_inl, control_inl, Rigid.push_apply _ _ m]
    · exact congrFun ((control_inr ..).trans ((congrArg _ (Rigid.push_controls ..)).trans (control_inr ..).symm)) i

theorem autOfVec_add (v w) : B.autOfVec k n (v + w) = B.autOfVec k n v * B.autOfVec k n w := by
  have o (e : Fin B.M.D → ℤ) := Rigid.off_box (d := B.M.D) (n := n) (B.adic_off_comp_read (k := k) fun u l => (((u.val • e) l : ℤ) : ZMod (ℓ ^ (2 * n)))).finitary
  rw [autOfVec, autOfVec, autOfVec, ← map_mul, gate, gate, gate, (B.commute_control ..).symm.mul_mul_mul_comm, ← map_mul control,
    ← Boxes.Register.move_add (B.adic_off_comp_read (· • _)) (B.adic_off_comp_read (· • _)), ← Boxes.Register.move_add (o _) (o _)]
  congr 3
  · exact congrArg (Rigid.box ℓ B.M.D n).move (by ext; simp [mul_add])
  · congr 1; ext; simp [mul_add]

def real (n : ℕ) : B.Vec →+ Fin B.M.D → ℝ := .mk' (fun v l => v.1 l / ℓ ^ n) fun _ _ => by ext; simp [add_div]

theorem real_apply (v l) : B.real n v l = v.1 l / ℓ ^ n := rfl

def effect (k n : ℕ) (v : B.Vec) (ζ : Z) : UnitAddCircle := B.M.val (B.real n v) ζ + fracPow k (B.val v.2 (T.galois ζ))

theorem control_marks (w i ζ) : B.R.gate (control ((B.adic k).move fun u => (B.pushControl k).read u • residue k w)) • B.marks N k n i ζ =
    B.shifted N k n (fracPow k (B.val w (T.galois ζ))) i ζ := by
  refine (B.c.toLead.digits_lemma1 ..).trans (congrArg _ (funext fun x => ?_))
  refine congrArg₂ _ (Rigid.dependsOn_phase _ _ (Sum.forall.2 ⟨by simp, by simp⟩))
    (congrArg₂ _ (B.M.dependsOn_read _ _ _ (Sum.forall.2 ⟨by simp, by simp⟩)) ?_)
  rw [control_inr, shift, shift, Boxes.Register.read_move (B.adic_off_comp_read (· • _)), dotProduct_add, dotProduct_smul, residue_dot, val, dotProduct_mulVec,
    fracPow_apply, ← map_nsmul ZMod.toAddCircle]
  simp

variable (N k) [NeZero N] (price : ℝ) {ε : ℝ}

theorem d2_autOfVec_le (p : 0 < ε) : ∃ η > 0, ∀ᶠ n in atTop, ∀ v, ‖B.real n v‖ ≤ η * ℓ ^ n → ∀ ζ, |Z.pos ζ| ≤ 1 → ∀ τ, dist (B.effect k n v ζ) τ ≤ η →
    d2 (B.autOfVec k n v • B.marks N k n () ζ) (B.shifted N k n τ () ζ) ≤ ε := by
  have pl := Rigid.base_pos (ℓ := ℓ)
  obtain ⟨e, pe, small⟩ := ((Rigid.tendsto_perturbationRadius B.c tendsto_id).eventually_le_const p).exists_gt
  obtain ⟨C, pC, row⟩ := B.exists_row_le
  obtain ⟨η, pη, l⟩ := exists_pos_mul_lt pe (6 * B.M.D * ℓ ^ k + ℓ ^ N * (1 + ℓ ^ k))
  have a : 0 ≤ 6 * B.M.D * ℓ ^ k * η := by positivity
  have b : 0 ≤ ℓ ^ N * (1 + ℓ ^ k) * η := by positivity
  refine ⟨η, pη, ?_⟩
  have t := (Rigid.tendsto_base_pow (ℓ := ℓ)).const_mul_atTop pη
  filter_upwards [t.eventually_ge_atTop 1, t.eventually_ge_atTop (B.M.D * C)] with n one big v s ζ h τ d
  have u (x) : (((B.pushControl k).read x).val : ℝ) ≤ ℓ ^ k := mod_cast (ZMod.val_lt _).le
  have := B.M.d2_marks_push (N := N) (n := n) (ε := e) B.c (fun _ => 1) (B.isShift k (fracPow k (B.val v.2 (T.galois ζ)))) (B.isShift k τ)
    (V := ℓ ^ k * (η * ℓ ^ n)) (B.adic_off_comp_read (k := k) (·.val • B.real n v)).finitary
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_two.trans Rigid.two_le_base)) one) (fun x => by grw [norm_nsmul_le, u, s])
    (by field_simp; linarith) (i := ()) (ζ := ζ) fun x => by
      rw [shift, shift, add_assoc, dist_add_left, Nat.cast_one, one_mul, one_mul, Rigid.Frame.val, dotProduct_smul, AddCircle.coe_nsmul, ← smul_add,
        dist_eq_norm, ← smul_sub, add_comm (fracPow k _)]
      rw [dist_eq_norm, effect, Rigid.Frame.val] at d
      grw [norm_nsmul_le, d, u, row ζ h, big, mul_div_cancel_right₀ _ (by positivity)]
      linarith
  refine le_of_eq_of_le ?_ (this.trans small)
  rw [autOfVec, gate, map_mul, mul_smul, control_marks]
  congr 4; ext x l
  simp only [Pi.smul_apply, real_apply, nsmul_eq_mul]
  rw [mul_left_comm, mul_div_cancel₀ _ (by positivity)]
  exact_mod_cast (round_intCast _).symm

theorem d2_autOfVec_Y_le (p : 0 < ε) : ∃ η > 0, ∀ᶠ n in atTop, ∀ v z, ‖B.real n v‖ ≤ η * ℓ ^ n →
    Nearly (window D 1 (Z.pos z)) η (fun ω => T.θ ω * z⁻¹ ∈ unitBand Z 0 → ‖B.effect k n v (T.θ ω * z⁻¹)‖ ≤ η) →
      d2 (B.autOfVec k n v • B.Y price N k n z) (B.Y price N k n z) ≤ ε := by
  obtain ⟨η, pη, h⟩ := B.d2_autOfVec_le N k (show 0 < ε / 6 by positivity)
  refine ⟨min η (ε / 6), by positivity, h.mono fun n h v z s m => (B.d2_aut_le ..).trans ?_⟩
  refine (Nearly.integral_le (c := ε / 6) (B := 2) (m.mono_ae (min_le_right ..) ((ae_window_mem_band T z).mono fun ω b l =>
    h v (by grw [s, min_le_left]) _ (abs_pos_le b) 0 (by grw [dist_zero_right, l b, min_le_left]))) (by positivity) zero_le_two fun ω => ?_).trans ?_
  · grw [d2_le_norm_add, norm_aut, B.norm_marks_le]; norm_num
  · grw [window_real_le]; linarith

def reach (n : ℕ) : ℝ := 2 + Real.exp (n ^ (3 / 4 : ℝ))

theorem two_le_reach (n) : 2 ≤ reach n := le_add_of_nonneg_right (exp_nonneg _)

theorem eventually_rpow_le (C : ℝ) {a b : ℝ} (l : a < b) : ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ a ≤ n ^ b := by
  filter_upwards [((tendsto_rpow_atTop (sub_pos.2 l)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop C, eventually_gt_atTop 0] with n h p
  grw [h]; simp [← rpow_add (Nat.cast_pos.2 p)]

theorem eventually_le_reach (K C : ℝ) : ∀ᶠ n : ℕ in atTop, K * Real.exp (C * √n) ≤ reach n := by
  filter_upwards [eventually_rpow_le (1 + C) (a := 1 / 2) (b := 3 / 4) (by norm_num), (tendsto_exp_atTop.comp tendsto_root).eventually_ge_atTop K] with n h k
  grw [reach, ← h, k, ← sqrt_eq_rpow]; simp [add_mul, Real.exp_add]

variable (ℓ) in
theorem eventually_reach_le (K : ℕ) : ∀ᶠ n : ℕ in atTop, reach n ^ K ≤ ℓ ^ n := by
  filter_upwards [eventually_rpow_le (4 * K) (a := 3 / 4) (b := 1) (by norm_num), eventually_rpow_le 1 (a := 0) (b := 3 / 4) (by norm_num)] with n h k
  rw [rpow_one] at h; rw [rpow_zero] at k
  have : reach n ≤ Real.exp (n ^ (3 / 4 : ℝ)) ^ 2 := by unfold reach; nlinarith [add_one_le_exp (n ^ (3 / 4 : ℝ))]
  have p := zero_le_two.trans (two_le_reach n)
  grw [this, ← Rigid.two_le_base (ℓ := ℓ), ← exp_log two_pos]
  simp only [← Real.exp_nat_mul, exp_le_exp]; push_cast; nlinarith [log_two_gt_d9, n.cast_nonneg (α := ℝ)]

theorem norm_real_sub (n z) : ‖B.real n (B.vector k n z) - B.multiplier k n • B.M.ρ z *ᵥ B.x‖ ≤ 1 / ℓ ^ n := by
  have pl := Rigid.base_pos (ℓ := ℓ)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => ?_
  rw [Pi.sub_apply, real_apply, div_sub' (by positivity), norm_div, norm_of_nonneg (r := ℓ ^ n) (by positivity), norm_sub_rev]
  gcongr; rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc]; exact (abs_sub_round _).trans (by norm_num)

theorem effect_vector (C : ℝ) (p : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ z, Z.pos z ≤ C * √n → ∀ c : ℤ, |(c : ℝ)| ≤ Real.exp (C * √n) →
    ‖B.real n (c • B.vector k n z)‖ ≤ ε * ℓ ^ n ∧ ∀ ζ, |Z.pos ζ| ≤ 1 → Rigid.Small B.E (Real.exp (C * √n)) (B.M.val B.x (ζ * z)) →
      ∀ b : ℤ, B.φ (B.M.val B.x (ζ * z)) = b → dist (B.effect k n (c • B.vector k n z) ζ) (c • fracPow k ((b : ℤ_[ℓ]) - B.val B.y (T.galois (ζ * z)))) ≤ ε := by
  have := B.weil.field
  obtain ⟨K, spec⟩ : ∃ K : ℕ, ∀ n, |B.multiplier k n - 0| ≤ reach n ^ K ∧ ∀ g, Rigid.Small B.E (reach n) g →
      dist ((B.multiplier k n * g : ℝ) : UnitAddCircle) (B.φ g / ℓ ^ k : ℝ) ≤ (reach n)⁻¹ :=
    ⟨_, fun n => ((Rigid.exists_represent B.E).choose_spec _ (two_le_reach n) (.mk' (fun g => (B.φ g / ℓ ^ k : ℝ)) fun _ _ => by simp [add_div]) 0).choose_spec⟩
  obtain ⟨-, -, -, A, one, entries, -⟩ := B.M.exists_linear
  obtain ⟨R, pR, row⟩ := B.exists_row_le
  have pl := Rigid.base_pos (ℓ := ℓ)
  have pβ : 0 ≤ B.M.β := by rw [B.β_eq]; positivity
  filter_upwards [eventually_le_reach 1 C, eventually_le_reach (B.M.D * A * ‖B.x‖) (B.M.β * C), eventually_le_reach ((B.M.D * R + 2) / ε) C,
    eventually_reach_le ℓ 1, eventually_reach_le ℓ (K + 2)] with n h₁ h₂ h₃ h₄ h₅ z hz c hc
  have two := two_le_reach n
  rw [pow_one] at h₄; rw [div_mul_eq_mul_div, div_le_iff₀ p] at h₃
  have pos : 0 ≤ B.M.D * R * Real.exp (C * √n) := by positivity
  have near : ‖B.real n (B.vector k n z) - B.multiplier k n • B.M.ρ z *ᵥ B.x‖ ≤ 1 / reach n := by grw [norm_real_sub, ← h₄]
  refine ⟨?_, fun ζ l small b e => ?_⟩
  · have : ‖B.M.ρ z *ᵥ B.x‖ ≤ reach n := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (Rigid.abs_dot_le ..).trans <| by
      grw [(pi_norm_le_iff_of_nonneg (by positivity)).2 (entries z i), hz, ← h₂, mul_assoc B.M.β]; linarith
    have t := (spec n).1; rw [sub_zero] at t
    grw [map_zsmul, norm_zsmul_le, Int.norm_eq_abs, hc, norm_le_norm_add_norm_sub' _ (B.multiplier k n • B.M.ρ z *ᵥ B.x), near, _root_.norm_smul, this,
      Real.norm_eq_abs, t, ← h₅, show 1 / reach n ≤ reach n ^ (K + 1) from (div_le_one_of_le₀ (by linarith) (by linarith)).trans (one_le_pow₀ (by linarith))]
    calc _ = 2 * Real.exp (C * √n) * reach n ^ (K + 1) := by ring
      _ ≤ reach n * ε * reach n ^ (K + 1) := by gcongr ?_ * _; linarith
      _ = _ := by ring
  · have eq : B.effect k n (c • B.vector k n z) ζ = c • (B.M.val (B.real n (B.vector k n z)) ζ - fracPow k (B.val B.y (T.galois (ζ * z)))) := by
      rw [effect, map_zsmul, Rigid.Frame.val, dotProduct_smul, AddCircle.coe_zsmul, Prod.smul_snd, val, mulVec_smul, dotProduct_smul, map_zsmul, ← smul_add]
      simp [vector, val, Rigid.Frame.val, sub_eq_add_neg, mulVec_neg]
    have d := (spec n).2 _ (small.mono (by linarith))
    rw [e, Rat.cast_intCast] at d
    rw [eq, dist_eq_norm, ← smul_sub, map_sub, sub_sub_sub_cancel_right, fracPow_intCast]
    grw [norm_zsmul_le, Int.norm_eq_abs, hc, ← dist_eq_norm, dist_triangle _ ((B.multiplier k n * B.M.val B.x (ζ * z) : ℝ) : UnitAddCircle), d,
      Rigid.dist_coe_le, ← B.M.val_mulVec, ← B.M.val_smul, ← B.M.val_sub, Rigid.Frame.val, Rigid.abs_dot_le, near, row ζ l]
    field_simp; linarith [exp_pos (C * √n)]

theorem fracPow_eq_zero {a : ℤ_[ℓ]} (h : ‖a‖ ≤ (ℓ : ℝ) ^ (-k : ℤ)) : fracPow k a = 0 := by
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker] at h
  rw [fracPow_apply, h, map_zero]

theorem eventually_le_exp (K C : ℝ) (A : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ x > 0, log x ≤ C * √n → K * x ^ A ≤ Real.exp ((1 + A * C) * √n) := by
  filter_upwards [(tendsto_exp_atTop.comp tendsto_root).eventually_ge_atTop K] with n h x p l
  grw [h, Function.comp_apply, (log_le_iff_le_exp p).1 l, ← Real.exp_nat_mul, ← Real.exp_add]; exact le_of_eq (by ring_nf)

theorem fixes (C : ℝ) (p : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ z, Z.pos z ∈ Icc (√n / 2) (C * √n) → ∀ c : ℤ, |(c : ℝ)| ≤ Real.exp (C * √n) →
    d2 (B.autOfVec k n (c • B.vector k n z) • B.Y price N k n z) (B.Y price N k n z) ≤ ε := by
  obtain ⟨η, pη, h⟩ := B.d2_autOfVec_Y_le N k price p
  have most := nearly_of_most ((Integers.most_iff.1 (B.near _ (zpow_pos (Rigid.base_pos (ℓ := ℓ)) (-k)))).and
    (Packets.most_of_cofiniteFrobeniusFilter (T := T) (Packets.eventually_frobs.2 (B.weil.small.mono fun p h z i =>
      (show Rigid.Small B.E (B.r * √(Real.exp (Z.pos z)) ^ B.a) (B.M.val B.x z) by
        simpa [Packets.pos_of_inClass i, exp_log (Integers.prime_pos p)] using h z i 1 one_pos))))) pη
  filter_upwards [h, B.effect_vector k (max C (1 + B.a * (C + 1))) pη, (tendsto_root.atTop_div_const two_pos).eventually (eventually_forall_ge_atTop.2 most),
    eventually_le_exp B.r (C + 1) B.a, tendsto_root.eventually_ge_atTop 1] with n h e m le one z hz c hc
  obtain ⟨s, e⟩ := e z (by grw [hz.2, ← le_max_left]) c (by grw [hc, ← le_max_left])
  refine h _ z s ((m _ hz.1).imp fun ω ⟨near, small⟩ i => ?_)
  obtain ⟨b, hb⟩ := B.int small.mem small.integral
  have := e _ (abs_pos_le i)
  rw [inv_mul_cancel_right] at this
  have := this (small.mono ((le _ (by positivity) ?_).trans (by grw [← le_max_right]))) b hb
  · rwa [fracPow_eq_zero k (by rw [norm_sub_rev]; simpa [hb, PadicInt.norm_def, val] using near), smul_zero, dist_zero_right] at this
  · rw [log_sqrt (exp_nonneg _), log_exp, T.pos_θ]; linarith [((mem_band_iff_log_mem_Ico ..).1 i).2, hz.2, Integers.log_prime_pos ω.1]

structure IsMetric (δ : L.SubspaceFlag → L.SubspaceFlag → ℝ) : Prop where
  comm (x y) : δ x y = δ y x
  triangle (x y z) : δ x z ≤ δ x y + δ y z
  le (x y) : δ x y ≤ d2 x y
  aut (γ : Aut L) (x y) : δ (γ • x) (γ • y) = δ x y

omit [Sheaves L] [Places L] in
theorem isMetric_d2 : IsMetric (L := L) d2 := ⟨fun _ _ => d2_comm .., fun _ _ _ => d2_triangle .., fun _ _ => le_rfl, fun _ _ _ => d2_aut ..⟩

theorem isMetric_rampDist (v : L.Place) (a) : IsMetric (rampDist v a) := ⟨rampDist_comm v a, rampDist_triangle v a, rampDist_le_l2Dist v a, rampDist_aut v a⟩

theorem relation (C : ℝ) (m : ℕ) (p : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ (s : Finset ℕ) (z : ℕ → Z) (c : ℕ → ℤ) (y : Z) (b : ℤ) (w), s.card ≤ m →
    (∀ i ∈ s, Z.pos (z i) ∈ Icc (√n / 2) (C * √n) ∧ |(c i : ℝ)| ≤ Real.exp (C * √n)) → |(b : ℝ)| ≤ Real.exp (C * √n) →
    (b : ℝ) • B.M.ρ y *ᵥ B.x = ∑ i ∈ s, (c i : ℝ) • B.M.ρ (z i) *ᵥ B.x →
    residue k (b • B.act (T.galois y) *ᵥ B.y - w) = residue k (∑ i ∈ s, c i • B.act (T.galois (z i)) *ᵥ B.y) → ∀ δ, IsMetric δ → ∀ x,
      δ (B.autOfVec k n (b • B.vector k n y + (0, w)) • B.Y price N k n x) (B.Y price N k n x) ≤
        ε + 2 * ∑ i ∈ s, δ (B.Y price N k n x) (B.Y price N k n (z i)) := by
  obtain ⟨e, pe, small⟩ := exists_pos_mul_lt p (m + 1)
  obtain ⟨η, pη, h⟩ := B.d2_autOfVec_Y_le N k price pe
  obtain ⟨R, pR, row⟩ := B.exists_row_le
  obtain ⟨κ, pκ, tiny⟩ := exists_pos_mul_lt pη (B.M.D * R + 1)
  have pl := Rigid.base_pos (ℓ := ℓ)
  filter_upwards [h, B.fixes N k price C pe, eventually_le_reach ((m + 1) / κ) C, eventually_reach_le ℓ 1]
    with n h fix l₁ l₂ s z c y b w card bd hb real adic δ d x
  set Y := B.Y price N k n
  set v := b • B.vector k n y + (0, w) - ∑ i ∈ s, c i • B.vector k n (z i) with hv
  have one {c : ℤ} (l : |(c : ℝ)| ≤ Real.exp (C * √n)) (z) : ‖(c : ℝ) • (B.real n (B.vector k n z) - B.multiplier k n • B.M.ρ z *ᵥ B.x)‖ ≤ κ / (m + 1) := by
    grw [_root_.norm_smul, Real.norm_eq_abs, l, norm_real_sub, ← l₁.trans ((pow_one _).ge.trans l₂)]; field_simp; rfl
  have size : ‖B.real n v‖ ≤ κ := by
    have : B.real n v = (b : ℝ) • (B.real n (B.vector k n y) - B.multiplier k n • B.M.ρ y *ᵥ B.x) -
        ∑ i ∈ s, (c i : ℝ) • (B.real n (B.vector k n (z i)) - B.multiplier k n • B.M.ρ (z i) *ᵥ B.x) := by
      have : B.real n (0, w) = 0 := by ext; simp [real_apply]
      simp only [_root_.smul_sub, Finset.sum_sub_distrib, smul_comm _ (B.multiplier k n), ← Finset.smul_sum, real]
      simp only [hv, map_sub, map_add, map_sum, map_zsmul, this, Int.cast_smul_eq_zsmul]; abel
    grw [this, norm_sub_le, one hb, norm_sum_le_of_le _ fun i m => one (bd i m).2 _, Finset.sum_const, nsmul_eq_mul, card]; field_simp; linarith
  have zero : residue k v.2 = 0 := by
    rw [← sub_eq_zero.2 adic.symm, ← map_sub]; congr 1
    simp only [hv, vector, Prod.snd_sub, Prod.snd_add, Prod.smul_snd, Prod.snd_sum, smul_neg, Finset.sum_neg_distrib]; abel
  have : 0 ≤ B.M.D * R * κ := by positivity
  have rest : δ (B.autOfVec k n v • Y x) (Y x) ≤ e := (d.le ..).trans <| h v x (by grw [← one_le_pow₀ (one_le_two.trans Rigid.two_le_base)]; linarith) <|
    .of_forall (fun ω i => by
      rw [effect, fracPow_apply, val, dotProduct_mulVec, ← residue_dot, zero, dotProduct_zero, map_zero, add_zero]
      grw [Rigid.norm_coe_le, Rigid.Frame.val, Rigid.abs_dot_le, size, row _ (abs_pos_le i)]; linarith) pη.le
  have all (t : Finset ℕ) (sub : t ⊆ s) :
      δ (B.autOfVec k n (∑ i ∈ t, c i • B.vector k n (z i) + v) • Y x) (Y x) ≤ e + t.card * e + 2 * ∑ i ∈ t, δ (Y x) (Y (z i)) := by
    induction t using Finset.induction with
    | empty => simpa
    | insert i t new ih =>
      obtain ⟨mem, sub⟩ := Finset.insert_subset_iff.1 sub
      rw [Finset.sum_insert new, Finset.sum_insert new, Finset.card_insert_of_notMem new, add_assoc, autOfVec_add, mul_smul]
      grw [d.triangle _ (B.autOfVec k n (c i • B.vector k n (z i)) • Y x), d.aut, ih sub,
        d.triangle (_ • _) (B.autOfVec k n (c i • B.vector k n (z i)) • Y (z i)), d.aut, d.triangle (_ • _) (Y (z i)), d.le (_ • _),
        fix _ (bd i mem).1 _ (bd i mem).2, d.comm (Y (z i))]
      push_cast; linarith
  have := all s subset_rfl
  rw [hv, add_sub_cancel] at this
  grw [this, card]; linarith

end FiniteCoverTheory.FrobeniusIntegralMatrices.Box
