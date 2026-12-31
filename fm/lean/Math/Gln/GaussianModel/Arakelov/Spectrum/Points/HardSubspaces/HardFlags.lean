import Gln.GaussianModel.Arakelov.Spectrum.Points.HardSubspaces.TestsAndPermutations
import Gln.GaussianModel.Arakelov.Spectrum.Points.HardSubspaces.ChainPacking

noncomputable section
namespace GaussianFoundations.Points.Hardness
open Maass Maass.HardSubspace₂ Maass.HardSubspace₂.Permutations Finset Equiv MeasureTheory Filter
open scoped BigOperators
variable {L : Lin} [World L] {c : ℝ} {j₀ : ℕ}

variable (L) in
structure Smoothed (T R : ℕ) (v m : ℝ) where
  {α μ : Type}
  [finite : Fintype α]
  [finite' : Fintype μ]
  {F : ℕ → L.Sub α}
  {Φ : L.Sub (α ⊕ Unit)}
  {Q : Maass.Partition L α}
  {S : Set Site}
  σ : α → Perm (Fin R)
  z : μ → α → ℝ
  packing : IsPacking Φ
  span (A) : span Q A = pack Φ (rows L A)
  chain : Chain T F
  neutral : (∀ t, Neutral (F t)) ∧ Neutral Φ
  on : (∀ t, On S (F t)) ∧ On Sᶜ Φ
  inv (a) : (σ a).symm = σ a
  bits : squares T F (shuffle σ) ≤ 2 ^ R * Nat.card α * (6 * (T ^ 2 * v + 2))
  lowers (i j) : LowersOne F {a | σ a i = j}
  variance (a b) : ∑ k, (z k a - z k b) ^ 2 ≤ 2 * #{i | σ a i ≠ σ b i}
  peak : m ≤ ∑ t ∈ range T, meanPeak Q (pack Φ (F t)) z

theorem HasChains.exists_smoothed (h : HasChains L c j₀) (c0 : 0 < c) (two : Halves L) : ∃ γ > (0 : ℝ), ∃ m > (0 : ℝ), ∀ᶠ b : ℕ in atTop,
    ∀ l ≥ j₀, 2 ^ b * b = 4 * 2 ^ l → ∀ T : ℕ, T ≤ γ * √(2 ^ b) → Nonempty (Smoothed L T (2 * 2 ^ b) (816 / b) (m * T * √(2 ^ b))) := by
  classical
  obtain ⟨w, w0, hw⟩ : ∃ w > 0, c * meanPos = 48 * w := ⟨c * meanPos / 48, by have := meanPos_pos; positivity, by ring⟩
  obtain ⟨v, v0, v1, vc, vw⟩ : ∃ v > 0, v ≤ 1 ∧ v ≤ c / 8 ∧ v ≤ w ^ 2 / 128 := ⟨min 1 (min (c / 8) (w ^ 2 / 128)), by positivity, by simp⟩
  have small {ε : ℝ} (p : 0 < ε) := tendsto_one_div_atTop_nhds_zero_nat.eventually_le_const p
  obtain ⟨g, g0, gv, gw⟩ := ((eventually_gt_atTop 0).and ((small (ε := v ^ 2 / 544) (by positivity)).and (small (ε := w ^ 2 / 64) (by positivity)))).exists
  have := NeZero.of_pos g0
  obtain ⟨γ, γ0, retain⟩ := exists_retained (K := L) (g * g) w0
  refine ⟨γ, γ0, w / (4 * (g * g : ℕ)), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 816, (tendsto_natCast_atTop_atTop.const_mul_atTop (pow_pos v0 2)).eventually_ge_atTop (544 * (g * g + 1)),
    ((Real.tendsto_sqrt_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).const_mul_atTop w0).eventually_ge_atTop 1]
    with b b0 bv (br : 1 ≤ w * √(2 ^ b)) l o e T hT
  obtain ⟨I, _, _, _, π, cI, code⟩ := exists_perms (by omega) e
  have j : I ⊕ I ≃ Fin (2 * 2 ^ b) := Fintype.equivFinOfCardEq (by rw [Fintype.card_sum, cI, two_mul])
  let ρ a := j.permCongr (.sumCongr 1 (π a))
  obtain ⟨M, split⟩ := exists_split_test (L := L) g (π ·)
  obtain ⟨F, ch, nF, far, p₁, p₂, p₃, p₄⟩ := h.exists_passes o T ((walshMatrix _).right Unit) M (shuffle ρ) (shuffle ρ⁻¹)
  have N : ((2 ^ l : ℕ) : ℝ) = 2 ^ b * b / 4 := by rify at e ⊢; linarith
  have R1 : (1 : ℝ) ≤ 2 ^ b := one_le_pow₀ one_le_two
  replace bv := mul_le_mul_of_nonneg_right bv (zero_le_one.trans R1)
  replace p₁ := (p₁ 0 le_rfl v ⟨v0.le, v1⟩ (by rw [N]; push_cast; linarith [show (0 : ℝ) ≤ g * g * 2 ^ b by positivity])).1
  replace p₂ := (p₂ (g * g * 2 ^ b + b * (2 ^ b / g)) (by
    simp only [Fintype.card_prod, Fintype.card_fun, cI, Fintype.card_fin]; rw [pow_add, pow_mul 2 b, pow_mul 2 (g * g)]; gcongr; exact Nat.lt_two_pow_self.le)
    v ⟨v0.le, v1⟩ (by rw [N]; push_cast; grw [Nat.cast_div_le, div_eq_mul_one_div _ (g : ℝ), gv]; push_cast; linarith)).1
  have bits {m} (p : Passes (κ := Fin (2 * 2 ^ b) → Bool) (2 ^ l) T F m) := (p (2 * 2 ^ b) (by simp) √(816 / b)
    ⟨by positivity, Real.sqrt_le_one.2 (div_le_one_of_le₀ (mod_cast b0) (by simp))⟩
    (by have : 0 < b := (by omega); rw [N, Real.sq_sqrt (by positivity)]; field_simp; push_cast; linarith)).2
  obtain ⟨S, cS, oF⟩ := exists_on_family F
  obtain ⟨Φ, φ, bΦ, hΦ, oΦ⟩ := exists_fresh_packing L (Bits (2 ^ l)) cS
  obtain ⟨Q, q, -⟩ := exists_packed φ
  have oS s := smoothed_mem (T := T) (π ·) s oF
  have d {X Y : L.Sub _} (x : On S X) (y : On S Y) := φ.dist_pack (On.indep_compl x oΦ) (On.indep_compl y oΦ)
  have r0 : 0 < √(2 ^ b) := by positivity
  have r2 : Fintype.card I = √(2 ^ b) ^ 2 := by simp [cI]
  refine (retain Q (π ·) (X := fun t => pack Φ (F t)) (Y := fun s t => pack Φ (smoothed (π ·) s T F t)) r0 r2 hT (fun t m => ?_) ?_ fun s => ?_).elim fun s k => ?_
  · obtain ⟨A, a⟩ := exists_wide_cut two (F t)
    have r A : rk (pack Φ (F t) ⊓ span Q A) = rk (F t ⊓ rows L A) / 2 ^ 2 ^ l := by
      rw [q, ← φ.packs.pack_inf, φ.rk_pack (X := F t ⊓ rows L A) (On.indep_compl (Class.inf _ (oF t) (Class.comap _ (Class.bot _))) oΦ)]; simp
    have : width (Q.map fun a => decide (a ∈ A)) (pack Φ (F t)) = (rk (F t) - rk (F t ⊓ rows L A) - rk (F t ⊓ rows L Aᶜ)) / 2 ^ 2 ^ l := by
      simp [width, map_eq_span, r, φ.rk_pack (On.indep_compl (oF t) oΦ), Set.preimage, Set.compl_def]; ring
    have wide : c / 4 ≤ width (Q.map fun a => decide (a ∈ A)) (pack Φ (F t)) := by linarith only [this, a, far t m, p₁ t m, vc]
    have k := le_meanPeak_table Q (pack Φ (F t)) (π ·) code (· ∈ A) r0 r2
    have := meanPos_pos; grw [← wide] at k; linarith only [k, br, congr($hw * √(2 ^ b))]
  · choose B cut near using fun t => split (F t)
    simp only [d (oF _) (oS ..), ← sum_div]
    calc _ ≤ 𝔼 ω, 2 * total T F (B · ω) / Nat.card (Bits (2 ^ l)) := by gcongr with ω; exact total_smoothed_le_two_mul_of_cutBy _ _ ch (cut · ω)
      _ = 2 * ∑ t ∈ range T, 𝔼 ω, dist (F t) (B t ω) / Nat.card (Bits (2 ^ l)) := by simp only [mul_div_assoc, ← mul_expect, total, sum_div, expect_sum_comm]
      _ ≤ 2 * ∑ t ∈ range T, w ^ 2 / 32 := by gcongr with t m; linarith only [near t, p₂ t (mem_range.1 m), vw, gw]
      _ = _ := by simp; ring
  · simp only [d (oS ..) (oS ..), ← sum_div]
    exact (div_le_iff₀ (Scales.card_pos _)).2 ((sum_total_erase (fun _ => reflection _) s F).trans_eq (by rw [rk_top]))
  refine ⟨⟨fun a => j.permCongr (exchange s (π a)), _, φ, q, ch.smooth (fun _ => reflection _) _, ⟨smoothed_mem _ s nF, bΦ, hΦ⟩, ⟨oS s, oΦ⟩,
    fun _ => rfl, (squares_smoothed ..).trans ?_, fun x y => ?_, fun x y => ?_, k⟩⟩
  · have := squares_conj ch ρ (j.permCongr (exchange s 1))
    grw [bits p₃, bits p₄, Real.sq_sqrt (by positivity)] at this
    refine le_of_eq_of_le (congrArg _ (congrArg _ (funext fun a => ?_))) (this.trans_eq (by simp; ring))
    rw [exchange_eq, permCongr_mul, permCongr_mul]; rfl
  · simpa only [permCongr_apply, ← j.eq_symm_apply] using
      exchange_lowers s (ch.smooth (fun _ => reflection _) _).anti (smoothed_lowers (π ·) s two ch) (j.symm x) (j.symm y)
  · rw [table_sq]; gcongr 2
    exact card_le_card_of_injOn (fun i => j (.inl i)) (fun i => by simp +contextual [exchange_inl]) (j.injective.comp Sum.inl_injective).injOn

theorem exists_size {θ : ℝ} (p : 0 < θ) {P : ℕ → Prop} (h : ∀ᶠ b in atTop, P b) : ∀ᶠ n : ℕ in atTop, ∃ b e : ℕ, P b ∧ b = 4 * 2 ^ e ∧ 3 * b ≤ θ * n ∧ θ * n ≤ 6 * b := by
  obtain ⟨b₀, h⟩ := eventually_atTop.1 h
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop p).eventually_ge_atTop (6 * b₀ + 12)] with n l
  obtain ⟨e, a, b⟩ := exists_nat_pow_near (x := θ * n / 12) (by linarith [b₀.cast_nonneg (α := ℝ)]) one_lt_two
  rw [pow_succ] at b; exact ⟨_, e, h _ (by rify; linarith), rfl, by push_cast; linarith, by push_cast; linarith⟩

theorem HasChains.hard (h : HasChains L c j₀) (c0 : 0 < c) (two : Halves L) : Hard L := by
  obtain ⟨γ, γ0, m, m0, h⟩ := h.exists_smoothed c0 two
  obtain ⟨θ, θ0, compare⟩ := exists_le_paired (K := L)
  have big {a : ℝ} (p : 0 < a) := (tendsto_id.const_mul_atTop p).eventually_ge_atTop
  have mθ : 0 < m * √(θ / 2) := by positivity
  obtain ⟨C, C0, C₁, C₂, C₃⟩ := ((eventually_gt_atTop 0).and <| (big γ0 4).and <| (big mθ 16).and <|
    (tendsto_pow_atTop two_ne_zero).eventually_ge_atTop (24 * (816 * (6 / θ) + 2))).exists
  have grow {a : ℝ} (p : 0 < a) := ((tendsto_pow_const_div_const_pow_of_one_lt 1 one_lt_two).const_mul (6 / θ)).eventually_le_const (u := a) (by simpa)
  refine ⟨C, C0, ?_⟩
  filter_upwards [exists_size θ0 (h.and <| (eventually_ge_atTop j₀).and <| (grow one_pos).and (grow (a := (γ / 2) ^ 2) (by positivity))),
    eventually_gt_atTop 0, (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually (big mθ 8)] with n ⟨b, e, ⟨h, o, g₁, g₂⟩, be, lo, hi⟩ n0 n₁
  have b4 : 4 ≤ b := by have := e.two_pow_pos; omega
  have nb : n ≤ 6 / θ * b := by field_simp; linarith
  grw [pow_one, ← mul_div_assoc, div_le_iff₀ (by positivity), ← nb] at g₁ g₂
  dsimp only [id, Function.comp] at C₁ C₂ n₁
  obtain ⟨s⟩ := h (b + e) (by omega) (by rw [pow_add]; nth_rw 2 [be]; ring) _ (Nat.floor_le (by positivity))
  have r2 : √(2 ^ b) ^ 2 = 2 ^ b := by simp
  have r0 : 0 < √(2 ^ b) := by positivity
  generalize √(2 ^ b) = r at r2 r0 s
  have n1 : (1 : ℝ) ≤ n := mod_cast n0
  rw [← r2] at g₂
  have hT := Nat.div_two_lt_floor (a := γ * r) (le_of_sq_le_sq (by linarith) (by positivity))
  generalize ⌊γ * r⌋₊ = T at s hT
  have T0 : 0 < T := Nat.cast_pos.1 (hT.trans' (by positivity))
  have nT : (n : ℝ) ≤ T ^ 2 := by grw [← hT.le]; linarith
  have root : √(2 * 2 ^ b : ℕ) ≤ 2 * r := Real.sqrt_le_iff.2 ⟨by positivity, by push_cast; linarith [sq_nonneg r]⟩
  let _ := s.finite; let _ := s.finite'
  refine nonempty_hardFlag s.packing s.span s.chain T0 n0 C0 (by rify; linarith) s.neutral.1 s.neutral.2 s.on.1 s.on.2 s.inv ?_ s.lowers ?_ ?_
  · grw [s.bits, mul_left_comm, ← C₃]; gcongr _ * ?_
    have : T ^ 2 * (n / b) ≤ T ^ 2 * (6 / θ) := by gcongr _ * ?_; exact div_le_of_le_mul₀ (by simp) (by positivity) nb
    linear_combination 24 * 816 * this + 48 * nT
  · grw [root, ← hT.le]; linear_combination r / 2 * C₁
  have exp : 2 * (2 * 2 ^ b : ℕ) ^ 2 ≤ Real.exp (θ * n) := calc
    _ = (2 : ℝ) ^ (b * 2 + 3) := by push_cast; ring
    _ ≤ Real.exp 1 ^ (b * 2 + 3) := by gcongr; exact Real.exp_one_gt_two.le
    _ ≤ _ := by rw [Real.exp_one_pow]; gcongr; rify at b4 ⊢; linarith
  have k := sum_le_sum fun t (_ : t ∈ range T) => compare s.Q (pack s.Φ (s.F t)) s.σ exp s.variance (√(2 * 2 ^ b : ℕ))⁻¹
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, card_range, nsmul_eq_mul, mul_div_right_comm, Real.sqrt_mul (x := θ / 2) (by positivity)] at k
  replace k := k.trans' (c := m * √(θ / 2) * √n * T / 2) (by grw [← s.peak, root]; exact le_of_eq (by field_simp))
  have : C⁻¹ ≤ m * √(θ / 2) / 16 := (inv_le_iff_one_le_mul₀ C0).2 (by linarith)
  grw [div_eq_mul_inv _ C, this]; linear_combination k / 4 + (T : ℝ) / 16 * n₁

end GaussianFoundations.Points.Hardness
