import Gln.GaussianModel.FiniteCovers.Companions.Boxes.ThickStrips
import Gln.GaussianModel.FiniteCovers.Companions.DigitInduction.Main
import Gln.GaussianModel.FiniteCovers.Rigidity.LevelInduction.Main
import Gln.GaussianModel.FiniteCovers.Averages.Values.Main

noncomputable section
namespace FiniteCoverTheory.FrobeniusIntegralMatrices.Box
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions Filter Topology Matrix MeasureTheory Set Real
open Integers (HoldsForMostPlaces window placesOver PrimePlace)
open SlidingFunctions.Cells (Nearly onBand)
open GaussianFoundations.SlidingFunctions.Box

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {T : SlidingFunctions.Tower D Z} {ℓ : ℕ} [Fact ℓ.Prime]
  (B : Box T ℓ) {price h c ε : ℝ} {N k n : ℕ}

theorem integral : B.M.Integral T := fun l => (B.basis l).elim fun g e => ⟨B.E, g⁻¹, B.weil.field, B.a + 1, by
  filter_upwards [B.weil.small, eventually_primes_iff.2 ((eventually_cast_ge B.r).mono fun _ h _ => h)] with p s big
  filter_upwards [Packets.ae_inClass T p] with v i
  have one : (1 : ℝ) ≤ p := mod_cast p.2.one_le
  have := B.M.val_mulVec g B.x (T.θ (p, v) * g⁻¹)
  rw [e, inv_mul_cancel_right, Rigid.Frame.val, dotProduct_single, mul_one] at this
  simpa only [this, pow_one] using (s _ i 1 one_pos).mono (H' := p ^ (B.a + 1)) (by grw [big, sqrt_le_self_iff.2 (.inr one), mul_one, pow_succ'])⟩

theorem shift_zero : B.shift 0 0 = 0 := by
  have : Subsingleton (ZMod (ℓ ^ 0)) := inferInstanceAs (Subsingleton (ZMod 1))
  ext i ζ u; rw [shift, Subsingleton.elim (_ ⬝ᵥ _) 0, map_zero]; simp

def limit (price : ℝ) (N : ℕ) : ℝ := B.M.coh (unitLoads Z price) T B.c (fun _ => 1) N 0

variable [Values T]

theorem coh_mem [NeZero N] : B.coh price N k n ∈ Icc 0 16 := ⟨T.remoteBandCoherence_nonneg _ B.constantMarks,
  le_of_tendsto' (Rigid.tendsto_remoteBandCoherence _ T B.constantMarks) fun z => (pow_le_pow_left₀ (Flag.norm_nonneg _) (B.norm_mixed_le 0 z) 2).trans (by norm_num)⟩

variable [HasLieCurves T]

theorem tendsto_limit (price N k) [NeZero N] : Tendsto (B.coh price N k) atTop (𝓝 (B.limit price N)) := by
  have := (B.coh_adic price N k).add (B.M.tendsto_coh (N := N) (unitLoads Z price) T B.c (fun _ => 1) (B.isShift 0 0))
  rw [zero_add] at this
  exact (B.shift_zero ▸ this.congr fun _ => sub_add_cancel .. :)

theorem le_limit : ∃ c > 0, ∀ A : ℕ, ∀ᶠ N : ℕ in atTop, c ≤ B.limit (N ^ A) N :=
  (B.integral.le_coh_single B.c).imp fun c ⟨p, h⟩ => ⟨p, fun A => by
    filter_upwards [h _ (Rigid.isSteady_indicator_band 0) (by simp [integral_indicator_const _ (band_measurableSet ..), Measure.real]) A, eventually_cast_ge 1] with N h one
    exact h _ rfl rfl ⟨le_max_left .., max_le (one_le_pow₀ one) le_rfl⟩⟩

theorem thin (A : ℕ) (p : 0 < ε) : ∃ C : ℕ, ∀ᶠ N : ℕ in atTop, ∀ t, ∀ ξ ≥ (N : ℝ), ∀ p : Nat.Primes, N ≤ log p →
    letI X := T.mixed (unitLoads Z (N ^ A)) (B.marks N 0 (N ^ 2)) t
    ∫ z in unitBand Z ξ, ∫ v, rampDist v (D.thick ((N : ℝ) ^ C)⁻¹ (Z.pos z - t) (p, v)) (X z) (X (z * T.θ (p, v) ^ 1)) ∂placesOver D p ≤ ε := by
  obtain ⟨Z', _, q, ker, fine⟩ := B.exists_fine 0
  obtain ⟨C, thin⟩ := T.mixed_thin q 1
  have : Subsingleton (ZMod (ℓ ^ 0)) := inferInstanceAs (Subsingleton (ZMod 1))
  refine ⟨(A + 4) * C, ?_⟩
  filter_upwards [eventually_pow fine 2, eventually_pow (thin.and ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const p)) (A + 4),
    eventually_far (A + 4), eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually (eventually_log B.eventually_good)]
    with N fine ⟨thin, small⟩ far pos good t ξ l p big
  have := NeZero.of_pos pos
  have one : (1 : ℝ) ≤ N := mod_cast pos
  rw [pow_mul, ← Nat.cast_pow N (A + 4)]
  exact (thin _ _ _ (fine N (Nat.le_self_pow two_ne_zero N) _ (N ^ A) (by rw [← pow_mul]; gcongr; simp) (by push_cast; gcongr; simp)) t ξ
    (by linarith [sqrt_le_self_iff.2 (.inr one)]) p (fun u i => (ker u).2 ⟨T.pos_inertia p u i, good p big u i, Subsingleton.elim (α := Matrix _ _ _) ..⟩) 1).trans
      (by rwa [pow_one])

theorem le_respond (price N k) [NeZero N] (l : c < B.limit price N) : ∀ᶠ n : ℕ in atTop, ∀ ξ ≥ √n, ∀ t (Y : Z → L.SubspaceFlag), BddFlags Y →
    c ≤ (∫ z in unitBand Z ξ, T.respond ((unitBand Z 0).indicator fun _ => 1) (B.marks N k n ()) t z (Y z)) +
      4 * ∫ z in unitBand Z ξ, d2 (T.mixed (unitLoads Z price) (B.marks N k n) t z) (Y z) := by
  obtain ⟨Z', _, q, -, fine⟩ := B.exists_fine k
  obtain ⟨b, cb, l⟩ := exists_between l
  filter_upwards [fine, eventually_ge_atTop N, (B.tendsto_limit price N k).eventually_const_le l, eventually_far 2, eventually_pow ((T.mixed_norm q 1).and
    ((eventually_cast_ge price).and ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const (sub_pos.2 cb)))) 2]
    with n fine a big far ⟨law, le, small⟩ ξ hξ t Y y
  have m := B.bddFlags_marks (N := N) (k := k) (n := n) (τ := 0)
  replace law := law _ _ _ (fine N a _ price le_rfl le) t ξ (by linarith [sqrt_nonneg n])
  have := T.bddFlags_mixed (unitLoads Z price) m (measurable_const (a := t)) measurable_id'
  have eq := fun z => (T.isAverage (unitLoads Z price) m t z).eq
  set X := T.mixed (unitLoads Z price) (B.marks N k n) t
  let F (z) := T.respond ((unitBand Z 0).indicator fun _ => 1) (B.marks N k n ()) t z (Y z)
  have f : BddReal F := by simp only [F, Frobenius.respond, integral_unitLoads]; exact bddReal_window (by fun_prop) (by fun_prop)
  have := mean_mono (μ := onBand Z ξ) (f := fun _ => b) (g := fun z => F z + 4 * d2 (X z) (Y z) + |‖X z‖ ^ 2 - B.coh price N k n|) (.of_forall fun z => by
    have a := le_of_abs_le (T.abs_respond_sub_right ((unitLoads Z price).confined ()) ((unitLoads Z price).nonneg ()) (m ()) t z (X z) (Y z))
    have w := mul_le_mul_of_nonneg_right (B.weigh_norm_le (price := price) (N := N) (k := k) (n := n) z) (d2_nonneg (X z) (Y z))
    have e := (eq z).ge.trans (sub_le_self _ (by simp only [unitLoads_price]; positivity))
    simp only [Frobenius.weigh, unitLoads_index, Finset.sum_singleton] at w e
    linarith [neg_le_abs (‖X z‖ ^ 2 - B.coh price N k n), show F z = T.respond ((unitLoads Z price).κ ()) _ t z (Y z) from rfl])
  linear at this
  rw [pow_one] at law; unfold coh at this; linarith

theorem exists_plateau {F : ℕ → ℕ → ℝ} (b : ∀ᶠ N in atTop, ∀ A, F N A ∈ Icc 0 c) (next : ℕ → ℕ) (p : 0 < ε) :
    ∃ A, ∃ᶠ N in atTop, F N A - F N (next A) ≤ ε := by
  by_contra! h
  have (i : ℕ) : ∃ A, ∀ᶠ N in atTop, F N A ≤ c - i * ε := by
    induction i with
    | zero => exact ⟨0, b.mono fun _ h => by simpa using (h 0).2⟩
    | succ i ih => exact ih.elim fun A k => ⟨next A, (k.and (h A)).mono fun _ ⟨_, _⟩ => by push_cast; linarith⟩
  obtain ⟨i, l⟩ := exists_lt_nsmul p c
  obtain ⟨A, k⟩ := this i
  obtain ⟨N, k, b⟩ := (k.and b).exists
  linarith [(b A).1, nsmul_eq_mul i ε]

theorem exists_minimal_weight : ∃ c > 0, ∀ δ > 0, ∀ H : ℕ → ℕ, ∃ A : ℕ, ∃ᶠ N : ℕ in atTop, ∀ h ∈ Icc (1 : ℝ) (N ^ H A), ∀ k, ∀ᶠ n : ℕ in atTop,
    (∀ ξ ≥ √n, ∀ P ≥ √n, defect T (B.Y (N ^ A) N k n) h ξ P ≤ δ) ∧ ∃ P ≥ √n, Knows T (B.Y (N ^ A) N k n) (B.marks N k n ()) h c 2⁻¹ P := by
  obtain ⟨c, pc, lower⟩ := B.le_limit
  refine ⟨c / 200, by positivity, fun δ pδ H => ?_⟩
  obtain ⟨ε, p, small⟩ := exists_between (show 0 < min (δ / 38) (c / 20) by positivity)
  rw [lt_min_iff] at small
  choose C thin using fun A => B.thin A p
  obtain ⟨A, often⟩ := exists_plateau (F := fun N A => B.coh (N ^ A) N 0 (N ^ 2) + B.limit (N ^ A) N) (c := 16 + 16) ((eventually_ne_atTop 0).mono fun N z A =>
    have := NeZero.mk z; have := isClosed_Icc.mem_of_tendsto (B.tendsto_limit (N ^ A) N 0) (.of_forall fun _ => B.coh_mem)
    ⟨add_nonneg B.coh_mem.1 this.1, add_le_add B.coh_mem.2 this.2⟩) (fun A => A + (H A + C A)) (show 0 < ε ^ 2 / 2 by positivity)
  obtain ⟨Z', _, q, -, fine⟩ := B.exists_fine 0
  set A' := A + (H A + C A) with hA
  refine ⟨A, often.mp ?_⟩
  filter_upwards [thin A, lower A', B.defect_level A' p, eventually_pow fine 2, eventually_pow (price_mean_mixed_unitLoads_le_two_mul T q p) (A' + 4), eventually_far (A' + 4),
    eventually_gt_atTop 0] with N thin lower ladder fine moved far pos flat h ⟨h₁, h₂⟩ k
  have := NeZero.of_pos pos
  have one : (1 : ℝ) ≤ N := mod_cast pos
  have ph : 0 < h := by linarith
  have le : (N : ℝ) ^ A ≤ N ^ A' := by gcongr; omega
  have anti (k n) : B.coh (N ^ A') N k n ≤ B.coh (N ^ A) N k n := remoteBandCoherence_anti T B.constantMarks le
  have anti' := le_of_tendsto_of_tendsto' (B.tendsto_limit _ N 0) (B.tendsto_limit _ N 0) (anti 0)
  have pε := pow_pos p 2
  have dearer {M t : ℝ} (a : 1 ≤ M) (b : M ≤ N ^ (H A + C A)) (l : t ≤ 0) : max 1 ((N : ℝ) ^ A) * Real.exp t ≤ max 1 ((N : ℝ) ^ A') * Real.exp (-log M) := by
    rw [max_eq_right (one_le_pow₀ one), max_eq_right (one_le_pow₀ one), Real.exp_neg, exp_log (by linarith)]
    grw [l, b, hA, pow_add _ A, Real.exp_zero]; field_simp; rfl
  have bottom (ξ P : ℝ) (a : N ≤ ξ) (b : N ≤ P) : defect T (B.Y (N ^ A) N 0 (N ^ 2)) h ξ P ≤ 4 * (9 * ε) := by
    refine defect_le T (B.bddFlags_Y measurable_id') (by positivity) fun r l => ?_
    have f {a} (l : a ≤ (N : ℝ) ^ A') := fine N (Nat.le_self_pow two_ne_zero N) (N ^ (A' + 4)) a (by rw [← pow_mul]; gcongr; simp)
      (l.trans (by push_cast; gcongr; simp))
    have u := one_le_pow₀ (n := H A + C A) one
    have neg := neg_nonpos.2 (log_nonneg u)
    have move (t l k) (x) (m : ξ ≤ x) := moved (f le) (f le_rfl) (by change B.coh .. - B.coh .. ≤ _; linarith) t _ l (dearer u le_rfl k) x
      (by linarith [sqrt_le_self_iff.2 (.inr one)])
    have bd (a t : ℝ) := T.bddFlags_mixed (unitLoads Z a) (B.bddFlags_marks (N := N) (k := 0) (n := N ^ 2) (τ := 0)) (measurable_const (a := t)) measurable_id'
    set t := -log (N ^ (H A + C A)) with ht
    have := mean_rampDist_le T (ξ := ξ) (η := 2 * ε + 2 * ε) (t := 0) (t' := t) (h' := ((N : ℝ) ^ C A)⁻¹) (bd (N ^ A) 0) (bd (N ^ A) t) (fun x m =>
      mean_le _ (.of_forall fun z => (d2_triangle ..).trans_eq (congrArg (· + _) (d2_comm ..)))
        ((mean_add ((bd ..).d2 (bd ..)) ((bd ..).d2 (bd ..))).trans_le (add_le_add (move t le_rfl neg x m) (move 0 neg le_rfl x m)))
        ((bd ..).d2 (bd ..)) (((bd ..).d2 (bd ..)).add ((bd ..).d2 (bd ..)))) ph
      (by rw [ht, neg_neg, exp_log (by positivity), pow_add]; field_simp; simpa) r 1
    grw [thin t ξ a r (b.trans l)] at this
    simp only [sub_zero, pow_one] at this
    exact this.trans (by linarith)
  obtain ⟨Z'', _, q', -, fine'⟩ := B.exists_fine k
  filter_upwards [B.defect_adic (N ^ A) N k ph p, eventually_ge_atTop (N ^ 2), eventually_ge_atTop N, tendsto_root.eventually_ge_atTop (N : ℝ),
    B.knows (N ^ A) N k ph (show 0 < c / 200 by positivity) (inv_pos.2 two_pos), B.le_respond (c := 0.9 * c) (N ^ A') N k (by linarith), fine', eventually_far 2,
    eventually_pow ((price_mean_mixed_unitLoads_le_two_mul T q' p).and (eventually_cast_ge (N ^ A'))) 2,
    ((B.tendsto_limit (N ^ A) N k).sub (B.tendsto_limit (N ^ A') N k)).eventually_le_const (u := ε ^ 2) (by linarith [anti 0 (N ^ 2)])]
    with n adic n₁ n₂ n₃ knows responds fine far ⟨moved, big⟩ flat
  refine ⟨fun ξ a P b => ?_, (knows _ le_rfl ?_).elim fun _ h => ⟨_, by simp, h⟩⟩
  · grw [adic ξ a P b, ladder _ le h ⟨(inv_le_one_of_one_le₀ (one_le_pow₀ one)).trans h₁, h₂.trans (by gcongr; omega)⟩ n n₁ ξ a P b,
      bottom ξ P (n₃.trans a) (n₃.trans b)]
    linarith
  · have := responds _ le_rfl (-log h) (B.Y (N ^ A) N k n) (B.bddFlags_Y measurable_id')
    have m := moved (fine N n₂ _ _ le_rfl (le.trans big)) (fine N n₂ _ _ le_rfl big) flat 0 _ (neg_nonpos.2 (log_nonneg h₁))
      (dearer h₁ (h₂.trans (by gcongr; simp)) le_rfl) (√n) (by linarith [sqrt_nonneg n])
    unfold Y at this ⊢; linarith

theorem exists_thin : ∃ c > 0, ∀ δ > 0, ∃ N > 0, ∃ h > 0, ∀ k, ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
    (∀ ξ ≥ √n, ∀ P ≥ √n, defect T (B.Y 1 N k n) h ξ P ≤ δ) ∧ ∀ ξ ≥ √n, ∃ i : Fin 2, Knows T (B.Y 1 N k n) (B.marks N k n ()) 1 c ε (ξ + i.1) := by
  obtain ⟨c, pc, lower⟩ := B.le_limit
  refine ⟨c / 100, by positivity, fun δ pδ => ?_⟩
  have p : 0 < δ / 6 := by positivity
  obtain ⟨C, thin⟩ := B.thin 0 p
  obtain ⟨N, pos, thin, lower, ladder⟩ := ((eventually_gt_atTop 0).and (thin.and ((lower 0).and (B.defect_level C p)))).exists
  have := NeZero.of_pos pos
  have one : (1 : ℝ) ≤ N ^ C := one_le_pow₀ (mod_cast pos)
  have ph : 0 < ((N : ℝ) ^ C)⁻¹ := by positivity
  rw [pow_zero] at lower
  refine ⟨N, pos, _, ph, fun k ε pε => ?_⟩
  filter_upwards [B.defect_adic 1 N k ph p, eventually_ge_atTop (N ^ 2), tendsto_root.eventually_ge_atTop (N : ℝ),
    B.knows 1 N k one_pos (show 0 < c / 100 by positivity) pε, B.le_respond (c := 98 * (c / 100)) 1 N k (by linarith)] with n adic n₁ n₂ knows responds
  refine ⟨fun ξ a P b => ?_, fun ξ l => knows ξ l (by simpa [Y, d2_self] using responds ξ l 0 (B.Y 1 N k n) (B.bddFlags_Y measurable_id'))⟩
  grw [adic ξ a P b, ladder _ one _ ⟨le_rfl, (inv_le_one_of_one_le₀ one).trans one⟩ n n₁ ξ a P b,
    defect_le T (B.bddFlags_Y measurable_id') p.le fun r l => by simpa [Y] using thin 0 ξ (n₂.trans a) r (by linarith)]
  linarith

end FiniteCoverTheory.FrobeniusIntegralMatrices.Box
