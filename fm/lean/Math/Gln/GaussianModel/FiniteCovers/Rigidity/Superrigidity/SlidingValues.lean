import Gln.GaussianModel.FiniteCovers.Rigidity.Superrigidity.Defs
import Gln.GaussianModel.FiniteCovers.Rigidity.Superrigidity.MarkChoice
import Gln.GaussianModel.FiniteCovers.Rigidity.ShiftCoherence

noncomputable section
namespace FiniteCoverTheory.Rigid
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions MeasureTheory Function Filter Topology
open Entropy (Leads)

variable {𝕜 : Type} [NormedField 𝕜] {ℓ N b : ℕ} [Fact ℓ.Prime] {A U ε : ℝ}

theorem exists_norm_le {u : Controls ℓ → 𝕜} (f : Finitary u) : ∃ U ≥ 0, ∀ x, ‖u x‖ ≤ U := by
  obtain ⟨K, d⟩ := f; obtain ⟨v, e⟩ := exists_states ℓ K
  exact ⟨‖u ∘ v‖, _root_.norm_nonneg _, fun x => d (e x) ▸ norm_le_pi_norm (u ∘ v) _⟩

theorem norm_cut_le {u y y' : 𝕜} (h : ‖u‖ ≤ U) (a : ‖y‖ ≤ A) (a' : ‖y'‖ ≤ A) (P : Prop) [Decidable P] :
    ‖u * y - (if P then u else 0) * y'‖ ≤ U * A + U * A :=
  norm_sub_le_of_le (norm_mul_le_of_le h a) (norm_mul_le_of_le (le_trans (by split_ifs <;> simp) h) a')

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem exists_net [ProperSpace 𝕜] (a : 0 ≤ A) (p : 0 < ε) :
    ∃ (F : Finset 𝕜) (τ : 𝕜 → F), Measurable τ ∧ (∀ t : F, ‖t.1‖ ≤ A) ∧ ∀ x, ‖x‖ ≤ A → dist (τ x).1 x ≤ ε := by
  obtain ⟨F, s, c⟩ := (isCompact_closedBall (0 : 𝕜) A).elim_nhds_subcover (Metric.closedBall · ε) fun x _ => Metric.closedBall_mem_nhds x p
  simp only [Set.subset_def, Metric.mem_closedBall, dist_zero_right, Set.mem_iUnion] at s c
  have : Nonempty F := let ⟨t, m, _⟩ := c 0 (by simpa); ⟨t, m⟩
  obtain ⟨τ, m, l⟩ := exists_least (g := fun (t : F) x => dist t.1 x) fun _ => Continuous.measurable (by fun_prop)
  exact ⟨F, τ, m, fun t => s t t.2, fun x b => let ⟨t, m, e⟩ := c x b; (l ⟨t, m⟩ x).trans (by rwa [dist_comm])⟩

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {T : SlidingFunctions.Tower D Z} {κ : Z → ℝ} {ξ : ℕ → ℝ}
  {ψ : ℕ → Z → 𝕜} {φ : Z → 𝕜} (h : StaysBounded T ξ ψ) (g : Z)
include h

omit [BorelSpace 𝕜] in
theorem StaysBounded.tendsto_pos : Tendsto (fun j => Z.pos (Z.real (ξ j) * g)) atTop atTop := by
  simpa [Z.pos_mul] using tendsto_atTop_add_const_right _ (Z.pos g) h.recedes

theorem StaysBounded.measurableSet (A : ℝ) (j z) : MeasurableSet {ζ | A < ‖ψ j (ζ * z)‖} :=
  measurableSet_lt measurable_const ((h.measurable j).comp (measurable_mul_const z)).norm

theorem StaysBounded.eventually_rare (k : IsRegion κ) : ∀ᶠ A : ℝ in atTop,
    Tendsto (fun j => T.total (fun ζ => κ ζ * {ζ | A < ‖ψ j (ζ * (Z.real (ξ j) * g))‖}.indicator 1 ζ) (Z.real (ξ j) * g)) atTop (𝓝 0) := by
  obtain ⟨B, s⟩ := k.confined.support
  obtain ⟨C, r⟩ := h.bounded (B + |Z.pos g|)
  filter_upwards [eventually_ge_atTop C] with A l
  refine (tendsto_total_zero (ξ := ξ) (B := 1) (f := fun j => ({ζ | A < ‖ψ j (ζ * (Z.real (ξ j) * g))‖} ∩ support κ).indicator 1) T k.confined k.nonneg g
    (fun j => measurable_const.indicator ((h.measurableSet ..).inter (measurableSet_support k.confined.measurable)))
    (fun _ _ => by unfold Set.indicator; split_ifs <;> simp) fun _ ε p => tendsto_nhds_bot_mono' r fun j => measure_mono fun ω m => ?_).congr fun j => ?_
  · obtain ⟨a, b⟩ := Set.mem_of_indicator_ne_zero (p.trans m.2).ne'
    refine ⟨?_, l.trans_lt (by simpa only [Set.mem_ofPred, inv_mul_cancel_right] using a)⟩
    have := s _ b; rw [T.pos_θ_mul_inv, Z.pos_mul, Z.pos_real] at this; clear * - this; grind
  · congr 1; ext ζ; by_cases e : κ ζ = 0 <;> simp [e, Set.indicator]

variable [SlidingFunctions.Values T] [LieValues T] [NeZero N] {R : Digits L ℓ} (c : Leads R) {M : Frame Z} {χ : 𝕜 →+ UnitAddCircle} (base : IsBase χ b)
  (reach : ∀ u, M.Reaches T ξ fun j z => χ (u * ψ j z)) {u : Controls ℓ → 𝕜} (f : Finitary u)
include base reach f

theorem StaysBounded.rounded (k : IsRegion κ) (p : 0 < ε)
    (rare : Tendsto (fun j => T.total (fun ζ => κ ζ * {ζ | A < ‖ψ j (ζ * (Z.real (ξ j) * g))‖}.indicator 1 ζ) (Z.real (ξ j) * g)) atTop (𝓝 0)) :
    ∃ η > 0, ∃ m : ℕ, ∀ I W e, IsRun ‖(b : 𝕜)‖ κ I W e → ∃ s ⊆ W.index, s.card ≤ m ∧ ∀ s' ⊇ s, ∀ ϱ : 𝕜 → 𝕜, Measurable ϱ → (∀ x, ‖ϱ x‖ ≤ A) →
      (∀ x, ‖x‖ ≤ A → dist (ϱ x) x ≤ η) → ∀ δ, IsShift δ → (∀ i u, Smooth (δ i · u)) → ∀ᶠ n in atTop, ∀ᶠ j in atTop, M.coh W T c (b ^ ·) N δ ≤
        ‖T.mixed W (M.marks c (b ^ ·) N n (δ + spread χ b (fun i x => if i ∈ s' then u x else 0) (fun ζ => ϱ (ψ j (ζ * (Z.real (ξ j) * g)))) e))
          (Z.pos (Z.real (ξ j) * g)) (Z.real (ξ j) * g)‖ ^ 2 + 6 * ε := by
  obtain ⟨U, o, le⟩ := exists_norm_le f
  obtain ⟨K, -, w⟩ := base.exists_gap N c M (U * A + U * A)
  obtain ⟨η, q, m, w⟩ := w ε p
  obtain ⟨a, q, l⟩ := exists_pos_mul_lt q U
  refine ⟨a, q, m, fun I W e r => (w κ I W e r).imp fun s ⟨sub, card, w⟩ => ⟨sub, card, fun s' sup ϱ meas small near δ H smooth => ?_⟩⟩
  obtain ⟨S, d⟩ := id f
  filter_upwards [M.le_of_reaches (N := N) (K := S) (ψ := fun j z x => χ (u x / b ^ e * ψ j z)) T c W (b ^ ·) H r.price_one_le_multiplierConstant (fun i => r.κ_eq i ▸ k.smooth) smooth
    h.recedes g (fun j => Z.pos (Z.real (ξ j) * g)) (fun j _ => base.continuous.measurable.comp ((h.measurable j).const_mul _))
    (fun _ _ _ _ e => by simp only [d e]) (fun _ => reach _) p, (r.separate k base.two_le).eventually_le N c T M p] with n push cont
  have t := (T.tendsto_total k.confined (.of_forall fun _ => k.smooth.continuous.continuousAt)).comp (tendsto_comap_iff.2 (h.tendsto_pos g))
  filter_upwards [push, (((rare.mul_const (W.index.card • 2)).add (t.mul_const ε)).mul t).eventually_le_const (u := 2 * ε) (by simp [k.integral, p])] with j push t
  simp only [comp_apply] at t
  generalize Z.real (ξ j) * g = z at *
  have P : Measurable fun ζ => ψ j (ζ * z) := (h.measurable j).comp (measurable_mul_const z)
  have H₁ := H.add (base.isShift f P (fun _ => id) e)
  have H₂ := H.add (base.isShift f (meas.fun_comp P) (fun i x => if i ∈ s' then x else 0) e)
  have B : BddReal ({ζ | A < ‖ψ j (ζ * z)‖}.indicator 1) := (BddReal.const 1).indicator (h.measurableSet ..)
  have v := (cont _ _ _ H₁ H₂ ((B.mul (.const (W.index.card • 2))).add (.const ε)) fun ζ _ => by
    by_cases i : ζ ∈ {ζ | A < ‖ψ j (ζ * z)‖}
    · rw [Set.indicator_of_mem i, Pi.one_apply, one_mul]
      exact le_add_of_le_of_nonneg (Finset.sum_le_card_nsmul _ _ _ fun _ _ => d2_mark_le_two ..) p.le
    rw [Set.indicator_of_notMem i, zero_mul, zero_add]
    refine (w n _ _ ζ (fun i x => u x * ψ j (ζ * z) - (if i ∈ s' then u x else 0) * ϱ (ψ j (ζ * z))) H₁ H₂ (fun _ _ => by simp [spread, mul_sub])
      fun _ x => norm_cut_le (le x) (not_lt.1 i) (small _) _).2 fun _ m x => ?_
    simp only [sup m, ite_true, ← mul_sub]
    exact (norm_mul_le_of_le (le x) (by rw [← dist_eq_norm']; exact near _ (not_lt.1 i))).trans l.le).1 (Z.pos z) z
  rw [total_affine T k.confined B] at v
  rw [show (fun i ζ x => b ^ i • χ (u x / b ^ e * ψ j (ζ * z))) = spread χ b (fun _ x => id (u x)) (fun ζ => ψ j (ζ * z)) e by
    ext; rw [← map_nsmul, spread]; congr 1; simp; ring] at push
  linarith

variable {g} in
theorem StaysBounded.keeps [ProperSpace 𝕜] [Principle T] (P : Possible T (fun j => Z.real (ξ j) * g) ψ φ) :
    Keeps b N c M T ‖(b : 𝕜)‖ (spread χ b (fun _ => u) φ) := by
  have Φ e : IsShift (spread χ b (fun _ => u) φ e) := base.isShift f P.measurable (fun _ => id) e
  refine .of_smooth base.two_le Φ fun κ k ε p => ?_
  obtain ⟨U, o, le⟩ := exists_norm_le f
  obtain ⟨B, sup⟩ := k.confined.support
  obtain ⟨B', top⟩ := k.confined.bounded
  obtain ⟨A', bdd⟩ := P.bounded B
  obtain ⟨A, rare, a₁, a₂⟩ := ((h.eventually_rare g k).and ((eventually_ge_atTop 0).and (eventually_ge_atTop A'))).exists
  obtain ⟨K, K₀, back⟩ := base.exists_gap N c M (U * A + U * A)
  obtain ⟨η, q, m, back⟩ := back ε p
  obtain ⟨a, a₀, a₃⟩ := exists_pos_mul_lt q U
  obtain ⟨ε₁, p₁, l₁⟩ := exists_pos_mul_lt p (2 * (K / min a 1) + 1)
  obtain ⟨η₁, q₁, choice⟩ := P.exists_choice k (h.tendsto_pos g) p₁
  obtain ⟨ε₂, p₂, l₂⟩ := exists_pos_mul_lt q₁ 9
  obtain ⟨η₂, q₂, m', forth⟩ := h.rounded (N := N) g c base reach f k p₂ rare
  obtain ⟨F, τ, meas, small, near⟩ := exists_net (𝕜 := 𝕜) a₁ (lt_min q₁ q₂)
  have : Nonempty F := ⟨τ 0⟩
  obtain ⟨C, ⟨c₁, c₂⟩, c₃, c₄⟩ := (((eventually_ge_atTop B).and (eventually_ge_atTop B')).and
    ((eventually_ge_atTop gauss4).and (eventually_ge_atTop ((m + m' : ℕ) * Fintype.card F : ℝ)))).exists
  have c₀ := gauss4_nonneg.trans c₃
  obtain ⟨ρ, q, gains⟩ := exists_gains T C p₂
  refine ⟨ε₂, p₂, ?_⟩
  filter_upwards [(((tendsto_pow_atTop two_ne_zero).comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop q).eventually_ge_atTop ((C + 1) ^ 8)]
    with I price W e r δ H smooth free
  obtain ⟨s, sub, card, back⟩ := back κ I W e r
  obtain ⟨s', sub', card', forth⟩ := forth I W e r
  obtain ⟨n, ⟨forth, upper⟩, cont, lim⟩ := (((forth (s ∪ s') Finset.subset_union_right (τ · |>.1) meas.subtype_val (fun _ => small _)
    (fun x l => (near x l).trans (min_le_right ..)) δ H smooth).and (M.remoteBandCoherence_le_zero W T N c (b ^ ·) p₂)).and
    (((r.separate k base.two_le).eventually_le N c T M p).and
      ((M.tendsto_coh (N := N) W T c (b ^ ·) (H.add (Φ e))).eventually_le_const (lt_add_of_pos_right _ p)))).exists
  let Δ (σ : Z → F) := δ + spread χ b (fun i x => if i ∈ s ∪ s' then u x else 0) (σ · |>.1) e
  have S {σ} (m : Measurable σ) : IsShift (Δ σ) := H.add (base.isShift f m.subtype_val (fun i x => if i ∈ s ∪ s' then x else 0) e)
  have J j : Measurable fun ζ => τ (ψ j (ζ * (Z.real (ξ j) * g))) := meas.comp ((h.measurable j).comp (measurable_mul_const _))
  obtain ⟨g₀, G, reg, often, lower⟩ := gains ℕ F W (s ∪ s') (fun t => M.marks c (b ^ ·) N n (Δ fun _ => t)) κ _ _ r.κ_eq k.smooth.continuous
    (fun ζ => (le_of_abs_le (top ζ)).trans c₂) (fun ζ n => (sup ζ n).trans c₁) (Finset.union_subset sub sub')
    (le_trans (by gcongr; exact (Finset.card_union_le ..).trans (add_le_add card card')) c₄)
    (calc _ ≤ (I * C + I) ^ 8 := by gcongr; exacts [r.card_le, mod_cast r.one_le]
      _ = (C + 1) ^ 8 * I ^ 8 := by ring
      _ ≤ ρ * I ^ 2 * I ^ 8 := by gcongr; exact price
      _ = _ := by rw [r.price]; ring)
    (fun t => { M.constantMarks c (b ^ ·) (S measurable_const) with moment _ _ := (momentLE_mark ..).mono c₃ })
    (fun t i => continuous_iff_continuousAt.2 fun _ => M.continuousAt_marks c _ (S measurable_const) fun x =>
      ((smooth i x).continuous.add continuous_const).continuousAt)
    (fun i m t t' => funext fun ζ => by simp only [Frame.marks, Δ, Pi.add_apply, spread, m, ite_false, zero_mul]) (h.tendsto_pos g) J
  replace lower σ m : g₀ + ∫ ζ, κ ζ * G (σ ζ) ζ ≤ T.remoteBandCoherence W (M.marks c (b ^ ·) N n (Δ σ)) := lower σ m
  have best σ m := le_sub_iff_add_le'.2 ((lower σ m).trans (upper _ (S m)))
  obtain ⟨σ, m, good⟩ := choice F Subtype.val G _ _ _ reg J (fun j => h.measurableSet A j _) rare (fun j ζ i => (near _ (not_lt.1 i)).trans (min_le_left ..))
    (often.mp (forth.mono fun j x y => by linarith [x.trans (add_le_add y le_rfl)])) best
  have E : BddReal fun ζ => min (dist (σ ζ).1 (φ ζ)) 1 :=
    ⟨(m.subtype_val.dist P.measurable).min measurable_const, 1, fun _ => (abs_of_nonneg (by positivity)).trans_le (min_le_right ..)⟩
  have v := (cont _ _ _ (S m) (H.add (Φ e)) ((E.mul (.const (K / min a 1))).add (.const ε)) fun ζ z => by
    have w := back n _ _ ζ (fun i x => (if i ∈ s ∪ s' then u x else 0) * (σ ζ).1 - u x * φ ζ) (S m) (H.add (Φ e)) (fun _ _ => by simp [Δ, spread, mul_sub])
      fun _ x => (norm_sub_rev ..).trans_le (norm_cut_le (le x) ((bdd ζ (sup ζ z)).trans a₂) (small _) _)
    rcases le_total (dist (σ ζ).1 (φ ζ)) a with l | l
    · refine le_add_of_nonneg_of_le (by positivity) (w.2 fun i m x => ?_)
      simp only [Finset.mem_union_left _ m, ite_true, ← mul_sub]
      exact (norm_mul_le_of_le (le x) (by rwa [← dist_eq_norm])).trans a₃.le
    · exact le_add_of_le_of_nonneg (w.1.trans ((mul_div_cancel₀ K (lt_min a₀ one_pos).ne').ge.trans (by gcongr))) p.le).2
  simp only [mul_add, ← mul_assoc] at v
  rw [integral_add ((k.confined.mul E).integrable_volume.mul_const _) (k.confined.integrable_volume.mul_const _), integral_mul_const,
    integral_mul_const, k.integral] at v
  have x : 0 ≤ ∫ ζ, κ ζ * min (dist (σ ζ).1 (φ ζ)) 1 := integral_nonneg fun ζ => mul_nonneg (k.nonneg ζ) (by positivity)
  have y : (∫ ζ, κ ζ * min (dist (σ ζ).1 (φ ζ)) 1) * (K / min a 1) ≤ ε₁ * (K / min a 1) := by gcongr; linarith [best σ m]
  linarith [lower σ m]

end FiniteCoverTheory.Rigid
