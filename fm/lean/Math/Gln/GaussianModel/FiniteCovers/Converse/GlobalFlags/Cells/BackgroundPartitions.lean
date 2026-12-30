import Gln.GaussianModel.FiniteCovers.Converse.GlobalFlags.Cells.Energy
import Gln.GaussianModel.FiniteCovers.Averages.Values.BackgroundExistence

noncomputable section
namespace FiniteCoverTheory.Converse
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions Filter Topology MeasureTheory Set Real Metric
open GaussianFoundations.SlidingFunctions.Cells hiding Stage
open GaussianFoundations.SlidingFunctions.Cells.Build LieCells
open GaussianFoundations.Rules (IsOpenProfile mass)

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z Y : Flow}

theorem HasRound.shape {C : Motives.Curve D Y} {j M : ℝ} (h : HasRound C.energy j) (l : 0 ≤ j) (big : 3 * j ^ 2 ≤ M) :
    ∃ F : Shape C (exp (-j) ^ 2) 0 M, ∀ z, 0 < F.outer z → z ∈ ball 1 (exp (-j) ^ 3) := by
  obtain ⟨U, x, s, op, sub, small, pos, lt⟩ := h
  have one := exp_le_one_iff.2 (neg_nonpos.2 l)
  have := pow_le_one₀ (n := 2) (exp_nonneg _) one; have := pow_le_pow_of_le_one (exp_nonneg _) one (Nat.le_succ 2)
  have o := isOpenProfile_of_subset op (sub.trans ball_subset_closedBall)
  set α := Y.shift (x⁻¹ * Y.real s) (constIndicatorProfile 1 U)
  have mem {z} (p : 0 < α z) : dist z (Y.real s) < s := by
    simpa only [inv_mul_cancel_right, mul_inv_cancel_left] using (dist_mul_right _ _ (x⁻¹ * Y.real s)).trans_lt (sub (slab_one_pos_iff.1 p))
  have vol : mass α = volume.real U := by rw [Rules.mass_shift, mass_slab_one_eq_volume op.measurableSet]
  rw [← ofReal_measureReal (measure_ne_top_of_subset sub measure_ball_lt_top.ne), ← ENNReal.ofReal_mul (by positivity), ← vol] at lt
  have pV : 0 < mass α := pos_of_mul_pos_right (ENNReal.ofReal_pos.1 lt.pos) (by positivity)
  have en : C.energy α ≤ .ofReal (M * mass α) := by
    grw [C.energy_shift o, le_self_add.trans lt.le, Flow.exp, ← ENNReal.ofReal_mul (exp_nonneg _), Y.pos_mul, Y.pos_inv, Y.pos_real,
      show -Y.pos x + s ≤ 1 by linarith [neg_le_of_abs_le pos], exp_one_lt_three, ← big, mul_assoc]
  refine ⟨⟨α, α, o.shift _, o.shift _, fun _ => slab_one_le_one _ _, fun _ => le_rfl, fun p => indicator_of_mem (slab_one_pos_iff.1 p) fun _ => (1 : ℝ), fun {z} p => ?_, pV,
    by simp, en, en, ?_⟩, fun z p => ?_⟩
  · have := abs_lt.1 ((Y.abs_pos_sub_le ..).trans_lt (mem p)); rw [Y.pos_real] at this; constructor <;> linarith
  · refine (measure_mono (t := ball 1 (2 * s)) ?_).trans ?_
    · rintro _ ⟨x, u, y, v, rfl⟩
      rw [mem_ball, ← mul_inv_cancel x, dist_mul_left]; linarith [mem u, mem v, dist_triangle_right y x⁻¹ (Y.real s)]
    · grw [FiniteCoverTheory.Cells.volume_ball_eq 1 x, le_add_self.trans lt.le]; gcongr; linarith [sq_nonneg j]
  · rw [mem_ball]; linarith [mem p, dist_triangle z (Y.real s) 1, (FiniteCoverTheory.Cells.dist_real_one (Z := Y) s).trans (abs_of_nonneg ((abs_nonneg _).trans pos))]

theorem IsCells.tiling {C : Motives.Curve D Y} {a b j ν : ℝ} {I₀ : Type} [Fintype I₀] {U : I₀ → Set Y} (c : IsCells C.energy a b j U) {J : Set ℝ}
    (sub : J ⊆ Icc a b) (big : exp (-j) ≤ ν) :
    Nonempty (Tiling C J (closedBall 1 (exp (-j))) (ball 1 (exp (-j) ^ 3)) (exp (-j)) ν (j ^ 4 * exp b)) := by
  classical
  let I := {i // ∃ x ∈ U i, Y.pos x ∈ J}
  choose x mem inJ using fun i : I => i.2
  have near {i : I} {z} (m : z ∈ U i) := c.small i z m _ (mem i)
  have total : ∑ i : I, C.energy (constIndicatorProfile 1 (U i)) ≤ _ :=
    (le_self_add.trans (Fintype.sum_subtype_add_sum_subtype _ fun i => C.energy (constIndicatorProfile 1 (U i))).le).trans c.energy_le
  have finite (i : I) := ENNReal.sum_ne_top.1 (ne_top_of_le_ne_top (by simp) total) i (by simp)
  refine ⟨{ I, ψ i := constIndicatorProfile 1 (U i), core i := {z | ball z (exp (-j) ^ 3) ⊆ U i}, le_one _ := slab_one_le_one _
            profiles := ⟨fun i => isOpenProfile_of_subset (c.isOpen i) fun _ => near, finite,
              fun p q => Subtype.ext (c.disjoint.eq (not_disjoint_iff.2 ⟨_, slab_one_pos_iff.1 p, slab_one_pos_iff.1 q⟩))⟩
            pos_near p := ⟨_, inJ _, (Y.abs_pos_sub_le ..).trans (near (slab_one_pos_iff.1 p))⟩, near {i z z'} p q := ?_, measurable i := ?_, loss := ?_
            energy_le := ENNReal.toReal_sum (fun i _ => finite i) ▸ ENNReal.toReal_le_of_le_ofReal (by positivity) total
            eq_one m := indicator_of_mem (m (mem_ball_self (by positivity))) _
            plateau {i z s} m k := indicator_of_mem (m (by simpa using (dist_mul_right s 1 z).trans_lt k)) _ }⟩
  · rw [mem_closedBall, ← mul_inv_cancel z', dist_mul_right]; exact c.small i z (slab_one_pos_iff.1 p) z' (slab_one_pos_iff.1 q)
  · convert (isOpen_thickening (δ := exp (-j) ^ 3) (E := (U i)ᶜ)).measurableSet.compl
    ext z; simp only [mem_ofPred_eq, mem_compl_iff, mem_thickening_iff, subset_def, mem_ball']; grind
  · refine ((c.le (exp (-j) ^ 3) (by positivity)).trans' (measure_mono ?_)).trans (ENNReal.ofReal_le_ofReal (le_of_eq_of_le ?_ big))
    · exact fun z ⟨u, v⟩ => ⟨sub u, fun i s => v (mem_iUnion.2 ⟨⟨i, z, s (mem_ball_self (by positivity)), u⟩, s⟩)⟩
    · rw [← exp_nat_mul, ← exp_add]; ring_nf

variable (T : Frobenius D Z) (Q : Class L)

structure Tiled (q : Onto Z Y) (j : ℝ) (C : FullCurve D Y) : Prop where
  sharp : C.Sharp
  frob (ω) : C.frob ω = q (T.θ ω)
  isPart (p U) : MeasurableSet U → IsPart D p {v | C.frob (p, v) ∈ U}
  translates (g) : TranslatesOver Q (C.moved g).toCurve
  good {p : Nat.Primes} : j < p → p ∈ C.good
  round : HasRound C.energy j
  cells {a b} : b - a ∈ Icc 1 (j / 2) → ∃ (I : Type) (_ : Fintype I) (U : I → Set Y), IsCells C.energy a b j U

structure Carries (q : Onto Z Y) (j : ℕ) (C : FullCurve D Y) (m : Z → L.SubspaceFlag) : Prop extends IsMarking j (log j) m where
  tiled : Tiled T Q q (2 * j) C
  mem (ζ) : (m ζ).In (Q ·)
  steady : IsAlmostTranslationInvariantOn q (exp (-(2 * j))) (exp (-√j)) m

namespace Tiled
variable [Averaging L]

theorem exists_probing_background : ∀ᶠ X : ℕ in atTop, ∀ {Y : Flow} {q : Onto Z Y} {C N ρ b w ε j δ η m} {S : Set Site}, Tiled T Q q j C → Sizes N ρ b w ε j X → 2 * ρ ∈ Icc 1 (j / 2) →
    IsMarking N ρ m → (∀ ζ, (m ζ).In (Q ·)) → IsAlmostTranslationInvariantOn q (exp (-j)) δ m → 4 * (δ + (2 * ρ + 1) / N) ≤ η → S.Countable →
    ∃ κ, ∀ t, ∃ A, Probing T m t η S κ q A ∧ (A.b = b ∧ A.w = w ∧ A.ε = ε ∧ A.R = X ^ 100) ∧ ∃ g, A.C = C.moved g := by
  obtain ⟨M, -, windows⟩ := Marks.exists_weighs
  filter_upwards [((tendsto_pow_atTop (n := 10) (by simp)).eventually ((eventually_weighs D).and (eventually_ge_atTop M))).natCast_atTop]
    with X weighs Y q C N ρ b w ε j δ η m S curve s long h inQ ⟨e, ie, le, ev⟩ hη cS
  have := curve.sharp
  obtain ⟨N4, ρ0, hb, hw, ⟨ε0, ε1⟩, hX, hρ, j1, jX, hj⟩ := s
  have N1 : 1 ≤ N := by linarith
  have β1 := one_le_pow₀ (n := 3) N1
  have ρw : 8 * ρ + 4 ≤ w := by nlinarith
  have w0 : (0 : ℝ) < w := by linarith
  have d0 : 0 < (ε / w) ^ 20 := by positivity
  have wd : w * (ε / w) ^ 20 ≤ ε := (le_div_iff₀' w0).1 (pow_le_of_le_one (by positivity) ((div_le_one w0).2 (by linarith)) (by norm_num))
  obtain ⟨d, hd⟩ : ∃ d, d = (ε / w) ^ 20 := ⟨_, rfl⟩
  replace hX : (d ^ 4)⁻¹ ≤ X := le_of_eq_of_le (by rw [hd]; field_simp) hX
  rw [← hd] at d0 wd
  have d1 : 4 * d ≤ ε := by nlinarith
  have d4 : d ^ 4 ≤ d := pow_le_of_le_one d0.le (by linarith) four_ne_zero
  have wX : 10000 * (w : ℝ) ≤ X := by grw [← hX, d4]; field_simp; linarith
  have X1 : (1 : ℝ) ≤ X := by linarith
  have pw (a b : ℕ) (l : a < b) : 6 * (X : ℝ) ^ a ≤ X ^ b := by grw [← pow_le_pow_right₀ X1 l.nat_succ_le, pow_succ']; gcongr; linarith
  have X10 : (X : ℝ) < X ^ 10 := by linarith [pw 1 10 (by norm_num)]
  have inv : ((X : ℝ) ^ 10)⁻¹ ≤ d ^ 4 := inv_le_of_inv_le₀ (by positivity) (hX.trans X10.le)
  have hℓ : exp (-j) ≤ ((X : ℝ) ^ 10)⁻¹ := by rw [exp_neg]; exact inv_anti₀ (by positivity) ((pow_le_pow_right₀ X1 (by norm_num)).trans hj)
  obtain ⟨_, _, _, c⟩ := curve.cells (a := -ρ) (b := ρ) (by rwa [sub_neg_eq_add, ← two_mul])
  obtain ⟨G⟩ := c.tiling (region_subset (x := 1) (y := 0) (r := -2 * ((X : ℝ) ^ 10)⁻¹) (by simp)) (ν := d ^ 3 / 8) (by grw [hℓ, inv]; field_simp; linarith)
  have e0 : 0 ≤ e := fun ζ => (d2_nonneg ..).trans (ev ζ 1 (by simp [exp_nonneg]))
  have pick (i) : ∃ ζ', ∀ ζ, 0 < G.ψ i (q ζ)⁻¹ → d2 (m ζ') (m ζ) ≤ e ζ := ⟨Classical.epsilon fun ζ => 0 < G.ψ i (q ζ)⁻¹, fun ζ p => by
    simpa using ev ζ (ζ⁻¹ * _) (by simpa using G.near p (Classical.epsilon_spec (p := fun ζ => 0 < G.ψ i (q ζ)⁻¹) ⟨ζ, p⟩))⟩
  choose ζ near using pick
  choose φ hφ _ bound mean close using fun i => Marks.exists_truncation (by simp) N4 (h.mean_eq (ζ i)) (h.moment (ζ i))
  choose S' cS' on using fun i => exists_sites ((m (ζ i)).comp (φ i) (hφ i))
  have cnt := cS.union (countable_iUnion cS')
  replace on (i τ) := On.mono (on i τ) ((subset_iUnion S' i).trans (subset_union_right (s := S)))
  obtain ⟨g, dis⟩ := C.exists_copy cnt
  obtain ⟨F, reach⟩ := HasRound.shape (C := (C.moved g).toCurve) curve.round (M := X ^ 10) (by positivity)
    (by grw [jX, ← pw 2 10 (by norm_num)]; gcongr; norm_num)
  let P : BackgroundData (C.moved g).toCurve w := {
    ρ, x := 1, y := 0, δ := d, M := X ^ 10, β := N ^ 3, ℓ := exp (-j), ν := _, E := _, U := _, V := _
    tiling := ⟨G.I, G.ψ, G.core, ⟨G.profiles.1, G.profiles.2, G.profiles.3⟩, G.le_one, G.pos_near, G.near, G.energy_le, G.measurable, G.eq_one, G.plateau, G.loss⟩
    shape := F, reach, mark i := (m (ζ i)).comp (φ i) (hφ i)
    isMark i := ⟨lawSupportedIn_comp _ _ measurableSet_Icc (bound i), mean i, fun τ => On.mono (on i τ) dis.subset_compl_right⟩
    neutral i := (h.neutral _).comp (isLat_class _) _
    m := (exists_simple G.measurable fun i => (m (ζ i)).comp (φ i) (hφ i)).choose, m_eq := (exists_simple G.measurable _).choose_spec
    δ_pos := d0, small := by linarith, M_pos := by positivity, inv_le := inv, ℓ_pos := exp_pos _, ℓ_le := hℓ, ρ_nonneg := ρ0, exp_le := by linarith
    one_le := β1, wide := by linarith, weighs := weighs.1
    cost := by
      grw [hρ, jX, show 2 * ρ ≤ X by linarith, show (w : ℝ) ≤ X by linarith]
      linarith [pw 3 10 (by norm_num), pw 6 10 (by norm_num)]
    good p l := curve.good (by linarith) }
  refine (P.exists_stage' curve.frob curve.isPart (curve.translates g) (fun i => (inQ _).comp (isLat_class _) (hφ i)) (R := X ^ 100) cnt dis on
    (by push_cast; exact (pow_mul (X : ℝ) 10 10).ge) (show exp (-j) ≤ _ by rw [exp_neg, Nat.cast_pow, ← pow_mul]; exact inv_anti₀ (by positivity) hj)
    ⟨ε0, ε1⟩ ε0.le hd.le hb hw (show (w : ℝ) ≤ X ^ 10 by linarith) (windows.mono weighs.2)).imp fun κ k t => ?_
  obtain ⟨A, probed, eC, rfl, eS, ⟨e1, e2, e3, e4, -⟩, -, -, eY⟩ := k t
  refine ⟨A, ⟨⟨probed.some.hasLevels, eC ▸ curve.frob, rfl, eS ▸ subset_union_left, fun ξ => ?_⟩, probed⟩, ⟨e1, e2, e3, e4.trans (Nat.cast_pow ..)⟩, g, eC⟩
  simp only [eY]
  exact (P.near' q h N1 (show _ * d ≤ _ by
      grw [pow_le_pow_right₀ N1 (show 2 ≤ 3 by norm_num), show N ^ 3 ≤ w by nlinarith only [hb, hw, β1, ρ0]]; linarith)
    (fun _ k => (one_pos.not_ge (k.1.trans k.2 : (1 : ℝ) ≤ 0)).elim) e0 ie
    (fun i z p => (d2_triangle ..).trans (add_le_add (close i) (near i z p))) _ ξ).trans (by change 4 * (_ + (2 * ρ + 1) / N) ≤ _; linarith)

theorem fine (a : ℕ) : ∃ k : ℕ, ∀ c > k, ∀ e > (0 : ℕ), ∃ K : ℕ, ∀ᶠ j : ℕ in atTop, ∀ {Y : Flow} {q : Onto Z Y} {C m}, Carries T Q q j C m →
    ∀ S : Set Site, S.Countable → ∃ κ, ∀ t, ∃ A, Probing T m t ((j : ℝ) ^ a)⁻¹ S κ q A ∧ A.b = j ^ k ∧ A.w = j ^ c ∧ A.ε = ((j : ℝ) ^ e)⁻¹ ∧ A.R = j ^ K ∧
      ∀ p ∈ C.good, p ∈ A.C.good := by
  refine ⟨(a + 2) * 3 + 2, fun c big e pos => ⟨(c + e) * 80 * 100, ?_⟩⟩
  filter_upwards [(tendsto_pow_atTop (n := (c + e) * 80) (by positivity)).eventually (exists_probing_background T Q), eventually_cast_ge 10000,
    (Build.eventually_pow_le ((c + e) * 80 * 300)).natCast_atTop, (tendsto_sqrt_atTop.eventually (Build.eventually_pow_le (2 * (a + 2)))).natCast_atTop,
    (tendsto_log_atTop.eventually_ge_atTop 1).natCast_atTop] with j cov l x y long Y q C m f S cS
  have one : (1 : ℝ) ≤ j := by linarith
  have lg := log_le_self j.cast_nonneg
  have le := pow_le_pow_right₀ (m := 2) (n := (c + e) * 80) one (by omega)
  rw [pow_mul, sq_sqrt j.cast_nonneg] at y
  refine (cov (N := j ^ (a + 2)) (ρ := log j) (b := j ^ ((a + 2) * 3 + 2)) (w := j ^ c) (ε := ((j : ℝ) ^ e)⁻¹)
    (η := ((j : ℝ) ^ a)⁻¹) f.tiled ⟨?_, by positivity, ?_, ?_, ⟨by positivity, ?_⟩, by simp [pow_mul, pow_add],
      by rw [exp_log (by positivity), Nat.cast_pow]; nlinarith only [l, le], by linarith, by rw [Nat.cast_pow]; nlinarith only [l, le],
      by grw [Nat.cast_pow, ← pow_mul, x]; gcongr; linarith⟩ ⟨by linarith, two_mul_le_exp.trans (by simp [exp_log (one_pos.trans_le one)])⟩
    (marking_mono f.toIsMarking (le_self_pow₀ one (by positivity)) le_rfl) f.mem f.steady ?_ cS).imp fun κ k t => ?_
  · linarith [le_self_pow₀ (n := a + 2) one (by positivity)]
  · rw [pow_add _ (_ * 3), pow_mul]; gcongr; nlinarith only [l, lg]
  · grw [Nat.cast_pow, ← pow_le_pow_right₀ one big.nat_succ_le, pow_succ' _ (_ + 2)]; gcongr; linarith
  · grw [← le_self_pow₀ one pos.ne', ← l]; norm_num
  · grw [exp_neg, ← y, lg, pow_add]; field_simp; nlinarith only [l]
  obtain ⟨A, p, ⟨e1, e2, e3, e4⟩, g, eC⟩ := k t
  exact ⟨A, p, e1, e2, e3, by simp [e4, pow_mul], fun _ l => eC ▸ l⟩

theorem models (a : ℕ) : ∃ k : ℕ, ∀ c > k, ∀ e > (0 : ℕ), ∃ K : ℕ, ∀ᶠ j : ℕ in atTop, ∀ {Y : Flow} {q : Onto Z Y} {C m}, Carries T Q q j C m → ∀ t,
    ∃ A, Modelled T m t ((j : ℝ) ^ a)⁻¹ ∅ q A ∧ A.b = j ^ k ∧ A.w = j ^ c ∧ A.ε = ((j : ℝ) ^ e)⁻¹ ∧ A.R = j ^ K ∧ ∀ p ∈ C.good, p ∈ A.C.good :=
  (fine T Q a).imp fun _ k c l e p => (k c l e p).imp fun _ k => k.mono fun _ k _ _ _ _ f t =>
    let ⟨_, k⟩ := k f ∅ countable_empty; let ⟨A, k, r⟩ := k t; ⟨A, k.1, r⟩

end Tiled
end FiniteCoverTheory.Converse
