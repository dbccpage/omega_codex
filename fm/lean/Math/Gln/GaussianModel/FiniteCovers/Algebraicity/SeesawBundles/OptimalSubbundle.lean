import Gln.GaussianModel.FiniteCovers.Algebraicity.SeesawBundles.LevelIntegrals
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Av.BestSubbundle
open GaussianFoundations (Lin World Sheaves Places PrimeDivisors)
open GaussianFoundations.Flag (extendedHeight)
open Host FiniteCoverTheory.Flags MeasureTheory Filter Topology NeutralBundleDegrees
open scoped ENNReal
variable {W : Lin} [World W] [Sheaves W] [Places W] {𝒟 : PrimeDivisors W Nat.Primes} {G : Type} {K : Cells 𝒟 G} [Terms W K] [Nonempty G] [Finite G]
  {M : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)} {a b a' b' c X : W.Sub Unit} {x : ℝ}

def subbundleObjective (M : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)) (x : ℝ) (X : W.Sub Unit) : ℝ := dg M X - x * GaussianFoundations.rk X

def best (M : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)) (x : ℝ) (a b : W.Sub Unit) : ℝ := ⨆ X : {X // a ≤ X ∧ X ≤ b ∧ extendedHeight X ≠ ∞}, subbundleObjective M x X.1

def h1 (M : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)) (x : ℝ) (a b : W.Sub Unit) : ℝ := best M x a b - subbundleObjective M x b

structure Nest (a b : W.Sub Unit) : Prop where
  le : a ≤ b
  lo : extendedHeight a ≠ ∞
  hi : extendedHeight b ≠ ∞

theorem Nest.self (h : extendedHeight c ≠ ∞) : Nest c c := ⟨le_rfl, h, h⟩

theorem Nest.inf (h : Nest a b) (k : Nest a' b') : Nest (a ⊓ a') (b ⊓ b') := ⟨inf_le_inf h.le k.le, ht_inf_ne h.lo k.lo, ht_inf_ne h.hi k.hi⟩

theorem Nest.sup (h : Nest a b) (k : Nest a' b') : Nest (a ⊔ a') (b ⊔ b') := ⟨sup_le_sup h.le k.le, ht_sup_ne h.lo k.lo, ht_sup_ne h.hi k.hi⟩

theorem Nest.best_le (n : Nest a b) {r : ℝ} (h : ∀ X, a ≤ X → X ≤ b → extendedHeight X ≠ ∞ → subbundleObjective M x X ≤ r) : best M x a b ≤ r :=
  have : Nonempty {X // a ≤ X ∧ X ≤ b ∧ extendedHeight X ≠ ∞} := ⟨a, le_rfl, n.le, n.lo⟩
  ciSup_le fun X => h _ X.2.1 X.2.2.1 X.2.2.2

variable (h : IsMarking K.Split M)
include h

theorem subbundleFunctional_supermodular (x : ℝ) (p : extendedHeight a ≠ ∞) (q : extendedHeight b ≠ ∞) :
    subbundleObjective M x a + subbundleObjective M x b ≤ subbundleObjective M x (a ⊓ b) + subbundleObjective M x (a ⊔ b) := by
  unfold subbundleObjective
  linear_combination degree_supermodular h p q + x * len_modular a b

theorem subbundleFunctional_le_sup_average (x : ℝ) (n : extendedHeight X ≠ ∞) : subbundleObjective M x X ≤ subbundleObjective M x (X ⊔ (av M) x) := by
  have f := (deg_step x h).1
  have := subbundleFunctional_supermodular h x n f
  unfold subbundleObjective at *
  linarith [dg_le_pair_av h (ht_inf_ne n f), dg_av_apply h x, le_pair_sub (inf_le_right (a := X)) (le_refl ((av M) x))]

theorem le_best (x : ℝ) (p : a ≤ X) (q : X ≤ b) (n : extendedHeight X ≠ ∞) : subbundleObjective M x X ≤ best M x a b := by
  refine le_ciSup (f := fun X : {X // a ≤ X ∧ X ≤ b ∧ extendedHeight X ≠ ∞} => subbundleObjective M x X.1)
    ⟨subbundleObjective M x ((av M) x), Set.forall_mem_range.2 fun X => (subbundleFunctional_le_sup_average h x X.2.2.2).trans ?_⟩ ⟨X, p, q, n⟩
  unfold subbundleObjective
  linarith [dg_le_pair_av h (ht_sup_ne X.2.2.2 (deg_step x h).1), dg_av_apply h x,
    pair_sub_le (le_refl ((av M) x)) (le_sup_right (a := X.1))]

theorem best_self (x : ℝ) (n : extendedHeight c ≠ ∞) : best M x c c = subbundleObjective M x c :=
  ((Nest.self n).best_le fun _ p q _ => (p.antisymm q) ▸ le_rfl).antisymm (le_best h x le_rfl le_rfl n)

theorem best_mono (x : ℝ) (n : Nest a b) (p : a' ≤ a) (q : b ≤ b') : best M x a b ≤ best M x a' b' :=
  n.best_le fun _ s t f => le_best h x (p.trans s) (t.trans q) f

theorem continuous_best (n : Nest a b) : Continuous fun x => best M x a b :=
  (LipschitzWith.of_le_add fun x y => n.best_le fun X p q f => by
    have := le_best h y p q f
    unfold subbundleObjective at *
    rw [Real.dist_eq]
    nlinarith [GaussianFoundations.rk_nonneg X, len_le_one X, neg_abs_le (x - y), abs_nonneg (x - y)]).continuous

theorem best_supermod (x : ℝ) (n : Nest a b) (n' : Nest a' b') :
    best M x a b + best M x a' b' ≤ best M x (a ⊓ a') (b ⊓ b') + best M x (a ⊔ a') (b ⊔ b') :=
  le_sub_iff_add_le.1 <| n.best_le fun _ p q f => le_sub_comm.1 <| n'.best_le fun _ p' q' f' => le_sub_iff_add_le'.2 <|
    (subbundleFunctional_supermodular h x f f').trans (add_le_add (le_best h x (inf_le_inf p p') (inf_le_inf q q') (ht_inf_ne f f'))
      (le_best h x (sup_le_sup p p') (sup_le_sup q q') (ht_sup_ne f f')))

theorem best_cut (x : ℝ) (n : Nest a b) (f : extendedHeight c ≠ ∞) :
    best M x a b + subbundleObjective M x c ≤ best M x (a ⊓ c) (b ⊓ c) + best M x (a ⊔ c) (b ⊔ c) :=
  best_self h x f ▸ best_supermod h x n (.self f)

theorem h1_nonneg (x : ℝ) (n : Nest a b) : 0 ≤ h1 M x a b := sub_nonneg.2 (le_best h x n.le le_rfl n.hi)

theorem h1_le (x : ℝ) (n : Nest a b) (f : extendedHeight c ≠ ∞) (e : a ⊔ c = b) (le : a' ≤ a ⊓ c) : h1 M x a b ≤ h1 M x a' c := by
  have p := best_cut h x n f
  rw [e, sup_eq_left.2 (le_sup_right.trans e.le), best_self h x n.hi] at p
  unfold h1
  linarith [best_mono h x (n.inf (.self f)) le inf_le_right]

theorem le_integral_h1 {r : GaussianFoundations.Flag.Map (W.Sub Unit) (W.Sub Unit)} {k : W.Sub Unit} {m s : ℝ} {Λ y₀ : GaussianFoundations.Flag (W.Sub Unit)} {y₁ : GaussianFoundations.Flag (W.Sub Unit)} {y : ℝ → W.Sub Unit} {f : ℝ → ℝ}
    (emb : GaussianFoundations.Flag.Map.IsEmb r) (m0 : 0 ≤ m) (hk : ∀ Z, GaussianFoundations.rk (k ⊔ r Z) = 1 - m * (1 - GaussianFoundations.rk Z))
    (hΛ : ∀ v, r (Λ v) ≤ k ⊔ (av M) v) (st : Stair y) (nest : ∀ u, Nest k (y u)) (top : ∀ᶠ u in atBot, y u = ⊤)
    (bot : ∀ᶠ u in atTop, y u = k) (hy : ∀ u, y₁ u ≤ y u) (s0 : 0 ≤ s) (i : Integrable f)
    (hf : ∀ u, h1 M u (y (u + s)) (y (u - s)) ≤ f u) :
    m * (∫ t in -s..s, GaussianFoundations.Flag.mean (GaussianFoundations.Flag.shift y₀ t ⊔ Λ)) - 2 * s * (GaussianFoundations.Flag.excess (GaussianFoundations.Flag.map y₀ r) y₁ 0 + (dg M ⊤ - dg M k)) ≤ ∫ u, f u := by
  let b (X : W.Sub Unit) (v : ℝ) := subbundleObjective M v (X ⊔ (av M) v) - subbundleObjective M v ⊤
  have fin (v) := (deg_step v h).1
  have hb (u) {v v' : ℝ} (le : v ≤ v') : b (y u) v' - b (y u) v ≤ (v' - v) * (1 - GaussianFoundations.rk (y u ⊔ (av M) v')) := by
    have := subbundleFunctional_le_sup_average h v (ht_sup_ne (nest u).hi (fin v'))
    rw [sup_assoc, sup_eq_right.2 (GaussianFoundations.Flag.antitone _ le)] at this
    simp only [b, subbundleObjective, len_top, total_eq] at this ⊢
    linarith
  have int (t) := intervalIntegrable <| (st.sub t).locallyIntegrable (f := b) fun u => by
    have : Antitone fun v => b (y (u - t)) v - v := fun v v' le => by
      nlinarith [hb (u - t) le, GaussianFoundations.rk_nonneg (y (u - t) ⊔ (av M) v')]
    simpa [Pi.add_def] using this.locallyIntegrable.add (continuous_id.locallyIntegrable (μ := volume))
  have mono : Monotone fun t => GaussianFoundations.Flag.shift y₀ t ⊔ Λ := fun _ _ le => sup_le_sup_right (shift_le_shift le_rfl le) _
  have ℓ {a b} : IntervalIntegrable (fun t => GaussianFoundations.Flag.mean (GaussianFoundations.Flag.shift y₀ t ⊔ Λ)) volume a b := (FiniteCoverTheory.Flags.strictMono_len.monotone.comp mono).intervalIntegrable
  obtain ⟨l, top⟩ := eventually_atBot.1 top
  obtain ⟨l', bot⟩ := eventually_atTop.1 bot
  refine le_of_le_of_eq (ge_of_tendsto (((tendsto_call_tail 0 (GaussianFoundations.Flag.shift y₀ s ⊔ Λ)).const_mul (2 * s * m)).const_add (∫ u, f u)) ?_)
    (by simp)
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (s - l), eventually_ge_atTop (l' + 3 * s)] with R R0 Rl Rl'
  have up : (∫ u in -R..R, b (y (u - -s)) u) - ∫ u in -R..R, b (y (u - s)) u ≤ ∫ u, f u := by
    have n (u) : Nest (y (u + s)) (y (u - s)) := ⟨st.anti (by linarith), (nest _).hi, (nest _).hi⟩
    rw [← intervalIntegral.integral_sub (int ..) (int ..)]
    refine (intervalIntegral.integral_mono (neg_le_self R0) ((int ..).sub (int ..)) i.intervalIntegrable fun u =>
      le_trans ?_ (hf u)).trans (interval_le i (fun u => (h1_nonneg h u (n u)).trans (hf u)) R0)
    have n' := (n u).sup (.self (fin u))
    refine le_trans ?_ (h1_le h u n' (n u).hi (by rw [sup_right_comm, sup_eq_right.2 (n u).le]) (le_inf le_sup_left (n u).le))
    simpa [b, h1] using le_best h u le_rfl n'.le n'.lo
  set e := GaussianFoundations.Flag.excess (GaussianFoundations.Flag.map y₀ r) y₁ 0 + (dg M ⊤ - dg M k) + m * GaussianFoundations.Flag.excess (GaussianFoundations.Flag.shift y₀ s ⊔ Λ) 0 R with he
  have := le_of_sq (f := fun t => (∫ u in -R..R, b (y (u - t)) u) + m * (∫ t in -s..t, GaussianFoundations.Flag.mean (GaussianFoundations.Flag.shift y₀ t ⊔ Λ)) - t * e) (c := m)
    (neg_le_self s0) fun t t' p le q => by
      have ω := sub_nonneg.2 le
      let g (u : ℝ) := m * GaussianFoundations.exc (DFunLike.coe (F := GaussianFoundations.Flag _) (GaussianFoundations.Flag.const R) u) ((GaussianFoundations.Flag.shift y₀ t' ⊔ Λ) u) + GaussianFoundations.exc ((GaussianFoundations.Flag.shift (GaussianFoundations.Flag.map y₀ r) t') u) ((GaussianFoundations.Flag.shift y₁ t') u)
      have ig : Integrable g := ((integrable_gap ..).const_mul m).add (integrable_gap ..)
      have i' : IntervalIntegrable (fun u => b (y (u - (t' - t) - t)) (u - (t' - t))) volume (-R) R := by
        simpa using (int t (-R - (t' - t)) (R - (t' - t))).comp_sub_right (t' - t)
      have a₁ := intervalIntegral.integral_mono_on (neg_le_self R0) (int t' ..) (i'.add (ig.intervalIntegrable.const_mul (t' - t)))
        fun u mem => by
          suffices 1 - GaussianFoundations.rk (y (u - t') ⊔ (av M) u) ≤ g u by
            rw [show u - (t' - t) - t = u - t' by ring]
            nlinarith [hb (u - t') (sub_le_self u ω)]
          have c := (FiniteCoverTheory.Flags.rank_sub_rank_le_excess _ _).trans ((GaussianFoundations.excess_sup_le₂ k (r (y₀ (u - t')) ⊔ r (Λ u)) (y (u - t') ⊔ (av M) u)).trans
            (add_le_add_right (GaussianFoundations.excess_sup_le₂ ..) _))
          rw [FiniteCoverTheory.Flags.exc_eq_zero_of_le (le_sup_of_le_left (nest _).le), FiniteCoverTheory.Flags.exc_eq_zero_of_le ((hΛ u).trans (sup_le_sup_right (nest _).le _)), ← emb.sup, hk] at c
          simp only [g, GaussianFoundations.Flag.const_apply, mem.2, ite_true, GaussianFoundations.excess_of_ge₂ le_top, len_top, total_eq, GaussianFoundations.Flag.sup_apply, GaussianFoundations.Flag.shift_apply, GaussianFoundations.Flag.map_apply]
          linarith [FiniteCoverTheory.Flags.excess_anti_right (x := r (y₀ (u - t'))) (le_sup_of_le_left (b := (av M) u) (hy (u - t')))]
      rw [intervalIntegral.integral_add i' (ig.intervalIntegrable.const_mul _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_right (fun u => b (y (u - t)) u)] at a₁
      have a₂ := interval_le ig (fun u => add_nonneg (mul_nonneg m0 (GaussianFoundations.exc_nonneg ..)) (GaussianFoundations.exc_nonneg ..)) R0
      rw [integral_add ((integrable_gap ..).const_mul m) (integrable_gap ..), integral_const_mul, ← gap_eq_integral,
        ← gap_eq_integral, gap_shift] at a₂
      have a₃ : GaussianFoundations.Flag.excess (GaussianFoundations.Flag.const R) (GaussianFoundations.Flag.shift y₀ t' ⊔ Λ) 0 ≤ R - GaussianFoundations.Flag.mean (GaussianFoundations.Flag.shift y₀ t' ⊔ Λ) + GaussianFoundations.Flag.excess (GaussianFoundations.Flag.shift y₀ s ⊔ Λ) 0 R := by
        have := gap_sub_rev (GaussianFoundations.Flag.const R) (GaussianFoundations.Flag.shift y₀ t' ⊔ Λ)
        rw [GaussianFoundations.Flag.mean_const, rate_one] at this
        rw [FiniteCoverTheory.Flags.excess_eq_shift 0 _ R, shift_origin]
        linarith [gap_mono_left (z := GaussianFoundations.Flag.const R) (mono q)]
      have a₄ : ∫ u in -R - (t' - t)..-R, b (y (u - t)) u = 0 := (intervalIntegral.integral_congr (g := 0) fun u mem => by
        rw [Set.uIcc_of_le (by linarith)] at mem
        simp [b, top (u - t) (by linarith [mem.2])]).trans (by simp)
      have a₅ := intervalIntegral.integral_mono_on (sub_le_self R ω) (intervalIntegrable_const (c := (R - (t' - t)) * m - (dg M ⊤ - dg M k)))
        (int t ..) fun u mem => by
          have := subbundleFunctional_le_sup_average h u (nest 0).lo
          have l : GaussianFoundations.rk k = 1 - m := by simpa using hk ⊥
          simp only [b, bot (u - t) (by linarith [mem.1]), subbundleObjective, l, len_top, total_eq] at this ⊢
          nlinarith [mem.1]
      have a₆ := intervalIntegral.integral_mono_on le ℓ (intervalIntegrable_const (c := GaussianFoundations.Flag.mean (GaussianFoundations.Flag.shift y₀ t' ⊔ Λ)))
        fun u mem => FiniteCoverTheory.Flags.strictMono_len.monotone (mono mem.2)
      rw [intervalIntegral.integral_const, smul_eq_mul] at a₅ a₆
      rw [← intervalIntegral.integral_add_adjacent_intervals (a := -s) (b := t) (c := t') ℓ ℓ]
      rw [← intervalIntegral.integral_add_adjacent_intervals (int t _ (-R)) (int t ..), a₄] at a₁
      have a₇ := intervalIntegral.integral_add_adjacent_intervals (int t (-R) (R - (t' - t))) (int t _ R)
      linear_combination a₁ + (t' - t) * a₂ + (t' - t) * m * a₃ + a₅ + m * a₆ + a₇ - (t' - t) * he
  simp only [intervalIntegral.integral_same, he] at this
  linarith

end FiniteCoverTheory.DivisibilityMarkings.Av.BestSubbundle
