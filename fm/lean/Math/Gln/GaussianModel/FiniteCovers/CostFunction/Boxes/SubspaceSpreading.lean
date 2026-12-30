import Gln.GaussianModel.FiniteCovers.CostFunction.Boxes.RemoteTestProfile
import Gln.GaussianModel.FiniteCovers.CostFunction.Boxes.AverageCostLeak
import Gln.GaussianModel.FiniteCovers.CostFunction.Boxes.CellwiseConstants
import Gln.GaussianModel.FiniteCovers.CostFunction.Crossings.Scale

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules GaussianFoundations.Motives GaussianFoundations.Graphs MeasureTheory Set Filter Topology Lin.Sub
open Integers (placesOver)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow}
open Plane.Band
namespace Cost

structure Source where
  (h s : ℝ)
  pos : 0 < h
  le_one : h ≤ 1
  low : s ≤ -1

theorem Box.eventually_mul_le (C : ℝ) {m n : ℕ} (l : m < n := by norm_num) : ∀ᶠ x : ℝ in atTop, C * x⁻¹ ^ n ≤ x⁻¹ ^ m := by
  filter_upwards [eventually_ge_atTop C, eventually_ge_atTop 1] with x c o
  calc _ ≤ x * x⁻¹ ^ (m + 1) := mul_le_mul c (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ o) l) (by positivity) (by positivity)
    _ = _ := by rw [pow_succ', mul_inv_cancel_left₀ (by positivity)]

namespace Target
open Box
variable {P : Plane L Z} (T : Target P) (S : Source) {N : Z → L.Sub Unit} {x R : ℝ}

theorem mass_source : mass (stripOn T.H S.h S.s (1 / 2)) = S.h / 4 := by rw [T.mass_stripOn one_half_pos.le]; ring

theorem four_le : (4 : ℝ) ≤ T.B.w := mod_cast T.le_w

abbrev source : P.Band := ⟨T.B.w, stripOn T.H S.h S.s (1 / 2), isOpenProfile_stripOn _ S.pos.le, by linarith [T.mass_source S, S.pos],
  by linarith [T.mass_source S, S.le_one, T.four_le]⟩

abbrev marking (n : Stepwise N) (c : ∀ z, P.ConstW (N z)) : Marking P :=
  ⟨stripOn T.H S.h S.s (1 / 2), N, (T.source S).profile, n, fun z => P.rat_of_const (c z).1, fun z => (c z).2⟩

def spread (n : Stepwise N) (c : ∀ z, P.ConstW (N z)) : T.B.BandFlag := (S.h / 4)⁻¹ • (T.marking S n c).on T.B.w T.B.ψ

structure _root_.FiniteCoverTheory.Cost.Source.Suits (x R : ℝ) : Prop where
  thick : x⁻¹ ^ 6 ≤ S.h
  low : Real.exp S.s ≤ x⁻¹ ^ 5
  near : -R ≤ S.s

variable {T S} in
theorem mem_of_source (s : S.Suits x R) {z} (h : (T.source S).ψ z ≠ 0) : z ∈ T.H ∧ |Z.pos z| ≤ R :=
  (stripOn_ne_zero.1 h).1.imp_right fun m => abs_le.2 ⟨by linarith [m.1, s.near], by linarith [m.2, s.near, S.low]⟩

theorem quarter_le : 1 / 4 ≤ mass T.B.ψ := by
  refine le_of_eq_of_le (by rw [← mass, T.mass_stripOn one_half_pos.le]; norm_num) (integral_mono (isOpenProfile_stripOn (ξ := 0) (ℓ := 1 / 2) T.H zero_le_one).profile.integrable
    T.B.profile.profile.integrable fun z => ?_ : mass _ ≤ _)
  rw [stripOn_apply]; split_ifs with m
  exacts [(targetProfileOn_eq_one m.1 (Ioo_subset_Icc_self (by simpa using m.2))).ge, T.B.profile.nonneg z]

theorem far_of_thin_testProfile : ∃ A > 0, ∀ {B : P.Band} {X : B.Crossing} {M : Marking P} {δ ξ ε : ℝ}, T.Probes X δ ξ ε → B.w = T.B.w → M.ψ = B.ψ → mass B.ψ ≤ 1 →
    0 < δ → A * δ ≤ ε → ε ≤ 1 / 2 → A ≤ ξ → Bdl (M.poly B.w) → ht (M.poly B.w) ≤ δ ^ 4 * Real.exp ξ → T.Far X M δ ξ ε := by
  obtain ⟨p, g⟩ := P.eventually_good.exists
  have four := T.four_le
  refine ⟨Real.log p + 12 * T.B.w, by positivity, fun {B X M δ ξ ε} h w e m d l s k b c => ⟨h, e, m, d, ⟨p, g, fun o => ?_, w ▸ l⟩, s, b, c⟩⟩
  obtain ⟨s, l, lo⟩ := X.low
  have := (lo _ (h.ne_zero o d.le)).2
  rw [Z.pos_real] at this; linarith [Real.log_two_lt_d9]

variable [Linear Z]

theorem eventually_ht : ∀ᶠ x : ℝ in atTop, ∀ {S : Source} {R N}, S.Suits x R → ∀ (f : Fine R x N) c,
    Bdl ((T.marking S f.1 c).poly T.B.w) ∧ 2 * T.B.w * ht ((T.marking S f.1 c).poly T.B.w) ≤ S.h / 4 * x⁻¹ ^ 3 := by
  obtain ⟨C, c0, le⟩ := T.energy_cells
  filter_upwards [eventually_ge_atTop 1, eventually_mul_le (8 * T.B.w * (Real.exp (1 / 2) + C)) (m := 3) (n := 4)] with x x1 big S R N s f c
  have p := S.pos; have four := T.four_le
  have e := le (ξ := S.s) (ℓ := 1 / 2) 1 f.finite.toFinset f x1 S.pos (by norm_num) (by simpa using s.near) (by simp; linarith [s.near, S.low])
  simp only [mul_one] at e
  have l : Real.log (1 / 2)⁻¹ ≤ x := by simp; linarith [Real.log_two_lt_d9]
  refine (P.ht_cellwise_le (T.source S).profile (T.source S).lt f.1 c (f.isPartition _) (fun _ _ _ a _ b _ _ => (eq_of_mem_cellOf a).trans (eq_of_mem_cellOf b).symm)
    (E := C * (S.h * 1) * Real.exp S.s * (1 / 2) * (x + x)) (by positivity) (e.trans (by rw [sq]; gcongr; exact S.le_one))).imp_right fun k => ?_
  have i := (T.source S).profile.profile.integrable_mul Z.continuous_exp
  have a := (integral_mono ((f.1.comp (1 - rk ·)).integrable i) i fun z =>
    mul_le_of_le_one_right (mul_nonneg (Z.exp_pos z).le ((T.source S).profile.nonneg z)) (by simp)).trans (T.comass_stripOn p.le one_half_pos.le).2
  calc _ ≤ 2 * T.B.w * (Real.exp (S.s + 1 / 2) * (S.h * x) + C * (S.h * 1) * Real.exp S.s * (1 / 2) * (x + x)) :=
        mul_le_mul_of_nonneg_left (k.trans (add_le_add (a.trans (by gcongr; nlinarith)) (div_le_self (by positivity) (by linarith)))) (by positivity)
    _ = S.h / 4 * (8 * T.B.w * (Real.exp (1 / 2) + C) * (Real.exp S.s * x)) := by rw [Real.exp_add]; ring
    _ ≤ _ := by grw [s.low, ← big, pow_succ _ 4, inv_mul_cancel_right₀ (by positivity)]

theorem eventually_spread_functional_le_sqrt : ∃ C > 0, ∀ᶠ x : ℝ in atTop, ∀ {S : Source} {R N}, S.Suits x R → ∀ (f : Fine R x N) c, T.FunctionalBoundedBy (C * √S.h) (T.spread S f.1 c) := by
  obtain ⟨C, le⟩ := T.kernel
  refine ⟨|C| + 2, by positivity, ?_⟩
  filter_upwards [T.eventually_ht] with x h S R N s f c
  have p := S.pos
  have a := (T.average_flag_bounded (M := T.marking S f.1 c) (fun z n => by linarith [(stripOn_ne_zero.1 n).1.2.2, S.low]) (by linarith [T.mass_source S, S.le_one]) (h s f c).1
    (l := (√S.h)⁻¹) (by positivity)).smul (t := (S.h / 4)⁻¹) (by positivity)
  refine a.mono ((inv_mul_le_iff₀ (by positivity)).2 ?_)
  have k : h1 ⊥ T.B.K (√S.h)⁻¹ ≤ |C| * √S.h := (le _ ((one_le_inv₀ (by positivity)).2 (Real.sqrt_le_one.2 S.le_one))).trans (by grw [div_inv_eq_mul, ← le_abs_self])
  have l : x⁻¹ ^ 3 ≤ √S.h := Real.le_sqrt_of_sq_le (by linarith [s.thick])
  grw [(h s f c).2, T.mass_source, l, ← mul_add, k]; gcongr
  linear_combination Real.div_sqrt (x := S.h) / 4 + 3 / 4 * Real.sqrt_nonneg S.h

theorem eventually_far : ∀ᶠ x : ℝ in atTop, ∀ {S : Source} {R}, S.Suits x R → ∃ X : (T.source S).Crossing, ∀ {N} (f : Fine R x N) c,
    T.Far X (T.marking S f.1 c) (x⁻¹ ^ 50) (T.far x) (x⁻¹ ^ 49) := by
  obtain ⟨A, -, far⟩ := T.far_of_thin_testProfile
  filter_upwards [T.eventually_ht, eventually_ge_atTop 3, eventually_ge_atTop (Real.exp A), eventually_mul_le A (m := 49) (n := 50),
    eventually_mul_le 5 (m := 49) (n := 50), eventually_mul_le 2 (m := 0) (n := 49)] with x h x3 xA a five two S R s
  obtain ⟨X, k⟩ := T.exists_crossing_strip x3 (B := T.source S) rfl ⟨S.pos.le, S.le_one⟩ (by linarith [S.low]) (by norm_num) (le_trans (by norm_num) T.le_w)
  have x1 : 1 ≤ x := by linarith
  have e := T.pow_le_exp_far x1
  refine ⟨X, fun f c => far (k.mono five) rfl rfl (by linarith [T.mass_source S, S.le_one]) (by positivity) a (by linarith)
    (Real.exp_le_exp.1 (xA.trans ((le_self_pow₀ x1 (by norm_num)).trans e))) (h s f c).1 (le_trans (b := 1) ?_ ?_)⟩
  · have := mul_le_of_le_one_right (div_pos S.pos four_pos).le (pow_le_one₀ (n := 3) (by positivity) (inv_le_one_of_one_le₀ x1))
    nlinarith [(h s f c).2, T.four_le, S.le_one]
  · rw [← pow_mul, inv_pow, one_le_inv_mul₀ (by positivity)]; exact (pow_le_pow_right₀ x1 (by norm_num)).trans e

theorem eventually_energy : ∀ᶠ x : ℝ in atTop, ∀ {ι : Type} {f : Z → ι} {b : ℝ} (u) (s : Finset ι), Fine b x f → -b ≤ T.far x + Z.pos u → T.far x + 1 + Z.pos u ≤ b →
    ∑ i ∈ s, P.energy ((cellOf (fun z => f (z * u)) i).indicator (T.crossing x).β) ≤ .ofReal (x⁻¹ ^ 48 * (Real.exp (T.far x) * cork (T.crossing x).K)) := by
  obtain ⟨C, c0, le⟩ := T.energy_cells
  filter_upwards [eventually_ge_atTop 1, T.eventually_isTestProfileCrossing, eventually_mul_le (102 * C * T.B.w) (m := 48) (n := 49)] with x x1 h big ι f b u s F lo hi
  have d : x⁻¹ ^ 50 ∈ Ioc 0 1 := ⟨by positivity, pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ x1)⟩
  nth_rw 1 [h.β_eq]
  refine (le u s F x1 d.1 d lo (by linarith [d.2])).trans (ENNReal.ofReal_le_ofReal ?_)
  have l : x + Real.log (x⁻¹ ^ 50)⁻¹ ≤ 51 * x := by simp; linarith [Real.log_le_self (by positivity : 0 ≤ x)]
  have := (T.crossing x).corank_K_pos
  have e : x⁻¹ ^ 49 = x⁻¹ ^ 50 * x := by field_simp
  grw [l, ← big, e]
  linear_combination -102 * C * x⁻¹ ^ 50 * x * Real.exp (T.far x) * h.width_mul_corank_eq_sq_div_two d.1

omit [Linear Z] in
theorem free_marking (n : Stepwise N) (c) {β} (o : IsOpenProfile β) (m : mass β ≤ 1) (h : ∀ z, β z ≠ 0 → -1 / 20 < Z.pos z) : (T.marking S n c).Free T.B.w β :=
  ⟨o, fun k => by_contra fun n => by linarith [(stripOn_ne_zero.1 k.1).1.2.2, S.low, h _ n], by linarith [T.mass_source S, S.le_one, T.four_le]⟩

omit [Linear Z] in
theorem moves_spread (n : Stepwise N) (c) {g : P.Gates} {η : ℝ} (h : ∀ z, T.B.ψ z ≠ 0 → ∀ y, (T.source S).ψ y ≠ 0 → exc (g.1 z • N y) (N y) ≤ η) :
    moves g (T.spread S n c) ≤ 2 * η := by
  have p := S.pos
  rw [spread, moves_smul _ _ (by positivity), inv_mul_le_iff₀ (by positivity), mul_left_comm, ← T.mass_source]
  exact Marking.moves_on_le (M := T.marking S n c) (fun z k => by_contra fun n => by linarith [(stripOn_ne_zero.1 k).1.2.2, S.low, (targetProfileOn_ne_zero.1 n).2.1])
    (by linarith [T.mass_source S, S.le_one, T.width]) h

theorem eventually_flagDefectAtScaleLeak_spread_le : ∀ᶠ x : ℝ in atTop, ∀ {S : Source} {R N}, S.Suits x R → ∀ (f : Fine R x N) c {g : Nat.Primes → P.Gates},
    (∀ p ∈ (T.crossing x).S, Fine 2 x (g p).1) →
    (∀ p ∈ (T.crossing x).S, ∀ z, T.B.ψ z ≠ 0 → ∀ y, (T.source S).ψ y ≠ 0 → (∃ π : GaussianInt, p * T.χ z = T.χ y * π) → exc ((g p).1 z • N y) (N y) ≤ x⁻¹ ^ 49) →
      (T.crossing x).crossingFlagDefectLeak g (T.spread S f.1 c) ≤ x⁻¹ ^ 40 := by
  filter_upwards [T.eventually_far, T.eventually_ht, T.eventually_crossed, T.eventually_energy, eventually_ge_atTop 1, eventually_mul_le 10 (m := 48) (n := 49),
    eventually_mul_le (4 * (5 + 2 * ht T.B.K)) (m := 46) (n := 48)] with x far low cr en x1 ten big S R N s f c g fine near
  obtain ⟨X, h⟩ := far s
  replace h := h f c
  replace low := low s f c
  generalize T.crossing x = X' at *
  have p := S.pos; have k0 := ht_nonneg T.bundle_ambient₂
  have eβ : X'.β = X.β := cr.testProfileCrossing.β_eq.trans h.β_eq.symm
  have H := ((T.marking S f.1 c).height_V_le h.free.lt low.1).trans (ENNReal.ofReal_le_ofReal (q := 1) (low.2.trans
    ((mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ x1))).trans (by linarith [S.le_one]))))
  have a := X'.leak_defect_average_le (g := g) (η := 3 * x⁻¹ ^ 48) (T.free_marking S f.1 c T.B.profile (mass_targetProfileOn _).2 fun _ n => (targetProfileOn_ne_zero.1 n).2.1) (eβ ▸ h.free) T.bundle_ambient₂
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top H) fun p m => ?_
  · have l : x ^ 48 ≤ X'.len := (pow_le_pow_right₀ x1 (by norm_num)).trans cr.le_len
    have l' : 1 ≤ x⁻¹ ^ 48 * X'.len := by rwa [inv_pow, one_le_inv_mul₀ (by positivity)]
    have : X'.crossingFlagDefectLeak g ((T.marking S f.1 c).on T.B.w T.B.ψ) ≤ (5 + 2 * ht T.B.K) * x⁻¹ ^ 48 := le_of_mul_le_mul_left
      (by linarith [ENNReal.toReal_le_of_le_ofReal zero_le_one H, mul_le_mul_of_nonneg_right (h.mass_le.trans l') k0]) (lt_of_lt_of_le (by positivity) l)
    rw [spread, X'.crossingFlagDefectLeak_const_smul _ _ (by positivity), inv_mul_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right s.thick (by positivity : 0 ≤ x⁻¹ ^ 40)]
  filter_upwards [cr.testProfileCrossing.frobenius p m, X'.ae_ne_zero m] with v ⟨θ, π, e⟩ ne g' eg
  have o := (targetProfileOn_ne_zero.1 (cr.testProfileCrossing.ne_zero m h.pos.le)).2
  rw [Z.pos_real] at o
  have E := en (P.θ (p, v))⁻¹ (Plane.Gates.vals g') (fine p m) (by simp; linarith [o.1]) (by simp; linarith [o.2])
  rw [← eg, Crossing.K, eβ] at E
  have eB : X'.probe = X.probe := by simp only [Crossing.probe, eβ]
  refine (congrArg (fun B : P.Band => moves (B := B) g' ((T.marking S f.1 c).on B.w B.ψ)) eB).trans_le
    ((h.moves_le (η := x⁻¹ ^ 49) g' (by positivity) E (by positivity) fun q n => ?_).trans ?_)
  · filter_upwards [h.frobenius q n, X.ae_ne_zero n] with v' ⟨_, π', e'⟩ ne' z b
    have u := ne z (eβ ▸ b)
    refine eg ▸ near p m _ u _ (ne' z b) ⟨π' * star π, ?_⟩
    have a := T.mul (P.θ (p, v)) (targetProfileOn_ne_zero.1 u).1
    have a' := T.mul (P.θ (q, v')) (stripOn_ne_zero.1 (ne' z b)).1.1
    have n : (p : ℂ) = π * starRingEnd ℂ π := by
      rw [Complex.mul_conj', ← e, ← Complex.ofReal_pow, T.norm θ, Flow.exp, P.pos_θ, Real.exp_log (mod_cast p.2.pos)]; simp
    rw [inv_mul_cancel_right] at a a'
    rw [n, map_mul, GaussianInt.toComplex_star, ← e, ← e']
    linear_combination starRingEnd ℂ (T.χ (P.θ (p, v))) * (a' - a)
  · linarith [mul_le_mul_of_nonneg_right (add_le_add h.mass_le h.small) (by positivity : 0 ≤ x⁻¹ ^ 49), (by positivity : 0 ≤ x⁻¹ ^ 49)]

theorem eventually_dist : ∀ᶠ x : ℝ in atTop, ∀ {S : Source} {R N}, S.Suits x R → ∀ {n : Stepwise N} {c} {X : (T.source S).Crossing},
    T.Far X (T.marking S n c) (x⁻¹ ^ 50) (T.far x) (x⁻¹ ^ 49) → ∀ {Y} {A : T.B.J}, Bdl Y → X.K ≤ Y → ht Y ≤ comass X.β * (1 - sh X.K Y + x⁻¹ ^ 8) →
      Bdl A.1 → ht A.1 ≤ x ^ 100 → dist (T.spread S n c) ((ind A).shift (-1)) ≤ 2 * sh X.K Y - meanOver (T.source S).ψ (rk <| N ·) - rk A +
        3 * X.mean (X.beyond · ((T.marking S n c).poly T.B.w) Y) + 2 * (T.crossing x).mean ((T.crossing x).beyond · A.1 Y) + x⁻¹ := by
  filter_upwards [T.eventually_isTestProfileCrossing, T.eventually_energy, eventually_ge_atTop 1, eventually_mul_le 1 (m := 48) (n := 49), eventually_mul_le 16 (m := 6) (n := 48),
    eventually_mul_le 480 (m := 7) (n := 48), eventually_mul_le (32 * T.B.w) (m := 7) (n := 8), eventually_ge_atTop (ht T.B.K), eventually_ge_atTop (4 * T.B.w : ℝ)]
    with x k en x1 one six seven eight xK xw S R N s n c X h Y A y l price a low
  generalize T.crossing x = X' at *
  have p := S.pos; have k0 := X.corank_K_pos; have w0 := X'.w_pos
  have eK : X'.K = X.K := by rw [Crossing.K, k.β_eq, ← h.β_eq]
  have E := en (f := fun _ => ()) (b := |T.far x| + 1) 1 {()} (.const _) (by simp; linarith [neg_abs_le (T.far x)]) (by simp [le_abs_self])
  simp only [Finset.sum_singleton, cellOf, ofPred_true, interior_univ, indicator_univ, eK] at E
  replace E := P.fin_of_energy_le (by positivity) E
  have le : x⁻¹ ^ 49 ≤ 2 * x⁻¹ ^ 48 := by linarith [(by positivity : 0 ≤ x⁻¹ ^ 48)]
  have h' : T.Far X (T.marking S n c) (x⁻¹ ^ 50) (T.far x) (2 * x⁻¹ ^ 48) :=
    { h with toProbes := h.1.mono le, prime := h.prime.imp fun _ k => ⟨k.1, k.2.1, k.2.2.trans le⟩, small := by linarith [s.thick, S.le_one] }
  have big : 2 * x ^ 100 ≤ x⁻¹ ^ 48 * (Real.exp (T.far x) * cork X.K) := by
    grw [← T.pow_le_exp_far x1, ← pow_le_pow_right₀ x1 (by norm_num : 249 ≤ 1000), ← eK, eq_div_of_mul_eq w0.ne' ((mul_comm ..).trans (k.width_mul_corank_eq_sq_div_two h.pos))]
    field_simp; linarith
  have d := h'.dist_le (k.mono le) rfl (T.free_marking S n c T.B.profile (mass_targetProfileOn _).2 fun _ n => (targetProfileOn_ne_zero.1 n).2.1) T.quarter_le E.1 T.bundle_ambient₂ y l
    (by positivity) price a (by linarith [E.2, le_self_pow₀ x1 (n := 100) (by norm_num)])
  have mean : (T.marking S n c).mean = S.h / 4 * (meanOver (T.source S).ψ (rk <| N ·) - 1) := by
    have i := (T.source S).profile.profile.integrable
    simp only [Marking.mean, ← T.mass_source, mul_sub, mul_one, meanOver, mul_div_cancel₀ _ (T.source S).pos.ne']
    exact integral_sub ((n.comp rk).integrable i) i
  rw [mean, show mass (T.source S).ψ = _ from T.mass_source S] at d
  refine le_of_mul_le_mul_left ?_ (div_pos p four_pos)
  rw [← GaussianFoundations.Flag.dist_smul _ _ (by positivity), spread, GaussianFoundations.Flag.smul_smul _ (by positivity) (by positivity), mul_inv_cancel₀ (by positivity), GaussianFoundations.Flag.one_smul]
  linarith [mul_le_mul_of_nonneg_right (six.trans s.thick) (X.mean_nonneg fun _ m => X.beyond_nonneg ((T.marking S n c).poly T.B.w) Y m),
    mul_le_mul_of_nonneg_right s.thick (by positivity : 0 ≤ x⁻¹)]

end Target
end Cost
end FiniteCoverTheory
