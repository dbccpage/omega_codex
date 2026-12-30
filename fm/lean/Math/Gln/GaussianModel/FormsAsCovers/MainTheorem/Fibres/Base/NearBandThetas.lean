import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Base.BandOrder
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Cover.Defs

noncomputable section
namespace FormsAsCovers.Summit.Cover.Graphs
open GaussianFoundations Grand FormsAsCovers.Graph FormsAsCovers.Period FormsAsCovers.Close FormsAsCovers.Cover Filter Topology NumberField Real MeasureTheory
open GaussianFoundations.Ideles (Place DegOne pnorm)
open Grand.Limit (Divisors units)
open FormsAsCovers.Summit.Near (IsDeep Squeezes)

variable {Y : GaussianFoundations.Flow} {P : Type} [Divisors P] {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {Fr : DegOne (Fld n) → Y} {c : P → Chain n}
  (G : Graphs Fr c) {θ ψ : Y → ℝ} {a b r ε M : ℝ}

theorem exists_unit (co : Continuous ψ) (e : 0 < ε) : ∃ θ ∈ mild Y, (∀ y, |Y.pos y| ≤ 1 / 2 → |θ y - ψ y| ≤ ε) ∧ ∃ u ∈ units P, ∀ p, IsFinite (c p) → G.order p θ = u p := by
  have k {ψ : Y → ℝ} (co : Continuous ψ) := G.dense (ψ := fun y => max (ψ y) 0 * Graph.Base.cut 2 (4 * Y.pos y))
    (have sub (y) (z : max (ψ y) 0 * Graph.Base.cut 2 (4 * Y.pos y) ≠ 0) : |Y.pos y - 0| < 3 / 4 := by
      have := mt Link.cut_eq_zero (right_ne_zero_of_mul z); clear * - this; grind
    ⟨⟨fun _ => mul_nonneg (by simp) (Link.cut_nonneg ..), by fun_prop, .of_support_subset_isCompact (isCompact_abs_pos_sub_le ..) fun y z => (sub y z).le⟩, sub _⟩) _ (half_pos e)
  obtain ⟨⟨θ, a, x, _, -, k⟩, θ', b, y, _, -, k'⟩ := And.intro (k co) (k co.neg)
  obtain ⟨⟨u, m, e⟩, u', m', e'⟩ := And.intro (k 0) (k' 0)
  refine ⟨_, sub_mem a.2 b.2, fun z l => ?_, _, sub_mem m.1 m'.1, fun p f => by simp [← e p f, ← e' p f]⟩
  specialize x z (by linarith); specialize y z (by linarith)
  rw [Link.cut_eq_one (by clear * - l; grind)] at x y; dsimp at y ⊢; clear * - x y; grind

variable [NeZero n] [IsGauss (Fld n)] [RankOne n] (fixed : ∀ p, (c p).IsFixed) (𝔭 : Place (Fld n)) (σ : Y)

def Under (θ : Y → ℝ) (a : ℝ) : Prop := ∃ J ∈ G.fibres 𝔭, J.2 ≤ a ∧ ∀ᶠ p in (G.lies fixed).deep 𝔭 σ, G.order p θ ≤ J.1 p

section
variable {G fixed 𝔭 σ}

theorem Under.mono (h : G.Under fixed 𝔭 σ θ a) (l : a ≤ b) : G.Under fixed 𝔭 σ θ b := let ⟨J, m, k, h⟩ := h; ⟨J, m, k.trans l, h⟩

theorem Under.add : G.Under fixed 𝔭 σ θ a → G.Under fixed 𝔭 σ ψ b → G.Under fixed 𝔭 σ (θ + ψ) (a + b) := fun ⟨_, m, l, h⟩ ⟨_, m', l', h'⟩ =>
  ⟨_, add_mem m m', add_le_add l l', (h.and h').mono fun _ k => (map_add ..).trans_le (add_le_add k.1 k.2)⟩

theorem Under.exists_near (h : G.Under fixed 𝔭 σ θ (a + ε)) (e : 0 < ε) : ∃ J ∈ G.fibres 𝔭, |J.2 - a| ≤ ε ∧ ∀ᶠ p in (G.lies fixed).deep 𝔭 σ, G.order p θ ≤ J.1 p := by
  obtain ⟨J, m, l, h⟩ := h
  have s : 0 < step 𝔭 := GraphBandOrders.step_pos
  obtain k | k := le_total a J.2
  · exact ⟨J, m, abs_le.2 (by constructor <;> linarith), h⟩
  obtain ⟨q, x, y⟩ := exists_rat_btwn (show (a - J.2) / step 𝔭 < (a + ε - J.2) / step 𝔭 by gcongr; linarith)
  refine ⟨_, add_mem m (Submodule.smul_mem _ q (G.areFibres 𝔭).mem), ?_, h.mono fun p l => le_add_of_le_of_nonneg l
    (mul_nonneg ((div_nonneg (sub_nonneg.2 k) s.le).trans x.le) (leg_nonneg c 𝔭 p))⟩
  rw [div_lt_iff₀ s] at x; rw [lt_div_iff₀ s] at y
  simp only [Prod.snd_add, Prod.smul_snd, Rat.smul_def, abs_le]; constructor <;> linarith

end

theorem under_early (e : Early (r + 1) θ) (le : ∀ y, |θ y| ≤ M) (far : Y.pos σ < r) (lt : apart n * M * exp (-r) * step 𝔭 < a) : G.Under fixed 𝔭 σ θ a := by
  obtain ⟨q, x, y⟩ := exists_rat_btwn ((lt_div_iff₀ GraphBandOrders.step_pos).2 lt)
  refine ⟨_, Submodule.smul_mem _ q (G.areFibres 𝔭).mem, (Rat.smul_def ..).trans_le ((le_div_iff₀ GraphBandOrders.step_pos).1 y.le), ?_⟩
  filter_upwards [(G.lies fixed).deep_corner 𝔭 σ (half_pos (sub_pos.2 far))] with p ⟨z, t, near, _, eq⟩
  refine (le_of_abs_le ((G.lies fixed).early_le (𝔭 := 𝔭) e le ?_)).trans (by dsimp; grw [Rat.smul_def, ← x]; linarith)
  rw [← eq, ← mul_assoc, ← exp_add]
  exact mul_lt_of_lt_one_left (pos_of_mul_pos_right (eq ▸ z) (exp_pos t).le) (exp_lt_one_iff.2 (by linarith [le_of_abs_le near]))

def part (θ : Y → ℝ) (r : ℝ) (y : Y) : ℝ := max (θ y) 0 * Graph.Base.cut r (Y.pos y)

theorem _root_.FormsAsCovers.Summit.Cover.Early.neg (e : Early r θ) : Early r (-θ) := ⟨e.1.neg, neg_mem e.2, fun l => by simp [e.3 l]⟩

theorem _root_.FormsAsCovers.Summit.Cover.Early.part (e : Early r θ) (s) : Profile (part θ s) ∧ Early r (part θ s) :=
  have a : Profile (Graphs.part θ s) := ⟨fun _ => mul_nonneg (by simp) (Link.cut_nonneg ..), by have := e.1; unfold Graphs.part; fun_prop,
    .intro (isCompact_abs_pos_sub_le (s + 1) 0) fun _ l => mul_eq_zero_of_right _ (Link.cut_eq_zero (le_of_lt (by simpa using l)))⟩
  ⟨a, a.2, a.mild, fun l => by simp [Graphs.part, e.3 l]⟩

theorem under_weight (e : Early (Y.pos σ + 1) θ) (le : ∀ y, |θ y| ≤ M) (pos : 0 < ε) : ∀ᶠ s in atTop, G.Under fixed 𝔭 σ θ
    (fdeg n * exp (-Y.pos σ) * (G.weight 𝔭 (fun y => part θ (s + 1) (y * σ)) - G.weight 𝔭 fun y => part (-θ) (s + 1) (y * σ)) + ε) := by
  filter_upwards [eventually_gt_atTop (Y.pos σ), eventually_ge_atTop (-Y.pos σ),
    ((tendsto_exp_neg_atTop_nhds_zero.const_mul (apart n * M)).mul_const (step 𝔭)).eventually_lt_const (u := ε / 3) (by simpa)] with s far big small
  have x := e.part (s + 1); have y := e.neg.part (s + 1)
  obtain ⟨_, _, J, m, l, k⟩ := G.squeeze 𝔭 x.1 x.2 (ε / 3) (by simpa)
  obtain ⟨J', m', _, _, l', k'⟩ := G.squeeze 𝔭 y.1 y.2 (ε / 3) (by simpa)
  have eq (y) : (θ - (part θ (s + 1) + -part (-θ) (s + 1))) y = θ y * (1 - Graph.Base.cut (s + 1) (Y.pos y)) := by
    dsimp [part]; linear_combination -Graph.Base.cut (s + 1) (Y.pos y) * max_zero_sub_max_neg_zero_eq_self (θ y)
  have := (G.under_early fixed 𝔭 σ ⟨e.1.sub (x.2.1.add y.2.1.neg), sub_mem e.2 (add_mem x.2.2 y.2.neg.2), fun {y} l => (eq y).trans <| (le_total (Y.pos y) (Y.pos σ + 1)).elim
      (fun l => by simp [e.3 l]) fun _ => by rw [Link.cut_eq_one (abs_le.2 ⟨by linarith, l⟩)]; simp⟩
    (fun y => (congrArg abs (eq y)).trans_le (by grw [abs_mul, abs_of_nonneg (sub_nonneg.2 (Link.cut_le ..)), ← Link.cut_nonneg]; simpa using le y)) far small).add
      (.add ⟨J, m, le_rfl, Eventually.mono (f := (G.lies fixed).deep 𝔭 σ) k fun _ => And.right⟩ (ψ := -part (-θ) (s + 1))
        ⟨_, neg_mem m', le_rfl, Eventually.mono (f := (G.lies fixed).deep 𝔭 σ) k' fun _ l => by simpa using l.1⟩)
  rw [sub_add_cancel] at this
  exact this.mono (by dsimp; linarith [abs_le.1 (l _ (.inr rfl)), abs_le.1 (l' _ (.inl rfl))])

omit [NeZero n] [IsGauss (Fld n)] [RankOne n] in
theorem weight_part (top : 0 < M) (pos : 0 < ε) : ∀ᶠ v : DegOne (Fld n) in cofinite, ∀ θ σ, Early (Y.pos σ + 1) θ → (∀ y, |θ y| ≤ M) → ∀ s ≥ |Y.pos (Fr v) + Y.pos σ|,
    |G.weight v.1 (fun y => part θ s (y * σ)) - G.weight v.1 (fun y => part (-θ) s (y * σ)) - Close.weight v * classMean (fun y => θ (y * σ)) (Fr v)| ≤ Close.weight v * ε := by
  filter_upwards [G.weight_near M _ (half_pos pos)] with v near θ σ e le s big
  have k {θ} (e : Early (Y.pos σ + 1) θ) (le : ∀ y, |θ y| ≤ M) := abs_le.1 <| near _ ((e.part s).1.right σ)
    (fun y => (mul_le_of_le_one_right (by simp) (Link.cut_le ..)).trans (max_le (le_of_abs_le (le _)) top.le)) (((e.part s).2.move σ).mono (by simp))
  have eq : classMean (fun y => θ (y * σ)) (Fr v) = classMean (fun y => part θ s (y * σ)) (Fr v) - classMean (fun y => part (-θ) s (y * σ)) (Fr v) := by
    have := (e.part s).2.1; have := (e.neg.part s).2.1
    simp only [classMean_eq]
    rw [← integral_sub (Zeros.integrable_haar (by fun_prop)) (Zeros.integrable_haar (by fun_prop))]
    simp [part, Link.cut_eq_one big]
  rw [eq, Close.weight, abs_le]; constructor <;> linarith [k e le, k e.neg (by simpa using le)]

include fixed

theorem order_le (m : θ ∈ mild Y) (m' : ψ ∈ mild Y) (le : ∀ y, |Y.pos y| ≤ 1 / 2 → θ y ≤ ψ y) :
    ∃ b, ∀ k ≥ 1, ∀ 𝔭 p t, IsDeep c k 𝔭 p t → G.order p θ ≤ G.order p ψ + b * leg c 𝔭 p := by
  have i : (θ - ψ) ⊔ 0 ∈ mild Y := mild_of_le (sub_mem m m') fun y => abs_max_le_max_abs_abs.trans (by simp)
  obtain ⟨b, corner, _⟩ := (((G.lies fixed).exists_corner i (A := {t | 1 / 2 ≤ |t|}) (isClosed_le (by fun_prop) (by fun_prop))
    fun y z => (le_of_not_ge fun l => z (by simp [le y l]) : 1 / 2 ≤ |Y.pos y|)).and (eventually_ge_atTop 0)).exists
  refine ⟨b, fun k one 𝔭 p t ⟨z, near, deep⟩ => ?_⟩
  have eq : exp (-t) * leg (fun p => (c p).fieldMirror) 𝔭 p = leg c 𝔭 p :=
    (GraphMeasures.graph_le (fixed p) 𝔭 t).resolve_left fun l => deep.not_ge ((le_min_iff.1 l).1.trans (le_mul_of_one_le_left z.le one))
  have := le_of_abs_le (le_of_not_gt fun l => (corner 𝔭 p z l).elim fun t' ⟨(far : _ ≤ |t'|), _, e⟩ => by
    obtain rfl := exp_injective (mul_right_cancel₀ (right_ne_zero_of_mul (eq ▸ z).ne') (eq.trans e.symm))
    linarith [abs_neg t])
  grw [← (G.lies fixed).mono (sub_mem m m') i le_sup_left, map_sub, special, Pi.inf_apply, inf_le_left] at this; linarith

theorem squeezes {s D Q} (h : ∀ δ > 0, ∀ σ, |Y.pos σ| ≤ 1 → ∀ 𝔭, ∃ J ∈ G.fibres 𝔭, ∃ J' ∈ G.fibres 𝔭, |J'.2 - J.2| ≤ δ ∧ Q σ 𝔭 J.2 ∧
    ∀ᶠ p in (G.lies fixed).deep 𝔭 σ, J.1 p ≤ D p ∧ D p ≤ J'.1 p) : Squeezes G s D Q := fun δ pos => by
  choose J m J' m' near q φ k prof at_ deep using fun σ : {σ // |Y.pos σ| ≤ 1} => h δ pos σ σ.2
  have common (σ) : ∃ ψ, Profile ψ ∧ 0 < ψ σ.1 ∧ ∀ 𝔭 ∈ s, ψ ≤ φ σ 𝔭 := by
    classical
    refine s.induction_on ⟨_, prof σ Classical.ofNonempty, at_ .., by simp⟩ fun 𝔭 _ _ ⟨ψ, a, z, l⟩ => ?_
    exact ⟨φ σ 𝔭 ⊓ ψ, ⟨fun _ => le_min ((prof ..).1 _) (a.1 _), (prof ..).2.inf a.2, (prof ..).3.inf a.3⟩, lt_min (at_ ..) z,
      (Finset.forall_mem_insert ..).2 ⟨inf_le_left, fun _ m => inf_le_of_right_le (l _ m)⟩⟩
  choose ψ prof' at' le using common
  obtain ⟨I, cover⟩ := (isCompact_abs_pos_sub_le (Z := Y) 1 0).elim_finite_subcover (fun σ => {y | 0 < ψ σ y}) (fun σ => isOpen_lt continuous_const (prof' σ).2)
    fun y l => Set.mem_iUnion.2 ⟨⟨y, by simpa using l⟩, at' _⟩
  obtain ⟨b, b0, low⟩ := (isCompact_abs_pos_sub_le 1 0).exists_forall_le' (continuous_finsetSum I fun σ _ => (prof' σ).2).continuousOn
    fun y l => Finset.sum_pos' (fun σ _ => (prof' σ).1 y) (by simpa only [Set.mem_iUnion, exists_prop] using! cover l)
  have flat := profile_plateau (Y := Y) (n := n) (ℓ := 0) (ε := 1 / 8) (by simp)
  obtain ⟨B, top⟩ := flat.3.exists_bound_of_continuous flat.2
  obtain ⟨a, big, a0⟩ := (((tendsto_id.atTop_mul_const b0).eventually_ge_atTop ((I.card + 1) * B + 2 * I.card)).and (eventually_gt_atTop 0)).exists
  choose θ tame close u unit eq using fun σ => G.exists_unit (ψ := fun y => a * ψ σ y - 1) (by have := (prof' σ).2; fun_prop) one_pos
  choose C upper using fun σ => G.order_le fixed (tame σ) (Submodule.smul_mem _ a (prof' σ).mild) fun y l => by dsimp; linarith [le_of_abs_le (close σ y l)]
  obtain ⟨C', lower⟩ := G.order_le fixed (Submodule.smul_mem _ (I.card + 1 : ℝ) flat.mild) (sum_mem (t := I) fun σ _ => tame σ) fun y l => by
    have := Finset.sum_le_sum (s := I) fun σ _ => show a * ψ σ y - 2 ≤ θ σ y by linarith [abs_le.1 (close σ y l)]
    grw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← low y (by simp; linarith)] at this
    grw [Pi.smul_apply, smul_eq_mul, le_of_abs_le (top y)]; simp at this big ⊢; linarith
  obtain ⟨K, one, large, all⟩ := ((eventually_ge_atTop 1).and <| (eventually_ge_atTop C').and <|
    I.eventually_all.2 fun σ _ => s.eventually_all.2 fun 𝔭 _ => eventually_ge_atTop (a * k σ 𝔭 + C σ)).exists
  have fin {𝔭 p t} (h : IsDeep c K 𝔭 p t) : graph (c p) t ≠ 0 := (h.2.2.trans' (mul_pos (by linarith) h.1)).ne'
  refine ⟨I, inferInstance, (·.1.1), (u ·), K, by linarith, fun i => ⟨i.1.2, Tests.Space.mem_div (Divisors.unit_mem (unit i))⟩, fun 𝔭 o =>
    ⟨fun p t h => ?_, fun i => ⟨_, m i 𝔭, _, m' i 𝔭, near i 𝔭, q i 𝔭, fun p t h l => deep i 𝔭 p h.1 (lt_of_mul_lt_mul_left ?_ a0.le)⟩⟩⟩
  · have := lower K one 𝔭 p t h
    rw [map_smul, (G.lies fixed).order_plateau (t := -t) (by simp) le_rfl (by simpa using fin h) (by simp; linarith [h.2.1])] at this
    simp only [map_sum, eq _ p (isFinite_of_graph (fixed p) (fin h)), neg_neg, smul_eq_mul] at this
    obtain ⟨i, m, l⟩ := Finset.exists_lt_of_sum_lt (s := I) (f := fun _ => graph (c p) t) (g := (u · p))
      (by simp; linarith [h.2.2, mul_le_mul_of_nonneg_right large h.1.le])
    exact ⟨⟨i, m⟩, l.le⟩
  have := h.1
  dsimp only at l
  grw [← eq _ p (isFinite_of_graph (fixed p) (fin h)), upper i K one 𝔭 p t h, map_smul, smul_eq_mul,
    (G.lies fixed).mono (prof' i).mild (prof i 𝔭).mild (le i 𝔭 o), ← all i i.2 𝔭 o] at l; linarith

theorem hasNodes (e : Early r θ) : Near.HasNodes G θ := by
  obtain ⟨M, M0, top⟩ := exists_mild e.2
  replace top (y) : |θ y| ≤ M := (top y).trans (mul_le_of_le_one_right M0.le (exp_le_one_iff.2 (by clear * -; grind)))
  have d := Link.field_degree_pos (n := n); have := apart_pos (n := n)
  obtain ⟨C, x, y⟩ := ((eventually_gt_atTop (apart n * M * exp (1 - r))).and (eventually_ge_atTop (fdeg n * exp 1 * exp 1 * M))).exists
  refine ⟨2 * C, fun ε pos => ?_⟩
  filter_upwards [eventually_ge_atTop (3 - r), (eventually_cofinite.1 (G.weight_part M0 (ε := ε / 2 / (fdeg n * exp 1)) (by positivity))).eventually_all.2
    fun v _ => eventually_gt_atTop (step v.1 + 1)] with L far few s
  refine G.squeezes fixed fun δ δ0 σ near 𝔭 => ?_
  replace near := abs_le.1 near; replace e := e.shift L; replace top : ∀ y, |Y.shift (Y.real L) θ y| ≤ M := fun _ => top _
  generalize Y.shift (Y.real L) θ = θ at e top ⊢
  have s0 : 0 < step 𝔭 := GraphBandOrders.step_pos
  have b0 : 0 < C * exp (-L) * step 𝔭 := by grw [← y]; positivity
  obtain ⟨η, η0, small, less, tiny⟩ := ((eventually_le_nhds (half_pos δ0)).and <| (eventually_le_nhds b0).and <|
    eventually_le_nhds (show 0 < ε / 2 * (step 𝔭 * exp (-step 𝔭)) by positivity)).exists_gt
  have top' (y) := (abs_neg _).trans_le (top y); have e' := e.mono (s := Y.pos σ + 1) (by linarith)
  obtain ⟨s, up, down, big⟩ := ((G.under_weight fixed 𝔭 σ e' top η0).and <| (G.under_weight fixed 𝔭 σ e'.neg top' η0).and <|
    eventually_all.2 fun h => eventually_ge_atTop |Y.pos (Fr ⟨𝔭, h⟩) + Y.pos σ|).exists
  rw [neg_neg, ← neg_sub, mul_neg] at down
  generalize def_a : fdeg n * exp (-Y.pos σ) * (G.weight 𝔭 _ - _) = a at up down
  have bound {θ} (e : Early (r + L) θ) (top : ∀ y, |θ y| ≤ M) : G.Under fixed 𝔭 σ θ (C * exp (-L) * step 𝔭) :=
    G.under_early fixed 𝔭 σ (r := -(1 - r + -L)) (e.mono (by linarith)) top (by linarith) (by rw [neg_neg, exp_add, ← mul_assoc]; gcongr)
  simp only [mul_assoc (2 : ℝ)]
  generalize def_b : C * exp (-L) * step 𝔭 = b at bound b0 less
  have clip {θ a} (h : G.Under fixed 𝔭 σ θ (a + η)) (k : G.Under fixed 𝔭 σ θ b) := Under.exists_near (a := max (min a b) (-b))
    ((le_total a b).elim (fun l => h.mono (by simp [l])) fun l => k.mono (by grw [← le_max_left, min_eq_right l]; linarith)) η0
  obtain ⟨⟨J', m', l', k'⟩, J, m, l, k⟩ := And.intro (clip up (bound e top)) (clip down (bound e.neg top'))
  refine ⟨-J, neg_mem m, J', m', by dsimp; clear * - l l' small b0; grind, ⟨?_, ?_⟩, (k.and k').mono fun p => .imp_left fun l => by simpa [neg_le] using l⟩
  · dsimp; clear * - l less b0; grind
  rintro v rfl window
  have w : Close.weight v = step v.1 * exp (-step v.1) := by rw [exp_neg, show step v.1 = log (pnorm v.1) from rfl, exp_log (mod_cast v.2.pos)]; rfl
  have w0 := Close.weight_nonneg v
  have close : |a - fdeg n * exp (-Y.pos σ) * (Close.weight v * classMean (fun y => θ (y * σ)) (Fr v))| ≤ ε / 2 * Close.weight v := by
    grw [← def_a, ← mul_sub, abs_mul, not_not.1 (mt (few v) (by linarith [abs_le.1 window])) θ σ e' top (s + 1) ((big v.2).trans (by simp)), abs_of_pos (by positivity),
      neg_le.1 near.1]
    exact le_of_eq (by field_simp)
  have inside : |fdeg n * exp (-Y.pos σ) * (Close.weight v * classMean (fun y => θ (y * σ)) (Fr v))| ≤ b := by
    have mean : |classMean (fun y => θ (y * σ)) (Fr v)| ≤ M := by
      simpa [classMean_eq] using norm_integral_le_of_norm_le_const (μ := Zeros.haar Y) (f := fun g => θ (g * Fr v * (g : Y)⁻¹ * σ)) (.of_forall fun _ => top _)
    grw [← mul_assoc, abs_mul, mean, abs_of_nonneg (by positivity), neg_le.1 near.1, w, show -step v.1 ≤ 1 + -L by linarith [abs_le.1 window], exp_add, ← def_b, ← y]; linarith
  rw [← w] at tiny; rw [← add_halves ε, add_mul]
  generalize fdeg n * exp (-Y.pos σ) * _ = f, ε / 2 * Close.weight v = E at close inside tiny ⊢
  dsimp; clear * - close inside tiny l; grind

end FormsAsCovers.Summit.Cover.Graphs
