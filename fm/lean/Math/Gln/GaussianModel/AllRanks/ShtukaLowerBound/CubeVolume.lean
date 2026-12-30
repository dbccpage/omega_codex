import Gln.GaussianModel.AllRanks.Volume.Defs
import Gln.GaussianModel.AllRanks.ShtukaLowerBound.SpanFlows
import Gln.GaussianModel.AllRanks.CountingFunctions.Statement

noncomputable section
namespace Grand.Lower
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Finset Grand.Count Grand.Volume Grand.Toric
open Chow (of)
open scoped Pointwise
variable {E β : Type} [AddCommGroup E] [Fintype β] {P Q : Val E → ℝ} {d : ℕ} {b s T Λ : ℝ}

def cube (e : β → E) : Val E → ℝ := ∑ j, seg (e j)

@[fun_prop] theorem isPolytope_cube (e : β → E) : IsPolytope (cube e) := by unfold cube; fun_prop
theorem cube_nonneg (e : β → E) : 0 ≤ cube e := sum_nonneg fun _ _ => seg_nonneg _

theorem vol_nsmul (Y : Numbers E d) (p : IsPolytope P) (t : ℕ) : vol Y (t • P) = t ^ d * vol Y P := by
  rw [Volume.vol, Volume.vol, Chow.of_nsmul p.toric, smul_pow, map_nsmul, nsmul_eq_mul, Nat.cast_pow, mul_div_assoc]

theorem vol_add_le (Y : Numbers E d) (p : IsPolytope P) (q : IsPolytope Q) (z : vol Y Q = 0) {t : ℕ} (one : 1 ≤ t) :
    t * vol Y (P + t • Q) ≤ t ^ d * vol Y (P + Q) := by
  simp only [Volume.vol, ← mul_div_assoc, Chow.of_add p.toric q.toric, Chow.of_add p.toric (q.nsmul t).toric, Chow.of_nsmul q.toric, add_pow, map_sum, mul_sum,
    ← nsmul_eq_mul', smul_pow, mul_smul_comm, map_nsmul]
  refine div_le_div_of_nonneg_right (sum_le_sum fun j m => ?_) (by positivity)
  obtain rfl | j0 := j.eq_zero_or_pos
  · simp [show Y.num (of Q ^ d) = 0 by simpa [Volume.vol, d.factorial_ne_zero] using z]
  have : 0 ≤ Y.num (of P ^ j * of Q ^ (d - j)) := by
    simpa using Y.prod_nonneg (s := univ) (F := Sum.elim (fun _ : Fin j => P) fun _ : Fin (d - j) => Q) ⟨.inl ⟨0, j0⟩, mem_univ _⟩ (by simp [p, q])
  rw [mem_range] at m
  simp only [nsmul_eq_mul, Nat.cast_pow]
  grw [← pow_le_pow_right₀ (Nat.one_le_cast.2 one : (1 : ℝ) ≤ t) (show d - j + 1 ≤ d by omega)]
  exact le_of_eq (by ring)

variable [Module ℚ E]

theorem digits_cube (e : β → E) : ∑ j, {0, e j} + points (cube e) = (2 : ℚ) • points (cube e) := by
  have : points (cube e) = ∑ j, points (seg (e j)) := by
    unfold cube
    induction (univ : Finset β) using Finset.cons_induction with
    | empty => simp
    | cons j s _ ih => rw [sum_cons, sum_cons, points_add (by fun_prop) (by fun_prop), ih]
  simp only [this, ← sum_add_distrib, digits_seg, smul_sum]

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k : SubField Ω} {I J : Type} {φ : Scaling k} {H : Count.Sizes k} {𝒰 : Ultrafilter I} {u : E → I → InvertibleMatrixClass Ω}

variable (k) in
def cubeSys (v : β → I → InvertibleMatrixClass Ω) (n : I) : Sys Ω := ∏ j, pairSys k (v j n)

theorem over_cubeSys (r : k.Rich) (v : β → I → InvertibleMatrixClass Ω) (n) : (cubeSys k v n).Over k ⊤ := .prod fun _ _ => over_pairSys r _

theorem size_cubeSys (r : k.Rich) (v : β → I → InvertibleMatrixClass Ω) (n) : (cubeSys k v n).size ≤ 2 ^ Fintype.card β * (cubeSys k v n).rank := by
  rw [cubeSys, ← card_univ]
  induction (univ : Finset β) using Finset.cons_induction with
  | empty => simp
  | cons j s _ ih =>
    have := (pairSys k (v j n)).rank_nonneg
    have : 0 ≤ (∏ j ∈ s, pairSys k (v j n)).size := rk_nonneg _
    grw [prod_cons, Sys.size_mul, Sys.rank_mul, (pairSys_spec r _).2, ih, card_cons]; exact le_of_eq (by ring)

def Close {I : Type} (c : I → Cost k) (l : Filter I) (X Y : I → Sys Ω) : Prop := ∃ (β : Type) (_ : Fintype β) (_ : β) (g g' : I → β → Auto Ω),
  (∀ n, Spans k (X n) fun b => (g n b).1) ∧ (∀ n, Spans k (Y n) fun b => (g' n b).1) ∧ ∀ b, Agree c l (fun n => matrixClass (g n b)) fun n => matrixClass (g' n b)

section
variable {c : I → Cost k} {l : Filter I} {X Y : I → Sys Ω}

omit [Complete Ω] in
theorem Close.pair {v w} (p : ∀ n, IsPair k (X n) (v n)) (q : ∀ n, IsPair k (Y n) (w n)) (h : Agree c l v w) : Close c l X Y := by
  choose a e s using p
  choose b f t using q
  exact ⟨Fin 2, _, 0, _, _, s, t, Fin.forall_fin_two.2 ⟨Agree.one, by simpa [e, f]⟩⟩

omit [Complete Ω] in
theorem Close.prod {α : Type*} {X Y : α → I → Sys Ω} (h : ∀ a, Close c l (X a) (Y a)) (s : Finset α) : Close c l (∏ a ∈ s, X a) (∏ a ∈ s, Y a) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨Unit, _, (), 1, 1, fun _ => spans_one, fun _ => spans_one, fun _ => Agree.one⟩
  | cons a s _ ih =>
    obtain ⟨β, _, b, f, f', p, p', u⟩ := h a
    obtain ⟨γ, _, b', g, g', q, q', v⟩ := ih
    choose σ _ s using fun n => (p n).mul (q n)
    choose τ _ t using fun n => (p' n).mul (q' n)
    rw [prod_cons, prod_cons]
    exact ⟨β × γ, _, (b, b'), fun n b => f n b.1 * Auto.copy (σ n) (g n b.2), fun n b => f' n b.1 * Auto.copy (τ n) (g' n b.2), s, t, fun b =>
      ((u b.1).comp (Y := fun n => matrixClass (g' n b.2)) (by simpa using v b.2)).trans (((u b.1).symm.trans (u _)).comp (by simpa using (v b.2).symm.trans (v _))).symm⟩

theorem Close.cost_sys_le_add_sum_graph (h : Close c l X Y) (r : k.Rich) : ∃ (β : Type) (_ : Fintype β) (z : β → I → InvertibleMatrixClass Ω), (∀ b, Agree c l (z b) 1) ∧
    ∀ (n) (h : Cost k), h.sys (X n) ≤ h.sys (Y n) + ∑ b, h (z b n).graph := by
  obtain ⟨β, _, b, g, g', p, q, a⟩ := h
  refine ⟨β, ‹_›, fun b n => matrixClass ((g' n b)⁻¹ * g n b), fun b => ((a b).symm.trans (a b)).ratio (by simpa using a b) .one, fun n h => ?_⟩
  simp only [((p n).cost_over_top_and_sys_eq_rels r (b := b) (Units.isUnit _)).2, ((q n).cost_over_top_and_sys_eq_rels r (b := b) (Units.isUnit _)).2, h.apply_graph_matrixClass]
  simpa using h.rels_comp (g := fun b => (g' n b).1) id fun b => ((g' n b)⁻¹ * g n b).1

end

theorem emb_div {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] (σ : SitedFieldEmbedding Ω Ω') (v w : InvertibleMatrixClass Ω) : InvertibleMatrixClass.emb σ (v / w) = InvertibleMatrixClass.emb σ v / InvertibleMatrixClass.emb σ w := by
  simp only [← InvertibleMatrixClass.map_toPartialFieldEmb]; exact InvertibleMatrixClass.map_div _ trivial trivial

def sumCost (H : Count.Sizes k) (T : ℝ) : Cost k := .sum H fun h => tiltedCostHeight h T rfl

omit [Complete Ω] in
theorem Agree.of_sum {l : Filter I} {v w} (a : ∀ h ∈ H, Agree (fun _ => tiltedCostHeight h T rfl) l v w) : Agree (fun _ => sumCost H T) l v w := by
  simpa only [sum_const_zero] using! tendsto_finsetSum H a

theorem IsPair.tilt_eq {X v} (p : IsPair k X v) (r : k.Rich) (l : 0 ≤ T) : H.tilt X T = sumCost H T v.graph :=
  sum_congr rfl fun h _ => by rw [← sys_tiltedCostHeight h l rfl, p.cost r]

variable [Exact k]

theorem within_cubeSys {v : β → I → InvertibleMatrixClass Ω} (h : ∀ j, ∀ h ∈ H, h.matrixSizes.Within 𝒰 (v j) b) (l : 0 ≤ T) (lt : #H * b < s) :
    H.Within 𝒰 (cubeSys k v) T (2 * (Fintype.card β * s)) := by
  simpa [Finset.prod_fn] using! Count.Sizes.Within.prod (A := univ) (fun j _ => within_pairSys (h j) l lt) l

variable [GaussianFoundations.Laurent.Products Ω] [Unbounded (𝒰 : Filter I)] (U : IsUnits φ H 𝒰 u) (𝓢 : Stable φ H 𝒰 d) (e : β → E) {W : I → Sys Ω}

theorem fills_cube : U.Fills 𝓢 (cubeSys k fun j => u (e j)) (∑ j, {0, e j}) := by
  simpa only [Finset.prod_fn] using! IsUnits.Fills.prod (s := univ) fun j => U.fills_pair 𝓢 (e j)

omit [GaussianFoundations.Laurent.Products Ω] [Unbounded (𝒰 : Filter I)] in
include U in
theorem bounded_cube : H.Bounded 𝒰 (cubeSys k fun j => u (e j)) := by
  simpa only [Finset.prod_fn] using! Count.Sizes.Bounded.prod (A := univ) fun j _ => U.bounded_pair (e j)

theorem fills_mul_box (w : U.Fills 𝓢 W (points (cube e))) (a : ℕ) :
    U.Fills 𝓢 (W * fun n => φ.box (cubeSys k (fun j => u (e j)) n) 0 a) (points (2 ^ a • cube e)) := by
  rw [show 2 ^ a • cube e = ((2 ^ a : ℚ) : ℝ) • cube e by ext; simp, points_smul (by positivity)]
  induction a with
  | zero => simpa [← Pi.one_def] using w
  | succ a ih =>
    convert ih.mul ((fills_cube U 𝓢 e).flow (t := 2 ^ a) (by positivity)) using 1
    · ext n; simp [φ.box_succ _ a.cast_nonneg, mul_assoc]
    · rw [← smul_add, add_comm (points _), digits_cube, smul_smul, pow_succ]

theorem exists_stable_vol (r : Rough φ H 𝒰 d (cubeSys k fun j => u (e j))) : ∃ 𝓢 : Stable φ H 𝒰 d, vol (U.numbers 𝓢) (cube e) = 1 := by
  refine r.exists_stable.imp fun 𝓢 h => ?_
  obtain ⟨l, ⟨-, h⟩, f, -⟩ := (h.and ((fills_cube U 𝓢 e).box r.bounded (isPolytope_cube e) (cube_nonneg e) (digits_cube e))).exists
  have := (f.hull_eq (isPolytope_cube e) two_pos.le).symm.trans (h 2 two_pos.le)
  grind

variable (β) in
theorem vol_cube_le (b : ℝ) : ∃ C, ∀ e : β → E, (∀ j, ∀ h ∈ H, h.matrixSizes.Within 𝒰 (u (e j)) b) → vol (U.numbers 𝓢) (cube e) ≤ C := by
  obtain ⟨C, C0, tail⟩ := 𝓢.tail
  obtain ⟨s, s0, lt⟩ := ((eventually_gt_atTop 0).and (eventually_gt_atTop (#H * b))).exists
  refine ⟨2 * C * (2 * C * (8 * Fintype.card β * s + 1)) ^ d, fun e size => ?_⟩
  obtain neg | pos := le_total (vol (U.numbers 𝓢) (cube e)) 0
  · exact neg.trans (by positivity)
  obtain ⟨W, w, c, small⟩ := U.exists_fills 𝓢 (isPolytope_cube e) (cube_nonneg e)
  obtain ⟨a, big⟩ := pow_unbounded_of_one_lt c one_lt_two
  have T0 : 0 < 2 ^ a * (2 * C * (8 * Fintype.card β * s + 1)) := by positivity
  have f := fills_mul_box U 𝓢 e w a
  have := tail _ _ (2 ^ a * (8 * Fintype.card β * s + 1)) ((2 ^ a) ^ d * vol (U.numbers 𝓢) (cube e)) T0 (by positivity) <| Eventually.and f.systems <| by
    filter_upwards [small _ T0, within_cubeSys size T0.le lt] with n x y
    grw [Pi.mul_apply, H.tilt_mul_le_two x.1 (φ.over_box y.1 ..) T0.le, H.tilt_box 𝓢.scales y.1 _ _ T0.le, zpow_zero, div_one, x.2, y.2, big.le, zpow_natCast]
    exact le_of_eq (by ring)
  rw [f.hull_eq (by fun_prop) (by positivity), vol_nsmul _ (by fun_prop), Nat.cast_pow, Nat.cast_two, min_self, mul_pow] at this
  generalize (2 * C * (8 * Fintype.card β * s + 1)) ^ d = K at this
  field_simp at this; linarith

theorem exists_vol_pos {γ : Type} [Fintype γ] (q : γ → E) (one : vol (U.numbers 𝓢) (cube q) = 1) (e : J → β → E) {N}
    (size : ∀ R j, ∀ h ∈ H, h.matrixSizes.Within 𝒰 (u (Sum.elim q (e R) j)) b)
    (gains : ∀ a : ℕ, ∃ R, ∀ᶠ n in 𝒰, H.Gains d N (φ.box (cubeSys k (fun j => u (e R j)) n) 0 a) (2 ^ a)) : ∃ R, 0 < vol (U.numbers 𝓢) (cube (e R)) := by
  obtain ⟨C, le⟩ := vol_cube_le (γ ⊕ β) U 𝓢 b
  obtain ⟨W, w, s, small⟩ := U.exists_fills 𝓢 (isPolytope_cube q) (cube_nonneg q)
  have s0 := (small 1 one_pos).nonneg zero_le_one
  obtain ⟨T, T0, eq⟩ : ∃ T > 0, 2 ^ N * (1 + (1 + 2 * s)) / T = 1 / 4 := ⟨4 * (2 ^ N * (1 + (1 + 2 * s))), by positivity, by field_simp⟩
  obtain ⟨a, big⟩ := pow_unbounded_of_one_lt (16 * T ^ d * C) one_lt_two
  refine (gains a).imp fun R gains => ?_
  obtain ⟨W', w', -⟩ := U.exists_fills 𝓢 (isPolytope_cube (e R)) (cube_nonneg _)
  have f := w.mul (fills_mul_box U 𝓢 _ w' a)
  rw [← points_add (by fun_prop) (by fun_prop), mul_left_comm] at f
  have o : Systems k 𝒰 (W * _) := w.systems.mul (gains.mono fun _ h => h.over)
  obtain ⟨B, κ, x, y⟩ := 𝓢.exists_reads₂ w.systems o
  have Λ0 : 0 < (2 ^ a : ℝ) ^ d / (4 * T ^ d) := by positivity
  have u := le_of_tendsto_of_tendsto (x.tendsto zero_le_one) ((((y.tendsto Λ0.le).div_const ((2 ^ a : ℝ) ^ d / (4 * T ^ d))).const_mul 2).add_const (1 / 2)) <| by
    filter_upwards [gains, (x.negligible.within T0.le one_pos).mul (small T T0) T0.le] with n g t
    have κ0 := x.pos n
    have := g.linear (Λ := κ n / (4 * T ^ d)) t.1 (by positivity) T0 κ0
    grw [t.2, eq, show κ n / (4 * T ^ d) * T ^ d / κ n = 1 / 4 by field_simp, div_mul_comm (κ n)] at this
    simp only [one_mul, Pi.mul_apply, mul_assoc, div_div, mul_comm (κ n)] at this ⊢; linarith
  grw [w.hull_eq (by fun_prop) zero_le_one, one, min_self, 𝓢.hull_le_mul_left o w'.systems Λ0.le, f.hull_eq (by fun_prop) Λ0.le, min_le_left] at u
  refine ((𝓢.hull_nonneg w'.systems zero_le_one).trans ((w'.hull_eq (by fun_prop) zero_le_one).trans_le (min_le_left ..))).lt_of_ne' fun z => ?_
  have v := vol_add_le _ (isPolytope_cube q) (isPolytope_cube _) z (Nat.one_le_two_pow (n := a))
  grw [show cube q + cube (e R) = cube (Sum.elim q (e R)) by simp [cube], le _ (size R), Nat.cast_pow, Nat.cast_two, ← le_div_iff₀' (by positivity)] at v
  grw [v] at u
  field_simp at u; linarith

theorem gains_of_vol_pos (pos : 0 < vol (U.numbers 𝓢) (cube e)) (d0 : d ≠ 0) {l : Filter J} {v : β → J → InvertibleMatrixClass Ω}
    (near : ∀ j, Agree (fun _ => sumCost H 1) (l.curry 𝒰) (v j ·.1) (u (e j) ·.2)) :
    ∃ N, ∀ a : ℕ, ∀ᶠ i in l, H.Gains d N (φ.box (cubeSys k v i) 0 a) (2 ^ a) := by
  have r := 𝓢.rich
  obtain ⟨W, w, s, small⟩ := U.exists_fills 𝓢 (isPolytope_cube e) (cube_nonneg e)
  have s0 := (small 1 one_pos).nonneg zero_le_one
  obtain ⟨C, C0, tail⟩ := 𝓢.tail
  obtain ⟨c, c0, big, inv⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop (C * (s + 2))).and
    ((tendsto_pow_atTop d0).inv_tendsto_atTop.eventually_le_const pos))).exists
  refine (gains_of_meter r d c0).imp fun N main a => ?_
  have pair (x : InvertibleMatrixClass Ω) (m : ℕ) := (isPair_pairSys r x).flow φ (2 ^ m)
  obtain ⟨γ, _, z, null, cost⟩ := (Close.prod (fun m => Close.prod (fun j => Close.pair (c := fun _ => sumCost H 1) (l := l.curry 𝒰)
    (fun n => pair (u (e j) n.2) m) (fun n => pair (v j n.1) m) <| squeeze_zero (fun _ => Cost.nonneg ..) (fun n => by
      grw [← emb_div, ← (pair _ m).tilt_eq r zero_le_one, H.tilt_flow' 𝓢.scales _ (by positivity) zero_le_one,
        H.tilt_mono _ (by positivity) (div_le_self zero_le_one (one_le_pow₀ one_le_two)), (isPair_pairSys r _).tilt_eq r zero_le_one])
      (mul_zero (2 ^ m : ℝ) ▸ Tendsto.const_mul (2 ^ m) (near j).symm)) univ) (range a)).cost_sys_le_add_sum_graph r
  simp only [Finset.prod_apply, ← map_prod, ← box_eq_prod] at cost
  have Λ0 : 0 < (2 ^ a / c) ^ d := by positivity
  have f := fills_mul_box U 𝓢 e w a
  have full := (f.hull_eq (by fun_prop) Λ0.le).trans <| min_eq_right <| by
    grw [vol_nsmul _ (by fun_prop), ← inv]; simp [div_eq_mul_inv, mul_pow]
  generalize eq : (2 ^ a / c) ^ d = Λ at Λ0 full
  have lim := tendsto_finsetSum univ fun b _ => (𝓢.tendsto_hull_mul (L := l) (Z := fun i n => pairSys k (z b (i, n))) (fun δ p =>
    (eventually_curry_iff.1 (Tendsto.eventually_le_const p (null b))).mono fun i h => h.mono fun n h =>
      ⟨over_pairSys r _, by simpa [(isPair_pairSys r _).tilt_eq r] using h⟩) w.systems Λ0.le).sub_const (𝓢.hull W Λ)
  filter_upwards [lim.eventually_le_const (u := c / 2 ^ a * Λ) (by simp only [sub_self, sum_const_zero]; positivity)] with i err
  have o := φ.over_box (over_cubeSys r v i) 0 a
  have sys : Systems k 𝒰 (W * fun _ => φ.box (cubeSys k v i) 0 a) := w.systems.mul (.of_forall fun _ => o)
  refine main H (fun X => 𝓢.hull (W * fun _ => X)) 1 _ _ (by simpa using 𝓢.isMeter w.systems) (fun X T Λ x one p => ?_) .one o (by positivity)
    ((H.tilt_one (by positivity)).trans_le c0.le) fun Λ' p le => ?_
  · have T0 : 0 < T := by linarith
    have := H.tilt_nonneg X T0.le
    grw [tail _ T _ Λ T0 p.le ((small T T0).mul (.of_forall fun _ => ⟨x, le_rfl⟩) T0.le), ← big]
    field_simp; nlinarith [show 0 ≤ (s + 1) * T * T ^ d + (2 + s * H.tilt X T) * Λ by positivity]
  grw [one_mul, ← le_div_iff₀ p, ← 𝓢.hull_div_anti sys p (le.trans_eq eq), le_div_iff₀ Λ0]
  obtain ⟨B, κ, reads⟩ := 𝓢.exists_reads (Sum.elim ![W, W * fun n => φ.box (cubeSys k (fun j => u (e j)) n) 0 a, W * fun _ => φ.box (cubeSys k v i) 0 a]
    fun b => (fun n => pairSys k (z b (i, n))) * W)
  have x := reads (.inl 0) w.systems
  have := le_of_tendsto_of_tendsto ((reads (.inl 1) f.systems).tendsto Λ0.le) (((reads (.inl 2) sys).tendsto Λ0.le).add <| tendsto_finsetSum univ fun b _ =>
    ((reads (.inr b) (.mul (.of_forall fun _ => over_pairSys r _) w.systems)).tendsto Λ0.le).sub (x.tendsto Λ0.le)) <| x.systems.mono fun n m => by
      have κ0 := x.pos n
      have e {X : Sys Ω} (x : X.Over k ⊤) := hull_mul_eq (M := B n * W n) r (mul_pos Λ0 κ0).le x m
      simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val, Pi.mul_apply, mul_comm (W n), mul_left_comm (B n), ← sub_div, ← sum_div, ← add_div,
        e (φ.over_box (over_cubeSys r ..) ..), e (over_pairSys r _), cost_sys_pairSys_eq_graph r, add_sub_cancel_left, add_assoc]
      gcongr; exact cost (i, n) _
  simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val] at this; linarith

end Grand.Lower
