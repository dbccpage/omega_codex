import Gln.GaussianModel.AllRanks.Volume.Units

noncomputable section

namespace Grand.Volume

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Variety _root_.Grand.Count Filter Topology Toric
open Lower (pairSys)
open scoped Pointwise

variable {E : Type} [AddCommGroup E] [Module ℚ E] {P : Val E → ℝ} {A B : Set E}

theorem points_smul {t : ℚ} (p : 0 < t) (P : Val E → ℝ) : points ((t : ℝ) • P) = t • points P := by
  ext; simp [Set.mem_smul_set_iff_inv_smul_mem₀ p.ne', mem_points, Pi.le_def, Val.map_rat, inv_mul_le_iff₀, p]

theorem digits_seg (ψ : E) : {0, ψ} + points (seg ψ) = (2 : ℚ) • points (seg ψ) := by
  refine Set.Subset.antisymm ?_ (Set.smul_set_subset_iff.2 fun _ m => ?_)
  · rw [← one_add_one_eq_two, (convex_points _).add_smul zero_le_one zero_le_one, one_smul]
    exact Set.add_subset_add_right (by simp [Set.insert_subset_iff, mem_points, seg_nonneg, lin_le_seg])
  obtain ⟨t, ⟨a, b⟩, rfl⟩ := mem_points_seg.1 m
  rcases le_total (2 * t) 1 with l | l
  · exact ⟨0, by simp, _, mem_points_seg.2 ⟨2 * t, ⟨by linarith, l⟩, rfl⟩, by module⟩
  · exact ⟨ψ, by simp, _, mem_points_seg.2 ⟨2 * t - 1, ⟨by linarith, by linarith⟩, rfl⟩, by module⟩

theorem exists_digits (p : IsPolytope P) (z : 0 ≤ P) : ∃ s : Finset E, 0 ∈ s ∧ ↑s + points P = (2 : ℚ) • points P := by
  classical
  obtain ⟨V, a, b⟩ := isPolytope_iff.1 p
  have ne : V.Nonempty := (b 0).imp fun _ h => h.1
  have n : (0 : ℚ) < V.card := by positivity
  have key : (V.card : ℚ)⁻¹ • points P + points P ⊆ (V.card : ℚ)⁻¹ • (V : Set E) + points P := by
    nth_rw 2 [← one_smul ℚ (points P)]
    rw [← (convex_points P).add_smul (by positivity) zero_le_one]
    refine Set.smul_set_subset_iff.2 fun ψ m => ?_
    obtain ⟨c, c0, t, rfl⟩ := Finset.mem_convexHull'.1 (points_eq a b ▸ m)
    obtain ⟨χ, m, l⟩ := Finset.exists_le_of_sum_le (f := fun _ => (V.card : ℚ)⁻¹) (g := c) ne (by simp [t, n.ne'])
    refine ⟨_, Set.smul_mem_smul_set m, _, (points_eq a b).ge (Finset.mem_convexHull'.2
      ⟨fun x => ((V.card : ℚ)⁻¹ + 1) * c x - if x = χ then (V.card : ℚ)⁻¹ else 0, fun x m => ?_, by simp [← Finset.mul_sum, t, m], rfl⟩), by simp [sub_smul, m, mul_smul, Finset.smul_sum]⟩
    have := mul_nonneg (inv_nonneg.2 n.le) (c0 x m)
    dsimp only; split_ifs with e; exacts [by subst e; linarith, by linarith [c0 x m]]
  have (j : ℕ) : ∃ s : Finset E, 0 ∈ s ∧ ↑s + points P = (j / V.card : ℚ) • points P + points P := by
    induction j with
    | zero => exact ⟨0, by simp [p.nonempty]⟩
    | succ j ih =>
      obtain ⟨s, o, e⟩ := ih
      refine ⟨s + (V.card : ℚ)⁻¹ • insert 0 V, by simpa using Finset.add_mem_add o (Finset.smul_mem_smul_finset (a := (V.card : ℚ)⁻¹) (V.mem_insert_self 0)), ?_⟩
      rw [Nat.cast_succ, add_div, (convex_points P).add_smul (by positivity) (by positivity), add_right_comm, ← e, add_right_comm, Finset.coe_add, add_assoc, add_assoc,
        Finset.coe_smul_finset, one_div, Finset.coe_insert]
      exact congrArg _ (Set.Subset.antisymm (by gcongr; exact Set.insert_subset (by simpa [mem_points]) a) (key.trans (by gcongr; simp)))
  rw [← one_add_one_eq_two, (convex_points _).add_smul zero_le_one zero_le_one]
  simpa [n.ne'] using this V.card

namespace IsUnits

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {I : Type} {φ : Scaling k} {H : Count.Sizes k} {𝒰 : Ultrafilter I}
  [Unbounded (𝒰 : Filter I)] {u : E → I → InvertibleMatrixClass Ω} {d : ℕ} (U : IsUnits φ H 𝒰 u) (𝓢 : Stable φ H 𝒰 d) {X Y : I → Sys Ω} {Λ : ℝ}

def Holds (X : I → Sys Ω) (A : Set E) : Prop := ∃ W, (∀ n, Rep k (X n) (W n)) ∧ 1 ≤ W ∧ (U.monos 𝓢).Fills W A

def Fills (X : I → Sys Ω) (A : Set E) : Prop := ∀ t : ℚ, 0 < t → U.Holds 𝓢 (fun n => φ.flow t (X n)) (t • A)

theorem holds_box (h : U.Fills 𝓢 X A) (w : H.Bounded 𝒰 X) (p : IsPolytope P) (z : 0 ≤ P) (e : A + points P = (2 : ℚ) • points P) :
    ∀ᶠ l in slow (𝒰 : Filter I), U.Holds 𝓢 (fun n => φ.box (X n) (-l n) 0) (points P) := by
  obtain ⟨V, rep, one, fill, apart⟩ : ∃ V : ℕ → I → Finset (Op Ω), (∀ j n, Rep k (φ.flow (2 ^ (-(j + 1 : ℕ) : ℤ)) (X n)) (V j n)) ∧ (∀ j, 1 ≤ V j) ∧
      (∀ j, (U.monos 𝓢).Fills (V j) (((2 : ℚ) ^ (j + 1))⁻¹ • A)) ∧ Pairwise fun i j => Apt (V i) (V j) := by
    choose V r o f using fun j : ℕ => h (2 ^ (j + 1))⁻¹ (by positivity)
    choose g s _ using fun n => QuaternionForms.exists_separate_copies (fun j => ((↑) : V j n → Op Ω)) ()
    exact ⟨fun j => (g · j) • V j, fun j n => by rw [zpow_neg, zpow_natCast]; simpa using (r j n).copy _, fun j => one_le_copy (o j) _, fun j => (f j).copy _,
      fun i j ne => ⟨fun n => Finset.forall_mem_image.2 fun x a => Finset.forall_mem_image.2 fun y b => ((((s n).pairwise ne).apply ⟨x, a⟩).symm.apply ⟨y, b⟩).symm⟩⟩
  let W a c := ((List.range' a c).map V).prod
  have succ a c : W a (c + 1) = W a c * V (a + c) := by simp [W, List.range'_concat]
  have apt {a c N} (h : ∀ j, a ≤ j → j < a + c → Apt (V j) N) : Apt (W a c) N :=
    List.prod_induction (Apt · N) (fun _ _ => .mul) .one (List.forall_mem_map.2 (by simpa using h))
  have last a c : Apt (W a c) (V (a + c)) := apt fun _ _ l => apart l.ne
  have ones a c : 1 ≤ W a c := List.prod_induction (1 ≤ ·) (fun _ _ h k => h.trans (le_mul_of_one k _)) le_rfl (List.forall_mem_map.2 fun _ _ => one _)
  have reps (a c : ℕ) n : Rep k (φ.box (X n) (-(a + c : ℕ)) (-a)) (W a c n) := by
    induction c with
    | zero => simpa [W] using Rep.one
    | succ c ih =>
      rw [succ, ← φ.box_mul_box (b := -(a + c + 1 : ℕ) + 1) _ (by omega) (by omega), ← add_assoc, φ.box_succ _ le_rfl, φ.box_self, one_mul, mul_comm]
      convert ih.mul (rep _ n) ((last a c).1 n) using 3; omega
  have fills m : ∃ S, (U.monos 𝓢).Fills (W 0 m) S ∧ S + ((2 : ℚ) ^ m)⁻¹ • points P = points P := by
    induction m with
    | zero => exact ⟨0, .one, by simp⟩
    | succ m ih =>
      obtain ⟨S, f, s⟩ := ih
      exact ⟨_, succ 0 m ▸ f.mul (fill _) (last ..), by rw [zero_add, add_assoc, ← smul_add, e, smul_smul, pow_succ, mul_inv, inv_mul_cancel_right₀ two_ne_zero, s]⟩
  choose S fills sum using fills
  obtain ⟨s, -, small⟩ := w.exists_slow_box 𝓢.scales
  filter_upwards [small, slow_tendsto] with l small big
  have split m : ∀ᶠ n in 𝒰, W 0 (l n) n = W 0 m n * W m (l n - m) n := (big.eventually_ge_atTop m).mono fun n le => by
    rw [← Pi.mul_apply, ← List.prod_append, ← List.map_append]; nth_rw 2 [← zero_add m]; rw [List.range'_append_1, Nat.add_sub_cancel' le]
  refine ⟨fun n => W 0 (l n) n, fun n => by simpa using reps 0 (l n) n, fun n => ones _ _ n, .of_small (fun ψ mem a mono => .of_small ?_) ?_⟩
  · choose x left y right eq using fun m => (sum m).ge mem
    choose χ right scale using right
    dsimp only at eq scale
    choose b mb c using fun m => (U.monos 𝓢).exists_mono_separatedFamilies_single (y m) fun n => W 0 (l n) n
    choose b' agree same using id mb
    obtain ⟨s, size⟩ := U.exists_size 𝓢 p
    refine (tendsto_small 𝓢 (l := atTop) (Z := fun m => 1 ⊔ single (b m)) (Y := fun m n => pairSys k (matrixClass (b' m n)))
      (fun m n => by rw [← same m]; exact rep_pairSys k (b' m n)) (by simp) fun δ q => ?_).frequently (.of_forall fun m => ⟨1, ?_⟩)
    · filter_upwards [((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_div_atTop (H.card * s)).eventually_lt_const q] with m lt
      exact within_pairSys (fun h i => (agree m h i).within (scale m ▸ size _ (right m) (2 ^ m)⁻¹ (by positivity) h i)) zero_le_one (lt.trans_eq' (by push_cast; ring))
    obtain ⟨a', ma, c'⟩ := (U.monos 𝓢).exists_mono_separatedFamilies_single (x m) (single (b m))
    rw [one_smul, mul_sup']
    have sub : (counter 𝓢).Sub (W 0 m) fun n => W 0 (l n) n := .of_span ((split m).mono fun n e => by rw [e]; exact finsetSpan_mono (le_mul_of_one (ones m _) (W 0 m) n))
    refine ⟨(Apt.one.sup (c m)).symm, ((U.monos 𝓢).sub mono (eq m ▸ (U.monos 𝓢).mul ma (mb m))).trans ?_⟩
    rw [map_mul]
    exact ((((fills m).2 _ (left m) _ ma).trans sub).mul_right c' (c m).symm).trans (.of_le le_sup_right)
  · refine (tendsto_small 𝓢 (l := atTop) (Z := fun m n => W m (l n - m) n) (fun m n => reps _ _ n) (fun _ n => ones _ _ n) fun δ q => ?_).frequently (.of_forall fun m =>
      ⟨_, (fills m).1.mono ((Set.subset_add_left _ (Set.zero_mem_smul_set (by simpa [mem_points]))).trans (sum m).le),
        ⟨fun n => (apt fun _ _ _ => (apt fun _ _ _ => apart (by omega)).symm).1 n⟩, .of_span ((split m).mono fun _ e => e ▸ le_rfl)⟩)
    filter_upwards [(tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).eventually (eventually_mul_zpow_le s q)] with m le
    exact ((small (-m) 1 one_pos).mono le).congr ((big.eventually_ge_atTop m).mono fun n le => by rw [Nat.add_sub_cancel' le])

theorem fills_one : U.Fills 𝓢 1 0 := fun _ _ => ⟨1, by simpa using fun _ => .one, le_rfl, by simpa using .one⟩

theorem fills_row {β : Type} [Fintype β] {ψ : β → E} {a : β → I → Auto Ω} (p : ∀ b, U.Agrees (ψ b) (a b)) {o} (e : a o = 1)
    (r : ∀ n, Rep k (X n) (.image (fun b => ofMap (a b n).1) .univ)) : U.Fills 𝓢 X (.range ψ) := fun t z => by
  have f := Monos.Fills.finsetSup (𝓜 := U.monos 𝓢) (s := .univ) fun b _ => .of_mono ⟨_, (p b).flow 𝓢 z, rfl⟩
  rw [show ⋃ i ∈ Finset.univ, {t • ψ i} = t • Set.range ψ by ext; simp [Set.mem_smul_set]] at f
  refine ⟨_, fun n => ?_, ?_, f⟩
  swap; · exact Finset.le_sup_of_le (Finset.mem_univ o) fun n => Finset.one_subset.2 (by simp [e])
  convert (show Rep k (φ.flow t (X n)) _ from (r n).map (φ.emb t) fun _ => φ.emb_const t) using 1
  ext; simp [ofMap_hom, eq_comm]

theorem fills_pair (ψ : E) : U.Fills 𝓢 (fun n => pairSys k (u ψ n)) {0, ψ} := by
  convert U.fills_row 𝓢 (ψ := ![0, ψ]) (a := ![1, _]) (o := 0) (Fin.forall_fin_two.2 ⟨U.agrees_one, U.agrees_rep ψ⟩) rfl fun n => ?_
  · simp [Set.pair_comm]
  · convert rep_pairSys k (u ψ n).rep; simp; ext; simp [eq_comm, or_comm]

omit [Products Ω] [Unbounded (𝒰 : Filter I)] in
include U in
theorem bounded_pair (ψ : E) : H.Bounded 𝒰 fun n => pairSys k (u ψ n) :=
  have ⟨_, l⟩ := (H.eventually_all.2 fun _ m => let ⟨s, w⟩ := U.bounded m ψ; (eventually_ge_atTop s).mono fun _ => w.mono).exists
  ⟨_, fun _ p => within_pairSys l p.le (lt_add_one _)⟩

omit [Products Ω] [Unbounded (𝒰 : Filter I)] in
theorem bounded_row {β : Type} [Fintype β] {ψ : β → E} {a : β → I → Auto Ω} (p : ∀ b, U.Agrees (ψ b) (a b)) (o : β)
    (r : ∀ n, Lower.Spans k (X n) fun b => (a b n).1) : H.Bounded 𝒰 X := by
  obtain ⟨s, l⟩ := (eventually_all.2 fun b => H.eventually_all.2 fun h m =>
    let ⟨s, w⟩ := U.bounded m (ψ b); (eventually_ge_atTop s).mono fun _ => ((p b h m).within w).mono).exists
  refine ⟨∑ _ : β, (H.card * s + 1), fun T z => ?_⟩
  filter_upwards [eventually_all.2 fun b => eventually_tiltHt_le (l b) z.le (lt_add_one _)] with n l
  refine ⟨((r n).cost_over_top_and_sys_eq_rels (Exact.rich k) (a o n).isUnit).1, (tilt_le_of_spans (r n) (a o n).isUnit z.le).trans (Finset.sum_le_sum fun b _ => ?_)⟩
  simpa only [← tiltedCostHeight_eq z.le, Lower.Cost.apply_graph_matrixClass] using l b

variable {U 𝓢}

namespace Fills

theorem holds (h : U.Fills 𝓢 X A) : U.Holds 𝓢 X A := by simpa using h 1 one_pos

theorem systems (h : U.Fills 𝓢 X A) : Systems k 𝒰 X := have ⟨_, r, o, _⟩ := h.holds; .of_forall fun n => (r n).over (Finset.one_subset.1 (o n))

theorem flow (h : U.Fills 𝓢 X A) {t : ℚ} (p : 0 < t) : U.Fills 𝓢 (fun n => φ.flow t (X n)) (t • A) := fun s q => by
  simpa [φ.flow_flow, p, q, smul_smul] using h _ (mul_pos q p)

theorem mul (h : U.Fills 𝓢 X A) (j : U.Fills 𝓢 Y B) : U.Fills 𝓢 (X * Y) (A + B) := fun t p =>
  have ⟨V, r, o, f⟩ := h t p
  have ⟨W, s, e, l⟩ := j t p
  have ⟨g, a⟩ := exists_separatedFamilies_smul W V
  ⟨V * g • W, fun n => by simpa using (r n).mul ((s n).copy _) (a.symm.1 n), o.trans (le_mul_of_one (one_le_copy e g) _), smul_add t A B ▸ f.mul (l.copy g) a.symm⟩

theorem prod {β : Type*} {s : Finset β} {X : β → I → Sys Ω} {A : β → Set E} (h : ∀ b, U.Fills 𝓢 (X b) (A b)) : U.Fills 𝓢 (∏ b ∈ s, X b) (∑ b ∈ s, A b) := by
  induction s using Finset.cons_induction with
  | empty => exact U.fills_one 𝓢
  | cons b s _ ih => rw [Finset.prod_cons, Finset.sum_cons]; exact (h b).mul ih

theorem box (h : U.Fills 𝓢 X A) (w : H.Bounded 𝒰 X) (p : IsPolytope P) (z : 0 ≤ P) (e : A + points P = (2 : ℚ) • points P) : ∀ᶠ l in slow (𝒰 : Filter I),
    U.Fills 𝓢 (fun n => φ.box (X n) (-l n) 0) (points P) ∧ H.Bounded 𝒰 fun n => φ.box (X n) (-l n) 0 := by
  obtain ⟨s, -, small⟩ := w.exists_slow_box 𝓢.scales
  refine .and (eventually_countable_forall.2 fun t => eventually_imp_distrib_left.2 fun q => ?_) (small.mono fun _ h => ⟨_, h 0⟩)
  have q' : (0 : ℝ) < t := mod_cast q
  filter_upwards [U.holds_box 𝓢 (h.flow q) (w.flow 𝓢.scales q') (p.ratCast_smul q.le) (smul_nonneg q'.le z) (by rw [points_smul q, ← smul_add, e, smul_comm])] with l h
  simpa only [points_smul q, Scaling.box, map_prod, φ.flow_flow q' (zpow_pos two_pos _), φ.flow_flow (zpow_pos two_pos _) q', mul_comm] using h

theorem hull_le (h : U.Fills 𝓢 X A) (j : U.Fills 𝓢 Y B) (l : A ⊆ B) (p : 0 < Λ) : 𝓢.hull X Λ ≤ 𝓢.hull Y Λ := by
  obtain ⟨V, r, o, f⟩ := h.holds
  obtain ⟨W, s, e, g⟩ := j.holds
  grw [← tail_eq 𝓢 r o p, ← tail_eq 𝓢 s e p, (f.sub g l).le.tail_le p]

end Fills

variable (U 𝓢)

theorem exists_fills (p : IsPolytope P) (z : 0 ≤ P) : ∃ X, U.Fills 𝓢 X (points P) ∧ H.Bounded 𝒰 X := by
  obtain ⟨s, o, e⟩ := exists_digits p z
  have (ψ : s) : ∃ a, U.Agrees ψ a ∧ (ψ.1 = 0 → a = 1) := by
    by_cases e : ψ.1 = 0; exacts [⟨1, e ▸ U.agrees_one, by simp⟩, ⟨_, U.agrees_rep ψ, by simp [e]⟩]
  choose a agree one using this
  have : Nonempty s := ⟨0, o⟩
  choose X r using fun n => Lower.exists_spans (Exact.rich k) fun b => (a b n).1
  exact ⟨_, ((U.fills_row 𝓢 agree (one ⟨0, o⟩ rfl) fun n => .of_spans (r n)).box (U.bounded_row agree ⟨0, o⟩ r) p z (by simpa using e)).exists.choose_spec⟩

theorem filled : (U.monos 𝓢).Filled d where
  fill {P} p := by
    obtain ⟨ψ, m⟩ := p.nonempty
    obtain ⟨X, f, w⟩ := U.exists_fills 𝓢 (p.sub_lin ψ) (sub_nonneg.2 m)
    have key (t : ℕ) (z : 0 < t) : ∃ W, (U.monos 𝓢).Fills W (points (t • P)) ∧ (∀ n, tail (Op k.lin) 1 (W n) = 1) ∧ ∀ n, Rep k (φ.flow t (X n)) (W n) := by
      obtain ⟨W, r, o, f⟩ := f t (mod_cast z)
      have i n := (u (t • ψ) n).rep.isUnit.map ofMap
      refine ⟨_, by convert f.mono_mul ⟨_, U.agrees_rep (t • ψ), rfl⟩; rw [← points_smul (mod_cast z), ← points_lin, ← points_add (by fun_prop) (by fun_prop)]; congr; ext; simp; ring,
        fun n => ?_, fun n => by simpa [Finset.singleton_mul] using (r n).unit_mul (i n)⟩
      exact (tail_one_eq (Submodule.subset_span (le_mul_of_one o _ n (Finset.mem_singleton_self _))) fun _ _ => (i n).dvd).trans (isUnit_iff_rank.1 (i n))
    obtain ⟨W, f, o, r⟩ := key 1 one_pos
    obtain ⟨W', f', o', r'⟩ := key 2 two_pos
    simp only [one_smul, Nat.cast_one, φ.flow_one] at f r
    refine ⟨W, f, ⟨o, X, w, r⟩, W', f', fun Λ z => ?_⟩
    simp only [counter, stableTail_eq 𝓢 r z, stableTail_eq 𝓢 r' (show 0 < 2 ^ d * Λ by positivity), share_eq_one o, share_eq_one o', Nat.cast_ofNat, 𝓢.flow w.systems z.le]
    field_simp
  near {R} r := by
    obtain ⟨X, f, w⟩ := U.exists_fills 𝓢 (r.sup .zero) le_sup_right
    choose W r o f using fun m : ℕ => f (2 ^ m)⁻¹ (by positivity)
    refine (tendsto_small 𝓢 (l := atTop) r o fun δ z => ?_).frequently (.of_forall fun m => ⟨m, fun Q l ψ mem => (f m).2 ψ ?_⟩)
    · simpa using (tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).eventually (w.eventually_flow 𝓢.scales one_pos z)
    · rw [Set.mem_inv_smul_set_iff₀ (by positivity), mem_points]
      norm_cast; grw [map_nsmul, mem_points.1 mem, l, ← le_sup_left]

@[irreducible] def numbers : Numbers E d := (U.filled 𝓢).exists_numbers.choose

theorem hasMult {W} (p : IsPolytope P) (f : (U.monos 𝓢).Fills W (points P)) : (counter 𝓢).HasMult W (vol (U.numbers 𝓢) P) := by
  unfold numbers; exact (U.filled 𝓢).exists_numbers.choose_spec P W p f

variable {U 𝓢} in
theorem Fills.hull_eq (h : U.Fills 𝓢 X (points P)) (p : IsPolytope P) (z : 0 ≤ Λ) : 𝓢.hull X Λ = min (vol (U.numbers 𝓢) P) Λ := by
  obtain ⟨W, r, o, f⟩ := h.holds
  obtain rfl | z := z.eq_or_lt
  · rw [𝓢.hull_zero h.systems, min_eq_right (U.hasMult 𝓢 p f).nonneg]
  · rw [← tail_eq 𝓢 r o z, U.hasMult 𝓢 p f Λ z]

end IsUnits

end Grand.Volume
