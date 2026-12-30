import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Slices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.EvenSites
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.ImagesCokernels

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Long
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes GenericFibreTheory.Rational Finset Filter Topology Real ZeroObject Transport
open Transport.Frame hiding IsLimit exists_light exists_slices
open FormsAsCovers.Summit.Model (dim reach)
open FormsAsCovers.Summit.Model.Over (Kernels)
open FormsAsCovers.Language.Thick (coh)
open FormsAsCovers.Tests.Mods (Avoids)
open Grand.Limit (Divisors IsConvex)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {h g v Z : Deg H} {E : Y.Cx H} {D : Set (P → ℝ)} {c C K : ℝ} {γ : Equiv.Perm GaussianFoundations.Site}

theorem thin_le_thin (nef : h ∈ (Y.all.rich H).nef) (c : IsConvex (g - v).1) (dom : Dom (Y.all.rich H) ((1 : ℝ) • h) (g - v)) :
    thin (injective Y H) h v E ≤ (1 + cost d 1) * thin (injective Y H) h g E :=
  let ⟨z, m, u⟩ := Y.exists_central c
  have i : Y.all.of (g - v) z ∈ injective Y H := ⟨_, _, m, u, rfl⟩
  thin_mono nef dom (Tests.Filtration.of_mem ..) (fun _ j => ⟨mul_mem_injective i j, mul_mem_injective j i⟩) (by module) E

theorem along_eq_zero [NeZero d] (am : IsAmple (Y.all.rich H) h) (pos : 0 ≤ Z.1) : along h Z E ≤ 0 ↔ Avoids ((Y.all.cox H).form Z) E.obj := by
  obtain ⟨C, all⟩ := exists_frame d
  obtain ⟨σ, f⟩ := all Y Y.Cᵐᵒᵖ am
  have e := size_res h ((Y.all.cox H).form Z) E; have := f.one_le
  rw [show ((Y.all.cox H).form Z).x = Y.all.of Z 1 from ite_eq_left pos, Tests.Cox.form_g] at e
  rw [Tests.Mods.avoids_iff, ← FinPart.isZero_iff (A := Tests.Mods.res _ E), ← σ.mass_eq_zero, along, ← e, ← (σ.mass_nonneg _).ge_iff_eq']
  exact ⟨fun l => by grw [f.mass_le, l, mul_zero], fun l => by grw [f.le_mass, l, mul_zero]⟩

structure Lifts (v : Deg H) (s : Y.flat.Ring) (u : ℕ × ℕ × ℕ → Y.Ring) : Prop where
  mem : s ∈ Y.flat.all.sec v
  terms (q) : u q ∈ Y.all.sec v
  eq : Y.flat.fn s = Y.seq u

theorem Lifts.one (pos : 0 ≤ Z.1) : Lifts (Y := Y) Z 1 1 := ⟨Y.flat.all.one pos, fun _ => Y.all.one pos, by simp⟩

structure Traces (h : Deg H) (c : ℝ) (F : Y.flat.Cx H) (E : Y.Cx H) : Prop where
  small : size h F ≤ c * size h E
  thin ⦃θ δ : ℝ⦄ ⦃v g : Deg H⦄ : θ ∈ Set.Icc 0 1 → 0 < δ → IsConvex v.1 → IsConvex (g - (v + δ • (convex P).polar H)).1 → Dom (Y.all.rich H) (θ • h) g →
    thin (injective Y.flat H) h v F ≤ c * (thin (injective Y H) h g E + θ * size h E)
  terms ⦃θ : ℝ⦄ ⦃v s u r⦄ : θ ∈ Set.Icc 0 1 → Dom (Y.all.rich H) (θ • h) v → Lifts v s u → (∀ q, loss h v (Y.all.of v (u q)) E ≤ r) →
    loss h v (Y.flat.all.of v s) F ≤ c * (r + θ * size h E)
  avoids ⦃Z : Deg H⦄ : 0 ≤ Z.1 → IsConvex Z.1 → Dom (Y.all.rich H) ((1 : ℝ) • h) Z → Avoids ((Y.all.cox H).form Z) E.obj → Avoids ((Y.flat.all.cox H).form Z) F.obj

set_option maxHeartbeats 1200000 in
theorem IsLimit.exists_fine [NeZero d] {Q} (lim : IsLimit (Y.all.rich H) (translatedDefects Y H γ D) h (26 * K) c E Q) (big : X.IsBig H) (am : IsAmple (Y.all.rich H) h) (t : IsThick E)
    {T} (defect : ∀ δ ∈ translatedDefects Y H γ D, IsDefect T δ) (nonneg : ∀ Z ∈ D, 0 ≤ Z) (l : d + 1 ≤ K) :
    ∃ F : Y.flat.Cx H, IsFine D (K • h) F ∧ (∀ a, Dom (Y.all.rich H) (K • h) a → F.obj.chi a = Q a) ∧ Traces h ((d + 1) * (3 + cost d 1) * c) F E := by
  obtain ⟨_, _, x, k, lim⟩ := lim
  choose w light F below neat spares same using fun n => exists_light defect (k n).1 (k n).2.1 (k n).2.2
  simp only [← same] at lim; clear k same
  have K0 : 0 < K := d.cast_add_one_pos.trans_le l
  have c0 := (below 0).nonneg; have w0 n := (below n).pos; have := size_nonneg h E; have := slope_pos d
  obtain ⟨ε, ε0, lt, zero⟩ : ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧ (∀ n : ℕ, x * (1 / (n + 1)) < ε n) ∧ Tendsto (fun q => ε q.1) tripleUltrafilter.1 (𝓝 0) :=
    ⟨fun n => (|x| + 1) * (1 / (n + 1)), fun _ => by positivity, fun _ => by beta_reduce; gcongr; linarith [le_abs_self x],
      (tendsto_of_le (c := |x| + 1) fun _ => (abs_of_pos (by positivity)).le).comp tendsto_stage⟩
  have bound {K a} (m : Dom (Y.all.rich H) (K • h) a) n : w n * len ((coh 0 (F n)).obj a) ≤ cost d K * (c * size h E) := by
    have := w0 n; have := cost_twist_constant_pos d K; grw [len_le_row, row_le am.nef m, mul_left_comm, (below n).size]
  have wide {a} (m : Dom (Y.all.rich H) (K • h) a) := m.of_le (y := 26 * K) am.nef (by linarith)
  choose M multiple _ even using fun n => exists_scaled (fun a => (elen_turn_obj (γ := γ)).trans_ne (finite_rowsOf (F n) a)) (w0 n).le (light n)
  have m n : Scales (w n) (F n) (M n) := ⟨(w0 n).le, isMultiple_turn (multiple n), fun _ => QuaternionForms.Rk_ne_top Module.Finite.fg_top _⟩
  have near n a (i : Dom (Y.all.rich H) (K • h) a) : w n * irreg (F n) a ≤ ε n ∧ NearEven (M n) a ⌈cost d K * (c * size h E) + 1⌉₊ (ε n) := by
    have p := div_pos (ε0 n) (w0 n); have := w0 n
    refine ⟨((le_div_iff₀' (w0 n)).1 (neat n (wide i)).1).trans (lt n).le, mul_div_cancel₀ (ε n) (w0 n).ne' ▸
      even n p.le (nearEven_of_lt ?_ ((elen_turn_obj.trans (length_gradedPoints_obj ..)).trans_le (ENNReal.ofReal_le_natCast.2 (Nat.le_ceil _)))) ?_⟩
    · exact ((defect _ (.inl rfl)).ofReal ..).trans_lt ((ENNReal.ofReal_lt_ofReal_iff p).2 (((neat n (wide i)).2 _ (.inl rfl)).trans_lt (by gcongr; exact lt n)))
    · grw [(Nat.ceil_lt_add_one (len_nonneg _)).le, mul_add_one, bound i, light n, ← Nat.le_ceil]
  obtain ⟨L⟩ := Model.Over.nonempty_flat (M := fun q => M q.1) big (fun a => let ⟨K, i⟩ := (am.eventually a).exists
    ⟨_, fun q => (ENNReal.ofReal_toReal ((m _).3 a)).ge.trans (ENNReal.ofReal_le_natCast.2 ((((m _).dim_eq a).trans_le (bound i _)).trans (Nat.le_ceil _)))⟩)
    (areThick am t (fun _ => m _) (fun _ => below _) (fun _ => (ε0 _).le) zero fun q a i => near q.1 a (i.of_le am.nef l))
  obtain ⟨R⟩ := L.rounding (am.smul K0) fun 𝔸 _ a i => by
    have k n := (m n).gap_le fun p l => (neat n ((i p l).congr (smul_smul ..) rfl)).1
    refine squeeze_zero (fun _ => (k _).1) (fun q => (k _).2.trans ?_) (mul_zero (defectConstantCost d) ▸ zero.const_mul _)
    rw [mul_left_comm, mul_div_cancel₀ _ (w0 _).ne']; exact mul_le_mul_of_nonneg_left (lt _).le (by unfold defectConstantCost; positivity)
  have kernels θ (i : θ ∈ Set.Ioc (0 : ℝ) 1) n (j : n ∈ range (d + 1)) : Kernels L.mod (n • h) ((θ / 2) • h) (c * (thinAt h θ E + θ * size h E)) := by
    obtain ⟨δ, δ0, nef⟩ := id am
    have p := half_pos i.1
    refine kernels_flat L (fun _ => (ε0 _).le) zero (fun q => (near q.1 _ (dom_row (v := 0) am.nef j l (.zero (by simpa using am.nef))).1).2) big (mul_pos p δ0)
      (am.smul p).nef fun q => ((m _).kernels (below _) i.1.le i.2 (.refl (am.smul i.1).nef) j).1.anti ((m _).3 _) ?_
    rw [show θ • h - ((θ / 2) • h + (θ / 2 * δ) • (convex P).polar H) = (θ / 2) • (h - δ • (convex P).polar H) by module]
    exact (Y.all.rich H).nef.smul_mem p.le nef
  have total {f : ℕ → ℝ} {y} (l : ∀ n ∈ range (d + 1), f n ≤ y) : ∑ n ∈ range (d + 1), f n ≤ (d + 1) * y := by simpa using sum_le_card_nsmul _ _ _ l
  have small : size h R.cx ≤ (d + 1) * (c * size h E) := (size_eq_sum ..).trans_le <| total fun n j =>
    (R.row_eq (dom_row (v := 0) am.nef j l (.zero (by simpa using am.nef))).1).trans_le <| le_of_tendsto' (L.tendsto_dim _) fun q => by
      have := w0 q.1
      grw [(m _).dim_eq, len_le_row, ← (below q.1).size, size_eq_sum, ← single_le_sum (fun _ _ => Tests.Mods.row_nonneg) j]
  have lost {n v} (j : n ∈ range (d + 1)) (dom : Dom (Y.all.rich H) ((1 : ℝ) • h) v) s :
      lossAt (n • h) (n • h + v) (Y.flat.all.of v s) R.cx = dim L.mod (n • h) + dim L.mod (n • h + v) - 2 * reach L.mod (n • h) (n • h + v) s := by
    obtain ⟨a, b⟩ := dom_row am.nef j l dom
    rw [R.lossAt_eq a b, reach, add_sub_cancel_left, ← gauge_eq, ← erank_eq]; rfl
  have terms {v s u r} (dom : Dom (Y.all.rich H) ((1 : ℝ) • h) v) (e : Lifts v s u) (le : ∀ n q, w n * loss h v (Y.all.of v (u q)) (F n) ≤ r) :
      loss h v (Y.flat.all.of v s) R.cx ≤ (d + 1) * r := (loss_eq_sum ..).trans_le <| total fun n j => by
    rw [← add_sub_cancel_left (n • h) v] at e
    rw [lost j dom, L.reach_mod e.1, e.3]
    exact le_of_tendsto' (((L.tendsto_dim _).add (L.tendsto_dim _)).sub ((L.tendsto_reach e.2).const_mul 2)) fun q => ((m _).loss_le j v _).trans (le _ q)
  have c1 := cost_twist_constant_pos d 1
  refine ⟨R.cx, ⟨R.regular fun _ => id, R.isThick am l fun η p => ?_, R.isOver (fun a i => isOver_flat L (fun _ => (ε0 _).le) zero fun q => (near q.1 a i).2) ?_⟩,
    fun a i => ?_, ?_, fun θ δ v g i δ0 cv cg dom => ?_, fun θ v s u r i dom e le => ?_, fun Z pos cZ dom a => ?_⟩
  · have two : Tendsto (fun θ : ℝ => 2 * θ) (𝓝[>] 0) (𝓝[>] 0) := by simpa using TendstoNhdsWithinIoi.const_mul (two_pos (α := ℝ)) (tendsto_id (x := 𝓝[>] (0 : ℝ)))
    filter_upwards [two.eventually (Ioc_mem_nhdsGT one_pos), two.eventually ((((t.tendsto am.nef).add
      ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const (size h E))).const_mul c).eventually_le_const (u := η) (by simpa))] with θ i le n j
    simpa only [mul_div_cancel_left₀ θ two_ne_zero] using (kernels _ i n j).mono le
  · intro Z mem a i b _ e
    obtain ⟨g, rfl⟩ := (Equiv.addLeft a).surjective b
    obtain rfl : Z = g.1 := add_left_cancel e
    have one := nonneg _ mem
    rw [← add_sub_cancel_left a g] at one
    refine (L.reach_mod (Y.flat.all.one one)).trans ?_
    rw [map_one, ← map_one Y.seq]
    refine tendsto_nhds_unique (L.tendsto_reach (s := 1) fun _ => Y.all.one one) (squeeze_zero (fun _ => Model.reach_nonneg) (fun q => ?_) zero)
    rw [(m _).reach_eq, add_sub_cancel_left, ← stray_support]
    exact ((le_div_iff₀' (w0 _)).1 ((neat _ (wide i)).2 _ (.inr ⟨g, mem, rfl⟩))).trans (lt _).le
  · rw [R.chi_eq i, eq_comm, ← sub_eq_zero]
    refine tendsto_nhds_unique (((tendsto_pi_nhds.1 lim a).comp tendsto_stage).sub (L.tendsto_dim a)) (squeeze_zero_norm (fun q => ?_) zero)
    have := w0 q.1
    change |w q.1 * (F q.1).obj.chi a - _| ≤ _
    grw [(m _).dim_eq, ← mul_sub, abs_mul, abs_of_pos this, abs_chi_le, (near _ a i).1]
  · grw [small, ← sub_nonneg]; ring_nf; positivity
  · have := thin_nonneg (injective Y H) h g E; have := i.1
    have rest : IsConvex (g - v).1 := (cg.add (Divisors.smul_mem δ0.le H.2)).congr fun _ => by simp [Tests.Space.polar]; ring
    have one := dom.of_le am.nef i.2
    have dv := one.trans (.of_nef cv rest)
    refine thin_le_units (by positivity) fun s mem unit => (total (y := (3 + cost d 1) * c * (thin (injective Y H) h g E + θ * size h E)) fun n j => ?_).trans_eq (by ring)
    have a := kernels_flat L (fun _ => (ε0 _).le) zero (fun q => (near q.1 _ (dom_row am.nef j l dv).1).2) big δ0 cv
      (fun q => ((m _).kernels (below _) i.1 i.2 dom j).1.anti ((m _).3 _) cg) s mem unit
    have b := le_of_tendsto_of_tendsto' (L.tendsto_dim _) ((L.tendsto_dim _).add_const _) fun q => ((m _).kernels (below _) i.1 i.2 (dom.trans (.of_nef cv rest)) j).2 cv
    grw [thin_le_thin am.nef rest (one.trans (.of_nef rest (by simpa)))] at b
    rw [lost j dv]; linarith [show 0 ≤ c * cost d 1 * (θ * size h E) by positivity]
  · have := (loss_nonneg ..).trans (le default); have := i.1
    grw [terms (r := c * (r + θ * size h E)) (dom.of_le am.nef i.2) e fun n q => by grw [(below n).loss _ i.1 i.2 dom, le], ← sub_nonneg]; ring_nf; positivity
  exact (along_eq_zero (Y := Y.flat) am pos).1 ((terms (r := 0) dom (.one pos) fun n _ => mul_nonpos_of_nonneg_of_nonpos (w0 n).le
    ((along_eq_zero am pos).2 (spares n (by rwa [Tests.Cox.form_g]) a))).trans_eq (mul_zero _))

variable {z : Fin (d + 1) → ℂ}

set_option maxHeartbeats 400000 in
theorem exists_traces (d : ℕ) [NeZero d] (K : ℝ) {z : Fin (d + 1) → ℂ} (one : 1 ≤ C) (sum : ∑ n, z n = 1)
    (all : ∀ (i : Case d) (h : i.G), IsAmple i.A h → ∃ σ : Stability (i.𝔸.Mod i.c.R), IsSharp i.A h C z σ) :
    ∃ (c : ℝ) (I : Type) (_ : Fintype I) (u : I → ℝ), ∀ ⦃P : Type⦄ [Divisors P] ⦃X : Summit.Model P d⦄ ⦃Y : X.Over⦄ ⦃H : (convex P).Convex⦄ ⦃h σ γ D⦄ ⦃E : Y.Cx H⦄, X.IsBig H →
      IsSharp (Y.all.rich H) h C z σ → AreSmall Y D (tiny d C • h) → Seen (Y.all.rich H) σ (translatedDefects Y H γ D) (tiny d C • h) ((2 * tiny d C) • h) E →
      σ.Between (-(2 * π / 3)) (π / 6) E → IsThick E → ∃ F : I → Y.flat.Cx H, (∀ i, IsFine D (K • h) (F i) ∧ Traces h c (F i) E) ∧ E.obj.chi = ∑ i, u i • (F i).obj.chi := by
  obtain ⟨κ0, κ1, -⟩ := tiny_spec (d := d) one
  obtain ⟨k, long, le⟩ := (tendsto_natCast_atTop_atTop.eventually ((eventually_ge_atTop (d + 1 : ℝ)).and (eventually_ge_atTop K))).exists
  obtain ⟨m, m1, coarse⟩ := (tendsto_natCast_atTop_atTop.eventually ((eventually_ge_atTop (1 : ℝ)).and
    (eventually_ge_atTop (2 * (C * ((d + 5) * (26 * k + (26 * k + 1 + d)))))))).exists
  obtain ⟨U, -, first⟩ := exists_quot d (p := turned z 1 (-(π / 4))) (by simp [eval_turned sum]) 1
  choose u deg second using fun i => exists_quot d (p := .X ^ (26 * k + 1) * turned z m (angle i)) (by simpa [eval_turned sum] using cos_angle i) U
  let I := near d ×ˢ range (d + 1)
  refine ⟨(d + 1) * (3 + cost d 1) * (2 * partCostConstant d m C * cost d (26 * k + 1 + d)), I, inferInstance, fun i => (u i.1.1).coeff i.1.2, fun P _ X Y H h σ γ D E big f s seen narrow thick => ?_⟩
  have nef := (f.ample.smul κ0).nef
  obtain ⟨σ', f'⟩ : ∃ σ' : Stability (Y.Cx H), IsSharp (Y.all.rich H) ((m : ℝ) • h) C z σ' := all ⟨Y.all.rich H, ⟨Y.Cᵐᵒᵖ⟩⟩ _ (f.ample.smul (one_pos.trans_le m1))
  obtain ⟨Q, total, lim⟩ := exists_slices f f' (moves Y H) (isDefect_turned (γ := γ) s nef) κ0 κ1 m1 (.zero_id (isZero_zero _) E) <|
    List.forall_mem_cons.2 ⟨⟨.seen_of_isNearlyRegularComplex (h := tiny d C • h + (4 * (d + 1) : ℝ) • tiny d C • h + (2 * tiny d C) • h) (isDefect_turned s nef) nef nef (.zero (isDefect_turned s nef))
      (by convert zero_mem (Y.all.rich H).nef; module), .zero (isZero_zero _), .zero (isZero_zero _)⟩, List.forall_mem_singleton.2 ⟨seen, narrow⟩⟩
  choose F fine chi within using fun i : I => have mem := mem_product.1 i.2; have l := mem_range_succ_iff.1 mem.2
    ((lim _ mem.1).2 (26 * k) (26 * k + 1 + d) (26 * k + 1 + i.1.2) (by positivity) (by norm_cast; omega) (by norm_cast; omega) (by
      push_cast; grw [l, ← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith)).exists_fine big f.ample thick (isDefect_turned s nef) (s · · |>.1) long
  have congr {p q : Polynomial ℝ} {Q} (z : op h ((.X - .C 1) ^ (d + 1)) Q = 0) : (.X - .C 1) ^ (d + 1) ∣ p - q → op h p Q = op h q Q := fun ⟨a, e⟩ =>
    sub_eq_zero.1 (by rw [← _root_.sub_apply, ← map_sub, e, mul_comm, map_mul]; exact (congrArg (op h a) z).trans (map_zero _))
  have same : E.obj.chi = ∑ i ∈ I, (u i.1).coeff i.2 • op h (.X ^ (26 * k + 1 + i.2) * turned z m (angle i.1)) (Q i.1) := by
    have := congr (op_chi f.ample.nef E) first
    rw [map_mul, map_one] at this
    rw [← (congrArg (op h U) total).trans this |>.trans (rfl : _ = E.obj.chi), map_sum, sum_product]
    refine sum_congr rfl fun i m => ?_
    rw [← congr (lim i m).1 (second i)]
    conv_lhs => rw [(u i).as_sum_range' _ (deg i), sum_mul, map_sum, _root_.sum_apply]
    exact sum_congr rfl fun n _ => by rw [← Polynomial.smul_X_eq_monomial, smul_mul_assoc, map_smul, ← mul_assoc, ← pow_add, add_comm n]; rfl
  refine ⟨F, fun j => ⟨(fine j).of_subset fun _ i => i.of_le f.ample.nef le, within j⟩, ?_⟩
  have val (u : I → ℝ) : ⇑(∑ i, u i • Grand.GradedComplexes.hilbert (F i)) = ∑ i, u i • (F i).obj.chi := by
    induction (univ : Finset I) using cons_induction with
    | empty => rfl
    | cons _ _ _ ih => rw [sum_cons, sum_cons, ← ih]; rfl
  refine (congrArg DFunLike.coe (polyFun_ext_range (p := Grand.GradedComplexes.hilbert E) (f.ample.smul (d.cast_add_one_pos.trans_le long)) fun a i => ?_)).trans (val _)
  change E.obj.chi a = _
  rw [val, same, Finset.sum_apply, Finset.sum_apply, ← I.sum_coe_sort]; exact sum_congr rfl fun j _ => congrArg (_ * ·) (chi j a i).symm

end FormsAsCovers.Summit.Far.Long
