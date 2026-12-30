import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.StableLattices.ReferenceModules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.GlobalComparison.BoxSubquotients
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.SixPartsCriterion

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Far.Cone
open FormsAsCovers.Bound.Flat GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Words Orders Filter Topology
open Boxes (Surface Cross Sheet Reference Joined AreSimple)
open Lift.Worlds (ruleOf)
open scoped NNReal

variable {K F P Arr B J I E α : Type} [OpField K] [OpField F] [Consts K F] [Grand.Variety.Serves K F] [Algebra ℚ F] {S : Surface K F P} {r : ℕ} {D₀ : S.Excess} {Q : Set Site}
  {T : ℕ → Stage S r D₀} {c C : ℝ≥0} {𝒩 : Set F} (count : Q.Countable) (b : Blocks Q) (part : Fin 3 → Option B)

namespace StableLatticeDatum

structure HasLargeLevel (x : StableLatticeDatum Arr B J I E Q T) : Prop where
  large : IsLarge x.w (steps x.n) r D₀ (T x.n).ρ.cross (T x.n).M
  skoda : Generates ((T x.n).Θ x.w) (T x.n).ρ.cross (T x.n).ξ
  slow : ((T x.n).M : ℝ) ^ 6 ≤ 2 ^ (x.n / 40)

abbrev HasLargeLevel.level {x : StableLatticeDatum Arr B J I E Q T} (h : x.HasLargeLevel) : Level Arr B J I E Q S r D₀ D₀ := { T x.n, x with
  q := steps x.n
  Θ := (T x.n).Θ x.w
  large := ⟨h.large, h.large⟩
  skoda := h.skoda
  letters := (T x.n).letters x.arrow x.w
  e := (2 ^ (x.n / 40))⁻¹
  η := max x.η ((2 ^ (x.n / 40))⁻¹ * (10 * (T x.n).M * (T x.n).M))
  inside := ⟨x.inside.1, x.inside.2.trans (ENNReal.ofReal_le_ofReal (le_max_left ..))⟩
  small := ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two), h.slow.trans_eq (by unfold steps; push_cast; field_simp), le_max_of_le_right (by grw [x.size])⟩ }

end StableLatticeDatum

omit [Algebra ℚ F] in
theorem corank_mem {Λ : Degrees K F} {G} {L : Layout G Arr B} (σ : Setup Λ L) {R : Rule Arr B} {W : Lat Λ} {n M} (bound : R.Bounded C) (tight : W.Tight ((Finset.Ico 0 (0 + n)).sup σ.ring) 1)
    (size : W.base.space.len ≤ M) (U y) : Boxes.corank σ R 0 n U y W ∈ Set.Icc 0 (C ^ n * (M + 2)) := by
  refine Set.Icc_subset_Icc_right ?_ (R.gauge_mem (Lift.Wider.valid_levels_ops σ W _ U) _ y)
  have := abs_le.1 (tight.close (σ.rings _).tame).len
  rw [List.length_range']
  exact mul_le_mul (by gcongr; exact bound.1) (show (W.pair (σ.rings _).tame).space.len ≤ _ by linarith only [this.1, this.2, size]) (Mod.len_nonneg _) (by positivity)

theorem tendsto_ratio {𝓘 : Ultrafilter α} {x x' l l' : α → ℝ} {μ M A : ℝ} (pos : 0 < μ) (size : ∀ᶠ i in 𝓘, l i ∈ Set.Icc μ M) (bound : ∀ᶠ i in 𝓘, x i ∈ Set.Icc 0 A)
    (u : Tendsto (fun i => x' i - x i) 𝓘 (𝓝 0)) (v : Tendsto (fun i => l' i - l i) 𝓘 (𝓝 0)) : Tendsto (fun i => x i / l i - x' i / l' i) 𝓘 (𝓝 0) := by
  obtain ⟨_, ⟨le, -⟩, (p : Tendsto ..)⟩ := isCompact_Icc.ultrafilter_le_nhds' (𝓘.map l) size
  obtain ⟨_, -, (q : Tendsto ..)⟩ := isCompact_Icc.ultrafilter_le_nhds' (𝓘.map x) bound
  simpa using (q.div p (pos.trans_le le).ne').sub ((u.add q).div (v.add p) (by linarith))

open Grand.Limit (Divisors)

variable {P₁ P₂ ι κ : Type} [Divisors P₁] [Divisors P₂] [Nonempty P₁] [Fintype ι] [DecidableEq ι] [Fintype κ] {d d' N L : ℕ} [NeZero d'] {Y : Summit.Model P₁ d} {Y' : Summit.Model P₂ d'}
  {g : Line.Product ι Y Y'} {H : (Summit.convex P₁).Convex} {H' : (Summit.convex P₂).Convex} {fits : g.lines.Fits H H'} {a : ℕ → ℝ} {e s : ℝ} {t : κ → B → ℤ}
  {low : ∀ n, Letters (Lift.Sym (Y'.self.all.rich H')) I E (T n).ρ.cross.degrees Q} {near : ℕ → κ → Lift.Worlds.Part (Y'.self.all.rich H')} {𝓘 : Ultrafilter α}
  {X : α → StableLatticeDatum (Lift.Sym (Y'.self.all.rich H')) B J I E Q T} (rounds : Line.HasRounds ι d d' L N e) (e0 : 0 ≤ e) (far : (Lift.numbers d').N < L ∧ L ≤ N) (pos : 0 < (c : ℝ)) (s0 : 0 < s)
  (slow : AreSlow T) (late : Tendsto (fun i => ((X i).n, (X i).w)) 𝓘 (atTop.curry atTop))
  (paired : ∀ᶠ i in 𝓘, (X i).IsPaired fits N L a c (s / 2 ^ (X i).n) (low _) (near (X i).n) t) {b part}

theorem layout_arrows_limit (k n U) : (layout (K := K) (Φ := F) (Arr := Arr) (J := J) (I := I) (E := E) part).arrows (.range' k n) ⊆ Letters.late k U := by
  rintro _ ⟨m, i, a, rfl⟩; exact (List.mem_range'_1.1 i).1

include late in
theorem eventually_of_eventually_atTop_pair {p : StableLatticeDatum _ B J I E Q T → Prop} (h : ∀ᶠ n in atTop, ∀ᶠ w in atTop, ∀ x, StableLatticeDatum.n x = n → x.w = w → p x) : ∀ᶠ i in 𝓘, p (X i) :=
  (late.eventually (p := fun z : ℕ × ℕ => ∀ x, StableLatticeDatum.n x = z.1 → x.w = z.2 → p x) (eventually_curry_iff.2 h)).mono fun _ h => h _ rfl rfl

include rounds e0 far pos s0 slow late paired

set_option maxHeartbeats 1000000 in
theorem eventually_suits (joined : AreJoined J c C b part low (fun n => ruleOf (near n) t)) (h : ∀ i, (X i).HasLargeLevel) (k j U y) :
    ∃ D > 0, ∀ᶠ i in 𝓘, (h i).level.Suits b part k j U D y := by
  obtain ⟨⟨A, suits⟩, ⟨A', bounds⟩, θ, joined⟩ := And.intro (exists_suits D₀ D₀ r b part J κ fits a rounds e0 far pos k j y)
    (And.intro (Boxes.exists_bounds (K := K) (L := layout part) pos C k j y) joined)
  obtain ⟨D, D1, cost⟩ := exists_ge_ge 1 ((Fintype.card κ * Lift.huge d') ^ j)
  refine ⟨D, by positivity, (paired.mp (eventually_of_eventually_atTop_pair late (p := fun x => x.IsPaired fits N L a c (s / 2 ^ x.n) (low _) (near x.n) t →
    ∀ h : x.HasLargeLevel, h.level.Suits b part k j U D y) ?_)).mono fun i k => k (h i)⟩
  filter_upwards [joined (k + j), slow.eventually s (Nat.zero_le _) one_pos, slow.small (4 * A' * θ) (i := 1) (by simp) (Nat.zero_le _),
    slow.small (2 * A * s) (i := 3) (j := 3) (by simp) (by simp), tendsto_root.eventually_ge_atTop (2 * j + 2)] with n joined one two three big
  replace big : 2 * j + 2 ≤ steps n := le_trans (mod_cast big) (Nat.le_self_pow (by simp) _)
  have bound := (T n).contracted.bound
  obtain ⟨lower, upper⟩ := bounds joined (layout_arrows_limit k j U)
  refine (suits (M := (T n).M) (q := steps n) (ε := s / 2 ^ n) (e := ((2 : ℝ) ^ (n / 40))⁻¹ ^ 3) (low n) (near n) t
    ⟨by have := bound.big; omega, bound.dot, by linarith only [(T n).width, (T n).one_le]⟩ (by omega)
    ⟨by positivity, by simpa using one⟩ (mul_nonneg A'.coe_nonneg joined.pos.le) cost (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)))
    (by grw [← D1]; linear_combination (two + three) / 2) (layout_arrows_limit k j U) lower upper).mono ?_
  rintro w suits x rfl rfl ⟨π, e₁, e₂, e₃, e₄, scalars, ⟨v, le, ext⟩, dead⟩ h W
  have q0 : 0 < steps x.n := NeZero.pos _
  have side (i) (l : i ≤ 6) : steps x.n ^ i * (x.w + 1) ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right q0 l)
  have := suits W π e₁ e₂ (e₃ ▸ ext) (le_trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (le_trans (by omega) (Nat.le_self_pow (by simp) _))) le) (T _).const scalars fun z m =>
    ⟨dead z m _ _ (by simpa using side 1) _ (le_of_eq_of_le (by ring) (side 4 (by simp))), dead z m _ _ le_rfl _ le_rfl⟩
  rwa [e₃, e₄] at this

set_option maxHeartbeats 1000000 in
theorem eventually_cell (h : ∀ i, (X i).HasLargeLevel) (small : Tendsto (h · |>.level.η) 𝓘 (𝓝 0)) (suits : ∀ k j U y, ∃ D > 0, ∀ᶠ i in 𝓘, (h i).level.Suits b part k j U D y)
    (tight : ∀ n, ∀ η > 0, ∀ᶠ i in 𝓘, (X i).Y.Tight ((Finset.Ico 0 (0 + n)).sup ((X i).case.F.rings b)) η) (σ : Finset (ℕ × FreeRing (Gen K J ℕ (Fin 3 × I)))) {ε : ℝ} (ε0 : 0 < ε) :
    ∀ᶠ i in 𝓘, letI x := X i; ∃ W ∈ (T x.n).cells (steps x.n ^ 6 * (x.w + 1)), ∀ p ∈ σ,
      |Boxes.corank ((low x.n).setup J b part) (ruleOf (near x.n) t) 0 p.1 (Letters.late 0 ∅) (.map (.op <| .own ·) p.2) W -
        Boxes.corank (x.case.F.setup J b part) x.R 0 p.1 (Letters.late 0 ∅) (.map (.op <| .own ·) p.2) x.Y| ≤ ε := by
  have each (p : ℕ × FreeRing (Gen K J ℕ (Fin 3 × I))) := paired.mp <| eventually_of_eventually_atTop_pair late (p := fun x => x.IsPaired fits N L a c (s / 2 ^ x.n) (low _) (near x.n) t →
      ∀ (W : Sheet S r D₀) U V, letI k : ℕ := steps x.n ^ 6 * (x.w + 1); k * (k * W.rows.u) ≤ (T x.n).M → (T x.n).ρ.cross.Piece W k k 0 U V →
        |Boxes.onSheets ((low x.n).setup J b part) (ruleOf (near x.n) t) 0 p.1 (Letters.late 0 ∅) (.map (.op <| .own ·) p.2) W U V -
          Boxes.onSheets (x.L.setup J b part) x.R 0 p.1 (Letters.late 0 ∅) (.map (.op <| .own ·) p.2) W U V| ≤ ε / 2) <| by
    obtain ⟨A, close⟩ := exists_piece_le (E := E) (F := F) D₀ r b part J κ fits a rounds e0 far pos 0 p.1 (.map (.op <| .own ·) p.2)
    filter_upwards [slow.eventually s (Nat.zero_le _) one_pos, slow.eventually (A * s) (i := 4) (by simp) (half_pos ε0)] with n one two
    have bound := (T n).contracted.bound
    filter_upwards [((tendsto_add_atTop_nat 1).const_mul_atTop' (pow_pos (NeZero.pos (steps n)) 6)).eventually
      (close (M := (T n).M) (ε := s / 2 ^ n) (low n) (by have := bound.big; omega) bound.dot ⟨by positivity, by simpa using one⟩)]
    rintro w close x rfl rfl ⟨π, e₁, e₂, e₃, e₄, -, -, dead⟩ W U V area piece
    replace close := close _ le_rfl W π t piece (congrArg _ e₁) (layout_arrows_limit 0 p.1 ∅) fun z m => dead z m _ _ le_rfl _ le_rfl
    rw [e₁, e₂, e₃, e₄] at close
    refine close.trans (le_trans ?_ two)
    grw [mul_assoc _ _ W.rows.u, sq, mul_assoc _ _ W.rows.u, area]; exact le_of_eq (by ring)
  filter_upwards [Level.exists_piece (X := (h · |>.level)) small suits tight σ (half_pos ε0), σ.eventually_all.2 fun p _ => each p] with i ⟨W, U, V, rank, piece, first⟩ second
  have area : letI k : ℕ := steps (X i).n ^ 6 * ((X i).w + 1); k * (k * W.rows.u) ≤ (T (X i).n).M := le_of_eq_of_le (by rw [rank, bulk]; push_cast; ring!) (X i).size
  refine ⟨piece.on.lat, ⟨W, U, V, piece, area, rfl⟩, fun p m => ?_⟩
  rw [Boxes.corank_eq (W := piece.on.lat) _ _ _ W.rows, piece.hi_on, ← add_halves ε]
  exact (abs_sub_le ..).trans (add_le_add (second p m W U V area piece) (first p m))

set_option maxHeartbeats 2000000 in
theorem compares {ring arrow o μ M} (joined : AreJoined J c C b part low (fun n => ruleOf (near n) t)) (local₀ : AreSimple c C (T · |>.ρ.cross.degrees) 𝒩 ring arrow (fun n => ruleOf (near n) t))
    (null : AreDominated J c count b part low (fun n => ruleOf (near n) t) o) (kills : ∀ n, (T n).ρ.cross.Kills r D₀ 𝒩) 
    (bits : ∀ k b, Lift.Worlds.weight t part k b = 0 ∨ Lift.Worlds.weight t part k b = 1)
    (eq : ∀ n, (low n).ring = ring ∧ (low n).arrow = arrow n n ∧ (low n).letter (.inl o) = 1) (big : Fintype.card κ * Lift.huge d' ≤ C) (small : Tendsto (X · |>.η) 𝓘 (𝓝 0))
    (μ0 : 0 < μ) (size : ∀ᶠ i in 𝓘, (X i).case.len ∈ Set.Icc μ M) {𝓕 : ∀ i, Filter (Lat (X i).case.Λ)} (closed : ∀ i, Lat.Closed (𝓕 i)) (mem : ∀ i, pure (X i).Y ≤ 𝓕 i)
    (simple : ∀ n, ∀ η > 0, ∀ᶠ i in 𝓘, ∀ᶠ Y in 𝓕 i, ((X i).case.F.setup J b part).Simple (X i).R η c C n Y) :
    ∃ 𝒰 𝒱, Case.IsLimit c count b part (.map (X · |>.case) 𝓘) 𝒰 ∧ Compares (𝒰.map (.comap (.op <| .own ·))) 𝒱 o := by
  wlog h : ∀ i, (X i).HasLargeLevel ∧ (X i).R.Bounded C generalizing X with main
  · have good : ∀ᶠ i in 𝓘, (X i).HasLargeLevel ∧ (X i).R.Bounded C := .and (eventually_of_eventually_atTop_pair late <| (slow.le 1).mono fun n l =>
      ((eventually_large (r := r) (D₁ := D₀) (M := (T n).M) (T n).ρ.cross (NeZero.pos (steps n))).and (T n).skoda).mono <| by rintro _ h _ rfl rfl; exact ⟨h.1, h.2, by simpa using l⟩)
        (paired.mono fun _ ⟨_, _, _, _, e, _⟩ => e ▸ Lift.Worlds.ruleOf_bounded _ t big)
    have pick (i : α) : ∃ j, ((X j).HasLargeLevel ∧ (X j).R.Bounded C) ∧ ((X i).HasLargeLevel ∧ (X i).R.Bounded C → j = i) :=
      (em _).elim (⟨i, ·, fun _ => rfl⟩) fun n => good.exists.imp fun _ h => ⟨h, n.elim⟩
    choose j h fix using pick
    have lim : Tendsto j 𝓘 𝓘 := tendsto_id.congr' (good.mono fun i h => (fix i h).symm)
    rw [Filter.map_congr (m₂ := fun i => (X (j i)).case) (good.mono fun i h => congrArg (X · |>.case) (fix i h).symm)]
    exact main (X := (X <| j ·)) (late.comp lim) (lim paired) (small.comp lim) (lim size) (closed <| j ·) (mem <| j ·) (fun n η p => lim (simple n η p)) h
  obtain ⟨h, bound⟩ := forall_and.1 h
  replace small : Tendsto (h · |>.level.η) 𝓘 (𝓝 0) := tendsto_order.2 ⟨fun _ l => .of_forall fun _ => lt_max_of_lt_right (l.trans_le (by positivity)), fun ε p => by
    filter_upwards [small.eventually_lt_const p, late.eventually (p := fun z : ℕ × ℕ => 20 / ε * (T z.1).M ^ 6 ≤ 2 ^ (z.1 / 40))
      (eventually_curry_iff.2 ((slow.le _).mono fun _ h => .of_forall fun _ => h))] with i x y
    have one := (T (X i).n).one_le
    grw [← pow_le_pow_right₀ one (show 2 ≤ 6 by simp)] at y
    exact max_lt x (lt_of_le_of_lt (by grw [← y]; exact le_of_eq (by field_simp; norm_num)) (half_lt_self p))⟩
  have suits := eventually_suits rounds e0 far pos s0 slow late paired joined h
  have tight (n η) (p : 0 < η) := (simple n η p).mono fun i k => Setup.Simple.tight (mem i k) (.Ico 0 (0 + n)) (by simp)
  obtain ⟨𝒰, wild⟩ := Case.exists_limit count b part (C := C) pos (𝒰 := 𝓘.map (X · |>.case)) (Level.flat count (X := (h · |>.level)) small suits pos bound closed mem simple) μ0
    (size.mono fun _ => And.left)
  let gap (i) (W : Lat (T (X i).n).ρ.cross.degrees) (p : ℕ × FreeRing (Gen K J ℕ (Fin 3 × I))) :=
    Boxes.corank ((low (X i).n).setup J b part) (ruleOf (near (X i).n) t) 0 p.1 (Letters.late 0 ∅) (.map (.op <| .own ·) p.2) W -
      Boxes.corank ((X i).case.F.setup J b part) (X i).R 0 p.1 (Letters.late 0 ∅) (.map (.op <| .own ·) p.2) (X i).Y
  let cells (i) := (T (X i).n).cells (steps (X i).n ^ 6 * ((X i).w + 1))
  obtain ⟨W, choice⟩ : ∃ W : ∀ i, Finset _ × ℝ → Lat (T (X i).n).ρ.cross.degrees, ∀ σ : Finset _, ∀ ε > 0, ∀ᶠ i in 𝓘, ∃ k, W i k ∈ cells i ∧ ∀ p ∈ σ, |gap i (W i k) p| ≤ ε :=
    ⟨fun i k => @Classical.epsilon _ ⟨(T _).ρ.lat 0⟩ fun W => W ∈ cells i ∧ ∀ p ∈ k.1, |gap i W p| ≤ k.2, fun σ ε p =>
      (eventually_cell rounds e0 far pos s0 slow late paired h small suits tight σ p).mono fun _ h => ⟨(σ, ε), Classical.epsilon_spec h⟩⟩
  obtain ⟨𝓙, same, close⟩ := exists_choice choice
  have back : Tendsto (·.1.1) 𝓙.toFilter 𝓘 := (congrArg Ultrafilter.toFilter same).le
  have deep : IteratedLimitFilter T 𝓙.toFilter (X ·.1.1 |>.n) fun z => W z.1.1 z.1.2 := fun p k => ((late.comp back).eventually (p := fun z : ℕ × ℕ => ∀ W ∈ (T z.1).cells (steps z.1 ^ 6 * (z.2 + 1)), p z.1 W)
    (eventually_curry_iff.2 <| k.mono fun n k => ((tendsto_add_atTop_nat 1).const_mul_atTop' (pow_pos (NeZero.pos (steps n)) 6)).eventually (eventually_bind.1 k))).mono fun z k => k _ z.2
  have len : Tendsto (fun z => (W z.1.1 z.1.2).base.space.len - (X z.1.1).case.len) 𝓙.toFilter (𝓝 0) := by simpa only [gap, map_zero, corank_zero] using! close (0, 0)
  have large : ∀ᶠ z in 𝓙.toFilter, (W z.1.1 z.1.2).base.space.len ∈ Set.Icc (μ / 2) (M + 1) := by
    filter_upwards [back.eventually size, len.eventually (Icc_mem_nhds (neg_neg_of_pos (half_pos μ0)) one_pos)] with z x y
    exact ⟨by linarith only [x.1, y.1], by linarith only [x.2, y.2]⟩
  obtain ⟨𝒱, reference⟩ := Case.exists_limit (J := J) count b part (C := C) pos
    (𝒰 := 𝓙.map fun z => ⟨_, low (X z.1.1).n, ruleOf (near (X z.1.1).n) t, W z.1.1 z.1.2, 0, fun _ => zero_mem _, fun _ _ _ => .zero_left _⟩)
    (fun k l U y i δ p => (large.and (deep ((eventually_bind.1 (joined.flat count local₀ slow pos (eq · |>.imp_right And.left) kills (M + 1) k l U y i δ p)).mono
      fun _ h => eventually_inf_principal.1 (eventually_map.1 h)))).mono fun _ h => h.2 h.1.2) (half_pos μ0) (large.mono fun _ => And.left)
  have ranks {y} (m : y ∈ polys (gens .univ False {z | z.2.1 ≠ 2})) : Orders.rank (𝒰.map (.comap (.op <| .own ·))) y = Orders.rank (𝒱.map (.comap (.op <| .own ·))) y := by
    have ratio (n y) := tendsto_ratio μ0 (back.eventually size) ((back.eventually (size.and (tight n 1 one_pos))).mono fun z k =>
      corank_mem ((X z.1.1).case.F.setup J b part) (bound _) k.2 k.1.2 _ _) (close (n, y)) len
    refine rank_eq (𝓘 := 𝓙) (X := (X ·.1.1 |>.case)) (show Case.IsLimit c count b part (.map (X · |>.case) (𝓙.map (·.1.1))) 𝒰 by rwa [same])
      reference (fun n => ?_) fun n => ?_
    · simp only [Boxes.density_eq (m := m)]; exact ratio n y
    simp only [Boxes.density_eq (U := ∅) (m := zero_mem _)]; exact ratio n 0
  refine ⟨𝒰, _, wild, wild.ordered, reference.ordered, fun l p => ⟨rank_idem wild l p (paired.mono fun i ⟨π, e₁, _, e₃, e₄, _⟩ => ?_),
    rank_idem reference l p (.of_forall fun z => Lift.Worlds.rank_idem (part := part)
      (X := ⟨_, low (X z.1.1).n, ruleOf (near (X z.1.1).n) t, W z.1.1 z.1.2, 0, fun _ => zero_mem _, fun _ _ _ => .zero_left _⟩) (Eq.refl (ruleOf _ t)) (eq _).2.2 bits p)⟩,
    ⟨1, one_pos, fun x y m m' => by rw [ranks m, ranks (mul_mem m m'), one_mul]⟩, null deep (half_pos μ0) large reference⟩
  refine Lift.Worlds.rank_idem (X := (X i).case) e₄.symm (Subtype.ext ?_) bits p
  change Ser.C.toRingHom ((X i).L.letter _).1 = 1
  rw [← e₃, π.shared.2, e₁, (eq _).2.2]; exact map_one _

end FormsAsCovers.Summit.Far.Cone
