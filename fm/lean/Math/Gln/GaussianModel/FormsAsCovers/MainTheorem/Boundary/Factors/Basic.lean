import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Factors.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.OperatorProduct

noncomputable section

namespace FormsAsCovers.Summit.Joint
open Filter Real Main Fibres Summit.Boundary Layers
open Grand (frank)
open Grand.Limit (Divisors IsConvex majorant)

variable {G : Given} {C : Choices G} {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} (w : FactorWithLines C.pr C.total X)

structure IsSound : Prop where
  costs : Exact.modelConstantsCost d ≤ C.κ
  base (s) ⦃u⦄ : Exact.IsBase C.o (C.T.moved C.k · |>.det) 0 u → IsConvex u → X.IsLow (pencils w) (u ∘ Exact.place C.k (-s) ∘ w.σ)
  unit (φ) : X.IsLow (pencils w) fun p => (C.pr (w.σ p)).det.G φ
  wall (s) : ∀ x ∈ w.l, C.classes.far.Z ∘ place s x.1 ∈ X.lows (pencils w) ∧ ∀ δ, C.classes.far.Z ∘ Exact.thin δ ∘ place s x.1 ∈ X.lows (pencils w)
  line (s) : ∀ υ ∈ units w s (spare w s), X.IsLow (pencils w) υ

namespace Basic
omit [NeZero d]

theorem le_pencils (j) : w.s j ≤ pencils w :=
  le_add_of_nonneg_of_le w.grid.first.1 (Finset.single_le_sum (fun j _ => (w.grid.segment j).1) (Finset.mem_univ j))

theorem line {υ} (m : υ ∈ w.l.map (fun x p => (x.1 p).2) ++ w.spare) : υ ∈ Grand.Limit.units P ∧ |υ| ∈ X.lows (pencils w) := by
  have unit : υ ∈ Grand.Limit.units P := List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun x m => (w.factors.each x m).2.1, w.factors.unit⟩ υ m
  obtain ⟨j, -, e⟩ := w.coords υ m
  refine ⟨unit, Divisors.sup_mem (Divisors.unit_mem unit) (Divisors.unit_mem (neg_mem unit)), abs_nonneg υ, 2, zero_le_two,
    .of_limit fun ε ε0 => ⟨υ, Divisors.unit_mem unit, fun p => le_add_of_le_of_nonneg ?_ (mul_pos ε0 (Divisors.majorant_pos p)).le⟩⟩
  obtain ⟨a, b⟩ := max_le_iff.1 (show max (υ p) 0 ≤ pencils w p from (e.ge.trans (le_pencils w j)) p)
  change υ p ≤ 2 * pencils w p - |υ p|
  obtain k | k := abs_choice (υ p) <;> linarith only [a, b, k]

variable (C) in
def HasGauge : Prop := ∀ {Q : Type} [Divisors Q] {c : Q → Grand.Chain (Graph.base G.n)} {υ Z}, Exact.IsBase C.o c υ Z → ∃ M, ∃ a > 0, ∀ s, ∃ m,
  Summit.Cover.HasNumbers C.fast C.slow (a * exp (-s)) a m ∧ ∀ q p, c q = (Exact.scale (-s) (C.pr p)).det → exp (-s) * |Z q| ≤ m p + M * |exp (-s) * υ q|

theorem HasGauge.le (h : HasGauge C) {Q : Type} [Divisors Q] {c : Q → Grand.Chain (Graph.base G.n)} {υ Z} (base : Exact.IsBase C.o c υ Z) (s) (ρ : P → Q)
    (same : ∀ p, c (ρ p) = (Exact.scale (-s) (C.pr (w.σ p))).det) (low : |υ ∘ ρ| ∈ X.lows (pencils w)) : ∃ A ∈ X.lows (pencils w), |Z ∘ ρ| ≤ A := by
  obtain ⟨M, a, a0, h⟩ := h base
  obtain ⟨m, num, le⟩ := h s
  obtain ⟨hom⟩ := w.lifting.hom
  have mem : m ∘ w.σ ∈ X.lows (pencils w) := by
    refine ⟨w.lifting.pulls num.convex, (num.nonneg <| w.σ ·), 4 * a * (exp (-s) + 1), by positivity,
      ((Total.pseudo_of_numbers num a0 C.atlases.one).pull hom).mono fun p => ?_⟩
    have fast : C.fast (w.σ p) ≤ pencils w p := le_add_of_nonneg_right (Finset.sum_nonneg (f := w.s) (fun j _ => (w.grid.segment j).1) p)
    have slow : C.slow (w.σ p) ≤ pencils w p := (w.slow.ge.trans (le_pencils w _)) p
    change 4 * a * (exp (-s) * C.fast (w.σ p) + C.slow (w.σ p)) - m (w.σ p) ≤ 4 * a * (exp (-s) + 1) * pencils w p - m (w.σ p)
    rw [mul_assoc (4 * a), add_one_mul]; gcongr
  refine ⟨_, add_mem ((X.lows _).smul_mem (exp_pos s).le mem) ((X.lows _).smul_mem (abs_nonneg M) low), fun p =>
    le_of_mul_le_mul_left ((le _ _ (same p)).trans ?_) (exp_pos (-s))⟩
  change _ ≤ exp (-s) * (exp s * m (w.σ p) + |M| * |υ (ρ p)|)
  rw [mul_add, ← mul_assoc (exp _), ← exp_add, neg_add_cancel, exp_zero, one_mul, mul_left_comm, abs_mul, abs_exp]
  gcongr; exact le_abs_self M

theorem isBase_unit {n} [Grand.HasField n] {c : P → Grand.Chain n} (k : Graph.IsChains c) (o φ) : Exact.IsBase o c 0 fun p => (c p).G φ := by
  obtain ⟨Q, _, S, ρ, c', _, -, k', -, same, off, base⟩ := Exact.exists_base k (zero_mem _) o
  convert base _ (Divisors.unit_mem (k'.unit φ)) using 1
  ext p
  by_cases m : p ∈ S <;> simp [Infinity.True.pull, m, same p, off p]

theorem pulls (s) {x} (m : x ∈ w.l) : Exact.Pulls fun q => (place s x.1 q).1 := ((Exact.pulls_place (-s)).comp .fst).comp (w.factors.each x m).1

theorem HasGauge.isSound [NeZero d] (h : HasGauge C) (le : Exact.modelConstantsCost d ≤ C.κ) : IsSound w := by
  have zero : |(0 : P → ℝ)| ∈ X.lows (pencils w) := by rw [abs_zero]; exact zero_mem _
  have scaled (t : ℝ) {υ} (m) : t • υ ∈ Grand.Limit.units P ∧ |t • υ| ∈ X.lows (pencils w) := ⟨Submodule.smul_mem _ t (line w m).1,
    (show |t| • |υ| = |t • υ| from funext fun _ => (abs_mul ..).symm) ▸ (X.lows _).smul_mem (abs_nonneg t) (line w m).2⟩
  refine ⟨le, fun s u base c => ?_, fun φ => ?_, fun s x m => ?_, fun s υ m => ?_⟩
  · obtain ⟨A, mem, le⟩ := HasGauge.le w h base s (Exact.place C.k (-s) ∘ w.σ) (fun _ => rfl) zero
    exact .of_le mem ((Exact.pulls_place (-s)).comp w.lifting.pulls c) le
  · obtain ⟨A, mem, le⟩ := HasGauge.le w h (isBase_unit C.T.places.dets C.o φ) 0 w.σ (fun _ => by rw [neg_zero, Exact.scale_zero]) zero
    exact .of_le mem (w.lifting.pulls (Divisors.unit_mem (C.T.places.dets.unit φ))) le
  · have all (t : ℝ) : (fun q => C.classes.far.Z ((place s x.1 q).1, t * (x.1 q).2)) ∈ X.lows (pencils w) := by
      obtain ⟨unit, low⟩ := scaled t (List.mem_append_left _ (List.mem_map_of_mem m))
      obtain ⟨A, ⟨-, -, c, c0, k⟩, le⟩ := HasGauge.le w h C.classes.far.base s (fun q => ((place s x.1 q).1, t * (x.1 q).2))
        (fun q => show (Exact.scale (-s) (C.pr (x.1 q).1)).det = _ by rw [Exact.scale_det, Exact.scale_det, (w.factors.each x m).2.2.2.1]) low
      exact ⟨(pulls w s m).line unit (C.classes.far.dominates _ (.inl rfl)).convex, fun _ => C.classes.far.nonneg _, c, c0,
        k.mono (sub_le_sub_left ((le_abs_self _).trans le) _)⟩
    exact ⟨all (exp s), fun δ => by have := all (δ⁻¹ * exp s); simp only [mul_assoc] at this; exact this⟩
  obtain ⟨υ, m, rfl⟩ : ∃ u ∈ w.l.map (fun x p => (x.1 p).2) ++ w.spare, exp s • u = υ := List.mem_map.1 (by rw [List.map_append, List.map_map]; exact m)
  exact .of_le (scaled _ ‹_›).2 (Divisors.unit_mem (scaled _ ‹_›).1) le_rfl

theorem eventually_hasGauge : ∀ᶠ C : Choices G in choices G, HasGauge C := eventually_choices.2 fun X => .of_forall fun _ => X.T.eventually_numbers.mono fun _ h =>
  .of_forall fun _ => .of_forall fun _ _ => .of_forall fun _ => .of_forall fun _ => .of_forall fun _ _ _ => .of_forall fun _ => .of_forall fun _ _ _ => @h

theorem cost_eventually_constant_le_kappa (d : ℕ) [NeZero d] : ∀ᶠ C : Choices G in choices G, Exact.modelConstantsCost d ≤ C.κ :=
  eventually_choices.2 fun _ => .of_forall fun _ => .of_forall fun _ => .of_forall fun _ => .of_forall fun _ _ => .of_forall fun _ => .of_forall fun _ =>
    (eventually_ge_atTop _).mono fun _ l _ _ => .of_forall fun _ => .of_forall fun _ _ _ => l

end Basic

theorem eventuallyOnAllWings_isSound : EventuallyOnAllWings G fun _ _ _ _ _ _ => IsSound := (Basic.eventually_hasGauge.and ((Basic.cost_eventually_constant_le_kappa _).and (Basic.cost_eventually_constant_le_kappa _))).mono
  fun C h _ => ⟨fun a => Basic.HasGauge.isSound (C.oneFactorWithLines a) h.1 h.2.1, fun a => Basic.HasGauge.isSound (C.wings a) h.1 h.2.2⟩

variable {w}

theorem IsSound.eventually_factor (h : IsSound w) : ∀ᶠ B : ℝ in atTop, ∀ s k, k.map Prod.fst = w.l →
    ∃ f : List (Layers.Factor d (frank G.n - 1) (C.fast ∘ w.σ) (placeClassProfile w s) B), f.map (fun x => (x.ζ, x.υ)) = raw s k ∧ ∀ y ∈ f, y.IsLong ∧
      ∃ x ∈ w.l, ∀ δ, y.H ∘ y.map δ = C.classes.far.H ∘ Exact.thin δ ∘ place s x.1 ∧ y.Z ∘ y.map δ = C.classes.far.Z ∘ Exact.thin δ ∘ place s x.1 := by
  filter_upwards [eventually_ge_atTop C.classes.far.B, eventually_all.2 fun a => eventually_ge_atTop ((C.classes.far.deep a).lower h.costs).walled.choose]
    with B first second s k eq
  have sub : ∀ x ∈ k, x.1 ∈ w.l := fun x m => eq ▸ List.mem_map_of_mem m
  clear eq
  induction k with
  | nil => exact ⟨[], rfl, nofun⟩
  | cons x k old =>
    obtain ⟨m, sub⟩ := List.forall_mem_cons.1 sub
    obtain ⟨f, eq, rest⟩ := old sub
    obtain ⟨-, unit, -, same, -⟩ := w.factors.each _ m
    have one {z V} (ez : (fun q => (C.T.moved C.k q).chain.z) ∘ (fun q => (place s x.1.1 q).1) = z) (eV : C.classes.V ∘ (fun q => (place s x.1.1 q).1) = V) :
        ∃ y : Layers.Factor d (frank G.n - 1) z V B, [(y.ζ, y.υ)] = raw s [x] ∧ y.IsLong ∧
          ∀ δ, y.H ∘ y.map δ = C.classes.far.H ∘ Exact.thin δ ∘ place s x.1.1 ∧ y.Z ∘ y.map δ = C.classes.far.Z ∘ Exact.thin δ ∘ place s x.1.1 := by
      subst ez eV
      have dom := C.classes.far.dominates _ (.inr (.inr rfl))
      exact ⟨.of (Basic.pulls w s m) (Submodule.smul_mem _ (exp s) unit) h.costs ⟨C.classes.far.convex, dom.convex⟩ dom (C.classes.far.exact x.2) (C.classes.far.thin x.2)
        (C.classes.far.deep x.2) ⟨C.classes.far.pos, first⟩ (second x.2), rfl, isLong_of (C.classes.far.lean x.2), fun _ => ⟨rfl, rfl⟩⟩
    obtain ⟨y, e, long, walls⟩ := one (z := C.fast ∘ w.σ) (V := placeClassProfile w s)
      (funext fun q => Exact.scale_z.trans ((Infinity.Pole.legs_det (C.pr (x.1.1 q).1)).1.symm.trans (congrArg Grand.Chain.z (same q))))
      (funext fun q => Near.band_eq_of_det_eq C.classes.outer (same q) _)
    exact ⟨y :: f, congrArg₂ (· ++ ·) e eq, List.forall_mem_cons.2 ⟨⟨long, _, m, walls⟩, rest⟩⟩

end FormsAsCovers.Summit.Joint
