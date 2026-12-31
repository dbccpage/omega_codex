import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.FactorSteps.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.TotalSpace.AtlasTranslates
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.ThetaHalves
import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.ChoicesExist

noncomputable section

namespace FormsAsCovers.Summit.Far.WingBlurStep

open Filter Topology Set Main Summit.Boundary Joint Transport
open Fibres (FactorWithLines polars polars_mem)
open Real (exp exp_pos)
open Grand (resGL)
open Grand.Limit (Divisors IsConvex majorant majorant_pos)
open FormsAsCovers.Cover.Model (Special)
open Long (Plain fixedFactorDivisors)
open Robustness.Whole (EventuallyMapsCharts eventually_eventuallyMapsCharts)

variable {P : Type} [Divisors P] {d : ℕ}

theorem receives {P₀ : Type} [Graph.Meets d P₀] {W : Counted P₀} {A₀ A : W.Atlas} {f : W.Hom W.toSource} (h : EventuallyMapsCharts A₀ A f) (Y : A₀.Places P) (Y' : A.Places P) {ρ : P → P}
    (pulls : Exact.Pulls ρ) (val : ∀ p ψ, Y'.val p (f.exp ψ) = Y.val (ρ p) ψ) (bound : ∃ C > 0, ∀ p, Y.model.weak (ρ p) ≤ C * Y'.model.weak p) : Receives Y.model Y'.model ρ := by
  have this (k) : ∃ (c : Change W.K W.F W.K W.F) (e : Y.model.E k →+ Y'.model.E k), (Y.model.chart k).Maps (Y'.model.chart k) c.hom e ∧
      (f.Maps (A₀.piece k) (A.piece k) → c = f.change ∧ ∀ ψ, (Y'.model.val k · (e ψ)) = (Y.model.val k · ψ) ∘ ρ) := by
    by_cases m : f.Maps (A₀.piece k) (A.piece k)
    exacts [⟨_, m.exp, m.chart, fun _ => ⟨rfl, fun ψ => funext (val · ψ.1)⟩⟩, ⟨_, _, (h.le k).chart, (absurd · m)⟩]
  choose c e chart same using this
  exact ⟨⟨⟨fun _ => .inl ⟨_, fun _ => rfl⟩, @pulls⟩, c, e, chart, Nat.hyperfilter_le_atTop (h.maps.mono fun k m => (same k m).2), bound⟩, _,
    Nat.hyperfilter_le_atTop (h.maps.mono fun k m => (same k m).1)⟩

def faster {P₀ : Type} [Graph.Meets d P₀] {W : Counted P₀} {A₀ A : W.Atlas} (h : ∀ k, (Halves.same W).Maps (A₀.piece k) (A.piece k)) (Y : A₀.Places P) (Y' : A.Places P)
    (val : Y'.val = Y.val) (weak : Y.weak = Y'.weak) : Y.model.Hom Y'.model (· ∘ id) :=
  ⟨⟨fun _ => .inl ⟨_, fun _ => rfl⟩, id⟩, (Halves.same W).change, (h · |>.exp), (h · |>.chart), fun _ ψ => congrArg (fun v p => v p ψ.1) val,
    1, one_pos, fun p => (congrFun weak p).le.trans (one_mul _).ge⟩

variable {G : Given}

variable {C : Choices G} [NeZero d] {X X₀ : Summit.Model P d} {w : FactorWithLines C.pr C.total X}

variable (C) in
def IsLowBase : Prop := ∃ u, Exact.IsBasePolytope (C.pr · |>.det) 0 u ∧ C.total.Pseudo (u - (C.T.innerBase C.target.square.full).size)

theorem eventually_isLowBase : ∀ᶠ C in Main.choices G, IsLowBase C := of_atlases (.of_forall fun _ => trivial) fun C _ => eventually_atlases.2 <| by
  obtain ⟨A₀, v, built, low⟩ := (Total.eventually_legs C.target.square.full).exists
  refine ((C.T.innerBase C.target.square.full).eventually_hom A₀).mono fun A ⟨f, _⟩ => .of_forall fun _ _ _ => ⟨_, built, ?_⟩
  have := low.pull f
  rwa [map_sub, show (C.T.innerBase C.target.square.full).pull majorant = _ from Counted.Base.descends_size.pull_eq] at this

theorem IsLowBase.mem (h : IsLowBase C) (sound : IsSound w) : (C.T.innerBase C.target.square.full).size ∘ w.σ ∈ X.lows (pencils w) := by
  obtain ⟨u, built, low⟩ := h
  have zero : X.IsLow (pencils w) 0 := .of_mem (zero_mem _)
  have a : X.IsLow (pencils w) (u ∘ w.σ) := (built.comp w.σ).rec sound.unit (fun _ => zero.smul _) (fun _ _ a b => a.add b)
    (fun _ _ a => a.smul _) fun _ _ a b => a.sup b
  obtain ⟨_, ⟨-, -, c, z, k⟩, dom⟩ := a.dominated
  exact ⟨w.lifting.pulls (C.T.innerBase _).convex, fun _ => (C.T.innerBase _).nonneg _, c, z, ((k.add fun _ _ z big =>
    .of_convex (Divisors.add_mem (Divisors.smul_mem z.le dom.2) big.1)).add (low.pull w.lifting.hom.some)).mono fun p => le_of_eq (by simp)⟩

theorem turned {P₀ α ι : Type} [Divisors P₀] [Fintype α] [Fintype ι] {d₀} {X₀ : Summit.Model P₀ d₀} {turn : (α → Special G.n) → P → P}
    {R : Seeded C.o ι C.𝓖 X X₀ turn fun p => (C.pr (w.σ p)).det} (h : R.Serves w) (one : turn 1 = id) (moves : ∀ g, ∃ k : Special G.n, ∀ p, w.σ (turn g p) = k • w.σ p) :
    Turned w turn := by
  refine ⟨one, R.pulls, fun g p => by simpa using R.turn_inv g⁻¹ p, fun g s u plain => ?_, (h.factor · · |>.2)⟩
  induction plain with
  | unit φ => exact (R.unit φ).fixed g
  | band => exact (R.neg_band_mem_base w s).fixed g
  | line c m =>
    obtain ⟨υ, k, rfl⟩ := List.mem_map.1 (Long.units_eq w s ▸ m)
    obtain ⟨i, rfl⟩ := (h.lines υ).1 k
    rw [smul_smul]; exact ((R.lines i).1 _).fixed g
  | wall δ m => simpa only [mul_assoc] using! (h.comes_wall m (-s) (δ⁻¹ * exp s)).fixed g
  | base _ =>
    obtain ⟨k, e⟩ := moves g
    refine funext fun p => (congrArg _ (e p)).trans (eq_of_forall_dist_le fun ε z => ?_)
    have same : (C.T.val (k • w.σ p)).comp C.target.square.full.hom.exp = (C.T.val (w.σ p)).comp C.target.square.full.hom.exp :=
      AddMonoidHom.ext fun ψ => (congrArg (C.T.val _) (C.target.square.full.symmetry_exp k ψ)).symm.trans (C.T.val_symmetry k _ _)
    obtain ⟨δ, pos, small⟩ := exists_pos_mul_lt z (Graph.weak (k • w.σ p) + Graph.weak (w.σ p))
    obtain ⟨Δ, -, l⟩ := (C.T.innerBase C.target.square.full).limit δ pos
    refine abs_le.2 ⟨?_, ?_⟩ <;> linarith! [abs_le.1 (l (k • w.σ p)), abs_le.1 (l (w.σ p)), congrArg Δ same]
  | add _ _ a b => exact congrArg₂ (· + ·) a b
  | sup _ _ a b => exact congrArg₂ (· ⊔ ·) a b
  | @smul _ c _ _ a => exact congrArg (c • ·) a

section

variable {A : Atlases C.toScene} {w₀ : FactorWithLines C.pr A.one.model X₀} (low : (C.T.innerBase C.target.square.full).size ∘ w₀.σ ∈ X₀.lows (pencils (C := { C with atlases := A }) w₀))
  (same : w₀.σ = w.σ ∧ w₀.l = w.l ∧ w₀.spare = w.spare)
include low same

omit [NeZero d] in
theorem plain_again ⦃s u⦄ (h : Plain w s u) : Plain (C := { C with atlases := A }) w₀ s u := by
  obtain ⟨σ, l, spare, _⟩ := w₀
  obtain ⟨rfl, rfl, rfl⟩ : σ = w.σ ∧ l = w.l ∧ spare = w.spare := same
  induction h with
  | unit φ => exact .unit φ
  | band => exact Plain.band (C := { C with atlases := A })
  | line c m => exact .line c m
  | wall δ m => exact Plain.wall (C := { C with atlases := A }) δ m
  | base _ => exact .base low
  | add _ _ a b => exact a.add b
  | sup _ _ a b => exact a.sup b
  | smul _ z a => exact a.smul z

theorem norms_again (eq : pencils (C := { C with atlases := A }) w₀ = pencils w) (h : HasNorms (C := { C with atlases := A }) w₀ X₀) : HasNorms w X₀ := by
  have plain := plain_again low same
  obtain ⟨σ, l, spare, _⟩ := w₀
  obtain ⟨rfl, rfl, rfl⟩ : σ = w.σ ∧ l = w.l ∧ spare = w.spare := same
  refine h.imp fun U₀ => .imp_right fun h s k e => (h s k e).imp fun b => .imp_right fun h => h.mono fun H h large => ⟨fun Δ a ε z => ((h large).1 Δ a ε z).mono fun j h =>
    h.mono fun δ h I l _ N U Z W u pos top k => h pos top ?_, fun I l _ N U Z pos top k => (h large).2 pos top ?_⟩
  all_goals exact ⟨k.ample, k.low, k.round, k.fixed, k.top, plain k.plain, k.cvx, k.walls, eq ▸ k.pencils⟩

end

variable (C)

theorem exists_legs : ∃ M ≥ (0 : ℝ), Robustness.Polytopes.legs (C.pr · |>.chain) ≤ M • (C.T.innerBase C.target.square.full).size := by
  obtain ⟨_, ⟨s, ne, rfl⟩, -, eq⟩ := Summit.Total.exists_legs_polytope C.target.square.full
  choose M le using (C.T.innerBase C.target.square.full).bound
  have log := Real.log_pos one_lt_two
  refine ⟨(Real.log 2)⁻¹ * ∑ ψ ∈ s, |M ψ|, by positivity, ?_⟩
  rw [mul_smul, le_inv_smul_iff_of_pos log]
  exact eq.ge.trans fun p => Finset.sup'_le _ _ fun ψ m => (le_of_abs_le (le ψ p)).trans (mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (Finset.single_le_sum (fun ψ _ => abs_nonneg (M ψ)) m)) ((C.T.innerBase _).nonneg p))

variable {C} in
theorem exists_lower {pr : P → C.T.P} (same : ∀ p, (C.pr (pr p)).det = (C.pr (w.σ p)).det) : ∃ M ≥ (0 : ℝ), Robustness.Polytopes.legs (C.pr · |>.chain) ∘ pr ≤ M • lower w :=
  (exists_legs C).imp fun _ ⟨z, l⟩ => ⟨z, fun p => le_of_eq_of_le (by simp only [Function.comp, Robustness.Polytopes.legs, Pi.add_apply, ← FormsAsCovers.Graph.z_eq_of_fieldAnomaly (Graph.Pair.first _), ← Grand.Chain.fieldMirror_z, ← FormsAsCovers.Graph.z_eq_of_fieldAnomaly (Graph.Pair.second _), same])
    ((l (w.σ p)).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ((plain_ends (w := w) 0).2 p)) z))⟩

variable (w) in
structure Serves (A : Atlases C.toScene) (w₀ : FactorWithLines C.pr A.one.model X₀) : Prop where
  norms : HasNorms w X₀
  plain ⦃s u⦄ : Plain w s u → (∃ a > (0 : ℝ), lower w ≤ a • u) → u ∈ {u | (∃ s, Plain (C := { C with atlases := A }) w₀ s u) ∧ ∃ a > (0 : ℝ), lower w ≤ a • u}

variable {C} in
theorem serves {A : Atlases C.toScene} {w₀ : FactorWithLines C.pr A.one.model X₀} (low : IsLowBase { C with atlases := A }) (sound : IsSound (C := { C with atlases := A }) w₀)
    (five : Short.HasFive (C := { C with atlases := A }) w₀) (same : w₀.σ = w.σ ∧ w₀.l = w.l ∧ w₀.spare = w.spare) (eq : pencils (C := { C with atlases := A }) w₀ = pencils w) :
    Serves C w A w₀ := ⟨norms_again (w := w) (A := A) (w₀ := w₀) (low.mem sound) same eq (hasNorms sound five),
  fun s _ h => And.intro ⟨s, plain_again (w := w) (A := A) (w₀ := w₀) (low.mem sound) same h⟩⟩

set_option maxHeartbeats 3200000 in
theorem HasSteps.hasBlurs (steps : HasSteps G) (five : EventuallyOnAllWings G fun _ _ _ _ _ _ w => Short.HasFive w) : ∀ᶠ C : Choices G in Main.choices G, ∀ᶠ A in atlases C.toScene,
    ∀ [C.HasGrids], (∀ a, Long.HasSmoothings (C.oneFactorWithLines a) A.one.model.line.line) ∧ ∀ a, Long.HasSmoothings (C.wings a) A.above.model.line.line.line.line := by
  obtain ⟨Λ, count, steps⟩ := steps
  refine of_atlases (steps.and <| Eventually.and five <| Eventually.and eventuallyOnAllWings_isSound <| (grids G).and <| eventually_isLowBase.and (nonempty_kernels G)) fun C all => ?_
  obtain ⟨A₀, -, five₀, sound₀, _, low₀, -⟩ := all.exists
  have later := all.and (eventually_atlases (p := fun A => (∀ g : Λ C.toScene, EventuallyMapsCharts A₀.one A.one (C.T.symmetry g)) ∧
    ∀ x : Fin 2 × Λ C.toScene, EventuallyMapsCharts A₀.two A.two (C.target.square.symmetry (Pi.mulSingle x.1 x.2.1))) |>.2 ((eventually_eventuallyMapsCharts A₀.one _).mono fun _ a =>
      (eventually_eventuallyMapsCharts A₀.two _).mono fun _ b _ _ => ⟨a, b⟩))
  filter_upwards [later] with A₁ ⟨⟨steps, five₁, sound, _, low₁, ⟨K⟩⟩, one, two⟩
  obtain ⟨A₂, first, ⟨second, five₂, sound₂, _, low₂, -⟩, -, next⟩ := (steps.and later).exists
  filter_upwards [steps, second, all, eventually_atlases (p := fun A => (∀ k, (Halves.same _).Maps (A₁.one.piece k) (A.one.piece k)) ∧
    ∀ k, (Halves.same _).Maps (A₁.two.piece k) (A.two.piece k)) |>.2 ((A₁.one.eventually_maps _).mono fun _ a => (A₁.two.eventually_maps _).mono fun _ b _ _ => ⟨a, b⟩)]
    with A steps second ⟨_, five, sound₃, _, low, _⟩ le _
  let D (A) : Choices G := { C with atlases := A }
  have side {Q : Type} [Divisors Q] {pr : Q → C.T.P} (h : Exact.Pulls pr) : IsConvex (majorant ∘ pr) ∧ 0 ≤ majorant ∘ pr := ⟨h Divisors.majorant_mem, fun _ => (majorant_pos _).le⟩
  refine ⟨fun a => ?_, fun a => ?_⟩
  · have split : Splits ((D A₁).oneFactorWithLines a) (majorant ∘ (·.1.1)) 0 := ⟨side (D A₁).lifting_total.pulls, ⟨.zero, le_rfl⟩, funext fun q =>
      show majorant q.1.1 + |q.1.2| + |q.2| = majorant q.1.1 + 0 + (|q.1.2| + (|q.2| + 0)) by ring⟩
    have fast := serves (w := (D A₁).oneFactorWithLines a) (A := A) low (sound₃.1 a) (five.1 a) ⟨rfl, rfl, rfl⟩ rfl
    exact WingBlurStep.hasBlurs (sound.1 a) split (low₁.mem (sound.1 a)) thins_zero ((turned (K.kernel_serves_of_hasGrids a) (by ext <;> simp) fun _ => ⟨_, fun _ => rfl⟩).thins (sound.1 a)
      (Pi.constMonoidHom Unit _) (fun _ => .inl fun _ => rfl) (serves (w := (D A₁).oneFactorWithLines a) (A := A₀) low₀ (sound₀.1 a) (five₀.1 a) ⟨rfl, rfl, rfl⟩ rfl).norms
      (hasNorms (sound.1 a) (five₁.1 a)) fast.norms
      (fun g m => (receives (one ⟨g, m⟩) A₀.one.places A₁.one.places (ρ := (g⁻¹ • ·)) (fun _ => C.T.moves.convex _)
        (fun p ψ => by simpa only [smul_inv_smul] using! C.T.val_symmetry g (g⁻¹ • p) ψ) ((C.T.moves.bound g⁻¹).imp fun _ => .imp_right fun l p => (l p).2)).line.line)
      (D A₁).lifting_total.hom.some (D A).lifting_total.hom.some split (exists_lower fun _ => rfl) fast.plain ((steps.1 a).choose_spec _) false)
      (faster le.1 A₁.one.places A.one.places rfl rfl).line.line fast.norms
  have lifting (A i) := (D A).lifting_total.andThen ((D A).lifting_side i)
  have split : Splits ((D A₁).wings a) (majorant ∘ (C.side 0 · |>.1.1)) (majorant ∘ (C.side 1 · |>.1.1)) := ⟨side (lifting A 0).pulls, side (lifting A 1).pulls, funext fun q =>
    show majorant q.1.1.1.1 + |q.1.1.1.2| + |q.1.1.2| + |q.1.2| + |q.2| =
      majorant (Twin.π 0 q.1.1.1.1) + majorant (Twin.π 1 q.1.1.1.1) + (|q.1.1.1.2| + (|q.1.2| + (|q.1.1.2| + (|q.2| + 0)))) by rw [Twin.majorant_eq]; ring⟩
  have mid := serves (w := (D A₁).wings a) (A := A₂) low₂ (sound₂.2 a) (five₂.2 a) ⟨rfl, rfl, rfl⟩ rfl
  have fast := serves (w := (D A₁).wings a) (A := A) low (sound₃.2 a) (five.2 a) ⟨rfl, rfl, rfl⟩ rfl
  have slow := serves (w := (D A₁).wings a) (A := A₀) low₀ (sound₀.2 a) (five₀.2 a) ⟨rfl, rfl, rfl⟩ rfl
  have T := turned (K.serves_wings a) (by ext <;> simp [Total.turn]; rfl) fun _ => ⟨_, fun _ => rfl⟩
  have some (i j : Fin 2) : (∀ g, MonoidHom.mulSingle (fun _ => Special G.n) i g j = g) ∨ ∀ g, MonoidHom.mulSingle (fun _ => Special G.n) i g j = 1 := by
    by_cases e : j = i <;> simp [e]
  have maps {A : Atlases C.toScene} {g} (h : EventuallyMapsCharts A₀.two A.two (C.target.square.symmetry g)) := (receives h A₀.above.pairs A.above.pairs (Total.convex_turn _)
    (C.target.square.val_symmetry _) ((Total.bound_turn _).imp fun _ => .imp_right fun l p => (l p).2)).line.line.line.line
  have low (i) := exists_lower (w := (D A₁).wings a) fun q => Total.det_twin (T := C.T) q.1.1.1.1 i 0
  exact WingBlurStep.hasBlurs (sound.2 a) split (low₁.mem (sound.2 a))
    (T.thins (sound.2 a) _ (some 1) slow.norms (hasNorms (sound.2 a) (five₁.2 a)) mid.norms (fun g m => maps (two (1, ⟨g, m⟩))) (lifting A₁ 1).hom.some (lifting A₂ 1).hom.some
      split.symm (low 1) mid.plain ((first.2 a 1).choose_spec _) true)
    (T.thins (sound.2 a) _ (some 0) slow.norms mid.norms fast.norms (fun g m => maps (next (0, ⟨g, m⟩))) (lifting A₂ 0).hom.some (lifting A 0).hom.some
      split (low 0) fast.plain ((second.2 a 0).choose_spec _) false) (faster le.2 A₁.above.pairs A.above.pairs rfl rfl).line.line.line.line fast.norms

end FormsAsCovers.Summit.Far.WingBlurStep
