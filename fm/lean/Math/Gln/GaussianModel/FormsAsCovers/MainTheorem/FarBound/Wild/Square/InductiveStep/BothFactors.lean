import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.InductiveStep.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.GeometricData.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.FactorSteps.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.Kernels.Main

noncomputable section

namespace FormsAsCovers.Summit.Far.WingBlurStep

open Transport Filter Topology Set Main Summit.Boundary Joint
open Fibres (FactorWithLines)
open Grand (resGL)
open Grand.Limit (Divisors IsConvex majorant)
open FormsAsCovers.Cover.Model (Special)
open Robustness.Whole.SquareSetting (Data)
open scoped Grand.Volume

variable {P : Type} [Divisors P] {d : ℕ} {X X₁ : Summit.Model P d}

theorem Step.mono {F : Robustness.Factor X₁} {𝓖 𝓖' A R size bases} (h : Step X F 𝓖 A R size) (le : 𝓖 ≤ 𝓖') (sub : bases ⊆ F.bases) : Step X { F with bases } 𝓖' A R size := by
  have good {I H} {S : Robustness.Scale I H} {U Z β a Δ ε} (k : Robustness.Factor.IsGood { F with bases } S U Z β a Δ ε) : F.IsGood S U Z β a Δ ε :=
    { k with own := ⟨k.own.1, k.own.2⟩, moved ρ m := ⟨(k.moved ρ m).1, (k.moved ρ m).2⟩, few := k.few.imp fun _ k => k.mono fun _ k => ⟨k.1, fun g m => sub (k.2 g m)⟩ }
  intro m
  obtain ⟨c, c1, K, K1, h⟩ := h m
  refine ⟨c, c1, K, K1, fun b z => ?_⟩
  obtain ⟨ε, ε0, δ, δ0, h⟩ := h b z
  refine ⟨ε, ε0, δ, δ0, fun β m l i => (h β m l i).mono fun j h => h.mono fun H h top same big U am mem cv s z =>
    (h top same big am mem cv s z).imp fun _ => .imp_right fun h V e => (h e).mono fun Δ h r k one => (h r k one).imp fun _ => .imp_right fun h Z m l I S a fin one => ?_⟩
  exact h (sub m) l S (good a) (fun X' _ u ν c a b x y => (fin X' a b x y).imp fun _ => .imp_right fun h ε p => (h ε p).imp fun _ => .imp_left (le ·)) (one.imp fun _ => .imp_right good)

variable {G : Given} {C : Choices G} [NeZero d] {w : FactorWithLines C.pr C.total X}

theorem isInner_plain {P₀ α ι : Type} [Divisors P₀] [Fintype α] [Fintype ι] {d₀} {X₀ : Summit.Model P₀ d₀} {turn : (α → Special G.n) → P → P}
    (R : Seeded C.o ι C.𝓖 X₁ X₀ turn fun p => (C.pr (w.σ p)).det)
    (h : (∀ υ, υ ∈ w.l.map (fun x p => (x.1 p).2) ++ w.spare ↔ ∃ i, R.along.υ i = υ) ∧ ∀ x ∈ w.l, ∀ p, (C.pr (x.1 p).1).det = (C.pr (w.σ p)).det)
    (units : ∀ f, R.IsInner fun p => (C.pr (w.σ p)).det.G f)
    (lines : ∀ υ ∈ Five.coords w, ∀ t : ℝ, R.IsInner (t • υ)) (size : R.IsInner ((C.T.innerBase C.target.square.full).size ∘ w.σ)) {s u} (k : Long.Plain w s u) : R.IsInner u := by
  have all (i) := lines _ ((h.1 _).2 ⟨i, rfl⟩)
  induction k with
  | unit φ => exact units φ
  | band => exact R.isInner_comp_of_isOwn units all C.classes.outer.own (Exact.place C.k (-s) ∘ w.σ) _ (fun p => (exists_scale (G := G) (-s)).choose_spec (C.pr (w.σ p))) (.inl rfl)
  | line c m =>
    obtain ⟨υ, i, rfl⟩ := (List.mem_map (f := (Real.exp s • ·)) (l := Five.coords w)).1 (by rw [Five.coords, List.map_append, List.map_map]; exact m)
    rw [smul_smul]; exact lines υ i _
  | @wall x δ m =>
    obtain ⟨i, e⟩ := (h.1 _).1 (List.mem_append_left _ (List.mem_map_of_mem m))
    exact R.isInner_comp_of_isOwn units all C.classes.far.own (Exact.thin δ ∘ place s x.1) _
      (fun p => ((exists_scale (-s)).choose_spec (C.pr (x.1 p).1)).trans (congrArg (_ • ·) (h.2 x m p))) (.inr ⟨δ⁻¹ * Real.exp s, i, e ▸ funext fun _ => (mul_assoc ..).symm⟩)
  | base => exact size
  | add _ _ a b => exact a.add b
  | sup _ _ a b => exact a.sup b
  | smul _ z a => exact a.smul z

theorem steps_of [NeZero (2 * Grand.frank G.n - 2)] {c : Robustness.Polytopes.Ready C.L G.n} (D : Data X c) {Λ pr turn all}
    (step : ∀ slack, Step X (D.slowFactor slack) ((𝓝 1 ⊓ 𝓟 (D.footed.labels univ)).map D.turns) (D.π majorant) D.rest D.footed.size) (labels : D.labels = Λ)
    (hodge : ∀ j, D.π (c.Θ.Q D.χ j) = c.Θ.Q (C.pr · |>.chain) j ∘ pr) (own : D.π majorant = majorant ∘ pr)
    (base : D.turns = all ∧ D.footed.size = lower w ∧ ∀ ⦃s u⦄, Long.Plain w s u → D.footed.IsInner u) (one : ∀ g, all (Pi.mulSingle D.o g) = turn g) :
    Steps D.slow w Λ pr turn all D.rest := ⟨c.Θ, fun slack => by
  obtain ⟨⟨rfl, size, inner⟩, rfl⟩ := And.intro base labels
  obtain rfl : D.turn = turn := funext fun g => (D.turns_eq g).symm.trans (one g)
  simp only [factor, ← hodge, ← own, ← size]
  refine (step slack).mono (map_mono (inf_le_inf_left _ (principal_mono.2 fun _ h i => D.footed_le (h i).1))) fun _ ⟨⟨_, k⟩, l⟩ => ⟨⟨(inner k).1, l⟩, inner k⟩⟩

variable (G) in
def HasStep : Prop := ∀ (Y : Scene G) [NeZero (2 * Grand.frank G.n - 2)] {c : Robustness.Polytopes.Ready Y.L G.n} {P : Type} [Divisors P] {d} [NeZero d] {X : Summit.Model P d} (D : Data X c),
  D.IsInscribed → (D.other = 0 → D.rest = 0) → ∀ slack, Step X (D.slowFactor slack) ((𝓝 1 ⊓ 𝓟 (D.footed.labels univ)).map D.turns) (D.π majorant) D.rest D.footed.size

set_option maxHeartbeats 1600000

open Halves Diagonal.True.Footed

variable [NeZero (2 * Grand.frank G.n - 2)] (step : HasStep G) [C.HasGrids] {Λ : Subgroup (Special G.n)}

include step in
theorem steps_one {X X₁} {R : ModelWithoutLines C.o C.𝓖 X₁ (fun (g : Unit → Special G.n) (p : C.T.P) => (g ())⁻¹ • p) (C.pr · |>.det)} (base : IsTrueBase C.target.square.full R.toFooted id)
    (e : X = C.total) (h : HasBasis X () 0 Λ (C.pr · |>.chain) (fun _ => id) R.toFooted) (a) :
    Steps X₁.line.line (C.oneFactorWithLines a) Λ (·.1.1) (turnOne C) (fun g : Unit → _ => turnOne C (g ())) 0 := by
  subst e
  obtain ⟨c, slower, D, _, ⟨B⟩, is, rfl, ⟨⟩⟩ := h
  let E := B.line.line.data (by simp [Finset.eq_empty_of_forall_notMem (s := ({()} : Finset Unit)ᶜ)]; rfl)
  refine steps_of E (step C.toScene E (is.inscribed.line.line.data B.line.line _) B.line.line.sized.alone) is.labels (fun j => congrArg (· ∘ fun p : C.One => p.1.1) (is.hodge () j))
    (congrArg (· ∘ fun p : C.One => p.1.1) (is.size ())) (is.base (fun _ turn R => (fun g => Prod.map (Prod.map (turn g) id) id) = (fun g : Unit → _ => turnOne C (g ())) ∧
      R.line.line.size = lower (C.oneFactorWithLines a) ∧ ∀ ⦃s u⦄, Long.Plain (C.oneFactorWithLines a) s u → R.line.line.IsInner u) ⟨rfl, ?_, fun _ _ => ?_⟩) fun _ => rfl
  · ext; simp [size_line, base.size_eq, lower, Five.coords, add_assoc]
  refine isInner_plain (w := C.oneFactorWithLines a) R.seeded.line.line ⟨fun υ => by
      rw [Option.exists, Option.exists]
      change _ ↔ (fun p : C.One => p.2) = υ ∨ (fun p : C.One => p.1.2) = υ ∨ _; simp [eq_comm, or_comm], List.forall_mem_singleton.2 fun _ => rfl⟩
    (fun f => (base.det f).line.line) ?_ (base.size_eq ▸ base.size).line.line
  exact List.forall_mem_cons.2 ⟨fun t => (IsInner.snd (R := R.toFooted) t).line, List.forall_mem_singleton.2 IsInner.snd⟩

include step in
theorem steps_two {X X₁ i} {R : ModelWithoutLines C.o C.𝓖 X₁ (Total.turn (T := C.T) ·⁻¹) fun p => (C.pr (Twin.π 0 p)).det} (base : IsTrueBase C.target.square.full R.toFooted (Twin.π 0))
    (e : X = C.square) (h : HasBasis X i (majorant ∘ Twin.π (1 - i)) Λ (C.pr · |>.chain) Twin.π R.toFooted) (a) :
    Steps X₁.line.line.line.line (C.wings a) Λ (C.side i · |>.1.1) (turnTwo C i) (turnBoth C) (majorant ∘ (C.side (1 - i) · |>.1.1)) := by
  subst e
  obtain ⟨c, slower, D, _, ⟨B⟩, is, rfl, ⟨⟩⟩ := h
  let E := B.line.line.line.line.data (by
    rw [show ({i} : Finset (Fin 2))ᶜ = {1 - i} by clear B; revert i; decide, Finset.sum_singleton]; exact congrArg (· ∘ C.twin) (is.size _).symm)
  refine steps_of E (step C.toScene E (is.inscribed.line.line.line.line.data B.line.line.line.line _) B.line.line.line.line.sized.alone)
    is.labels (fun j => congrArg (· ∘ C.twin) (is.hodge i j)) (congrArg (· ∘ C.twin) (is.size i))
    (is.base (fun _ turn R => (fun g => Prod.map (Prod.map (Prod.map (Prod.map (turn g) id) id) id) id) = turnBoth C ∧ R.line.line.line.line.size = lower (C.wings a) ∧
      ∀ ⦃s u⦄, Long.Plain (C.wings a) s u → R.line.line.line.line.IsInner u) ⟨rfl, ?_, fun _ _ => ?_⟩) fun _ => rfl
  · ext; simp [size_line, base.size_eq, lower, Five.coords]; ring!
  refine isInner_plain (w := C.wings a) R.seeded.line.line.line.line ⟨fun υ => by
      iterate 4 rw [Option.exists]
      change _ ↔ (fun p : C.Two => p.2) = υ ∨ (fun p : C.Two => p.1.2) = υ ∨ (fun p : C.Two => p.1.1.2) = υ ∨ (fun p : C.Two => p.1.1.1.2) = υ ∨ _
      simp [eq_comm]; tauto,
    List.forall_mem_cons.2 ⟨fun _ => rfl, List.forall_mem_singleton.2 fun q => congrArg Prod.fst (C.twin q).same.symm⟩⟩
    (fun f => (base.det f).line.line.line.line) (fun υ m t => ?_) (base.size_eq ▸ base.size).line.line.line.line
  obtain rfl | rfl | rfl | rfl : υ = (·.2) ∨ υ = (·.1.2) ∨ υ = (·.1.1.2) ∨ υ = (·.1.1.1.2) := by simp [Five.coords] at m; tauto
  exacts [.snd t, (IsInner.snd (R := R.line.line) t).line, (IsInner.snd (R := R.line) t).line.line, (IsInner.snd (R := R.toFooted) t).line.line.line]

omit [NeZero (2 * Grand.frank G.n - 2)] in
theorem HasStep.hasSteps (step : HasStep G) : HasSteps G := by
  choose Γ₁ one single using fun Y : Scene G => eventually_single Y.target.square.full Y.hasGenerators (Y.smallChart ∅)
  choose Γ₂ two double using fun Y : Scene G => eventually_double Y.target.square Y.hasGenerators (Y.smallChart ∅)
  have pos (Y : Scene G) : NeZero (2 * Grand.frank G.n - 2) := ⟨by have := Y.T.rank; omega⟩
  choose Λ E count few bases using fun Y : Scene G => haveI := pos Y; exists_bases Y.target.square.full Y.hasGenerators ((one Y).union (two Y))
  refine ⟨Λ, count, eventually_choices.2 fun Y => .of_forall fun k => (Total.eventually_hasGauge Y.target.square.full).mono fun o large => .of_forall fun N => .of_forall fun ε T =>
    .of_forall fun bad => .of_forall fun η => .of_forall fun κ K tower => ?_⟩
  have := few Y; have := pos Y
  filter_upwards [single Y large, double Y large, Counted.aligned_le Y.T.eventually_inscribes,
    Counted.aligned_le (Kept.eventually_isEven (W := Y.T.counted) Y.target.square.full.fibres), Counted.aligned_le (eventually_countable_forall.2 fun ψ : E Y => eventually_all.2 fun i =>
    Y.T.counted.eventually_mem ((Kept.port (W := Y.T.source) Y.target.square.full.fibres i).exp ψ.1))] with A₀ ⟨R, le, base, _, ready⟩ double inscribes even has
  filter_upwards [double, Counted.aligned_le (Kept.eventually_isEven (W := Y.target.square.counted) Y.target.square.fibres),
    Counted.aligned_le (eventually_countable_forall.2 fun ψ : E Y => eventually_all.2 fun i =>
    Y.target.square.counted.eventually_mem ((Kept.port Y.target.square.fibres i).exp ψ.1))] with B₀ double even' has' above spare
  obtain ⟨R', le', base', _, ready'⟩ := double above
  have first := bases Y ready (le.trans subset_union_left) inscribes even (fun _ _ φ => φ.2) has
  have second := bases Y ready' (le'.trans subset_union_right) inscribes even' (fun i m φ => (above i m).mem φ.2) has'
  refine eventually_atlases.2 ((first ()).mono fun A first => (eventually_all.2 second).mono fun B second high room => ?_)
  intro grids
  let C : Choices G := ⟨Y, k, o, N, ε, T, η, κ, bad, K, tower, A, B, high, room⟩
  obtain ⟨s, e⟩ := Suits.model_eq A₀ A
  have x := steps_one (C := C) step base e (first s)
  have y (a i) := steps_two (C := C) step base' (model_above above high) (second i (suits_above above high)) a
  exact ⟨x, y⟩

end FormsAsCovers.Summit.Far.WingBlurStep
