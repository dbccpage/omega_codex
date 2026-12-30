import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LineRemoval
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.Kernels.SmallCharts
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.Kernels.ModelExistence

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far
open Filter Topology Main Fibres Joint Diagonal.True
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Cover.Model (Special)

variable {G : Given} {C : Choices G}

theorem exists_scale (s : ℝ) : ∃ g : GL (Fin (Graph.base G.n)) Grand.𝔸, ∀ p : Graph.Pair G.n, (Exact.scale s p).det = g • p.det := ⟨_, fun _ => rfl⟩

namespace Seeded
variable {P P₀ α ι : Type} [Divisors P] [Divisors P₀] [Fintype α] [Fintype ι] {d d₀ : ℕ} {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {turn : (α → Special G.n) → P → P}
  (w : FactorWithLines C.pr C.total X) (R : Seeded C.o ι C.𝓖 X X₀ turn fun p => (C.pr (w.σ p)).det) {u : P → ℝ}

structure Serves : Prop where
  lines (υ) : υ ∈ w.l.map (fun x p => (x.1 p).2) ++ w.spare ↔ ∃ i, R.along.υ i = υ
  factor : ∀ x ∈ w.l, (∀ p, (C.pr (x.1 p).1).det = (C.pr (w.σ p)).det) ∧ ∃ i, ∀ g p, x.1 (turn g p) = Prod.map ((g i)⁻¹ • ·) id (x.1 p)

theorem neg_band_mem_base (s) : R.Comes (-placeClassProfile w s) := R.comp_mem_base_of_line_multiple C.classes.outer.own (Exact.place C.k (-s) ∘ w.σ) _ (fun p => (exists_scale (G := G) (-s)).choose_spec (C.pr (w.σ p))) (.inl rfl)

namespace Serves
variable {w R} (h : R.Serves w)
include h

theorem comes_wall {x} (m : x ∈ w.l) (s t : ℝ) : R.Comes fun p => C.classes.far.Z (Exact.place C.k s (x.1 p).1, t * (x.1 p).2) :=
  R.comp_mem_base_of_line_multiple C.classes.far.own (fun p => (Exact.place C.k s (x.1 p).1, t * (x.1 p).2)) _ (fun p => ((exists_scale s).choose_spec (C.pr (x.1 p).1)).trans (congrArg (_ • ·) ((h.factor x m).1 p)))
    (.inr ⟨t, ((h.lines _).1 (List.mem_append_left _ (List.mem_map_of_mem m))).imp fun _ e => congrArg (t • ·) e.symm⟩)

theorem takes {x} (m : x ∈ w.l) : ∃ i, ∀ g p, Exact.Takes (fun p => C.pr (x.1 p).1) (Grand.resGL G.n (g i)⁻¹.toGL) p (turn g p) :=
  (h.factor x m).2.imp fun i e g p => by simp [Exact.Takes, e, Scene.pr, C.T.moves.eq]

theorem size_mem [NeZero d] (sound : IsSound w) : R.size ∈ X.lows (pencils w) := by
  obtain ⟨u, built, low⟩ := R.low
  have zero : X.IsLow (pencils w) 0 := .of_mem (zero_mem _)
  have a : X.IsLow (pencils w) u := built.rec sound.unit (fun _ => zero.smul _) (fun _ _ a b => a.add b) (fun _ _ a => a.smul _) fun _ _ a b => a.sup b
  have b (i) : X.IsLow (pencils w) (R.along.υ i) := sound.line 0 _ (by simpa [units, spare] using (h.lines _).2 ⟨i, rfl⟩)
  obtain ⟨_, ⟨-, -, c, z, k⟩, dom⟩ := (a.add (Finset.sum_induction (s := .univ) _ _ (fun _ _ => .add) zero fun i _ => (b i).sup (b i).neg)).dominated
  exact ⟨R.comes_size.convex, R.size_nonneg, c, z, ((k.add fun _ _ z big => .of_convex (Divisors.add_mem (Divisors.smul_mem z.le dom.2) big.1)).add low).mono
    fun p => le_of_eq (by simp [abs_eq_max_neg])⟩

theorem mem_lows_pencils [NeZero d] (sound : IsSound w) (m : u ∈ R.map.base.cone) : u ∈ X.lows (pencils w) := by
  obtain ⟨comes, z⟩ := Footed.mem_cone.1 m
  obtain ⟨M, l⟩ := comes.exists_le
  exact ⟨comes.convex, z, ((X.lows _).smul_mem (abs_nonneg M) (h.size_mem sound)).2.2.imp fun _ => .imp_right (·.mono
    (sub_le_sub_left (l.trans (smul_le_smul_of_nonneg_right (le_abs_self M) R.size_nonneg)) _))⟩

end Serves
end Seeded

theorem _root_.FormsAsCovers.Summit.Main.Scene.hasGenerators (X : Scene G) : Powers.HasGenerators X.surface.F.consts :=
  let ⟨_, N, dim, e⟩ := X.target.finiteDim; e ▸ Powers.CoverField.hasGenerators N dim

theorem _root_.FormsAsCovers.Summit.Main.Scene.exists_small (X : Scene G) (s : Finset _) : ∃ C : X.target.square.full.source.Small, ∀ ψ ∈ s, ψ ∈ C.V :=
  X.target.square.full.source.exists_small s (fun j => Total.Core.IsFull.hasGenerators X.hasGenerators (Total.Core.lower j)) X.target.square.full.generated

def _root_.FormsAsCovers.Summit.Main.Scene.smallChart (X : Scene G) (s : Finset X.target.square.full.source.E) : X.target.square.full.source.Small := (X.exists_small s).choose

theorem _root_.FormsAsCovers.Summit.Main.Scene.mem_smallChart (X : Scene G) {s ψ} (m : ψ ∈ s) : ψ ∈ (X.smallChart s).V := (X.exists_small s).choose_spec ψ m

variable (C) in
structure Kernels (small : C.target.square.full.source.Small) where
  one : ModelWithoutLines C.o C.𝓖 C.total (fun g p => (g ())⁻¹ • p) fun p => (C.pr p).det
  two : ModelWithoutLines C.o C.𝓖 C.square (Total.turn ·⁻¹) fun p => (C.pr (Twin.π 0 p)).det
  one_eq : ∃ (k : Counted.IsGood C.T.P (W := C.T.counted) C.target.square.full.fibres small C.atlases.one) (S : _),
    one.ready.B = k.fibred C.atlases.one.places S ∧ one.ready.Φ.hom = C.T.counted.flow ∧ one.label = fun g => (C.T.symmetry (g ())).change.hom
  two_eq : ∃ (k : Counted.IsGood _ C.target.square.fibres small C.atlases.two) (S : _),
    two.ready.B = k.fibred C.atlases.above.places S ∧ two.ready.Φ.hom = C.target.square.counted.flow ∧ two.label = (C.target.square.symmetry · |>.change.hom)
  under : Total.IsUnder C.target.square.full one id ∧ Total.IsUnder C.target.square.full two (Twin.π 0)

namespace Kernels
variable {small : C.target.square.full.source.Small} (K : Kernels C small)

abbrev shortWing := K.one.seeded.line
abbrev shortWings := K.two.seeded.line.line.line
abbrev doubleLineProduct := K.one.seeded.line.line
abbrev wings := K.two.seeded.line.line.line.line

theorem serves_shortWing [C.HasGrids] (a) : K.shortWing.Serves (C.shortWing a) :=
  ⟨fun υ => by
    rw [Option.exists]
    change _ ↔ (·.2) = υ ∨ _; simp [eq_comm], List.forall_mem_singleton.2 ⟨fun _ => rfl, (), fun _ _ => rfl⟩⟩

theorem serves_shortWings [C.HasGrids] (a) : K.shortWings.Serves (C.shortWings a) :=
  ⟨fun υ => by
    iterate 3 rw [Option.exists]
    change _ ↔ (·.2) = υ ∨ (·.1.2) = υ ∨ (·.1.1.2) = υ ∨ _; simp [eq_comm]; tauto,
    List.forall_mem_cons.2 ⟨⟨fun _ => rfl, 0, fun _ _ => rfl⟩, List.forall_mem_singleton.2 ⟨fun q => congrArg Prod.fst q.1.1.1.same.symm, 1, fun _ _ => rfl⟩⟩⟩

theorem kernel_serves_of_hasGrids [C.HasGrids] (a) : K.doubleLineProduct.Serves (C.oneFactorWithLines a) :=
  ⟨fun υ => by
    rw [Option.exists, Option.exists]
    change _ ↔ (·.2) = υ ∨ (·.1.2) = υ ∨ _; simp [eq_comm, or_comm], List.forall_mem_singleton.2 ⟨fun _ => rfl, (), fun _ _ => rfl⟩⟩

theorem serves_wings [C.HasGrids] (a) : K.wings.Serves (C.wings a) :=
  ⟨fun υ => by
    iterate 4 rw [Option.exists]
    change _ ↔ (·.2) = υ ∨ (·.1.2) = υ ∨ (·.1.1.2) = υ ∨ (·.1.1.1.2) = υ ∨ _; simp [eq_comm]; tauto,
    List.forall_mem_cons.2 ⟨⟨fun _ => rfl, 0, fun _ _ => rfl⟩, List.forall_mem_singleton.2 ⟨fun q => congrArg Prod.fst (C.twin q).same.symm, 1, fun _ _ => rfl⟩⟩⟩

theorem exists_one {ψ} (m : ψ ∈ small.V) : ∃ v, (C.total.chart K.one.ready.B.stage).x (K.one.ready.B.exp v) = C.T.counted.x (C.target.square.full.hom.exp ψ) ∧
    ∀ p, C.total.val K.one.ready.B.stage p (K.one.ready.B.exp v) = C.T.val p (C.target.square.full.hom.exp ψ) := by
  obtain ⟨k, S, e, -⟩ := K.one_eq
  rw [e]; exact ⟨⟨ψ, m⟩, Source.Piece.x .., fun _ => rfl⟩

theorem exists_two {ψ} (m : ψ ∈ small.V) : ∃ v,
    (C.square.chart K.two.ready.B.stage).x (K.two.ready.B.exp v) = C.target.square.counted.x (C.target.square.fibres.hom.exp ψ) ∧
      ∀ p, C.square.val K.two.ready.B.stage p (K.two.ready.B.exp v) = C.T.val (Twin.π 0 p) (C.target.square.full.hom.exp ψ) := by
  obtain ⟨k, S, e, -⟩ := K.two_eq
  rw [e]; exact ⟨⟨ψ, m⟩, Source.Piece.x .., fun p =>
    (congrArg (Total.HasSquare.val C.T p) (expMap_expMap (Square.kinds C.𝓖 C.𝓗 C.surface 1) (.at' 0) Total.Core.lower ψ).symm).trans (Total.HasSquare.val_expo_eq_val_proj ..)⟩

end Kernels

theorem eventually_kernels (S : ∀ C : Choices G, Set C.target.square.full.source.E) (count : ∀ C, (S C).Countable) (early : ∀ C A, S { C with atlases := A } = S C) :
    ∀ᶠ C : Choices G in Main.choices G, ∀ s : Finset _, ↑s ⊆ S C → Nonempty (Kernels C (C.smallChart s)) := by
  refine eventually_choices.2 fun X => .of_forall fun k => (Total.eventually_isGauged X.target.square.full).mono fun o large => .of_forall fun N => .of_forall fun ε A =>
    .of_forall fun bad => .of_forall fun η => .of_forall fun κ K B => ?_
  obtain no | ⟨⟨some⟩⟩ := isEmpty_or_nonempty (Atlases X)
  · exact .of_forall fun _ => .of_forall fun _ above spare => no.elim ⟨_, _, above, spare⟩
  let C : Choices G := ⟨X, k, o, N, ε, A, η, κ, bad, K, B, some⟩
  have := (Set.countable_ofPred_finite_subset (count C)).to_subtype
  have : Countable {s : Finset X.target.square.full.source.E // ↑s ⊆ S C} :=
    Function.Injective.countable (β := {t | t.Finite ∧ t ⊆ S C}) (f := fun s => ⟨s.1, s.1.finite_toSet, s.2⟩) fun _ _ e => Subtype.ext (Finset.coe_injective (congrArg Subtype.val e))
  let small (s : {s : Finset X.target.square.full.source.E // ↑s ⊆ S C}) := X.smallChart s.1
  filter_upwards [Total.eventually_polarisationWithoutLines X.target.square.full X.hasGenerators large small] with one first
  filter_upwards [X.target.square.eventually_polarisationWithoutLines X.hasGenerators large small] with two second above spare s sub
  replace sub : ↑s ⊆ S C := sub.trans (early C ⟨one, two, above, spare⟩).le
  obtain ⟨⟨R, _, _, u, a⟩, R', _, _, v, b⟩ := And.intro (first ⟨s, sub⟩) (second above ⟨s, sub⟩)
  exact ⟨R, R', ⟨_, _, a⟩, ⟨_, _, b⟩, u, v⟩

variable (G) in
theorem nonempty_kernels : ∀ᶠ C : Choices G in Main.choices G, Nonempty (Kernels C (C.smallChart ∅)) :=
  (eventually_kernels (fun _ => ∅) (by simp) fun _ _ => rfl).mono fun _ h => h ∅ (by simp)

end FormsAsCovers.Summit.Far
