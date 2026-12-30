import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.StableLattices.TopClass.LevelDataExistence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.Tilts.PathExistence

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Far.Steady
open Filter Topology Main Joint Fibres
open Grand.Limit (Divisors IsConvex)
open _root_.FormsAsCovers.Summit.Far.Short hiding PointGeometry HasWays HasWaysAtPoints baseExponents countable_stock baseExponents_early ways

variable {G : Given} {C : Choices G} {P P₀ α : Type} (ι : Type) [Divisors P] [Divisors P₀] [Nonempty P₀] [Fintype α] [Fintype ι] [DecidableEq ι] {d d₀ : ℕ} [NeZero d] [NeZero d₀]
  {X : Summit.Model P d} (X₀ : Summit.Model P₀ d₀) (turn : (α → Cover.Model.Special G.n) → P → P) {w : FactorWithLines C.pr C.total X} (mid : P → P) {s : ℚ} (ρ : Rig w s)

set_option genInjectivity false in
set_option genSizeOfSpec false in
set_option maxHeartbeats 800000 in
structure FlatGeometry (φ : Grand.Exponent (Graph.base G.n)) (guides : Finset (Option ℝ)) where
  R : Seeded C.o ι C.𝓖 X X₀ turn fun p => (C.pr (w.σ p)).det
  {A : C.chained.counted.Atlas}
  {small : C.target.square.full.source.Small}
  S : R.Stands A small
  serves : R.Serves w
  mul : R.along.Multiplies
  eq : middle R.along.toProduct = mid
  same : S.σ ∘ R.along.fst = w.σ
  r : Line.PrimeToPointPath S.upon.base S.blank.Ω S.blank.ord (torusOf A).ord (cond · nowhere (Boxes.reference (goodPrime C.classes) w.factors.family.dets ρ.eq.1))
  node : r.Node (goodPrime C.classes) (C.pr <| w.σ ·) guides
  T : Strip S.blank.Ω
  foot : Foot T (torusOf A)
  leads : Leads node foot
  wide : r.wide false = Boxes.whole (goodPrime C.classes) fun p => (C.pr (w.σ p)).det
  flat : Long.flat w s φ = (2 : ℝ) • S.blank.ord T.y
  dets (j i) : ∃ ψ, S.blank.ord (T.cut j i) = Wild.orders (fun p => (C.pr (w.σ p)).det) ψ
  tame {Z : P → ℝ} : (∃ a, ∀ p, Z p ≤ a * (ρ.b.z p + max (-Exact.Theta.theta (Exact.scale (-s) (C.pr (w.σ p)))) 0)) → ∃ c : NNReal, Z ≤ (c : ℝ) • (ρ.b.z + (T.core S.blank.ord 0)⁻)

variable (w) {ι X₀} in
def HasWays (f : Line.Product ι X₀ X) : Prop := ∀ (s : ℚ) (ρ : Rig w s), ∀ φ ∈ Long.flats C.classes, ∀ guides, ∃ x : FlatGeometry ι X₀ turn (middle f) ρ φ guides, x.R.along.toProduct = f

variable (C) in
def exponents : Set (Grand.Exponent (Graph.base G.n)) := (⋃ s : ℚ, stripExponentsAt C (goodPrime C.classes) s) ∪ ⋃ F, Boxes.guided (goodPrime C.classes) F

variable {ι X₀ turn} in
set_option maxHeartbeats 1600000 in
theorem hasWays (onto : w.σ.Surjective) {f : Line.Product ι X₀ X} {A} (reach : ∀ φ ∈ exponents C, C.exponent φ ∈ reached A) (stands : ∀ F ⊆ exponents C, F.Finite → ∃ small,
    (∀ φ ∈ F, C.exponent φ ∈ Source.Small.V small) ∧ ∃ (R : Seeded C.o ι C.𝓖 X X₀ turn fun p => (C.pr (w.σ p)).det) (S : R.Stands A small),
      R.Serves w ∧ R.along.Multiplies ∧ R.along.toProduct = f ∧ S.σ ∘ R.along.fst = w.σ) : HasWays turn w f := fun s ρ φ flat guides => by
  obtain ⟨F, ⟨finite, sub⟩, all⟩ := exists_leads (goodPrime C.classes) s flat w guides w.factors.family.dets ⟨ρ.eq.1, ρ.eq.2.1⟩
  replace sub : F ⊆ exponents C := fun _ m => (sub m).imp (Set.mem_iUnion.2 ⟨s, ·⟩) (Set.mem_iUnion.2 ⟨guides, ·⟩)
  obtain ⟨small, mem, R, S, serves, mul, eq, same⟩ := stands _ sub finite
  obtain ⟨r, node, T, foot, leads, wide, flat, dets, tame⟩ := all (small := small) S.upon.base (ord := S.blank.ord)
    (fun φ => funext fun q => (congrFun (pull_exponent φ.2.1) _).trans (congrArg (Grand.Chain.val · φ.1) (S.chain q).symm)) (fun φ m => ⟨reach φ (sub m), mem φ m⟩)
    fun p => (onto p.1).imp fun q e φ => (congrArg (C.chained.pull ((torusOf A).ord φ)) ((congrFun same q).trans e)).trans (Counted.Base.pull_val (B := C.chained) p)
  exact ⟨{ R, S, serves, mul, eq := congrArg middle eq, same, r, node, T, foot, leads, wide, flat, dets, tame }, eq⟩

variable (C) in
def flatExponents : Set C.target.square.full.source.E := C.exponent '' exponents C

theorem countable_stock (C : Choices G) : (flatExponents C).Countable := ((Set.countable_iUnion fun _ => countable_stripExponentsAt ..).union (countable_guided _)).image _

variable (G) in
set_option maxHeartbeats 1600000 in
theorem eventually_stock : ∀ᶠ C : Choices G in Main.choices G, ∃ A, (∀ φ ∈ exponents C, C.exponent φ ∈ reached A) ∧ ∀ F ⊆ exponents C, F.Finite →
    ∃ small, (∀ φ ∈ F, C.exponent φ ∈ Source.Small.V small) ∧ ∃ K : Kernels C small, Nonempty (Bases A K) := by
  filter_upwards [eventually_kernels (G := G) flatExponents countable_stock fun _ _ => rfl, eventually_bases (G := G) flatExponents countable_stock fun _ _ => rfl] with C kernels ⟨A, reach, bases⟩
  refine ⟨A, fun φ m => reach _ ⟨φ, m, rfl⟩, fun F sub fin => ?_⟩
  replace fin : Set.Finite (α := C.target.square.full.source.E) (C.exponent '' F) := fin.image _
  have le : ↑fin.toFinset ⊆ flatExponents C := fin.coe_toFinset.trans_subset (Set.image_mono sub)
  exact ⟨_, fun φ m => C.mem_smallChart (fin.mem_toFinset.2 ⟨φ, m, rfl⟩), (kernels _ le).some, bases _ le _⟩

end FormsAsCovers.Summit.Far.Steady
