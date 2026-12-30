import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.Tilts.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.PointGeometryExistence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.PathsFromPointGeometry
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.TameFrames
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.MiddleLevels
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.SizeFormula

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Short
open Filter Main Joint Fibres
open Grand.Limit (Divisors IsConvex)

variable {G : Given} {C : Choices G} {T : Set (Grand.Exponent (Graph.base G.n))}

abbrev Trail.all {s inner} (t : Trail C s inner) := Boxes.Trail.needs t ∅ ∪ .range t.v

variable (C T) in
structure Suffices : Prop where
  countable : T.Countable
  guided (F) : Boxes.guided (goodPrime C.classes) F ⊆ T
  ball (s : ℚ) {l} : 0 < l → ∀ i, letI B := ((lenses C.classes).balls l).ball i; ∃ t : Trail C s B.core, t.all ⊆ T ∧ t.IsTamed ∧ t.far = B.wide ∘ Exact.place C.k (-s) ∧
    ∀ j p, 0 < B.wide (Exact.place C.k (-s) p) → (∀ i, 0 < (C.pr p).det.val (t.u j i)) → ‖graph C (Exact.place C.k (-s) p) - B.β‖ ≤ 1 / (j + 1)
  prime (s : ℚ) (x : Site C.classes) : ∃ t : Trail C s x.core, t.all ⊆ T ∧ t.IsTamed ∧
    (∀ p, 0 < t.far p → Graph.IsFinite (C.pr p).det ∧ t.far p ≤ C.classes.V (Exact.place C.k (-s) p)) ∧ ∃ k : ℕ, x.core ∘ Exact.place C.k (-s) ≤ k • t.far⁺

theorem countable_guided (ℓ : Tests.Hecke.Good G.n C.N) : (⋃ F, Boxes.guided ℓ F).Countable := (Wild.countable_witnessed (G := ℓ)).mono <|
  Set.iUnion_subset fun _ => Set.iUnion₂_subset fun s _ => Set.image_subset_iff.2 (Wild.witness_mem s)

theorem exists_suffices (gauged : IsLargeOrder C) : ∃ T, Suffices C T := by
  choose a ball using fun (s : ℚ) (l : ℕ+) => exists_ballTrail gauged s l.2
  choose b prime using fun s : ℚ => Site.exists_trail gauged s
  have all {s inner} (t : Trail C s inner) : t.all.Countable := (Boxes.Trail.finite_needs t ∅).countable.union (Set.countable_range _)
  have count l := ((lenses C.classes).balls l).countable
  exact ⟨(⋃ F, Boxes.guided (goodPrime C.classes) F) ∪ ((⋃ (s) (l) (i), (a s l i).all) ∪ ⋃ (s) (x), (b s x).all),
    (countable_guided _).union (.union (by simp only [Set.countable_iUnion_iff, all, implies_true]) (by simp only [Set.countable_iUnion_iff, all, implies_true])),
    fun F _ m => .inl (Set.mem_iUnion.2 ⟨F, m⟩), fun s l p i => ⟨a s ⟨l, p⟩ i, fun _ m => .inr (.inl (Set.mem_iUnion.2 ⟨s, Set.mem_iUnion₂.2 ⟨⟨l, p⟩, i, m⟩⟩)), ball s ⟨l, p⟩ i⟩,
    fun s x => ⟨b s x, fun _ m => .inr (.inr (Set.mem_iUnion₂.2 ⟨s, x, m⟩)), prime s x⟩⟩

variable {P P₀ α ι : Type} [Divisors P] [Divisors P₀] [Nonempty P₀] [Fintype α] [Fintype ι] [DecidableEq ι] {d d₀ : ℕ} [NeZero d] [NeZero d₀] {X : Summit.Model P d}
  {X₀ : Summit.Model P₀ d₀} {turn : (α → Cover.Model.Special G.n) → P → P} {w : FactorWithLines C.pr C.total X} {mid : P → P} {s : ℚ} {ρ : Rig w s} {x : Scales.Point ρ.b}

theorem moved_unit (s f) : (fun q => (C.T.moved C.k q).det.G f) ∘ foot w s ∈ Grand.Limit.units P :=
  (Boxes.isChains_smul w.factors.family.dets (Exact.shrink _ (-s)).1 fun _ => (C.T.moved C.k (foot w s _)).det_fixed).unit f

theorem unit_zero {p} (z : C.chained.size p = 0) (f) : (C.pr p).det.G f = 0 := by
  obtain ⟨_, -, h⟩ := (C.T.isTame C.target.square.full).ball
  exact abs_nonpos_iff.1 ((h.exists.choose_spec f p).trans (mul_eq_zero_of_right _ (mul_eq_zero_of_right _ z)).le)

theorem Suffices.exists_trail (h : Suffices C T) (real : ρ.IsTrue x) (k : List (Scales.LinePolynomialData d ρ.b)) : ∃ (inner : _) (t : Trail C s inner) (y : _), t.all ⊆ T ∧ t.IsTamed ∧ Widens k x y ∧
    x.core = inner ∘ foot w s ∧ y.core = t.far ∘ w.σ ∧ ∀ (j : ℕ) D, (∀ i, D ≤ Wild.orders (fun p => (C.pr (w.σ p)).det) (t.u j i)) → y.Narrows D (1 / (j + 1)) := by
  obtain @⟨r, l, B, good, holds, rfl, i, core, β⟩ | ⟨x, concave, finite⟩ := real
  · obtain ⟨t, sub, tamed, far, narrow⟩ := h.ball s (four_pos.trans_le good.deep) i
    generalize ((lenses C.classes).balls l).ball i = A at *
    obtain ⟨A', same⟩ : ∃ A' : Scales.Ball ρ.b.z ρ.b.V ρ.b.graph (baseUnits w s) (Real.exp (-l / 4)) l, A'.core = A.core ∘ foot w s ∧ A'.wide = A.wide ∘ foot w s ∧ A'.β = A.β := by
      rw [ρ.eq.2.1, ρ.eq.2.2, ρ.fibre]; exact ⟨A.pull (foot w s), rfl, rfl, rfl⟩
    have le p (pos : 0 < B.core p) : B.core p ≤ A'.wide p := ((B.shape _ (.head _)).1 p).trans (A'.inside (by rwa [same.1, ← core])).1.ge
    refine ⟨_, t, .ball A'.wide B.β good (by rw [β, ← same.2.2]; exact (A'.holds (by rintro _ ⟨_, ⟨f, rfl⟩, rfl⟩; exact moved_unit s f)).2), sub, tamed,
      ⟨⟨1, zero_le_one, by simpa only [one_mul] using! le⟩, fun p pos => min_le_min_right _ (le p (lt_min_iff.1 pos).1), rfl⟩, core, same.2.1.trans (congrArg (· ∘ w.σ) far.symm), fun j D le p a b => ?_⟩
    rw [β, congrFun ρ.eq.2.2 p]; exact narrow j _ (a.trans_eq (congrFun same.2.1 p)) fun i => b.trans_le (le i p)
  obtain ⟨t, sub, tamed, far, n, le⟩ := h.prime s x
  refine ⟨_, t, .finite (t.far ∘ w.σ) ((Lift.eventually_lies (d := 1) (u := (Wild.orders (fun p => (C.pr (w.σ p)).det) <| t.φ true ·))
    (fun _ => Divisors.unit_mem (neg_mem (w.factors.family.dets.unit _))) Finset.univ_nonempty).1.congr (by simp)) fun p pos => by
      rw [ρ.eq.1, ρ.eq.2.1]; exact (far _ pos).imp_left And.left, sub, tamed, ⟨⟨n, n.cast_nonneg, fun p pos => ?_⟩, fun _ _ => le_rfl, rfl⟩, rfl, rfl, fun _ _ _ => trivial⟩
  replace le := (le (w.σ p)).trans_eq ((nsmul_eq_mul n (max (t.far (w.σ p)) 0)).trans (mul_max_of_nonneg _ _ n.cast_nonneg))
  exact (le_max_iff.1 le).resolve_right (by rw [mul_zero]; exact pos.not_ge)

variable (ι X₀ turn w mid) in
def HasWays : Prop := ∀ (s : ℚ) (ρ : Rig w s) pick x, ρ.IsTrue x → ∀ guides, Nonempty (PointGeometry ι X₀ turn mid (goodPrime C.classes) ρ pick x guides)

set_option maxHeartbeats 1600000 in
theorem Suffices.hasWays (h : Suffices C T) {A} (reach : ∀ φ ∈ T, C.exponent φ ∈ reached A) (stands : ∀ F ⊆ T, F.Finite → ∃ small, (∀ φ ∈ F, C.exponent φ ∈ Source.Small.V small) ∧
    ∃ (R : Seeded C.o ι C.𝓖 X X₀ turn fun p => (C.pr (w.σ p)).det) (S : R.Stands A small), R.Serves w ∧ R.along.Multiplies ∧ middle R.along.toProduct = mid ∧ S.σ ∘ R.along.fst = w.σ) :
    HasWays ι X₀ turn w mid := fun s ρ pick x real guides => by
  obtain ⟨inner, t, y, sub, tamed, widens, core, far, narrow⟩ := h.exists_trail real (ρ.lineTestList pick)
  have needs : Boxes.Trail.needs t guides ⊆ T := fun _ m => m.elim (sub <| .inl <| .inl ·) (·.elim (sub <| .inl <| .inr <| .inl ·) (h.guided _ ·))
  obtain ⟨small, mem, R, S, serves, mul, eq, same⟩ := stands _ needs (Boxes.Trail.finite_needs t guides)
  obtain ⟨E, poles, flat⟩ := tamed.exists_poles C.target.square.full C.regular
  obtain ⟨r, ⟨node⟩, wide, large⟩ := Boxes.Trail.exists_path_of_point_geometry t guides (σ := w.σ) w.factors.family.dets ⟨ρ.eq.1, ρ.eq.2.1⟩ far narrow (small := small) S.upon.base (ord := S.blank.ord)
    (fun φ => funext fun q => (congrFun (pull_exponent φ.2.1) _).trans (congrArg (Grand.Chain.val · φ.1) (S.chain q).symm)) (fun φ m => ⟨reach φ (needs m), mem φ m⟩)
    (fun j => reach _ (sub (.inr ⟨j, rfl⟩))) poles
  have := r.finite true
  obtain ⟨B, cone, poles, designs⟩ := S.exists_mem_base_cone_of_core_le r.X mul (r.φ true) ⟨E, flat, (large · |>.1)⟩ (core := x.core) fun j p => by
    rw [S.link_pull, same, Function.comp_apply]
    by_cases z : 0 < C.chained.size (w.σ p)
    · exact (congrFun core p).trans_le (((large j).2 ⟨_, z⟩).trans (Counted.Base.pull_val (B := C.chained) ⟨_, z⟩).ge)
    replace z := (C.chained.nonneg _).eq_of_not_lt' z
    obtain ⟨c, -, le⟩ := widens.core
    refine le_of_le_of_eq (not_lt.1 fun pos => pos.not_ge ((le p pos).trans (mul_eq_zero_of_right _ ?_).le)) (Counted.Base.pull_zero z).symm
    simp [far, unit_zero z]
  refine ⟨{ R, serves, eq, S, y, widens, r, node, B, mem := cone, poles, special := .of_forall fun _ _ _ on => on.mono fun p _ => ?_, charts j Λ m c := ?_, designs := ?_ }⟩
  · rw [wide, ← Wild.inf_legs (G := goodPrime C.classes)]; exact min_le_min (le_max_left ..) (le_max_left ..)
  · obtain rfl | rfl := List.mem_pair.1 m
    swap
    · exact S.localise r.pencils _ ⟨2, by
        simpa only [Wild.Base.Pencils.deg, one_smul, two_smul] using add_le_add (r.framed j).2.slow ((r.framed j).2.poles.trans_le (r.X j).fast.2.2.2)⟩ c
    generalize node.legs j = π
    obtain ⟨D, mem, sec⟩ := S.upon.receives c
    obtain ⟨-, n, σ, k⟩ := (AddSubmonoid.closure_le (S := π.cleared)).2 (by rintro _ ⟨u, ⟨x, h⟩, rfl⟩; exact ⟨Fibres.Finer.convex_pos h.1, π.clears h⟩) mem
    exact (π.exists_le n n).imp fun _ le => ⟨σ, Set.forall_mem_image.2 fun x i => Wild.Base.sec_mono (Y := S.upon.base) ((zero_add _).trans_le le)
      (k Wild.Base.convex_zero (Wild.Base.sec_mono (zero_add _).ge (sec x i)))⟩
  intros
  exact designs ‹_› _ _ _ rfl ‹IsFast ..›.pos.le ‹_› ‹_›

variable (w mid) in
inductive HasWaysAtPoints : Prop
  | mk {P₀ α ι : Type} [Divisors P₀] [Nonempty P₀] [Fintype α] [Fintype ι] [DecidableEq ι] {d₀} [NeZero d₀] {X₀ : Summit.Model P₀ d₀} {turn : (α → _) → P → P}
    (ways : HasWays ι X₀ turn w mid) (card : w.spare.length + w.l.length = Fintype.card ι)

open Classical in
variable (C) in
def baseExponents : Set C.target.square.full.source.E := if h : ∃ T, Suffices C T then C.exponent '' h.choose else ∅

theorem countable_stock (C : Choices G) : (baseExponents C).Countable := by unfold baseExponents; split_ifs with h; exacts [h.choose_spec.1.image _, Set.countable_empty]

theorem baseExponents_early (C : Choices G) (A) : baseExponents { C with atlases := A } = baseExponents C := by
  have : Suffices { C with atlases := A } = Suffices C := funext fun _ => propext ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩
  classical exact congrArg (fun p : Set _ → Prop => if h : ∃ T, p T then C.exponent '' h.choose else ∅) this

variable (G) in
set_option maxHeartbeats 1600000 in
theorem ways : OnFour G fun _ _ _ _ _ _ w mid => HasWaysAtPoints w mid := by
  filter_upwards [eventually_isGauged G, eventually_kernels baseExponents countable_stock baseExponents_early, eventually_bases baseExponents countable_stock baseExponents_early] with C gauged kernels ⟨A, reach, bases⟩ _
  obtain ⟨T, h, eq⟩ : ∃ T, Suffices C T ∧ baseExponents C = C.exponent '' T := have h := exists_suffices gauged; ⟨_, h.choose_spec, dif_pos h⟩
  replace reach φ (m : φ ∈ T) := reach _ (eq.ge ⟨φ, m, rfl⟩)
  have key (F) (sub : F ⊆ T) (fin : F.Finite) : ∃ small, (∀ φ ∈ F, C.exponent φ ∈ Source.Small.V small) ∧ ∃ K : Kernels C small, Nonempty (Bases A K) := by
    replace fin : Set.Finite (α := C.target.square.full.source.E) (C.exponent '' F) := fin.image _
    have le : ↑fin.toFinset ⊆ baseExponents C := fin.coe_toFinset.trans_subset ((Set.image_mono sub).trans eq.ge)
    exact ⟨_, fun φ m => C.mem_smallChart (fin.mem_toFinset.2 ⟨φ, m, rfl⟩), (kernels _ le).some, bases _ le _⟩
  have := Divisors.nonempty C.T.P; have := nonempty_places C.square
  refine ⟨fun a => ⟨?_, ?_⟩, fun a => ⟨?_, ?_⟩⟩
  · exact ⟨h.hasWays reach fun F x y => (key F x y).imp fun _ => .imp_right fun k => letI K := k.choose; letI B := k.choose_spec.some
      ⟨K.shortWing, B.shortWing, K.serves_shortWing a, (Seeded.multiplies K).1.1, rfl, rfl⟩, rfl⟩
  · exact ⟨h.hasWays reach fun F x y => (key F x y).imp fun _ => .imp_right fun k => letI K := k.choose; letI B := k.choose_spec.some
      ⟨K.doubleLineProduct, B.singleFactorScalars, K.kernel_serves_of_hasGrids a, (Seeded.multiplies K).1.2, rfl, rfl⟩, rfl⟩
  · exact ⟨h.hasWays reach fun F x y => (key F x y).imp fun _ => .imp_right fun k => letI K := k.choose; letI B := k.choose_spec.some
      ⟨K.shortWings, B.shortWings, K.serves_shortWings a, (Seeded.multiplies K).2.1, rfl, rfl⟩, rfl⟩
  exact ⟨h.hasWays reach fun F x y => (key F x y).imp fun _ => .imp_right fun k => letI K := k.choose; letI B := k.choose_spec.some
      ⟨K.wings, B.wings, K.serves_wings a, (Seeded.multiplies K).2.2, rfl, rfl⟩, rfl⟩

end FormsAsCovers.Summit.Far.Short
