import Gln.AbelianVarieties.PadicPeriodBound.HadamardCones.ReadingsAlongFilter

open Filter Topology Set
open scoped NNReal
noncomputable section
namespace HadamardCones
open AbcFoundations HCone Hadamard HeightLimitLattices
universe u v w
variable {X : Type u} {Y : Type v} [MetricSpace X] [Hadamard X] [HCone X] [MetricSpace Y] [Hadamard Y] [HCone Y]

variable {K K' A A' B B' : Set X} {x x' y y' z w c κ F : X} {σ τ ρ : X → X} {r : X → Y} {E : IsometryFamily X}

theorem co_sep (h : A.Countable) : ∃ W : Set X, W.Countable ∧ W ⊆ co A ∧ co A ⊆ closure W := by
  obtain ⟨T, cT, dT⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  let s : ℕ → Set X := fun n => n.rec (insert 0 A) fun _ t => t ∪ (image2 box t t ∪ image2 (fun (a : ℝ≥0) x => a • x) T t)
  have mo : Monotone s := monotone_nat_of_le_succ fun n => subset_union_left
  refine ⟨⋃ n, s n, countable_iUnion fun n => ?_, iUnion_subset fun n => ?_, co_le isClosed_closure ⟨subset_closure (mem_iUnion.2 ⟨0, .inl rfl⟩),
    fun c x hx => map_mem_closure₂ HCone.continuous_smul (dT c) hx ?_, fun x hx y hy => map_mem_closure₂ continuous_box hx hy ?_⟩
    fun x a => subset_closure (mem_iUnion.2 ⟨0, .inr a⟩)⟩
  · induction n with
    | zero => exact h.insert 0
    | succ n ih => exact ih.union ((ih.image2 ih _).union (cT.image2 ih _))
  · induction n with
    | zero => exact insert_subset (cone_convexHull A).zero (sub_co A)
    | succ n ih => exact union_subset ih (union_subset (image2_subset_iff.2 fun _ a _ b => (cone_convexHull A).box (ih a) (ih b))
        (image2_subset_iff.2 fun _ _ _ b => (cone_convexHull A).smul _ (ih b)))
  · intro a m y b
    obtain ⟨n, b⟩ := mem_iUnion.1 b
    exact mem_iUnion.2 ⟨n + 1, .inr (.inr ⟨a, m, y, b, rfl⟩)⟩
  · intro x a y b
    obtain ⟨n, a⟩ := mem_iUnion.1 a
    obtain ⟨m, b⟩ := mem_iUnion.1 b
    exact mem_iUnion.2 ⟨max n m + 1, .inr (.inl ⟨x, mo (le_max_left n m) a, y, mo (le_max_right n m) b, rfl⟩)⟩
theorem cone_image_of_isoOn (i : IsoOn K r) (k : IsClosedUnderAddSmul K) (k' : IsClosedUnderAddSmul K') (l : K' ⊆ K) : IsClosedUnderAddSmul (r '' K') := ⟨⟨0, k'.zero, i.zero k⟩,
  by rintro c _ ⟨x, a, rfl⟩; exact ⟨_, k'.smul c a, i.smul _ (l a)⟩, by rintro _ ⟨x, a, rfl⟩ _ ⟨y, b, rfl⟩; exact ⟨_, k'.box a b, i.box (l a) (l b)⟩⟩
theorem Perp.isoOn (p : Perp A B) (i : IsoOn K r) (k : IsClosedUnderAddSmul K) (l : co A ⊆ K) (l' : co B ⊆ K) : Perp (r '' A) (r '' B) := by
  have e : ∀ x ∈ r '' co A, ∀ y ∈ r '' co B, ip x y = 0 := by
    rintro _ ⟨x, a, rfl⟩ _ ⟨y, b, rfl⟩; rw [i.cone_inner_map_map_of_mem k (l a) (l' b), p x a y b]
  exact .of_le (cone_image_of_isoOn i k (cone_convexHull A) l) (cone_image_of_isoOn i k (cone_convexHull B) l') (image_mono (sub_co A)) (image_mono (sub_co B))
    (fun x a y b => (e x (image_mono (sub_co A) a) y (image_mono (sub_co B) b)).ge) fun x a y b => (e x a y b).le
variable {V : Type*} {l : Filter V} [CountableInterFilter l] {Z : V → Type w} [∀ v, MetricSpace (Z v)] [∀ v, Hadamard (Z v)] [∀ v, HCone (Z v)]
  {q : ∀ v, X → Z v}
theorem Rdg.isoOn (h : Rdg l K q) (a : A.Countable) (m : A ⊆ K) : ∀ᶠ v in l, IsoOn (co A) (q v) := by
  obtain ⟨W, c, s, d⟩ := co_sep a
  have s := s.trans (co_le h.closed h.cn m)
  filter_upwards [h.sh, (eventually_countable_ball c).2 fun x a => (eventually_countable_ball c).2 fun y b => h.iso x (s a) y (s b)] with v k i
  have := k.1.continuous
  exact k.isoOn fun x a y b => sub_eq_zero.1 (isClosed_singleton.closure_subset (map_mem_closure₂ (u := {0})
    (f := fun x y => dist (q v x) (q v y) - dist x y) (by unfold Function.uncurry; fun_prop) (d a) (d b) fun x a y b => sub_eq_zero.2 (i x a y b)))
theorem Rdg.perp (h : Rdg l K q) (a : A.Countable) (b : B.Countable) (m : A ⊆ K) (m' : B ⊆ K) (p : Perp A B) :
    ∀ᶠ v in l, Perp (q v '' A) (q v '' B) := (h.isoOn (a.union b) (union_subset m m')).mono fun _ i =>
  p.isoOn i (cone_convexHull _) (co_mono (subset_union_left.trans (sub_co _))) (co_mono (subset_union_right.trans (sub_co _)))
theorem Rdg.flat' (h : Rdg l K q) (a : A.Countable) (m : A ⊆ K) (p : Flat A) : ∀ᶠ v in l, Flat (q v '' A) :=
  (h.isoOn a m).mono fun _ i => .of (i.flat (cone_convexHull A) le_rfl p) (image_mono (sub_co A))

end HadamardCones
