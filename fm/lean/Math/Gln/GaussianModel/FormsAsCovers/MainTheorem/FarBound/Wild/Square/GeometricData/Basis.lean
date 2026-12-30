import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.GeometricData.LineProduct

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology Set Robustness Robustness.Polytopes Counted Diagonal.True OpHom
open Grand.Variety (emb late)
open FormsAsCovers.Cover.Model (Special)
open FormsAsCovers.Blur.True (thetas)
open Kept (port exponents Outline)
open Robustness.Whole (Charts)
open scoped Pointwise Grand.Volume

variable {P ι : Type} [Divisors P] [Fintype ι] {d n : ℕ} {L : Lin} [World L] [Arith L] [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] (c : Polytopes.Ready L n) (o : ι)

def HostsAfterLines {P₀ : Type} [Divisors P₀] {d₀ : ℕ} {X₀ : Summit.Model P₀ d₀} {B : Fibred c.𝓖 X₀ Unit} (Q : ℕ → P₀ → ℝ) (j : c.M.X.F →ₒ X₀.F) :
    ℕ → ∀ {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {F : Fibred c.𝓖 X ι} {π : P → P₀} {K}, Core B F o π K → Prop
  | 0, _, _, _, _, _, _, π, _, k => ∃ H : k.half.AveragingModelData c.M.X Q true, H.hom = k.change.hom.comp j ∧ ∀ i, majorant ∘ π ≤ H.Z.W i ∧ ∃ D, IsConvex D ∧ H.Z.W i = D ∘ π
  | m + 1, _, _, _, _, _, _, _, _, k => HostsAfterLines Q j m k.line

structure BlurredTotalSpace where
  {P₀ : Type}
  {d₀ : ℕ}
  [meets : Graph.Meets d₀ P₀]
  [action : MulAction (Special n) P₀]
  χ : P₀ → Chain n
  (total second own : Summit.Model P₀ (d₀ + 1))
  shtukas : IsShtukas total χ
  χ_smul (g : Special n) (p) : χ (g • p) = resGL n g.toGL • χ p
  convex_smul (g : Special n) {A : P₀ → ℝ} : IsConvex A → IsConvex (A ∘ (g • ·))
  low {A : P₀ → ℝ} : Graph.IsDivisor A → ∃ M > 0, ∀ᶠ m in 𝓝 1, ∀ g : Special n, resGL n g.toGL = m → ∀ c ≥ (0 : ℝ), Low χ (c * M) (c • A ∘ (g⁻¹ • ·))
  labels : Subgroup (Special n)
  countable : Countable labels
  lift : c.𝔾 →* labels
  res_lift (g) : resGL n (lift g).1.toGL = g
  sways : ∃ θ : c.V, Join.AbsorbsTranslations θ.1 (c.γ 0).1
  below : Fibred c.𝓖 own Unit
  into : c.M.X.F →ₒ own.F

attribute [instance] BlurredTotalSpace.meets BlurredTotalSpace.action

variable (X : Summit.Model P d)

variable (ι) in
structure Lower extends BlurredTotalSpace c where
  pr : ι → P → P₀
  toSlow (i) : total.Hom X (· ∘ pr i)
  turn : (ι → Special n) → P → P
  pr_action (g i p) : pr i (turn g p) = (g i)⁻¹ • pr i p
  turn_one : turn 1 = id
  turn_mul (g h) : turn (g * h) = turn h ∘ turn g
  footed : Footed c.𝓖 X turn
  footed_le : footed.Γ ⊆ labels
  outline : Outline footed.ready.B
  grounds : Grounds footed outline
  comes_legs (i) : footed.Comes (legs χ ∘ pr i)
  comes_chart (i φ) : footed.Comes fun p => own.val below.stage (pr i p) (below.exp φ)
  label_one : footed.label 1 = .id _
  label_mul (g h) : footed.label (g * h) = (footed.label g).comp (footed.label h)
  label_base (g) : ∀ a ∈ field outline.bottom, footed.label g a = a
  label_f (g i a) : footed.label g (footed.ready.B.T.f i a) = footed.ready.B.T.f i (ofFEmb (Sht.act _ (resGL n (g i).toGL)) a)
  label_other {g i} (ψ) : g i = 1 → footed.label g (outline.x i ψ) = outline.x i ψ
  absorbs : Absorbs c.toSetup outline.𝓡
  sub : ∀ ψ ∈ outline.E, ψ.val ∈ c.V
  chart_x (i) (ψ : outline.E) : ∀ᶠ m in atTop, HasScalar X m (fun a => outline.x i (a • ψ)) fun p => -(χ (pr i p)).val ψ
  terms (g : c.𝔾) (i) : ∃ ψ ∈ outline.E, (c.γ 0).1 + ψ.val = g.1 • (c.γ i).1
  hodge : ∀ a > (1 : ℝ), ∃ s : Finset outline.E, (∀ ψ ∈ s, (c.γ 0).1 + ψ.1.val ∈ thetas n) ∧
    ∀ m, total.AtMost (legs χ) (c.Θ.Q χ m) (a • Bridge.span₀ (fun (ψ : outline.E) p => -(χ p).val ψ) s)

structure Lower.Sized (D : Lower ι c X) (rest : P → ℝ) (other : ℕ) : Prop where
  convex : IsConvex rest
  nonneg : 0 ≤ rest
  fixed {g} : (∀ i ≠ o, g i = 1) → rest ∘ D.turn g = rest
  le : majorant ≤ majorant ∘ D.pr o + (rest + D.footed.size)
  dim : 2 * frank n - 2 + other + D.footed.ready.B.e = d ∧ D.footed.ready.B.e ≠ 0
  base : Order X D.footed.ready.B.e D.footed.size
  one : Order X (2 * frank n - 2 + D.footed.ready.B.e) (majorant ∘ D.pr o + D.footed.size)
  two : Order X (other + D.footed.ready.B.e) (rest + D.footed.size)
  alone : other = 0 → rest = 0

variable [NeZero d]

structure Basis (slower : Charts X) (D : Lower ι c slower.model) (rest : P → ℝ) where
  other : ℕ
  sized : D.Sized c o _ rest other
  same : Sends slower ⊤ (.id _) id
  shift {g : ι → Special n} : (∀ i, g i ∈ D.labels) → Sends slower atTop (D.footed.label g) (D.turn g)
  toFast : D.total.Hom X (· ∘ D.pr o)
  faster : slower.model.Hom X (· ∘ id)
  toModel (i) : D.second.Hom X (· ∘ D.pr i)
  fibred : Fibred c.𝓖 X ι
  kind : Kind X
  core : Core D.below fibred o (D.pr o) kind
  hostsAfterLines_core (m) : HostsAfterLines c o (c.Θ.Q D.χ) D.into m core
  mem_cone (m φ) : (slower.model.val m · (D.footed.map.exp m φ)) ∈ kind.cone
  mem_rest : rest ∈ kind.cone ∧ ∀ i ≠ o, ∀ A, IsConvex A → A ∘ D.pr i ∈ kind.cone
  deep : ∀ E ∈ kind.cone, ∃ x ≥ (0 : ℝ), X.Effective (x • (rest + D.footed.size) - E)
  covered : Set X.F
  covered_le : (field covered : Set X.F) ⊆ range (@emb core.Λ X.F _ _ core.consts)
  label_covered {g : ι → Special n} : (∀ i ≠ o, g i = 1) → ∀ a ∈ covered, D.footed.label g a = a
  lower_le : D.outline.bottom ⊆ field covered
  other_le : ∀ i ≠ o, (∀ ψ, D.outline.x i ψ ∈ field covered) ∧ ∀ m, ∀ᶠ k in late, ∀ Q, (toModel i).change.hom '' (D.second.chart m).variety.pad Q k ⊆ field covered
  systems (i) : ∀ ε > 0, ∃ δ > 0, ∀ s : Finset D.outline.E, ∀ᶠ j in late, ∀ R ∈ D.outline.𝓡, Variety.Cover.Tiny c.𝓖.factor.H δ R →
    ∃ N, D.second.IsSystem ε 0 N ∧ (toModel i).change.hom '' N = Kept.thin c.𝓖 (D.footed.ready.B.T.f i) (D.outline.x i) j s R
  hom_emb (a : Op (Sht (matrices L) n)) : core.change.hom (D.into (emb _ _ a)) = D.footed.ready.B.T.f o a
  hom_x (ψ : D.outline.E) : core.change.hom (D.into (c.M.x ⟨_, D.sub _ ψ.2⟩)) = D.outline.x o ψ
  label_x {g : ι → Special n} (h) {v : c.V} {ψ : Exponent n} : g o = (D.lift h).1 → v.1 = ψ.val →
    D.footed.label g (core.change.hom (D.into (c.M.x v))) = core.change.hom (D.into (c.M.acts.hom h (c.M.x v)))
  scalar {g : ι → Special n} {v : c.V} : g o ∈ D.labels → v.1 ∈ thetas n → ∃ m, HasScalar X m (fun a => D.footed.label g (core.change.hom (D.into (c.M.x (a • v)))))
    fun p => (D.χ ((g o)⁻¹ • D.pr o p)).G (c.Θ.γ 0) - (D.χ ((g o)⁻¹ • D.pr o p)).G v.1

variable {c o X}

set_option maxHeartbeats 1600000

abbrev Lower.line (D : Lower ι c X) : Lower ι c X.line where
  toBlurredTotalSpace := D.toBlurredTotalSpace
  pr i p := D.pr i p.1
  toSlow i := andLine (D.toSlow i)
  turn g := Prod.map (D.turn g) id
  pr_action g i p := D.pr_action g i p.1
  turn_one := by rw [D.turn_one]; rfl
  turn_mul _ _ := by rw [D.turn_mul]; rfl
  footed := D.footed.line
  footed_le := D.footed_le
  outline := D.outline.line
  grounds := D.grounds.line
  comes_legs i := comes_line (D.comes_legs i)
  comes_chart i φ := comes_line (D.comes_chart i φ)
  label_one := (congrArg onLine D.label_one).trans Whole.onLine_id
  label_mul g h := (congrArg onLine (D.label_mul g h)).trans (Whole.onLine_comp ..)
  label_base g a m := field_le (isSub_eq (onLine (D.footed.label g)).toRingHom (.id _)) (by
      rintro _ (⟨a, m, rfl⟩ | ⟨q, rfl⟩); exacts [((onLine_spec _).1 a).trans (congrArg (old X) (D.label_base g a (subset_field _ m))), (onLine_spec _).2 q])
    (field_le (isSub_field _) (union_subset (image_subset_iff.2 fun _ m => mem_lined_of_mem_field (subset_field D.outline.bottom (.inl m)))
      (lineBase_subset _ (subset_union_right.trans (subset_field D.outline.bottom)))) m)
  label_f g i a := ((onLine_spec _).1 _).trans (congrArg (old X) (D.label_f g i a))
  label_other ψ e := ((onLine_spec _).1 _).trans (congrArg (old X) (D.label_other ψ e))
  absorbs := D.absorbs
  sub := D.sub
  chart_x i ψ := (D.chart_x i ψ).mono fun _ => .line
  terms := D.terms
  hodge := D.hodge

theorem Lower.Sized.line {D : Lower ι c X} {rest other} (h : D.Sized c o X rest other) : D.line.Sized c o X.line (rest ·.1) other := by
  have add (A : P → ℝ) : (A ·.1) + D.footed.line.size = fun p => (A + D.footed.size) p.1 + |p.2| := by rw [D.footed.size_line]; exact funext fun _ => (add_assoc ..).symm
  have size := D.footed.comes_size.convex
  exact ⟨X.toLine.isPull.convex h.convex, fun _ => h.nonneg _, fun e => congrArg (· ∘ Prod.fst) (h.fixed e),
    fun p => (add_le_add (h.le p.1) (le_refl |p.2|)).trans ((add_assoc ..).trans (congrArg _ (congrFun (add rest) p).symm)).le, ⟨congrArg (· + 1) h.dim.1, Nat.succ_ne_zero _⟩,
    (congrArg _ D.footed.size_line).mpr (h.base.line size), (congrArg _ (add _)).mpr (h.one.line (Divisors.add_mem ((D.toSlow o).isPull.convex Divisors.majorant_mem) size)),
    (congrArg _ (add _)).mpr (h.two.line (Divisors.add_mem h.convex size)), fun e => congrArg (· ∘ Prod.fst) (h.alone e)⟩

abbrev Basis.line {slower : Charts X} {D : Lower ι c slower.model} {rest} (B : Basis c o X slower D rest) : Basis c o X.line slower.line D.line (rest ·.1) where
  other := B.other
  sized := B.sized.line
  same := Whole.onLine_id (X := X) ▸ B.same.line
  shift m := (B.shift m).line
  toFast := andLine B.toFast
  faster := B.faster.line
  toModel i := andLine (B.toModel i)
  fibred := B.fibred.line
  kind := B.kind.line
  core := B.core.line
  hostsAfterLines_core m := B.hostsAfterLines_core (m + 1)
  mem_cone m (φ : _ × ℚ) := Submodule.add_mem _ (Kind.fst_mem (B.mem_cone m φ.1)) (Kind.snd_mem φ.2)
  mem_rest := ⟨Kind.fst_mem B.mem_rest.1, fun i ne A c => Kind.fst_mem (B.mem_rest.2 i ne A c)⟩
  deep _ m := effective_line (Kind.convex m) (add_nonneg B.sized.nonneg D.footed.size_nonneg) (fun p => (add_assoc ..).trans_le
    (add_le_add le_rfl ((add_le_add le_rfl (max_le (le_abs_self p.2) (abs_nonneg _))).trans (congrFun D.footed.size_line p).ge))) (B.deep _ (Kind.slice_mem m))
  covered := old X '' B.covered ∪ range (new X)
  covered_le := Subset.trans (field_mono (union_subset_union_left _ (image_mono ((subset_field _).trans B.covered_le)))) B.core.fibred.range_large.ge
  label_covered e := by
    rintro _ (⟨a, m, rfl⟩ | ⟨q, rfl⟩); exacts [((onLine_spec (X := X) _).1 a).trans (congrArg (old X) (B.label_covered e a m)), (onLine_spec (X := X) _).2 q]
  lower_le := union_subset (image_subset_iff.2 fun _ m => mem_lined_of_mem_field (X := X) (B.lower_le (.inl m))) (lineBase_subset D.footed.ready.B (subset_union_right.trans B.lower_le))
  other_le i ne := (B.other_le i ne).imp (fun h ψ => mem_lined_of_mem_field (X := X) (h ψ)) fun h m => (h m).mono fun _ h Q =>
    image_subset_iff.2 fun a m => mem_lined_of_mem_field (X := X) (h Q ⟨a, m, rfl⟩)
  systems i ε p := (B.systems i ε p).imp fun _ => .imp_right fun h s => (h s).mono fun _ h R m tiny => (h R m tiny).imp fun N => .imp_right fun e =>
    (image_image (old X) (B.toModel i).change.hom N).symm.trans (by rw [e]; simp only [Kept.thin, Variety.image_tens, image_image, map_mul]; rfl)
  hom_emb a := congrArg (old X) (B.hom_emb a)
  hom_x ψ := congrArg (old X) (B.hom_x ψ)
  label_x h _ _ e k := ((onLine_spec (X := X) _).1 _).trans (congrArg (old X) (B.label_x h e k))
  scalar m k := (B.scalar m k).imp fun _ h => (congrArg (HasScalar X.line _ · _) (funext fun _ => (onLine_spec (X := X) _).1 _)).mpr h.line

end FormsAsCovers.Summit.Far.Halves
