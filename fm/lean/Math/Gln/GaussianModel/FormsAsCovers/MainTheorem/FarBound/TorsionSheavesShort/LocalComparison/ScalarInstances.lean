import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.BaseSurface

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Far

open Filter GaussianFoundations.Laurent Grand Grand.Limit Main Diagonal.True
open _root_.FormsAsCovers.Summit.Far.Line (twists centred sectionsOfDegree rayFrame localFrame Ray Scalars)
open Wild.Base (Pencils Projects)

variable {G : Given} {C : Choices G} {P P' α ι I : Type} [Divisors P] [Divisors P'] [Fintype α] [Fintype ι] [Fintype I] {d d' n : ℕ} {X : Summit.Model P d} {X' : Summit.Model P' d'}
  {turn : (α → FormsAsCovers.Cover.Model.Special G.n) → P' → P'} {c : P' → Chain (Graph.base G.n)} (A : C.chained.counted.Atlas) (small : C.target.square.full.source.Small)

instance : Countable (reached A) := countable_reached A

theorem nonempty_places [NeZero d] (X : Summit.Model P d) : Nonempty P := not_isEmpty_iff.1 fun _ => X.isBig_first.3.ne' <|
  (congrArg X.vol (Subsingleton.elim _ ((0 : ℝ) • X.first))).trans ((X.vol_smul X.isConvex_first le_rfl).trans (by simp [NeZero.ne]))

def smalls : AddSubgroup (Exponent (Graph.base G.n)) := (reached A ⊓ small.V).toAddSubgroup.comap C.exponent

variable {A small} {φ : Exponent (Graph.base G.n)}

theorem mem_smalls : φ ∈ smalls A small ↔ C.exponent φ ∈ reached A ∧ C.exponent φ ∈ small.V := .rfl

theorem root_mem_smalls (m : φ ∈ smalls A small) (k : ℕ) : (k : ℝ)⁻¹ • φ ∈ smalls A small :=
  show _ ∈ reached A ⊓ small.V from (map_inv_natCast_smul C.exponent ℝ ℚ k φ).symm ▸ Submodule.smul_mem _ _ m

variable (A small) in
abbrev linearExponents : Submodule ℚ (reached A) := small.V.comap (reached A).subtype

def ofSmall : smalls A small →+ linearExponents A small where
  toFun φ := ⟨⟨C.exponent φ.1, φ.2.1⟩, Submodule.mem_comap.2 (mem_smalls.1 φ.2).2⟩
  map_zero' := Subtype.ext (Subtype.ext (map_zero C.exponent))
  map_add' φ ψ := Subtype.ext (Subtype.ext (map_add C.exponent φ.1 ψ.1))

namespace Seeded

variable (R : Seeded C.o ι C.𝓖 X' X turn c) {t : ℚ} (p : 0 < t) {H : (Summit.convex P).Convex} {D : I → P → ℝ} {g : Deg H} {O : P → ℝ}
  {convex : ∀ v, IsConvex (twists n D ((t : ℝ) • g) v + O)} (b : ((R.along.lowering R.seed₀ (Fibred.square R.amalgam)).lattices convex).Basis)

abbrev frame : R.Φ₀.degrees.Frame fun v w => sectionsOfDegree X H (centred n g w - centred n g v) :=
  (R.flow p).frame (rayFrame (D := D) (localFrame b.frame R.Φ₀.le_degrees)) Subquotient₃.Flow.centred_smul fun c => ⟨c, 1, fun x m => (one_mul x).symm ▸ m⟩

theorem isLinear : IsLinear R.B₀.toFibration (R.frame p b).act := .flow p ((R.seed.isTrue _ (R.along.carries R.seed₀) b).isLinear _) _ _

variable (A small) in
structure Stands where
  σ : P → C.T.P
  upon : Upon R.B₀.toFibration R.Φ₀.degrees (torusOf A) (linearExponents A small) (C.chained.pull · ∘ σ)
  projects : Projects X upon.isPull.linear
  hard : RamanujanBound.IsHard (lin X.k)
  chain (p : P') : c p = (C.pr (σ (R.along.fst p))).det
  cube : ∃ D ∈ R.map.base.cone, R.B₀.Z ∘ R.along.fst ≤ D
  size (p : P') : R.size p = C.chained.pull Grand.Limit.majorant (σ (R.along.fst p)) + ∑ i, |R.along.υ i p|
  comes ⦃D : C.chained.Place → ℝ⦄ : IsConvex D → R.Comes (C.chained.pull D ∘ σ ∘ R.along.fst)
  dim : R.e = R.ready.B.e

namespace Stands

variable {R} (S : R.Stands A small)

def line : R.line.Stands A small := ⟨S.σ, S.upon, S.projects, S.hard, (S.chain ·.1), let ⟨D, m, l⟩ := S.cube; have h := Footed.mem_cone.1 m
  ⟨(D ·.1), Footed.mem_cone.2 ⟨by simpa using! h.1.line 0, (h.2 ·.1)⟩, (l ·.1)⟩,
  fun p => (congrFun R.toFooted.size_line p).trans (by rw [Fintype.sum_option, S.size]; exact (add_right_comm ..).trans (add_assoc ..)), fun _ c => by simpa using! (S.comes c).line 0,
  congrArg (· + 1) S.dim⟩

theorem isHard : RamanujanBound.IsHard (lin (Wild.Base.ConstantUltraPower S.upon.base)) := have := S.hard; isHard_ultraPower _

variable (π : Pencils S.upon.base)

theorem exists_ray (cv : IsConvex g.1) (pos : 0 ≤ g.1) (high : ∀ i, ∃ A, IsConvex A ∧ 0 ≤ A ∧ D i + O = A + (d + 1) • (t : ℝ) • g.1) :
    ∃ ρ : Ray n (centred n g) g (S.upon.frame π (R.frame p b)), ∀ j : ℤ, |j| ≤ n → (ρ.row j).1 = j + n :=
  let ⟨ρ, h⟩ := Subquotient₃.Flow.exists_true_ray (ℓ := R.along.baseLink) R.isRegular b R.Φ₀.le_degrees (R.flow p) (Λ' := R.Φ₀.degrees)
    (fun c => ⟨c, 1, fun x m => (one_mul x).symm ▸ m⟩) cv pos high
  ⟨S.upon.ray π ρ, h⟩

variable [NeZero d] [DecidableEq ι]

abbrev scalars : Scalars R.along.toProduct (reached A) (S.upon.frame π (R.frame p b)).act := have := nonempty_places X; S.upon.scalars π (R.isLinear p b) _

theorem ord_eq (m : C.exponent φ ∈ reached A) : (S.scalars p b π).ord ⟨_, m⟩ = fun q => (c q).val φ := funext fun q => S.chain q ▸ congrFun (pull_exponent m) _

example : Countable (reached A) := inferInstance

theorem ord_ofSmall (φ : smalls A small) : (S.scalars p b π).ord (ofSmall φ).1 = Wild.orders c φ.1 := S.ord_eq p b π φ.2.1

end Stands

end Seeded

theorem isHard_source (W : Source d) : RamanujanBound.IsHard (lin W.K) := inferInstance

namespace Bases

variable {K : Kernels C small} (B : Bases A K)

def total : K.one.seeded.Stands A small := ⟨id, B.one, B.projects.1, isHard_source C.T.counted.toSource, fun _ => rfl, K.one.flow_over_base.isBase.cube,
  fun p => (congrFun K.under.1.1 p).trans (add_zero _).symm, K.under.1.2.1, let ⟨_, _, e, _⟩ := K.one_eq; K.under.1.2.2.trans (congrArg (·.e) e).symm⟩
def square : K.two.seeded.Stands A small := ⟨Twin.π 0, B.two, B.projects.2, isHard_source C.target.square.counted.toSource, fun _ => rfl, K.two.flow_over_base.isBase.cube,
  fun p => (congrFun K.under.2.1 p).trans (add_zero _).symm, K.under.2.2.1, let ⟨_, _, e, _⟩ := K.two_eq; K.under.2.2.2.trans (congrArg (·.e) e).symm⟩

def shortWing : K.shortWing.Stands A small := B.total.line
def shortWings : K.shortWings.Stands A small := B.square.line.line.line
def singleFactorScalars : K.doubleLineProduct.Stands A small := B.total.line.line
def wings : K.wings.Stands A small := B.square.line.line.line.line

end Bases

end FormsAsCovers.Summit.Far
