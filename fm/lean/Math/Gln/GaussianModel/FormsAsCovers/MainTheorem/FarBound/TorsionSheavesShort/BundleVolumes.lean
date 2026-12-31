import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.ScalarInstances
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.LinkedModels

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit Model.Over Filter Topology
open Grand.Variety (late Consts)

variable {P P' ι : Type} [Divisors P] [Divisors P'] [Fintype ι] {d d' : ℕ} {X : Summit.Model P d} {X' : Summit.Model P' d'}

namespace Line.Product
variable (f : Line.Product ι X X')

def Multiplies : Prop := ∀ K > (0 : ℝ), ∃ c > 0, ∀ ⦃A⦄, IsConvex A → letI D p := A (f.fst p) + K * ∑ i, |f.υ i p|; IsConvex D ∧ X'.vol D = c * X.vol A

end Line.Product

namespace Lined
variable (f : Lined ι X X')

def onFlat : X.self.flat.Fn →ₒ X'.self.flat.Fn := UltraPower.map late (UltraPower.map late (UltraPower.map late f.link.fn))

theorem onFlat_mem {A s} (m : s ∈ X.self.wideSec A) : f.onFlat s ∈ X'.self.wideSec (A ∘ f.fst) := by
  obtain rfl | ⟨D, cv, le, a, rfl, t⟩ := m
  · exact .inl (map_zero _)
  have k := f.hom.isPull.convex cv; have first := f.hom.isPull.convex X.isConvex_first
  let φ : X.self.Fn →ₒ X'.self.Fn := f.link.fn
  have mem {D s V} (m : s ∈ X.self.all.sec D) (v : V ∈ X'.self.nearby (f.hom.isPull.linear D)) : φ (X.self.fn s) ∈ V := by
    refine Set.mem_of_eq_of_mem ((UltraPower.map_mk ..).trans (congrArg X'.self.fn (funext fun n => ?_))) (mem_pure.1 (nearby_sec (Y := X'.self) (l := pure ())
      (.of_forall fun _ => (f.hom.same X'.self).mem_sec (Diagonal.PartialClassEmbedding.ground_mem (f.hom.under X'.self) m)) v))
    obtain ⟨t, e⟩ := UltraPower.mk_surjective _ (s n)
    change UltraPower.map _ _ (s n) = UltraPower.map _ _ (UltraPower.map _ _ (s n))
    simp only [← e, UltraPower.map_mk]; rfl
  refine .inr ⟨_, k, f.hom.isPull.monotone le, (φ <| a ·), by simp only [onFlat, mk₃_apply, mk₂_apply, UltraPower.map_mk, φ], nearby_of_fractions k fun U u V v ε p => ?_⟩
  obtain ⟨δ, u, v, z, l⟩ := ((eventually_mem_nearby IsConvex.zero first u).and ((eventually_mem_nearby k first v).and (Ioc_mem_nhdsGT (half_pos p)))).exists
  filter_upwards [t ((hasBasis_nearby D).mem_of_mem z)] with q ⟨τ, x, β, y, unit, small⟩
  obtain ⟨r, eq⟩ : ∃ r, X.self.fn τ * r * X.self.fn τ = X.self.fn τ := let ⟨r, e, _⟩ := Mx.regular (.of fun _ _ : Unit => X.self.fn τ)
    ⟨r () (), by simpa [Matrix.mul_apply] using congrFun₂ e () ()⟩
  have one := Diagonal.Seeds.Ann.norm (q := X.self.fn τ * r - 1) (g := X.self.fn τ) ⟨by rw [sub_mul, eq, one_mul, sub_self], -1, r, by noncomm_ring⟩
  refine ⟨_, mem x (by rwa [map_smul, ← zero_add (_ • _)]), _, mem y (by rwa [map_add, map_smul]), φ r, ?_, .inl ?_⟩
  · rw [← map_mul, ← map_one φ, ← map_sub, φ.rank_map]; linarith
  grw [← map_mul, ← map_sub, φ.rank_map, show a q - X.self.fn β * r = (a q * X.self.fn τ - X.self.fn β) * r - a q * (X.self.fn τ * r - 1) by noncomm_ring, norm_sub_le,
    rank_mul_le_left _ r, rank_mul_le_right (a q) (_ - 1)]; linarith

def linked {K F P₀ : Type} [OpField K] [OpField F] [Consts K F] {S : Boxes.Surface K F P₀} (π : Boxes.Link S X) : Boxes.Link S X' where
  pull := .funLeft ℝ ℝ f.fst ∘ₗ π.pull
  sup D E := congrArg (· ∘ f.fst) (π.sup D E)
  convex m := f.hom.isPull.convex (π.convex m)
  j := f.onFlat.toRingHom.comp π.j
  sec c m := f.onFlat_mem (π.sec c m)

end Lined

namespace Seeded
open Main

variable {G : Given} {C : Choices G} {α : Type} [Fintype α] {turn : (α → FormsAsCovers.Cover.Model.Special G.n) → P' → P'} {c : P' → Chain (Graph.base G.n)} {R : Seeded C.o ι C.𝓖 X' X turn c}

theorem multiplies_line [DecidableEq ι] [NeZero d'] (h : R.along.Multiplies) : R.line.along.Multiplies := fun K pos => by
  obtain ⟨c, p, h⟩ := h K pos
  refine ⟨2 * K * c, by positivity, fun A cv => ?_⟩
  obtain ⟨cv, vol⟩ := h cv
  have eq : (fun p => A (R.line.along.fst p) + K * ∑ i, |R.line.along.υ i p|) =
      fun p : P' × ℝ => letI D := A (R.along.fst p.1) + K * ∑ i, |R.along.υ i p.1|; max (D + -K * p.2) (D + K * p.2) := funext fun p => by
    rw [Fintype.sum_option, max_add_add_left, neg_mul, max_comm, ← abs, abs_mul, abs_of_pos pos]
    change A (R.along.fst p.1) + K * (|p.2| + ∑ i, |R.along.υ i p.1|) = _; ring
  have side (t : ℝ) := (Summit.Line.isConvex_fst cv).add (((R.line.lines none).1 t).convex)
  rw [eq]
  exact ⟨Divisors.sup_mem (side _) (side _), (X'.vol_line_max cv cv (neg_le_self pos.le)).trans (by simp [← add_smul, vol]; ring)⟩

theorem multiplies [C.HasGrids] {small} (K : Kernels C small) :
    (K.shortWing.along.Multiplies ∧ K.doubleLineProduct.along.Multiplies) ∧ K.shortWings.along.Multiplies ∧ K.wings.along.Multiplies :=
  have key {P : Type} [Divisors P] {d} (X : Summit.Model P d) : (Line.Product.refl X).Multiplies := fun _ _ => ⟨1, one_pos, fun A c => by simpa [Line.Product.refl]⟩
  have one := multiplies_line (R := K.one.seeded) (key _)
  have two := multiplies_line (multiplies_line (multiplies_line (R := K.two.seeded) (key _)))
  ⟨⟨one, multiplies_line one⟩, two, multiplies_line two⟩

namespace Stands
variable [DecidableEq ι] [Nonempty P] {A small} (S : R.Stands A small) (cone : _)

def link : Boxes.Link (Wild.Base.surface S.upon.base cone) X' := R.along.linked (Wild.Base.link S.upon.toHom rfl)

theorem link_pull (D) : (S.link cone).pull D = C.chained.pull D ∘ S.σ ∘ R.along.fst := rfl

theorem link_j (s) : (S.link cone).j s = R.along.onFlat (Wild.Base.low X.self s) := rfl

theorem exists_fits (mul : R.along.Multiplies) {J : Type} [Finite J] {g : J → P → ℝ} (big : ∀ j, X.IsBig (g j)) : ∃ D₀ : (Wild.Base.surface S.upon.base cone).Offset,
    ∀ j, ∀ K > 0, ∃ u, D₀.Fits (fun D => X'.vol (R.along.up (g j) K + (S.link cone).pull D)) u := by
  obtain ⟨D₀, u, h⟩ := Boxes.Surface.Offset.exists_fits fun j => S.projects.exists_fits (Y := S.upon.base) (C := cone) (big j)
  refine ⟨D₀, fun j K pos => ?_⟩
  obtain ⟨c, p, vol⟩ := mul K pos
  exact ⟨_, (h j).mul p fun D m => (congrArg X'.vol (funext fun _ => add_right_comm ..)).trans (vol (Divisors.add_mem (big j).1 (S.upon.isPull.convex (cone.convex m)))).2⟩

end Stands
end Seeded
end FormsAsCovers.Summit.Far
