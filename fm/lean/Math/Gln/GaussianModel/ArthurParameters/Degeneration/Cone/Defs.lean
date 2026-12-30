import Gln.GaussianModel.ArthurParameters.Degeneration.Stack.GrothendieckGroup
import Gln.GaussianModel.Ramanujan.Cycles.Tor.Defs
import Gln.GaussianModel.Ramanujan.Variety.Constructions

noncomputable section
namespace ArthurParameters.Cut
open RamanujanBound Variety
variable (k : Type) [Field k]

variable {k} in
def chi {X : Variety k} (y : X.Point) (V : X.Mod) : ℤ := altSum (fun N => N.euler 0) ((X.cutMap y.ideal).tor V)

structure Scaling where
  B : Variety k
  part : B.G × ℤ → Submodule k B.A
  [graded : GradedAlgebra part]
  part_le (g : B.G × ℤ) : part g ≤ B.deg g.1
  irr_homog : B.irr.IsHomogeneous part

namespace Scaling
variable {k} (T : Scaling k)

@[instance_reducible] def stack : Variety k where
  G := T.B.G × ℤ
  A := T.B.A
  deg := T.part
  graded := T.graded
  irr := T.B.irr
  irr_fg := T.B.irr_fg
  irr_homog := T.irr_homog

@[simps] def forget : Map T.B T.stack := ⟨.id T.B.A, .fst T.B.G ℤ, fun h => T.part_le _ h, (Map.id T.B).irr_le⟩

instance : T.forget.Linear := ⟨fun _ => rfl⟩

@[simps] def point (y : T.stack.Point) : T.B.Point where
  ideal := y.ideal
  isPrime := y.isPrime
  homog := cast (congrArg T.B.Homog (Ideal.map_id (R := T.B.A) y.ideal)) (inferInstance : T.B.Homog (y.ideal.map T.forget.ring))
  relevant := y.relevant

end Scaling

structure Cone extends Scaling k where
  [projective : B.Projective]
  [integral : B.Integral]
  [domain : IsDomain B.A]
  smooth : B.SmoothAlong ⊥
  θ : toScaling.stack.Form
  θ_ne : θ.val ≠ 0
  ι : Type
  [fintype : Fintype ι]
  π : ι → B.A
  unit : ℕ
  unit_pos : 0 < unit
  π_mem (l : ι) : ∃ w : ℕ, unit ≤ w ∧ π l ∈ part (θ.deg.1, θ.deg.2 + w)
  proper (y : B.Point) : θ.val ∈ y.ideal → ∃ l, π l ∉ y.ideal
  lam : B.G
  spread : ℕ
  free (y : B.Point) : ∃ (b : ℕ) (n : ℤ), 0 < b ∧ |n| ≤ b * (spread * unit) ∧ ∃ η ∈ part (b • lam, n), η ∉ y.ideal
  probes : Set toScaling.stack.Point
  memIdealOfMemInvariantSubvarieties {y} : y ∈ probes → ∀ l, π l ∈ y.ideal

attribute [instance] Cone.projective Cone.integral Cone.domain Cone.fintype

namespace Cone
variable {k} (T : Cone k)

instance : Algebra.FiniteType k T.stack.A := Projective.finiteType (X := T.B)
instance : IsNoetherianRing T.stack.A := inferInstanceAs (IsNoetherianRing T.B.A)
instance : IsDomain T.stack.A := T.domain

def core : Ideal T.B.A := .span (.range T.π)

instance : T.B.Homog T.core := T.B.homog_span (Set.forall_mem_range.2 fun l => (T.π_mem l).elim fun _ h => ⟨_, T.part_le _ h.2⟩)

abbrev K : Type 1 := KGroup T.stack {y | T.θ.val ∉ y.ideal}

def hbar : Module.End ℂ T.K := 1 - KGroup.twist ((0, 1) : T.B.G × ℤ)

def degree (y : T.stack.Point) : T.K →ₗ[ℂ] ℂ := KGroup.lift fun V => (chi (T.point y) (T.forget.pull V) : ℂ)

structure Dual : Prop where
  injective : Function.Injective T.hbar
  detect (t : T.K) : (∀ y ∈ T.probes, T.degree y t = 0) → t ∈ LinearMap.range T.hbar

structure EigenvectorSplitting where
  x : T.stack.Point × ℤ →₀ ℂ
  x_le : ∀ a ∈ x.support, ∀ l, T.π l ∈ a.1.ideal
  weights : Finset ℤ
  abs_le : ∀ d ∈ weights, |d| ≤ T.spread * T.unit
  part : ℤ → T.K
  sum_part : ∑ d ∈ weights, part d = x.sum fun a n => n • KGroup.twist ((0, a.2) : T.B.G × ℤ) (KGroup.of _ a.1.sheaf)
  twist_part : ∀ d ∈ weights, KGroup.twist ((T.lam, d) : T.B.G × ℤ) (part d) = part d
  mass : ℤ → ℝ
  profile : T.stack.Point → ℂ
  degree_part : ∀ d ∈ weights, ∀ y ∈ T.probes, T.degree y (part d) = mass d * profile y

variable {T} in
def EigenvectorSplitting.Positive (x : T.EigenvectorSplitting) (n : ℕ) : Prop :=
  ∃ N ≤ n, (∀ j < N, ∑ d ∈ x.weights, x.mass d * (d : ℝ) ^ j = 0) ∧ 0 < ∑ d ∈ x.weights, x.mass d * (d : ℝ) ^ N

structure Detector where
  z : T.stack.Point
  mem : z ∈ T.probes
  smooth : (T.B.cut (T.point z).ideal).SmoothAlong ⊥
  σ : Type
  [finite : Finite σ]
  η : T.B.System σ
  η_deg : ∃ b : ℕ, 0 < b ∧ η.deg = b • T.lam
  strata : Finset (space k σ).Point
  cover (y : T.B.Point) : T.point z ≤ y → IsMax y → ∃ a ∈ strata, a ≤ η.map.pt y ∧ ∃ U : Submodule k (T.ι → k), a.dim + Module.finrank k U ≤ Fintype.card T.ι ∧
    ∀ x : T.B.Point, T.point z ≤ x → IsMax x → η.map.pt x = η.map.pt y → ∀ ξ : T.ι → k, (∃ b ∉ x.ideal, b * ∑ l, ξ l • T.π l ∈ x.ideal ^ 2) → ξ ∈ U

attribute [instance] Detector.finite

end Cone
end ArthurParameters.Cut
