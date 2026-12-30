import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.IteratedAveraging.FirstFiltrations
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.MultipleCovers.ScalarAgreement

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Long
open Filter Topology Short Diagonal
open Double (power along)
open Grand.Limit (Divisors IsConvex)
open Wide (acting IsLadder)
open scoped NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {G : Main.Given} {C : Main.Choices G} {P P₀ α ι I : Type} [Divisors P] [Divisors P₀] [Fintype α] [Fintype ι] {d d₀ : ℕ} [NeZero d] {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀}
  {turn : (α → Cover.Model.Special G.n) → P → P} {det : P → Grand.Chain (Graph.base G.n)} (R : Seeded C.o ι C.𝓖 X X₀ turn det) {H Z W : P → ℝ} {K : ℝ} (E : Sequence X H Z W ∅ K)

structure StepParameters where
  T : ℕ × ℕ → Set X.self.Ring
  (g long : ∀ p : ℕ × ℕ, Deg (E.h p.2))
  r : ℕ × ℕ → ℕ
  least : ℕ → ℕ

variable {E} (s : StepParameters E)

def StepParameters.AdmitLadders (𝒜 : ℕ → Set (P → ℝ)) : Prop := ∀ᶠ n in atTop, ∀ p : ℕ, ∃ c : ℝ≥0, ∀ ε > 0, ∀ᶠ i in atTop, letI G : Deg (E.h i) := (p * s.r (n, i)) • s.g (n, i)
  Wide.AreScalars (s.T (n, i)) (s.g (n, i)) ∧ s.T (n, i) ⊆ Double.smallRing R.ready.B.toFibration ∧ (s.long (n, i)).1 ∈ Set.Icc 0 ((c : ℝ) • (E.h i).1 - G.1) ∧
    ∀ u : Deg (E.h i), u.1 ∈ insert 0 (insert (s.long (n, i)).1 (𝒜 i)) → Bears ε E i (u + G)

variable (l : Filter I) (ψ : I → ℕ × ℕ)

structure Feet (γ : ℕ → P → ℝ) : Type 1 where
  late : Tendsto ψ l (atTop.curry atTop)
  least (i) : s.least (ψ i).1 ≤ (ψ i).2
  base (k) : γ k ∈ R.map.base.cone
  scalars (i) : Wide.AreScalars (s.T (ψ i)) (s.g (ψ i))
  {N o u b : ℕ}
  {δ ε : ℝ}
  {m η size : ℝ≥0}
  c : Covers N E o δ ε m η size
  shift : u ∈ Set.Icc 2 o
  L (i) : (power (Fin 4) (c.native (ψ i).2)).Limit
  faithful (i) : Boxes.Faithful (L i)
  θ : ℝ
  narrow : θ ∈ Set.Ioc 0 1
  (foot A : ∀ i, Deg (E.h (ψ i).2))
  x : I → X.self.Ring
  j : I → ℕ
  val (i) : (foot i).1 = (b : ℝ) • (4 ^ E.n (ψ i).2 : ℝ) • Z + γ (ψ i).2 + (3 * d - θ) • (E.h (ψ i).2).1
  twist (i) : A i = (((ψ i).1 + 1) * s.r (ψ i)) • s.g (ψ i) ∧ x i ∈ Wide.scalars X (A i) ∧ j i ≤ (ψ i).1 * s.r (ψ i)
  relations (i) : letI V := c.repeated {0, 1} ![1, x i, 0, x i * 0] (A i) u; (power (Fin 4) (c.native (ψ i).2)).Lattice V ∧ (∀ D, V D ≤ along {0, 1} (c.top _ u D)) ∧
    ∃ g : Deg (E.h (ψ i).2), g.1 = (4 ^ E.n (ψ i).2 : ℝ) • W ∧ ∀ D, along {0, 1} (c.top _ u (D - g)) ≤ V D
  Φ (i) : ℕ → (power (Fin 4) (c.native (ψ i).2)).Sub
  mono (i) : Monotone (Φ i)
  inside (i k) : (power (Fin 4) (c.native (ψ i).2)).Full (Φ i k) ∧ Φ i k ≤ along {0, 1} (c.top _ u (foot i))
  bounded (a : ℝ) : ∃ m : ℝ≥0, ∀ i, 𝔤 ((L i).hull (along {0, 1} (c.top _ u (foot i))) (a • (E.h (ψ i).2).1)) ⊥ ≤ m
  flat : Second.TendsToZero l fun i => 𝔤 ((L i).hull (Φ i (s.r (ψ i))) (θ • (E.h (ψ i).2).1)) ((L i).hull (Φ i 0) (θ • (E.h (ψ i).2).1))
  {cell : _}
  T : R.Thin cell
  {t : ℚ}
  pos : 0 < t
  a : ℝ
  high : d₀ + d + 2 ≤ a

namespace Feet

variable {R s l ψ} {γ : ℕ → P → ℝ} (F : Feet R s l ψ γ)

abbrev rel (i : I) (k : ℕ) : (power (Fin 4) (F.c.native (ψ i).2)).Sub :=
  F.c.repeated {0, 1} ![1, F.x i, 0, F.x i * 0] (F.A i) F.u (F.foot i + F.A i + (F.j i + k) • s.g (ψ i))

abbrev last (i : I) : (power (Fin 4) (F.c.native (ψ i).2)).Sub :=
  F.c.repeated {0, 1} ![1, F.x i, 0, F.x i * 0] (F.A i) F.u (F.foot i + (s.long (ψ i) + (F.A i + F.A i) + (2 * F.θ) • (convex P).polar _))

abbrev native (i : I) := Second.native (F.T.flowed F.pos) (F.L i).host

abbrev rung (i : I) (V : (power (Fin 4) (F.c.native (ψ i).2)).Sub) : (F.native i).Sub := Second.cover (F.T.flowed F.pos) (F.L i).host ((F.t : ℝ) • F.a • H) ((F.L i).hull V (F.θ • (E.h (ψ i).2).1))

structure Rungs : Type 1 where
  M (i) : (F.native i).Limit
  faithful (i) : Boxes.Faithful (M i)
  los (i) : Second.LosProperty (M i)
  sub (i) : ℕ → (F.native i).Sub
  le (i k) : sub i k ≤ F.rung i (F.Φ i k)
  ladder (i) : ∀ Y ∈ [(F.rung i <| F.Φ i ·), sub i], IsLadder (acting _) (s.T (ψ i)) (s.r (ψ i)) Y (F.rung i <| F.rel i ·)
  raises (i) : Wide.Raises (acting _) (s.T (ψ i)) (F.rung i <| F.rel i ·)
  δ : ℝ
  pos : 0 < δ

abbrev Rungs.kernel {F : Feet R s l ψ γ} (x : F.Rungs) (b : P → ℝ) (i : I) : (x.M i).host.Sub := letI hull V := (x.M i).hull V (b + x.δ • (E.h (ψ i).2).1); letI n := s.r (ψ i)
  hull (x.sub i n) ⊔ hull (F.rung i (F.Φ i n)) ⊓ hull (F.rung i (F.last i))

end Feet

end FormsAsCovers.Summit.Far.Long
