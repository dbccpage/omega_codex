import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.TowerDefs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.KoszulStaircases

noncomputable section
open Matrix Filter Topology
open scoped ComplexOrder
namespace ArtinSoluble.C.Zeta.EisensteinKronecker
open Z.K

section
variable (J : Type) [Fintype J] [DecidableEq J]

abbrev Fn : Type := Germ (residual (J → ℂ)) ℂ

abbrev ChartCandidate : Type := Matrix J J ℂ × ((J → ℂ) → ℂ)

variable {J}

def den (s : List (ChartCandidate J)) : (J → ℂ) → ℂ := (s.map Prod.snd).prod

theorem tendsto_mulVec (g : GL J ℂ) : Tendsto (g.val *ᵥ ·) (residual (J → ℂ)) (residual (J → ℂ)) :=
  (GeneralLinearGroup.toLin g).toLinearEquiv.toContinuousLinearEquiv.toHomeomorph.residual_map_eq.le

def Fn.pull (g : GL J ℂ) (F : Fn J) : Fn J := g.val.det • F.compTendsto _ (tendsto_mulVec g)

def ChartCandidate.pull (g : GL J ℂ) (U : ChartCandidate J) : ChartCandidate J := (g.valᵀ * U.1 * g.val.map (starRingEnd ℂ), fun z => U.2 (g.val *ᵥ z))

def IsMeromorphicWithPolesAlong (x : J → ℂ) (s : List (ChartCandidate J)) (F : Fn J) : Prop :=
  ∃ (m : ℕ) (G : (J → ℂ) → ℂ), AnalyticAt ℂ G x ∧ F = ↑(G / den s ^ m)

def EqNear (x : J → ℂ) (F G : Fn J) : Prop := ∃ W ∈ 𝓝 x, (↑(W.indicator 1 : (J → ℂ) → ℂ) : Fn J) * (F - G) = 0

variable {d : ℕ} (o : Fin d ≃ J) (v : Module.Basis (Fin d) ℂ (J → ℂ))

def PoleAt (S : Set (ChartCandidate J)) (c : List (ChartCandidate J) → Fn J) (x : J → ℂ) (r : ℂ) : Prop :=
  ∃ (t : ChartCandidate J → Fin d → Fn J) (e : List (ChartCandidate J) → Fn J), (∀ U j, IsMeromorphicWithPolesAlong x [U] (t U j)) ∧ (∀ s, IsMeromorphicWithPolesAlong x s (e s)) ∧
    (r ≠ 0 → ∀ U ∈ S, EqNear x (∑ j, t U j * ↑fun z : J → ℂ => (z - x) (o j)) 1) ∧
    ∀ U : Fin d → ChartCandidate J, (∀ i, U i ∈ S) → EqNear x (c (.ofFn U)) (r • (Matrix.of fun i => t (U i)).det + cob e (.ofFn U))

def jet (m : ℕ) (G : (J → ℂ) → ℂ) : ℂ := (fun F => (List.ofFn v).foldr (fun w F z => fderiv ℂ F z w) F)^[m] G 0

def prim {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) : Fn J →+ ℂ_[p] :=
  Classical.epsilon fun ε => ∀ G z, AnalyticAt ℂ G 0 → Tendsto (fun j : ℕ => ι (jet v (j.factorial - 1) G)) atTop (𝓝 z) → ε G = z

def basisDeterminant : ℂ := (Matrix.of fun σ j => v σ (o j)).det

def eig (g : GL J ℂ) (σ : Fin d) : ℂ := v.repr (g.val *ᵥ v σ) σ

def IsDiag (g : GL J ℂ) : Prop := ∀ σ, g.val *ᵥ v σ = eig v g σ • v σ
end

variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] (X : CMTypeData k p) {n : Type} [Fintype n] [DecidableEq n] (N : ℕ)

def chr (y x : n → k) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (Algebra.trace ℚ k (y ⬝ᵥ x) : ℚ))

def Dvd (y : n → k) : Prop := ∀ a, ‖X.ι (Z.K.emb X.Φ y a)‖ * p ^ N ≤ 1

def IsAut (g : GL n k) : Prop := ∀ i, Dvd X 0 (g.val i) ∧ Dvd X 0 (g⁻¹.val i)

variable (n) in
def tower : Filter (n → k) := ⨅ (a : k) (_ : ∀ σ ∈ X.Φ, ‖X.ι (σ a)‖ = p ^ N), 𝓟 {x | ∀ i, IsIntegral ℤ (x i / a)}

structure IsTheta (y : n → k) (H : Matrix (n × X.Φ) (n × X.Φ) ℂ) (θ : (n × X.Φ → ℂ) → ℂ) : Prop where
  analytic : ∀ z, AnalyticAt ℂ θ z
  period : ∀ᶠ a in tower X n N, shift H (Z.K.emb X.Φ a) θ = chr y a • θ
  le : ∀ x ∈ X.M n, ‖X.ι (normalisedValue H θ x)‖ ≤ 1

structure IsChart (U : ChartCandidate (n × X.Φ)) : Prop extends IsTheta X N 0 U.1 U.2 where
  pos : U.1.PosDef
  even : ∃ L ∈ tower X n N, ∀ a ∈ L, ∀ b ∈ L, ∃ m : ℤ, (herm U.1 (Z.K.emb X.Φ a) (Z.K.emb X.Φ b)).im = 2 * m
  unit : ∃ x ∈ X.M n, ‖X.ι (normalisedValue U.1 U.2 x)‖ = 1

variable (n) in
def missing (D : ℕ) : Set (ChartCandidate (n × X.Φ)) :=
  {U | IsChart X N U ∧ ∀ x : n → k, (∀ i, IsIntegral ℤ (D * x i)) → U.2 (Z.K.emb X.Φ x) = 0}

variable (n) in
def chartsAvoidingLatticeFilter : Filter (ChartCandidate (n × X.Φ)) := ⨅ (D : ℕ) (_ : D ≠ 0), 𝓟 (missing X n N D)

variable (n) in
def far : Filter (List (ChartCandidate (n × X.Φ))) := (chartsAvoidingLatticeFilter X n N).lift' fun S => {s | ∀ U ∈ s, U ∈ S}

variable (n) in
abbrev Cx : Type := Germ (far X n N) (Fn (n × X.Φ))

def sec (y : n → k) (s : List (ChartCandidate (n × X.Φ))) : AddSubgroup (Fn (n × X.Φ)) :=
  .closure {F | ∃ (m : ℕ) (θ : _), IsTheta X N y (m • (s.map Prod.fst).sum) θ ∧ F = ↑(θ / den s ^ m)}

def stalk (y : n → k) (s : List (ChartCandidate (n × X.Φ))) : AddSubgroup (Fn (n × X.Φ)) :=
  ⨆ (U) (_ : IsChart X N U ∧ ‖X.ι (U.2 0)‖ = 1), sec X N y (U :: s)

def cochains (S : List (ChartCandidate (n × X.Φ)) → AddSubgroup (Fn (n × X.Φ))) (r : ℕ) : AddSubgroup (Cx X n N) :=
  (AddSubgroup.pi .univ fun s => if s.length = r then S s else ⊥).map (Germ.coeAddHom _)

def glob (y : n → k) : ℕ → AddSubgroup (Cx X n N) := cochains X N (sec X N y)

def loc (y : n → k) : ℕ → AddSubgroup (Cx X n N) := cochains X N (stalk X N y)

def ball (y : n → k) : AddSubgroup ((n → k) → ℂ) :=
  .closure {φ | ∃ (a : k) (x y' : n → k) (r : ℂ), Dvd X N (y' - y) ∧ (∀ σ ∈ X.Φ, (p : ℝ) ^ N ≤ ‖X.ι (σ a)‖) ∧
    ‖X.ι r‖ ≤ ∏ b : n × X.Φ, ‖X.ι (b.2.1 a)‖ ∧ φ = {l | ∀ i, IsIntegral ℤ ((l i - x i) / a)}.indicator (r • chr y')}

def Vanishes (φ : (n → k) → ℂ) : Prop := ∀ M, ∀ᶠ x in tower X n M, φ x = 0

variable {d : ℕ} (v : Module.Basis (Fin d) ℂ (n × X.Φ → ℂ))

structure IsFrame (c : ℕ) (y : n → k) : Prop where
  small : ∀ σ a, ‖X.ι (v σ a)‖ * p ^ c ≤ p ^ N
  unit : ∀ σ, ‖∑ a : n × X.Φ, X.Ω a.2 * X.ι (Z.K.emb X.Φ y a * v σ a)‖ = 1

structure IsTorus {r : ℕ} (u : Fin r → GL n k) : Prop where
  bounded : ∃ D : ℕ, D ≠ 0 ∧ ∀ g ∈ Subgroup.closure (Set.range u), ∀ i j, IsIntegral ℤ (D * g.val i j)
  norm : ∀ i, ‖∏ σ, eig v (X.gl (u i)) σ‖ = 1
  indep : LinearIndependent ℝ fun i σ => Real.log ‖eig v (X.gl (u i)) σ‖
  aniso : ∃ c > 0, ∀ x ∈ stdLat X.Φ n, x ≠ 0 → c ≤ ‖∏ σ, v.repr x σ‖

def series {r : ℕ} (u : Fin r → GL n k) (φ : (n → k) → ℂ) (w : ℕ) : ℂ :=
  ((w - 1).factorial : ℂ) ^ d * ∑' x : Quot fun x x' : n → k => ∃ g ∈ Subgroup.closure (Set.range u), g.val *ᵥ x = x',
    φ x.out / (∏ σ, v.repr (Z.K.emb X.Φ x.out) σ) ^ w

variable {X N}

def dC (c : Cx X n N) : Cx X n N := ↑(cob (Quotient.out c))

def atNil (c : Cx X n N) : Fn (n × X.Φ) := Quotient.out c []

def act (g : GL n k) (c : Cx X n N) : Cx X n N :=
  ↑fun s : List (ChartCandidate (n × X.Φ)) => Fn.pull (X.gl g) (Quotient.out c (s.map (ChartCandidate.pull (X.gl g⁻¹))))

def HasPoles (o : Fin d ≃ n × X.Φ) (c : Cx X n N) (φ : (n → k) → ℂ) : Prop :=
  ∃ f : List (ChartCandidate (n × X.Φ)) → Fn (n × X.Φ), ↑f = c ∧ ∃ S ∈ chartsAvoidingLatticeFilter X n N, ∀ x, PoleAt o S f (Z.K.emb X.Φ x) (φ x)

end ArtinSoluble.C.Zeta.EisensteinKronecker
