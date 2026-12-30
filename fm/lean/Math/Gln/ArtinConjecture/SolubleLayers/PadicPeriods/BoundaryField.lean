import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Polydisc

open Filter Topology

namespace ArtinSoluble.P
noncomputable section

variable (p : ℕ) [Fact p.Prime] (C : Type) [NormedField C] [NormedAlgebra (PadicAlgCl p) C]

structure Boundary extends Roots p where
  complete : CompleteSpace C
  algClosed : IsAlgClosed C
  k : Type
  [fieldk : Field k]
  [chark : CharP k p]
  [isAlgClosed_k : IsAlgClosed k]
  j : WittVector p k →+* C
  norm_j : ∀ x, ‖j x‖ ≤ 1
  dense : Dense {c : C | IsAlgebraic j.range c}
  T : Type
  [fieldT : NormedField T]
  [charT : CharP T p]
  [perfectT : PerfectRing T p]
  sharp : T →*₀ C
  norm_sharp : ∀ x, ‖sharp x‖ = ‖x‖
  sharp_add : ∀ x y, ‖sharp (x + y) - sharp x - sharp y‖ ≤ (p : ℝ)⁻¹ * max ‖x‖ ‖y‖
  sharp_surj : ∀ u : ℕ → C, (∀ n, u (n + 1) ^ p = u n) →
    ∃ x : T, ∀ n, sharp ((iterateFrobeniusEquiv T p n).symm x) = u n
  jT : k →+* T
  sharp_tiltMap_eq_teichmuller : ∀ a, sharp (jT a) = j (WittVector.teichmuller p a)
  ς : C ≃+* C
  norm_ς : ∀ c, ‖ς c‖ = ‖c‖
  ς_j : ∀ x, ς (j x) = j (WittVector.frobenius x)
  ς_ζ : ∀ (c : C) (n : ℕ), c ^ p ^ n = 1 → ς c = c
  fr : T ≃+* T
  sharp_fr : ∀ x, ς (sharp (fr x)) = sharp x ^ p
  F : Type
  [fieldF : NormedField F]
  [completeF : CompleteSpace F]
  [algF : NormedAlgebra C F]
  [algF' : NormedAlgebra (PadicAlgCl p) F]
  [towerF : IsScalarTower (PadicAlgCl p) C F]
  wit : WittVector p T →+* F
  norm_witt_le_one : ∀ x, ‖wit x‖ ≤ 1
  witt_map_eq_algebraMap : ∀ x, wit (WittVector.map jT x) = algebraMap C F (j x)

namespace Boundary
attribute [instance] fieldk chark isAlgClosed_k fieldT charT perfectT fieldF completeF algF algF' towerF
variable {p C} (B : Boundary p C)

instance : IsUltrametricDist B.F := IsUltrametricDist.of_normedAlgebra (PadicAlgCl p)

def digit (x : WittVector p B.T) (i : ℕ) : B.T := (iterateFrobeniusEquiv B.T p i).symm (x.coeff i)

def term (n : ℕ) (x : WittVector p B.T) (i : ℕ) : ℝ := (p : ℝ)⁻¹ ^ i * ‖(B.fr⁻¹ ^ n) (B.digit x i)‖

def Conv (n : ℕ) (x : WittVector p B.T) : Prop := Tendsto (B.term n x) atTop (𝓝 0)

def ιW (n : ℕ) (x : WittVector p B.T) : C := ∑' i, (p : C) ^ i * B.sharp ((B.fr⁻¹ ^ n) (B.digit x i))

def graph (n : ℕ) : Subalgebra C (B.F × C) :=
  Algebra.adjoin C ((fun x => (B.wit x, B.ιW n x)) '' {x | B.Conv n x})

def R (n : ℕ) : Subalgebra C B.F := Algebra.adjoin C (B.wit '' {x | B.Conv n x})

def dagger : IntermediateField C B.F := IntermediateField.adjoin C (⋃ n, B.R n)

def ι (n : ℕ) (x : B.F) : C :=
  Classical.epsilon fun y => ∃ b ∈ B.graph n, b.2 ≠ 0 ∧ b * (x, y) ∈ B.graph n

def Takes (l : Filter ℕ) (x : B.F) (u : ℕ → C) : Prop := x ∈ B.dagger ∧ ∀ᶠ n in l, B.ι n x = u n

def ball (m : ℕ) (c : Finset C) (M : ℝ) : Set B.F :=
  {y | ∃ x : C → WittVector p B.T, (∀ a, B.Conv m (x a) ∧ ∀ i, B.term m (x a) i ≤ M) ∧
    y = ∑ a ∈ c, a • B.wit (x a)}

def Bounded (m : ℕ) (s : Set B.F) : Prop :=
  ∃ (c : Finset C) (M : ℝ), (∀ a ∈ c, IsAlgebraic B.j.range a) ∧ s ⊆ B.ball m c M

def Null (m : ℕ) {α : Type} (x : α → B.F) : Prop :=
  B.Bounded m (Set.range x) ∧ ∃ c : Finset C, (∀ a ∈ c, IsAlgebraic B.j.range a) ∧
    ∀ M > 0, ∀ᶠ i in cofinite, x i ∈ B.ball m c M

def O (s : Set C) : Subring B.F := Subring.closure (Set.range B.wit ∪ algebraMap C B.F '' s)

variable {σ : Type}

def MemBoundaryRing (a : MvPowerSeries σ B.F) : Prop :=
  ∃ s : Finset C, (∀ c ∈ s, B.j.IsIntegralElem c) ∧ ∀ m, a.coeff m ∈ B.O s

def IsTw [Fintype σ] (ℓ : σ → ℚ_[p]) (y : Chars p σ → C) (a : MvPowerSeries σ B.F) : Prop :=
  Bdd a ∧ ∀ χ, B.Takes atTop (ev a χ) fun n => y (B.θ ℓ n * χ)

end Boundary

def ofType (f : ℕ) (τ₀ τ : ZMod f) : Filter ℕ := atTop ⊓ 𝓟 {n : ℕ | τ₀ + n = τ}

theorem ofType_le (f : ℕ) (τ₀ τ : ZMod f) : ofType f τ₀ τ ≤ atTop := inf_le_left

instance (f : ℕ) [NeZero f] (τ₀ τ : ZMod f) : (ofType f τ₀ τ).NeBot :=
  frequently_iff_neBot.1 <| frequently_atTop.2 fun a =>
    ⟨f * a + (τ - τ₀).val, by nlinarith [NeZero.pos f], by simp⟩

end
end ArtinSoluble.P
