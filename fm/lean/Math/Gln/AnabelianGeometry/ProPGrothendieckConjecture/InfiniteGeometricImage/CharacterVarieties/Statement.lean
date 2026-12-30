import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.PadicLogarithm

noncomputable section
namespace ProPGrothendieck.CharacterVariety
open ProPGrothendieck.MeasureValuedCocycles Module
section
variable (p : ℕ) [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] (s : MulAut G) (q : ℚ)
variable {p} in
def KernelCharacterEigenspace {U : Subgroup G} (ψ : U →* ℂ_[p]ˣ) : Submodule ℂ_[p] (ψ.ker → ℂ_[p]) := .span _ {f | IsFiniteRankAdditiveMap ⊤ f ∧ ∀ (u : U) (x : ψ.ker), f (MulAut.conjNormal u x) = ψ u * f x}
def b1 (U : Subgroup G) : ℕ := finrank ℂ_[p] (KernelCharacterEigenspace (1 : U →* ℂ_[p]ˣ))
def ForallInducedPowerMaps (T : ∀ (_ : ℕ) (V : Type) [AddCommGroup V] [Module ℂ_[p] V], End ℂ_[p] V → Prop) : Prop := ∀ (U : OpenSubgroup G) (ψ : U.toSubgroup →* ℂ_[p]ˣ) (a : ℕ) (t : MulAut U.toSubgroup) (F : End ℂ_[p] (KernelCharacterEigenspace ψ)), IsOpen (ψ.ker : Set U.toSubgroup) →
  (∀ u, (t u).1 = (s ^ a) u ∧ ψ (t u) = ψ u) → (∀ f (x y : ψ.ker), y.1 = t x → (F f).1 x = f.1 y) → T a (KernelCharacterEigenspace ψ) F
def IsPureOfWeightOne₂ : Prop := ∃ ι : ℂ_[p] →+* ℂ, ForallInducedPowerMaps p s fun a _ _ _ F => ∀ c, F.HasEigenvalue c → ‖ι c‖ ^ 2 = q ^ a
def DeterminantOfFiniteOrder : Prop := ForallInducedPowerMaps p s fun a V _ _ F => IsOfFinOrder (LinearMap.det F ^ 2 / q ^ (a * finrank ℂ_[p] V))
variable (G)
def HasNonzeroCupProduct : Prop := ∃ (g : ℕ) (a b : Fin g → G) (f f' : G → ℂ_[p]), rel a b = 1 ∧ IsFiniteRankAdditiveMap ⊤ f ∧ IsFiniteRankAdditiveMap ⊤ f' ∧ ∑ i, (f (a i) * f' (b i) - f (b i) * f' (a i)) ≠ 0
def HasLinearBettiGrowth : Prop := ∃ c : ℕ, ∀ U : OpenSubgroup G, U.toSubgroup.index ≤ c * b1 p U.toSubgroup
end
def ForallGroupsWithAutomorphism (T : ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G], Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [Pf G] (s : MulAut G) (q : ℚ), p ≠ 2 → 1 < q →
  (∀ U : OpenSubgroup G, ∃ e, U.toSubgroup.index = p ^ e) → (∃ t : Finset G, Dense (Subgroup.closure (t : Set G) : Set G)) → Continuous s → (∀ V : OpenNormalSubgroup G, ∃ k, ∀ x, ((s ^ p ^ k) x)⁻¹ * x ∈ V) →
  IsPureOfWeightOne₂ p s q → DeterminantOfFiniteOrder p s q → HasNonzeroCupProduct p G → HasLinearBettiGrowth p G → T p G
def G1 : Prop := ForallGroupsWithAutomorphism fun p _ G _ _ => (∀ x : G, x ^ p = 1 → x = 1) → ∃ (g : ℕ) (a b : Fin g → G), IsProPSurfaceGroup p a b
def TorsionFreeExampleExists : Prop := ∀ l : ℕ, l.Prime → l ≠ 2 → ¬ ForallGroupsWithAutomorphism fun p _ G _ _ => p = l → ∃ x : G, x ^ p = 1 ∧ x ≠ 1
end ProPGrothendieck.CharacterVariety
