import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.Statement
import Gln.AutomorphicForms.GeneralLinear.LocalLevelBound.Statement

open NumberField Filter RamanujanSelberg Matrix Complex
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.MainTheorems₃
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link GeneralLinearForms.Local GeneralLinearForms.Twisted GeneralLinearForms.ClassicalForms

section
variable {K : Type} [Field K] [NumberField K]
def IsCompletion (S : Finset (Pl K)) (a β : Sys K) (μ : Multiset ℂ) (N : ℝ) (ε : ℂ) (T : Multiset ℝ) (Λ : ℂ → ℂ) : Prop :=
  0 < N ∧ Differentiable ℂ Λ ∧ (∀ s, Λ s = ε * conj (Λ (1 - conj s))) ∧ ∃ L, IsEuler S (fun v => eulerFactorPolynomial (a v)) L ∧
    ∀ s : ℂ, 2 < s.re → Λ s * loc S β μ s = (N : ℂ) ^ (s / 2) * (T.map fun τ : ℝ => (s - τ * I) * (s - 1 - τ * I)).prod * L s
def OnInvariants {d : ℕ} (r : GaloisGroup K → GL (Fin d) ℂ) (v : Pl K) (c : ℂ) : Prop := ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure K)), 𝔓.IsPrime → 𝔓.LiesOver v.asIdeal →
  ∀ σ : GaloisGroup K, (∀ x : 𝓞 (AlgebraicClosure K), σ • x - x ^ Ideal.absNorm v.asIdeal ∈ 𝔓) → ∃ w ≠ 0,
    (∀ τ : GaloisGroup K, (∀ x : 𝓞 (AlgebraicClosure K), τ • x - x ∈ 𝔓) → (r τ).val *ᵥ w = w) ∧ (r σ).val *ᵥ w = c • w
variable (K)
def PolesOfSums : Prop := ∀ (Y : RealIsobaricSum K) γ l T, Has Y γ → Whole γ l T → ∀ u : ℝ,
  T.count u = Finset.card {i | ∀ᶠ v in cofinite, Sat v (Y.f i).φ {qs v (-(u * I))}}
def PolesOfArtin : Prop := ∀ (N : Type) [Field N] [NumberField N] [Algebra K N] [IsGalois K N] (d : ℕ) (r : Gal(N/K) →* UnitaryMatrixGroup₂ d) γ l T, (∀ᶠ v in cofinite, Fits r v (γ v)) → Whole γ l T →
  T = Multiset.replicate (Set.finrank ℂ {x | ∀ σ, (r σ).val *ᵥ x = x}) 0 ∧ ((IsIrreducible fun σ => Unitary.toUnits (r σ)) → r ≠ 1 → T = 0)
def ZerosOfCompletions : Prop := ∀ (γ : Sys K) l T, Whole γ l T → (∃ μ N ε Λ, Artin.Match l μ ∧ (∀ m ∈ μ, 0 ≤ m.re) ∧ IsCompletion ∅ (lr γ) 0 μ N ε T Λ) ∧
  ∀ S β μ N ε T' Λ, IsCompletion S (lr γ) β μ N ε T' Λ → T ≤ T' ∧ ∀ s, Λ s = 0 → s.re = 1 / 2 ∨ ∃ τ ∈ T' - T, s = τ * I ∨ s = 1 + τ * I
def FiniteOrder : Prop := ∀ γ : Sys K, IsWeaklyAutomorphic γ → ∀ S β μ N ε T Λ, IsCompletion S (lr γ) β μ N ε T Λ → (∀ v ∈ S, ∀ z ∈ β v, ‖z‖ ≤ 1) → (∀ m ∈ μ, 0 ≤ m.re) →
  EntireOrd Λ 1 ∧ ∀ x : ℝ, ∃ C : ℝ, ∀ s : ℂ, |s.re| ≤ x → ‖Λ s‖ ≤ C * (1 + ‖s‖) ^ (2 * T.card)
def RootsOfArtin : Prop := ∀ (d : ℕ) (r : GaloisGroup K →ₜ* GL (Fin d) ℂ) (a : Sys K), (Set.range r).Finite → (∀ᶠ v in cofinite, HasPolynomial r v (pol (a v))) →
  ∀ v, ∀ c ∈ lr a v, IsOfFinOrder c ∧ OnInvariants r v c
def EigenvaluesOfU : Prop := ∀ (f : Form K) S a v (c : ℂ), f.n = 2 → Par f S a →
  (∀ t : (v.adicCompletion K)ˣ, Valued.v t.val = 1 → ∀ g, f.φ (g * finitePlaceEmbedding v (blockScalarDiagonal 1 t)) = f.φ g) → IsUOperatorEigenfunction v 1 f.φ (√(q v) * c) → c = 0 ∨ c ∈ lr a v
variable [RankinSelbergDefinitions.AdeleTopologyProperties K]
def LevelBound : Prop := ∀ (m : ℕ) (φ : G K (m + 1) → ℂ) (h : IsCuspForm φ) v (t : v.adicCompletion K) (j : ℕ), Eigen ⟨_, m.succ_pos, φ, h⟩ → 0 < j → Valued.v t = WithZero.exp (-(j : ℤ)) →
  LocalLevelBound.IsFixedByLastRowCongruence v t (finitePlaceEmbedding v) φ → (EpsilonFactors₂.epsilonExponentAndRootNumber v ⟨_, m.succ_pos, φ, h⟩).1 ≤ j
def IntegralConductor (R : Family) : Prop := ∀ (Y : RealIsobaricSum K) γ, Has Y γ → ∃ a : Pl K →₀ ℕ, (∀ v, EpsilonFactors₂.cond Y v = a v) ∧
  (∀ (p : Nat.Primes) (t : K →+* PadicAlgCl p) v, PlaceOf t v → EpsilonFactors₂.artin (EpsilonFactors₂.inert t) (R t γ) (lr γ v) = a v ∧
    ∃ s : ℕ, EpsilonFactors₂.swanIntegral (EpsilonFactors₂.inert t) (R t γ) = s ∧ a v + (lr γ v).card = Y.rank + s) ∧
  ∀ μ N ε, EpsilonFactors₂.HasFunctionalEquation q (lr γ) μ N ε → N = ((discr K).natAbs ^ Y.rank * a.prod fun v x => Ideal.absNorm v.asIdeal ^ x : ℕ)
end

structure Tied {N : ℕ} (χ : DirichletCharacter ℂ N) (l : Multiset ℂ) (φ : GL (Fin 2) ℝ → ℂ) (f : Form ℚ) (β : Sys ℚ) : Prop where
  rank : f.n = 2
  inf : ∀ τ, HasInfinitesimalCharacter τ f.φ l
  sat : ∀ (p : ℕ) v, q v = p → ¬ p ∣ N → Sat v f.φ (β v) ∧ (β v).prod = χ p
  hecke : ∀ (p : ℕ) v, q v = p → ¬ p ∣ N → ∃ c, IsInverseEulerSeries c (β v) ∧ ∀ j x, HeckeEigen χ (p ^ j) φ x → x = c j
  level : ∀ (p : ℕ) v c, q v = p → p ∣ N → (∀ g, Tm χ p φ g = c * φ g) → c = 0 ∨ c ∈ lr β v
  conductor : ∀ μ Q ε, EpsilonFactors₂.HasFunctionalEquation q (lr β) μ Q ε → ∃ m : ℕ, Q = m ∧ m ∣ N
def MaassAtLevel : Prop := ∀ (N : ℕ) (χ : DirichletCharacter ℂ N) l φ, IsMaassCuspFormGammaZero (n := 1) χ l φ → ∃ f β, Tied χ l φ f β
def QuarterAtLevel (R : Family) (A : ArchFamily) : Prop := ∀ (N : ℕ) (χ : DirichletCharacter ℂ N) l φ, IsMaassCuspFormGammaZero (n := 1) χ l φ → LapAt (MonoidHom.id _) φ (1 / 4) →
  ∃ (f : Form ℚ) (β : Sys ℚ) (r : GaloisGroup ℚ →ₜ* GL (Fin 2) ℂ), Tied χ l φ f β ∧ Attached R A f β r ∧
    (∀ σ ζ (c : ℕ), IsPrimitiveRoot ζ N → σ ζ = ζ ^ c → (r σ).val.det = χ c) ∧
    (∀ σ (ι : AlgebraicClosure ℚ →+* ℂ), (∀ z, ι (σ z) = conj (ι z)) → r σ = 1 ∨ r σ = -1) ∧
    (∀ (p : Nat.Primes) (t : ℚ →+* PadicAlgCl p) v, PlaceOf t v → EpsilonFactors₂.artin (EpsilonFactors₂.inert t) (R t β) (lr β v) ≤ N.factorization p) ∧
    ∀ (p : ℕ) v c, q v = p → p ∣ N → (∀ g, Tm χ p φ g = c * φ g) → c = 0 ∨ IsOfFinOrder c ∧ OnInvariants r v c

structure Added : Prop where
  poles (K : Type) [Field K] [NumberField K] : PolesOfSums K ∧ PolesOfArtin K
  completions (K : Type) [Field K] [NumberField K] : ZerosOfCompletions K ∧ FiniteOrder K
  conductors (K : Type) [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] : LevelBound K ∧ ∀ R : Family, IsRec R → IntegralConductor K R
  roots (K : Type) [Field K] [NumberField K] : RootsOfArtin K ∧ (IsTotallyReal K → EigenvaluesOfU K)
  level : MaassAtLevel ∧ ∀ (R : Family) (A : ArchFamily), Parametric R A → QuarterAtLevel R A

def Extras : Prop := Result ∧ Added

end GeneralLinearForms.MainTheorems₃
