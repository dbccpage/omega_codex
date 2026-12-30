import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.SliceStatements
import Gln.GaussianModel.Foundations.Zeros.EulerProduct.OrderOne
import Gln.GaussianModel.Foundations.SlidingFunctions.Consequences.MaximumPrinciple
import Gln.GaussianModel.QuaternionForms.Cone.ExplicitFormula.GammaFactors

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Zeros QuaternionForms QuaternionForms.Cone LanglandsGroupTheory
open GaussianFoundations.SlidingFunctions.Consequences (transform)
open Automorphic (IsChar)
open scoped Classical ComplexConjugate ContDiff

noncomputable section
namespace GeneralLinearForms.B
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local
open GeneralLinearForms.LanglandsGroupStatements.FunctorialLifts₂ (ps)

structure LFunctionData where
  β : Nat.Primes → Multiset ℂ
  μ : Multiset ℂ
  T : Multiset ℝ
  Q : ℝ
  Ξ : ℂ → ℂ
  n : ℝ → ℕ
def LFunctionData.L (A : LFunctionData) (s : ℂ) : ℂ :=
  A.Ξ s * SelbergMembership.ig A.μ s / ((A.Q : ℂ) ^ s * (A.T.map fun τ : ℝ => (s - τ * I) * (s - 1 - τ * I)).prod)
def LFunctionData.C (A : LFunctionData) (t : ℝ) : ℝ := A.Q ^ 2 * (A.μ.map fun m => ‖2 + t * I + m‖).prod
def lk (x : ℝ) : ℝ := Real.log ((49 / 4 + x ^ 2) / (9 / 4 + x ^ 2)) / 2
structure LFunctionData.Ok (A : LFunctionData) (D : ℕ) : Prop where
  roots : ∀ p, (A.β p).card ≤ D ∧ ∀ z ∈ A.β p, z ≠ 0 ∧ ‖z‖ ≤ 1
  gamma : A.μ.card = D ∧ ∀ m ∈ A.μ, 0 ≤ m.re
  poles : A.T.card ≤ D
  QPositive : 0 < A.Q
  order : LFun.IsEntireOfOrderOne A.Ξ
  zeros : ∀ s, A.Ξ s = 0 → s.re = 1 / 2
  eqn : ∃ η : ℂ, ‖η‖ = 1 ∧ ∀ s, A.Ξ s = η * conj (A.Ξ (1 - conj s))
  euler : ∀ s : ℂ, 1 < s.re → HasProd (fun p : Nat.Primes => (eulerFactorPolynomial (A.β p) (((p : ℕ) : ℂ) ^ (-s)))⁻¹) (A.L s)
  sparse : ∀ t : ℝ, Summable fun γ => (A.n γ : ℝ) / (1 + (γ - t) ^ 2)
  ratio : ∀ t : ℝ, HasSum (fun γ => A.n γ * lk (γ - t)) (Real.log ‖A.Ξ (4 + t * I)‖ - Real.log ‖A.Ξ (2 + t * I)‖)
def LFunctionData.zero : LFunctionData := ⟨0, 0, 0, 1, 1, 0⟩
def LFunctionData.add (A B : LFunctionData) : LFunctionData := ⟨A.β + B.β, A.μ + B.μ, A.T + B.T, A.Q * B.Q, A.Ξ * B.Ξ, A.n + B.n⟩
def LFunctionData.twist (A : LFunctionData) (τ : ℝ) : LFunctionData :=
  ⟨fun p => (A.β p).map (((p : ℕ) : ℂ) ^ (τ * I) * ·), A.μ.map (· - τ * I), A.T.map (· + τ), A.Q, fun s => (A.Q : ℂ) ^ (τ * I) * A.Ξ (s - τ * I), fun γ => A.n (γ - τ)⟩

section
variable {Z : Flow}
def Spec (S : Spectrum Z) (φ : Z → ℂ) (n : ℝ → ℕ) : Prop := ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
  (fun z => (f (Z.pos z) * φ z).re) ∈ flowTestFunctions Z ∧ HasSum (fun t => n t * (transform f t).re) (2 * S.τ fun z => (f (Z.pos z) * φ z).re)
variable (θ : Nat.Primes → Z) (X : Nat.Primes → Slices Z) (A : C(Z, ℂ) → LFunctionData)
def Pos : Prop := ∃ c : ℝ, ∀ (N : ℕ) (d : Fin N → ℕ) (φ : Fin N → C(Z, ℂ)) (r t : Fin N → ℝ), (∀ i, IsChar (d i) (φ i)) → ∑ i, r i * d i = 0 →
  (∀ u, 0 ≤ ∑ i, r i * (φ i u * exp (-(t i * Z.pos u * I))).re) → ∑ i, r i * Real.log ((A (φ i)).C (t i)) ≤ c * ∑ i, |r i| * d i
structure Analytic : Prop where
  frob : ∀ p, Z.pos (θ p) = Real.log p
  one : ∀ p k, (X p).E k 1 = 1
  const : ∀ d (φ : C(Z, ℂ)), IsChar d φ → ∀ᶠ p in cofinite, ∀ k : ℕ+, ∀ u ∈ (X p).T k, φ u = φ (θ p ^ (k : ℕ))
  ok : ∀ d (φ : C(Z, ℂ)), IsChar d φ → (A φ).Ok d
  terms : ∀ d (φ : C(Z, ℂ)), IsChar d φ → ∀ p (k : ℕ+), (X p).E k φ = ps k ((A φ).β p)
  poles : ∀ d (φ : C(Z, ℂ)), IsChar d φ → ∫ g : Z.ker, φ g ∂Zeros.haar Z = (A φ).T.card
  pos : Pos A
def Bounded : Prop := ∀ n (φ : C(Z, ℂ)) (M : ℕ) (δ : ℝ), 1 ≤ n → IsChar n φ → 0 < δ → ∃ c > (0 : ℝ), ∀ m (ψ : C(Z, ℂ)) (t : ℝ), 1 ≤ m → m ≤ M → IsChar m ψ →
  1 ≤ c * (A ψ).C t ∧ (A (φ * ψ)).C t ≤ c * (A ψ).C t ^ (n * (1 + δ))
def IsIrr (d : ℕ) (φ : C(Z, ℂ)) : Prop := ∃ ρ : Param Z d, Schur ρ ∧ ∀ u, φ u = (ρ u).val.trace
def HasFrobeniusEigenvalues₂ (φ : C(Z, ℂ)) (γ : Sys ℚ) : Prop := ∀ᶠ p in cofinite, ∀ j : ℕ+, φ (θ p ^ (j : ℕ)) = sm γ p j
end

def St_roots : Prop := ∀ (p : ℕ) [Fact p.Prime] (d : ℕ) (F : WeilGroup p × Lie.S3 → ℂ) (M : ℂ → ℂ), IsChar d F → FactorOf (WeilGroup.Basic p) F M →
  ∃ β : Multiset ℂ, β.card ≤ d ∧ (∀ z ∈ β, z ≠ 0 ∧ ‖z‖ ≤ 1) ∧ ∀ s : ℂ, 0 < s.re → M s = (eulerFactorPolynomial β ((p : ℂ) ^ (-s)))⁻¹
def St_sig : Prop := ∀ (L : Lin) [World L] [Large L] (Z : Flow) (Θ : Theta L) (N : Cover Θ Z), Equipped L → IsAbsolute N →
  ∃ (ι : QuaternionForms.WeilReal →ₜ* Z) (j : ∀ p : Nat.Primes, haveI := Fact.mk p.2; WeilGroup p × Lie.S3 →ₜ* Z) (κ : Measure Z) (S : Spectrum Z), IsCrossing κ S ∧
    (∀ p g, haveI := Fact.mk p.2; Z.pos (j p g) = WeilGroup.deg g.1 * Real.log p) ∧
    (∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (f : Z →ₜ* G),
      Galois.NoSmallSubgroups G → ∀ᶠ p : Nat.Primes in cofinite, haveI := Fact.mk p.2
        (∀ g, WeilGroup.deg g.1 = 0 → f (j p g) = 1) ∧ ∀ g, WeilGroup.deg g.1 = 1 → IsConj (f (frob N p)) (f (j p g))) ∧
    ∀ (ρ : URep Z) (b : ℝ → ℂ), IsTerms κ ρ b → (∀ G, FactorOf QuaternionForms.WeilReal.Basic (fun x => ρ.char (ι x)) G → Arch b G) ∧
      ∀ (p : Nat.Primes) M, haveI := Fact.mk p.2
        FactorOf (WeilGroup.Basic p) (fun x => ρ.char (j p x)) M → ∀ s : ℂ, 0 < s.re → M s = GaussianFoundations.Statement.factorAt b p s
def St_obeys : Prop := ∀ (Z : Flow) (κ : Measure Z) (S : Spectrum Z), IsCrossing κ S → ∀ ρ : URep Z, ∃ (b : ℝ → ℂ) (r : ℕ) (n : ℝ → ℕ), IsTerms κ ρ b ∧ r ≤ ρ.dim ∧
  ∫ g : Z.ker, ρ.char g ∂Zeros.haar Z = r ∧ (LFun.Formula b ρ.dim r fun t => n t) ∧ Spec S ρ.char n
def St_xi : Prop := ∀ (b : ℝ → ℂ) (D r : ℕ) (n : ℝ → ℕ) (μ : Multiset ℂ) (β : Nat.Primes → Multiset ℂ), (LFun.Formula b D r fun t => n t) → r ≤ D →
  (Arch b fun s => (μ.map fun m => Gammaℝ (s + m)).prod) → (μ.card = D ∧ ∀ m ∈ μ, 0 ≤ m.re) → (∀ p, (β p).card ≤ D ∧ ∀ z ∈ β p, z ≠ 0 ∧ ‖z‖ ≤ 1) →
  (∀ (p : Nat.Primes) (s : ℂ), 0 < s.re → GaussianFoundations.Statement.factorAt b p s = (eulerFactorPolynomial (β p) (((p : ℕ) : ℂ) ^ (-s)))⁻¹) →
  ∃ Q Ξ, LFunctionData.Ok ⟨β, μ, .replicate r 0, Q, Ξ, n⟩ D
def St_closed : Prop := LFunctionData.zero.Ok 0 ∧ (∀ (A B : LFunctionData) D E, A.Ok D → B.Ok E → (A.add B).Ok (D + E)) ∧ ∀ (A : LFunctionData) D τ, A.Ok D → (A.twist τ).Ok D
def St_spec : Prop := ∀ (Z : Flow) (S : Spectrum Z), Spec S 0 0 ∧ (∀ φ ψ m n, Spec S φ m → Spec S ψ n → Spec S (φ + ψ) (m + n)) ∧
  ∀ φ n (τ : ℝ), Spec S φ n → Spec S (fun z => exp (τ * Z.pos z * I) * φ z) fun γ => n (γ - τ)
def St_zeros : Prop := ∃ c : ℝ, ∀ (m : ℝ → ℝ) (B : ℝ), 0 ≤ B → (Summable fun x => |m x| / (1 + x ^ 2)) →
  (∀ b : ℝ → ℝ, ContDiff ℝ ∞ b → HasCompactSupport b → 0 ≤ b →
    ∑' x, m x * ∫ ξ, b ξ * Real.cos (x * ξ) ≤ B * ∫ ξ, b ξ * (Real.exp (-ξ / 2) + Real.exp (ξ / 2))) → ∑' x, m x * lk x ≤ c * B
def St_euler : Prop := ∃ c : ℝ, ∀ (A : LFunctionData) D (s : ℂ), A.Ok D → 3 / 2 ≤ s.re → A.L s ≠ 0 ∧ |Real.log ‖A.L s‖| ≤ c * D
def Ratio : Prop := ∃ c : ℝ, ∀ (A : LFunctionData) D (t : ℝ), A.Ok D →
  |Real.log ‖A.Ξ (4 + t * I)‖ - Real.log ‖A.Ξ (2 + t * I)‖ - Real.log (A.C t)| ≤ c * D
def St_ratio : Prop := St_euler → Ratio
def St_pos : Prop := St_zeros → Ratio → ∀ (Z : Flow) (κ : Measure Z) (S : Spectrum Z) (A : C(Z, ℂ) → LFunctionData), IsCrossing κ S →
  (∀ d (φ : C(Z, ℂ)), IsChar d φ → (A φ).Ok d ∧ Spec S φ (A φ).n) → Pos A
def Size : Prop := ∀ (k D : ℕ), 1 ≤ k → ∃ c > (0 : ℝ), ∀ (A : LFunctionData) (t : ℝ), A.Ok D → 0 < A.C t ∧ ‖A.L (1 / 2 - k + t * I)‖ ≤ c * A.C t ^ k ∧
  ∃ t' : ℝ, |t' - t| ≤ 1 ∧ A.C t ^ k ≤ c * ‖A.L (1 / 2 - k + t' * I)‖
def St_size : Prop := St_euler → Size
def St_cond : Prop := ∀ (Z : Flow) θ X (A : C(Z, ℂ) → LFunctionData), Analytic θ X A → Bounded A
def IrreducibleProductNonzeroMean : Prop := ∀ (Z : Flow) n m (φ ψ : C(Z, ℂ)), IsIrr n φ → IsIrr m ψ → ∫ g : Z.ker, (φ * ψ) g ∂Zeros.haar Z ≠ 0 →
  ∃ τ : ℝ, ∀ z, φ z = conj (ψ z) * exp (τ * Z.pos z * I)
def DeligneSerrePremise : Prop := ∀ (A : LFunctionData) D, A.Ok D → IsLogDerivTerms fun p j => ps j (A.β p)
def One : Prop := ∀ (L : Lin) [World L] [Large L] (Z : Flow) (Θ : Theta L) (N : Cover Θ Z), Equipped L → IsAbsolute N → ∃ X A, Analytic (frob N) X A

end GeneralLinearForms.B
