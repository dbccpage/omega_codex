import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Parameters.ReciprocityStatement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.ClassicalForms.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.TransfersStatement

open NumberField Filter Topology RamanujanSelberg Matrix MeasureTheory WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

noncomputable section
namespace GeneralLinearForms.MainStatements₂.Elliptic
open Recip (Adic PureOf HasPole IsFormOf cycloChar)
open Classical2 (nm ap)

variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime] (E : WeierstrassCurve K)

abbrev av (v : Pl K) : ℤ := Classical2.trace E v
def IsGood (v : Pl K) : Prop := HasGoodReduction (v.adicCompletionIntegers K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K))
def IsModel (v : Pl K) (W : WeierstrassCurve (𝓞 K)) : Prop := W.Δ ∉ v.asIdeal ∧ ∃ c : VariableChange K, W.baseChange K = c • E
def angle (v : Pl K) : ℝ := Real.arccos (av E v / (2 * √(nm v : ℝ)))
def symSys (n : ℕ) (v : Pl K) : Multiset ℂ := (Multiset.range (n + 1)).map fun k : ℕ => Complex.exp ((n - 2 * k) * angle E v * Complex.I)
def symExp (n : ℕ) : Multiset ℂ := (Multiset.range (n + 1)).map fun k : ℕ => (n : ℂ) / 2 - k
def HasTwoFields : Prop := ∃ v w : Pl K, IsGood E v ∧ IsGood E w ∧ av E v ≠ 0 ∧ av E w ≠ 0 ∧ ¬ IsSquare ((av E v ^ 2 - 4 * nm v) * (av E w ^ 2 - 4 * nm w))
def HasField : Prop := ∃ D : ℤ, D < 0 ∧ IsSquare (D : K) ∧ ∀ v : Pl K, IsGood E v → av E v ≠ 0 → IsSquare (D * (av E v ^ 2 - 4 * nm v))

def uniform : Measure ℝ := ENNReal.ofReal Real.pi⁻¹ • volume.restrict (Set.Icc 0 Real.pi)
def semicircle : Measure ℝ := uniform.withDensity fun θ => ENNReal.ofReal (2 * Real.sin θ ^ 2)
def mixed : Measure ℝ := (2⁻¹ : ENNReal) • (uniform + Measure.dirac (Real.pi / 2))
structure HasType (μ : Measure ℝ) (d : ℕ) : Prop where
  mean (f : ℝ → ℝ) : Continuous f →
    Tendsto (fun x : ℕ => (∑ᶠ v ∈ {v : Pl K | nm v ≤ x ∧ IsGood E v}, f (angle E v)) / {v : Pl K | nm v ≤ x ∧ IsGood E v}.ncard) atTop (𝓝 (∫ θ, f θ ∂μ))
  density (s : Set ℝ) : μ (frontier s) = 0 →
    Tendsto (fun x : ℕ => ({v : Pl K | nm v ≤ x ∧ IsGood E v ∧ angle E v ∈ s}.ncard : ℝ) / {v : Pl K | nm v ≤ x ∧ IsGood E v}.ncard) atTop (𝓝 (μ.real s))
  poles (n : ℕ) : HasPole (symSys E n) (if d ∣ n then 1 else 0)
def Below (d n : ℕ) : Prop := ∀ m : ℕ, 0 < m → m ≤ n → ¬ d ∣ 2 * m

open Polynomial in
structure Counts : Prop where
  good : ∀ᶠ v in cofinite, IsGood E v
  model (v) : IsGood E v ↔ ∃ W, IsModel E v W
  points (v W) : IsModel E v W → av E v = ap (W.map (Ideal.Quotient.mk v.asIdeal))
  factor (v) : IsGood E v → localPolynomial (v.adicCompletionIntegers K) (E.baseChange (v.adicCompletion K)) = 1 - C (av E v) * X + C (nm v : ℤ) * X ^ 2
  hasse (v) : IsGood E v → av E v ^ 2 ≤ 4 * nm v ∧ av E v = 2 * √(nm v : ℝ) * Real.cos (angle E v)
  ordinary : ∃ᶠ v : Pl K in cofinite, (nm v).Prime ∧ ¬ (nm v : ℤ) ∣ av E v
  riemann : ∃ L : ℂ → ℂ, (∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable (Int.cast ∘ E.LFunction) s ∧ L s = E.LSeries s) ∧ DifferentiableOn ℂ L {s | 1 / 2 < s.re} ∧
    ∀ s : ℂ, 1 / 2 < s.re → L s = 0 → s.re = 1
  type : HasType E semicircle 0 ∨ HasType E uniform 2 ∨ HasType E mixed 4
  generic : HasTwoFields E → HasType E semicircle 0
  automorphic : Fields2.Automorphic (symSys E 1)

def IsTateModule (r : Adic K ℓ 2) : Prop := ∃ (e : (Fin 2 → ℤ_[ℓ]) →+ ℕ → (E.toAffine⁄(AlgebraicClosure K)).Point) (ρ : GaloisGroup K → Matrix (Fin 2) (Fin 2) ℤ_[ℓ]),
  Function.Injective e ∧ Set.range e = {P | P 0 = 0 ∧ ∀ n, ℓ • P (n + 1) = P n} ∧
  ∀ σ, (r σ).val = (ρ σ).map (fun x : ℤ_[ℓ] => algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) x) ∧ ∀ x n, Affine.Point.map σ.toAlgHom (e x n) = e (ρ σ *ᵥ x) n
open Polynomial in
def IsSym {n : ℕ} (r : Adic K ℓ 2) (s : Adic K ℓ (n + 1)) : Prop := ∀ σ (i k : Fin (n + 1)),
  (s σ).val i k = ((C ((r σ).val 0 0) + C ((r σ).val 0 1) * X) ^ (n - i) * (C ((r σ).val 1 0) + C ((r σ).val 1 1) * X) ^ (i : ℕ)).coeff k

open Polynomial in
structure Tate (r : Adic K ℓ 2) (s : ∀ n, Adic K ℓ (n + 1)) : Prop where
  isModule : IsTateModule E r
  isSym (n) : IsSym r (s n)
  traces (v : Pl K) : IsGood E v → (ℓ : 𝓞 K) ∉ v.asIdeal → HasPolynomial r v (X ^ 2 - C (av E v : PadicAlgCl ℓ) * X + C (nm v : PadicAlgCl ℓ))
  det (σ) : (r σ).val.det = cycloChar ℓ σ
  arithmetic : Arithmetic r ∧ ∀ n, Arithmetic (s n)
  pure (n : ℕ) (j) : PureOf j (s n) n (symSys E n)
  field : Simple (fun σ => (r σ).val) ∨ HasField E
  irreducible (μ d n) : HasType E μ d → (Simple (fun σ => (s n σ).val) ↔ Below d n)
  restriction (μ) (F : Type) [Field F] [NumberField F] [Algebra K F] (ψ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure F) (n : ℕ) : HasType E μ 0 → ∃ t : Adic F ℓ (n + 1),
    (∀ (σ : GaloisGroup K) (τ : GaloisGroup F), (∀ x, ψ (σ x) = τ (ψ x)) → t τ = s n σ) ∧ Simple fun τ => (t τ).val

structure Free : Prop where
  counts (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic] : Counts E
  tate (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic] (ℓ : ℕ) [Fact ℓ.Prime] : ∃ (r : Adic K ℓ 2) (s : ∀ n, Adic K ℓ (n + 1)), Tate E r s
  dimensions (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) : ∃ s : Adic K ℓ (n + 1), Simple (fun σ => (s σ).val) ∧ Arithmetic s
  first : (⟨0, 0, 0, 1, 1⟩ : WeierstrassCurve ℚ).IsElliptic ∧ HasTwoFields (⟨0, 0, 0, 1, 1⟩ : WeierstrassCurve ℚ)

structure OnGood (𝒢 : FieldClass) (K : Type) [Field K] [NumberField K] : Prop where
  powers (E : WeierstrassCurve K) [E.IsElliptic] (n : ℕ) : ∃ P : Isobaric K, IsFormOf n (symSys E n) P ∧ P.rank = n + 1 ∧ (∀ τ, P.exponents τ = symExp n) ∧
    ∀ μ d, HasType E μ d → (P.card = 1 ↔ Below d n) ∧ ∃ ν Λ, IsCompletion P ν (if d ∣ n then {0} else 0) Λ
  cuspidal (E : WeierstrassCurve K) [E.IsElliptic] : HasTwoFields E ∨ ¬ HasField E → ∃ π : CuspidalRep K, π.n = 2 ∧ (∀ τ, π.exponents τ = {1 / 2, -(1 / 2)}) ∧
    ∀ᶠ v in cofinite, ∃ a, Satake {π} v a ∧ a.prod = 1 ∧ (√(q v) : ℂ) * a.sum = av E v
  ranks (n : ℕ) : ∃ y : CuspidalRep K × ℝ, IsLAlgebraic₂ {y} ∧ y.1.n = n + 1

end GeneralLinearForms.MainStatements₂.Elliptic
