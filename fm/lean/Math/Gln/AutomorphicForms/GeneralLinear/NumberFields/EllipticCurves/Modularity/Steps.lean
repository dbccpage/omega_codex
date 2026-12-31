import Gln.AutomorphicForms.GeneralLinear.NumberFields.EllipticCurves.Modularity.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArithmeticRepresentations.Steps
open NumberField Filter RamanujanSelberg Matrix
open scoped Classical
noncomputable section
namespace GeneralLinearForms.Reciprocity.Curve
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Link GeneralLinearForms.Local ArithmeticRepresentations₂
open GeneralLinearForms.ExactTransfers (HasIsobaricInfinitesimalCharacter₂)
open FiniteCoverTheory.Statement (GaloisGroup)
open GaussianFoundations.EllipticCurves (IsGood HasTwoFields HasType semicircle)
open GaussianFoundations.SlidingFunctions.Systems (IsIrr mult cycloPow unit dual)
variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime] (C : Chart K) (j : PadicAlgCl ℓ ≃+* ℂ) (E : WeierstrassCurve K)

variable (K ℓ) in
structure Given : Prop extends Base K ℓ where
  integers : St_integers K ℓ
  closed : ClosedUnder K ℓ
  pole : St_pole K
  inv (C : Chart K) (j : PadicAlgCl ℓ ≃+* ℂ) : St_inv C j
  zeros : Zeros K ℓ
variable (ℓ) in
def St_module : Prop := E.IsElliptic → ∃ r : LAdicRep K ℓ 2, IsTateModule E r ∧ HasTraces E r
structure Powers (r : LAdicRep K ℓ 2) (s : ∀ n, LAdicRep K ℓ (n + 1)) : Prop where
  elliptic : E.IsElliptic
  traces : HasTraces E r
  isSym (n) : IsSym r (s n)
  one : s 1 = r
  det (σ) : (r σ).val.det = cycloChar ℓ σ
  arithmetic (n) : Arithmetic (s n)
  pure (n : ℕ) (j : PadicAlgCl ℓ ≃+* ℂ) : PureOf j (s n) n (symSys E n)
  ordinary : ∃ᶠ v : Pl K in cofinite, v.asIdeal.absNorm.Prime ∧ ¬ (v.asIdeal.absNorm : ℤ) ∣ av E v
variable (ℓ) in
def St_powers : Prop := E.IsElliptic → ∀ r : LAdicRep K ℓ 2, HasTraces E r → ∃ s, Powers E r s
def St_schur : Prop := ∀ (d : ℕ) (r : LAdicRep K ℓ d), (Irreducible r ↔ IsIrr C.H (C.ch j r)) ∧ (Irreducible r ↔ mult C.H (C.ch j r * dual (C.ch j r)) (unit C.H) = 1) ∧
  ∀ (m : ℤ) a n, Arithmetic r → PureOf j r (2 * m) a → HasPole a n → mult C.H (⇑(cycloPow (emb j) (-m)) * C.ch j r) (unit C.H) = n
def St_simple : Prop := ∀ (r : LAdicRep K ℓ 2) s, Powers E r s → ∀ n : ℕ,
  C.ch j (s n) * dual (C.ch j (s n)) = ∑ m ∈ Finset.range (n + 1), ⇑(cycloPow (emb j) (-(m : ℤ))) * C.ch j (s (2 * m)) ∧
  ∀ μ d, HasType E μ d → HasPole (symSys E n) (if d ∣ n then 1 else 0) ∧ (Irreducible (s n) ↔ Simple d n)
variable (ℓ) in
def St_field : Prop := ∀ (r : LAdicRep K ℓ 2) s, Powers E r s → Irreducible r ∨ HasField E
variable (ℓ) in
def St_strong : Prop := ∀ (r : LAdicRep K ℓ 2) s, Powers E r s → HasType E semicircle 0 → ∀ (L : Type) [Field L] [NumberField L] [Algebra K L]
  (ψ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure L) (n : ℕ), ∃ t : LAdicRep L ℓ (n + 1),
    (∀ (σ : GaloisGroup K) (τ : GaloisGroup L), (∀ x, ψ (σ x) = τ (ψ x)) → t τ = s n σ) ∧ Irreducible t
def St_exponents : Prop := E.IsElliptic → ∀ n : ℕ, HasIsobaricInfinitesimalCharacter₂ (symSys E n) fun _ => symExp n
end GeneralLinearForms.Reciprocity.Curve
