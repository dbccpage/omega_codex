import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArithmeticRepresentations.Statement
import Gln.GaussianModel.Foundations.Statement.TateModules
import Gln.GaussianModel.Foundations.SlidingFunctions.EllipticCurves.MatrixSymmetricPowers
open NumberField Filter RamanujanSelberg Matrix WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section
namespace GeneralLinearForms.Reciprocity.Curve
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Link GeneralLinearForms.Local
open FiniteCoverTheory.Statement (GaloisGroup HasPolynomial)
open GaussianFoundations.EllipticCurves (IsGood angle HasTwoFields HasType uniform semicircle)
open GaussianFoundations.SlidingFunctions.Elliptic (sym)
variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime] (E : WeierstrassCurve K)

abbrev av (v : Pl K) : ℤ := GaussianFoundations.EllipticCurves.trace E v
def symSys (n : ℕ) : Sys K := fun v => (Multiset.range (n + 1)).map fun i : ℕ => Complex.exp ((n - 2 * i) * angle E v * Complex.I)
def symExp (n : ℕ) : Multiset ℂ := (Multiset.range (n + 1)).map fun i : ℕ => (n : ℂ) / 2 - i
def Simple (d n : ℕ) : Prop := ∀ m : ℕ, 0 < m → m ≤ n → ¬ d ∣ 2 * m
def IsTateModule (r : LAdicRep K ℓ 2) : Prop := ∃ (e : (Fin 2 → ℤ_[ℓ]) ≃+ GaussianFoundations.Motives.tateModule ℓ (E.toAffine⁄(AlgebraicClosure K)).Point)
  (ρ : GaloisGroup K → Matrix (Fin 2) (Fin 2) ℤ_[ℓ]), ∀ σ, (r σ).val = (ρ σ).map (fun x : ℤ_[ℓ] => algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) x) ∧
    ∀ x n, Affine.Point.map σ.toAlgHom ((e x).1 n) = (e (ρ σ *ᵥ x)).1 n
open Polynomial in
def HasTraces (r : LAdicRep K ℓ 2) : Prop := ∀ v : Pl K, IsGood E v → (ℓ : 𝓞 K) ∉ v.asIdeal →
  HasPolynomial r v (X ^ 2 - C (av E v : PadicAlgCl ℓ) * X + C (v.asIdeal.absNorm : PadicAlgCl ℓ))
def IsSym {n : ℕ} (r : LAdicRep K ℓ 2) (s : LAdicRep K ℓ (n + 1)) : Prop := ∀ σ, (s σ).val = sym n (r σ).val
def HasField : Prop := ∃ D : ℤ, D < 0 ∧ IsSquare (D : K) ∧ ∀ v : Pl K, IsGood E v → av E v ≠ 0 → IsSquare (D * (av E v ^ 2 - 4 * v.asIdeal.absNorm))

def Galois : Prop := ∀ (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime], (∀ n : ℕ, ∃ s : LAdicRep K ℓ (n + 1), Irreducible s ∧ Arithmetic s) ∧
  ∀ (E : WeierstrassCurve K) [E.IsElliptic], ∃ r : LAdicRep K ℓ 2, IsTateModule E r ∧ HasTraces E r ∧ Arithmetic r ∧ (Irreducible r ∨ HasField E) ∧
    ∀ n : ℕ, ∃ s : LAdicRep K ℓ (n + 1), IsSym r s ∧ Arithmetic s ∧ (∀ j, PureOf j s n (symSys E n)) ∧ ∀ μ d, HasType E μ d → (Irreducible s ↔ Simple d n)
structure Modular (K : Type) [Field K] [NumberField K] : Prop where
  powers (E : WeierstrassCurve K) [E.IsElliptic] (n : ℕ) : ∃ Y : RealIsobaricSum K, Has Y (symSys E n) ∧ Y.rank = n + 1 ∧ (∀ τ, Y.HasIsobaricInfinitesimalCharacter τ (symExp n)) ∧ ∀ μ d, HasType E μ d →
    (Y.r = 1 ↔ Simple d n) ∧ Whole (symSys E n) (∑ _τ : K →+* ℂ, symExp n) (if d ∣ n then {0} else 0)
  cuspidal (E : WeierstrassCurve K) [E.IsElliptic] : HasTwoFields E ∨ ¬ HasField E → ∃ f : Form K, f.n = 2 ∧ (∀ τ, HasInfinitesimalCharacter τ f.φ {1 / 2, -(1 / 2)}) ∧
    ∀ᶠ v in cofinite, ∃ a, Sat v f.φ a ∧ a.prod = 1 ∧ (√(q v) : ℂ) * a.sum = av E v
  ranks (n : ℕ) : Nonempty (Sums K (n + 1) fun Y => Y.r = 1)
end GeneralLinearForms.Reciprocity.Curve
