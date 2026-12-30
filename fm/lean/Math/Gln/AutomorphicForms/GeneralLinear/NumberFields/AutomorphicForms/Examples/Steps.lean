import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.Statement
import Gln.GaussianModel.FiniteCovers.CuspForms.Classical.ClassicalAdelicCorrespondence

open NumberField Filter Complex RamanujanSelberg CongruenceSubgroup
open UpperHalfPlane hiding I
open FiniteCoverTheory.Statement (IsMaassEigenform IsHolomorphicEigenform)
open FiniteCoverTheory.Rational (OnGroup turn der)
open GaussianCohomology.Weil (SmoothEquations)
open GeneralLinearForms.ConverseTheoremPreliminaries (IsSmoothOnRealGroup)
open scoped MatrixGroups Classical ContDiff

noncomputable section
namespace GeneralLinearForms.Examples₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ClassicalForms

def St_two : Prop := ∀ t d : ℂ, (∃ α β, two t d = {α, β}) ∧ ∀ α β, two t d = {α, β} ↔ α + β = t ∧ α * β = d

section
variable {K : Type} [Field K] [NumberField K] (v : Pl K) (ϖ : (v.adicCompletion K)ˣ) (φ : G K 2 → ℂ)
def opU (g : G K 2) : ℂ := ∑ᶠ b : Blk 2 1 → 𝓞 K ⧸ v.asIdeal, φ (g * finitePlaceEmbedding v (uni (fun p => algebraMap (𝓞 K) _ (b p).out) * blockScalarDiagonal 1 ϖ))
def opV (g : G K 2) : ℂ := φ (g * finitePlaceEmbedding v (RankTwoForms.Statement.diagonalGL 1 ϖ))
end
section
variable (K : Type) [Field K] [NumberField K]
def St_cos : Prop := ∀ (v : Pl K) (φ : G K 2 → ℂ) (α β : ℂ), Sat v φ {α, β} ↔ (∀ k ∈ KO v 2, ∀ g, φ (g * finitePlaceEmbedding v k) = φ g) ∧
  ∀ ϖ, Unif v ϖ → ∀ g, opU v ϖ φ g + opV v ϖ φ g = rt (nm v) * (α + β) * φ g ∧ φ (g * finitePlaceEmbedding v (blockScalarDiagonal 2 ϖ)) = α * β * φ g
def St_one : Prop := ∀ E : RankTwoForms.Statement.Eigenform K, RamanujanSelberg.IsCuspForm E.φ ∧ ∀ v : Pl K, ¬v.asIdeal ∣ E.level → Sat v E.φ {E.α v, E.β v}
def St_sharp : Prop := ∀ (v : Pl K) (φ : G K 2 → ℂ) (α β : ℂ), RamanujanSelberg.IsCuspForm φ → Sat v φ {α, β} → ∃ ψ : G K 2 → ℂ, RamanujanSelberg.IsCuspForm ψ ∧ IsUOperatorEigenfunction v 1 ψ (rt (nm v) * α)
def St_const : Prop := (∃ θ : RamanujanSelberg.Form K, θ.n = 1 ∧ (∀ v, Sat v θ.φ {1}) ∧ ∀ τ, RamanujanSelberg.HasInfinitesimalCharacter τ θ.φ {0}) ∧ let φ : G K 2 → ℂ := fun _ => 1
  ¬RamanujanSelberg.IsCuspForm φ ∧ (∀ v, Sat v φ {rt (nm v), (rt (nm v))⁻¹} ∧ ¬HasAlmostSquareIntegrableCoefficient (finitePlaceEmbedding v) φ) ∧ (∀ τ, RamanujanSelberg.HasInfinitesimalCharacter τ φ {1 / 2, -(1 / 2)}) ∧ ∀ j : GL (Fin 2) ℝ →* G K 2, ¬HasAlmostSquareIntegrableCoefficient j φ
def St_exp : Prop := LanglandsGroupStatements.LiftsAtInfinity K → ∀ (Y : RealIsobaricSum K) (t : Pl K → ℂ) τ l, Local.Has Y (fun v => two (t v) 1) → Y.HasIsobaricInfinitesimalCharacter τ l → LanglandsGroupStatements.OfWeight 1 l →
  Y.rank = 2 ∧ l = {1 / 2, -(1 / 2)} ∧ (ComplexEmbedding.IsReal τ → Y.r = 1)
end

def cut (Φ : Matrix (Fin 2) (Fin 2) ℝ → ℂ) (x : GL (Fin 2) ℝ) : ℂ := if 0 < x.val.det then Φ x.val else 0
def St_cap : Prop := ∀ (ψ : GL (Fin 2) ℝ → ℂ) (s : ℂ), IsSmoothOnRealGroup ψ → (∀ x, ∑ a, elementaryLieDerivative (MonoidHom.id _) a a ψ x = 0) →
  (∀ x, LaplaceEigenvalues.om ψ x = (2 * s ^ 2 - 1 / 2) * ψ x) → InfAt (MonoidHom.id _) ψ {s, -s}
section
variable {N : ℕ} (χ : DirichletCharacter ℂ N) (b : ℕ → ℂ) (s : ℂ) (k : ℤ) (f : ℍ → ℂ)
def Good : Prop := 0 < N ∧ ContDiffOn ℝ ∞ (f ∘ ofComplex) {z : ℂ | 0 < z.im} ∧ OnGroup χ (turn k (f ∘ ofComplex) · I) s b
def St_cut : Prop := Good χ b s k f → InfAt (MonoidHom.id _) (cut (turn k (f ∘ ofComplex) · I)) {s, -s}
def St_lift : Prop := Good χ b s k f → ∃ φ, IsAdelisation χ b s k f φ
def St_pow : Prop := ∀ μ (p : ℕ), IsMaassEigenform χ μ f b → p.Prime → ¬p ∣ N →
  ∃ c : ℕ → ℂ, (∀ j, HeckeEigen (n := 1) χ (p ^ j) (fun g : GL (Fin 2) ℝ => f (g • UpperHalfPlane.I)) (c j)) ∧ IsInverseEulerSeries c (two (b p) (χ p))
end
def ClassicalAdelicEigenformStep : Prop := AutomorphicFormDictionary
def St_tau : Prop := (∃ f : CuspForm (Gamma1 1) 12, ⇑f = ModularForm.discriminant ∧ IsHolomorphicEigenform 1 f tau) ∧ tau 2 = -24 ∧
  ∀ p n : ℕ, p.Prime → tau p * tau n = tau (p * n) + if p ∣ n then p ^ 11 * tau (n / p) else 0
def St_forms : Prop := Forms
def St_ends : Prop := RamanujanDeltaProperties

def St_cubic : Prop := ∀ (R F : Type) [CommRing R] [Field F] (W : WeierstrassCurve R) (φ : R →+* F), (φ W.Δ ≠ 0 → SmoothEquations (MvPolynomial.map φ '' cubic W) 1) ∧
  (Finite F → ((Link.solutions (cubic W) φ).ncard : ℤ) = Nat.card F + 1 - weierstrassFrobeniusTrace (W.map φ))
def St_zeta : Prop := ∀ (F E : Type) [Field F] [Finite F] [Field E] [Finite E] (W : WeierstrassCurve F) [W.IsElliptic] (φ : F →+* E) (m : ℕ), Nat.card E = Nat.card F ^ m →
  (∀ z ∈ two (weierstrassFrobeniusTrace W) (Nat.card F), ‖z‖ ^ 2 = Nat.card F) ∧ (weierstrassFrobeniusTrace (W.map φ) : ℂ) = ((two (weierstrassFrobeniusTrace W) (Nat.card F)).map (· ^ m)).sum
def St_curves : Prop := Curves
def St_ell : Prop := MainTheorems₃.Result → MainTheorems₃.Varieties → Elliptic

end GeneralLinearForms.Examples₂
