import Gln.GaussianModel.FiniteCovers.Statement.UnramifiedPrimes

noncomputable section
namespace FiniteCoverTheory.Statement
open NumberField IsDedekindDomain Polynomial Filter CongruenceSubgroup
open UpperHalfPlane hiding I
open RankTwoForms.Statement (Eigenform)
open scoped MatrixGroups Laplacian ContDiff

variable {N : ℕ} (χ : DirichletCharacter ℂ N)

structure IsMaassForm (μ : ℂ) (f : ℍ → ℂ) : Prop where
  smooth : ContDiffOn ℝ ∞ (f ∘ ofComplex) {z : ℂ | 0 < z.im}
  laplace (z : ℍ) : -z.im ^ 2 * Δ (f ∘ ofComplex) z = μ * f z
  modular : ∀ γ ∈ Gamma0 N, ∀ z : ℍ, f (γ • z) = χ (γ 1 1) * f z
  growth (γ : SL(2, ℤ)) : ∃ n : ℕ, (fun z => f (γ • z)) =O[atImInfty] fun z => z.im ^ n
  cuspidal (γ : SL(2, ℤ)) (z : ℍ) : ∫ x in (0 : ℝ)..N, f (γ • (x +ᵥ z)) = 0

structure IsMaassEigenform (μ : ℂ) (f : ℍ → ℂ) (a : ℕ → ℂ) : Prop extends IsMaassForm χ μ f where
  ne_zero : f ≠ 0
  hecke (p : ℕ) : p.Prime → ¬p ∣ N → ∀ z : ℍ,
    (χ p * f (ofComplex (p * z)) + ∑ b ∈ .range p, f (ofComplex ((z + b) / p))) / √p = a p * f z

structure IsHolomorphicEigenform {k : ℤ} (f : CuspForm (Gamma1 N) k) (a : ℕ → ℂ) : Prop where
  modular : ∀ γ ∈ Gamma0 N, ∀ z : ℍ, f (γ • z) = χ (γ 1 1) * (γ 1 0 * z + γ 1 1) ^ k * f z
  ne_zero : f ≠ 0
  hecke (p : ℕ) : p.Prime → ¬p ∣ N → ∀ z : ℍ,
    χ p * p ^ (k - 1) * f (ofComplex (p * z)) + (∑ b ∈ .range p, f (ofComplex ((z + b) / p))) / p = a p * f z

def heckePolynomial (a : ℕ → ℂ) (w : ℤ) (v : HeightOneSpectrum (𝓞 ℚ)) : ℂ[X] :=
  let p : ℕ := v.asIdeal.absNorm
  X ^ 2 - C (a p) * X + C (χ p * (p : ℂ) ^ w)

def HasArtinRepresentation (a : ℕ → ℂ) (ε : ℂ) : Prop := ∃ r : GaloisGroup ℚ →ₜ* GL (Fin 2) ℂ, (Set.range r).Finite ∧ IsIrreducible r ∧
  (∀ v : HeightOneSpectrum (𝓞 ℚ), ¬v.asIdeal.absNorm ∣ N → HasPolynomial r v (heckePolynomial χ a 0 v)) ∧
    ∀ (ι : AlgebraicClosure ℚ →+* ℂ) (c : GaloisGroup ℚ), (∀ x, ι (c x) = star (ι x)) → (r c).1.det = ε

def HasAdicRepresentations (a : ℕ → ℂ) (w : ℤ) : Prop := ∃ (E : Subfield ℂ) (P : HeightOneSpectrum (𝓞 ℚ) → E[X]), NumberField E ∧
  (∀ᶠ v in cofinite, (P v).map E.subtype = heckePolynomial χ a w v) ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime] (μ : E →+* PadicAlgCl ℓ),
    ∃ r : GaloisGroup ℚ →ₜ* GL (Fin 2) (PadicAlgCl ℓ), ∀ᶠ v in cofinite, HasPolynomial r v ((P v).map μ)

def MaassForms : Prop := ∀ N > 0, ∀ (χ : DirichletCharacter ℂ N) f a, IsMaassEigenform χ (1 / 4) f a → HasArtinRepresentation χ a 1

def HolomorphicForms : Prop := ∀ N > 0, ∀ k ≥ 1, ∀ (χ : DirichletCharacter ℂ N) (f : CuspForm (Gamma1 N) k) a,
  IsHolomorphicEigenform χ f a → HasAdicRepresentations χ a (k - 1) ∧ (k = 1 → HasArtinRepresentation χ a (-1))

def HasAdelicForm (a : ℕ → ℂ) (w : ℕ) (s : ℂ) : Prop := ∃ g : Eigenform ℚ, (∀ σ, HasExponents g.φ σ s (-s)) ∧
  ∀ v : HeightOneSpectrum (𝓞 ℚ), (v.asIdeal ∣ g.level ↔ v.asIdeal.absNorm ∣ N) ∧
    (¬v.asIdeal.absNorm ∣ N → polynomial (satake g) w v = heckePolynomial χ a w v)

structure AutomorphicFormDictionary : Prop where
  maass : ∀ N > 0, ∀ (χ : DirichletCharacter ℂ N) (r : ℂ) f a, IsMaassEigenform χ (1 / 4 + r ^ 2) f a → HasAdelicForm χ a 0 (.I * r)
  holomorphic : ∀ N > 0, ∀ (χ : DirichletCharacter ℂ N) (w : ℕ) (f : CuspForm (Gamma1 N) (w + 1)) a,
    IsHolomorphicEigenform χ f a → HasAdelicForm χ a w (w / 2)

structure Examples : Prop where
  maass : ∃ μ f a, IsMaassEigenform (1 : DirichletCharacter ℂ 1) μ f a
  delta : ∃ (f : CuspForm (Gamma1 1) 12) (a : ℕ → ℂ), (∀ z : ℍ, f z = ModularForm.eta z ^ 24) ∧ IsHolomorphicEigenform 1 f a
  eta : ∃ (χ : DirichletCharacter ℂ 144) (f : CuspForm (Gamma1 144) 1) (a : ℕ → ℂ),
    (∀ z : ℍ, f z = ModularForm.eta (12 * z) ^ 2) ∧ IsHolomorphicEigenform χ f a
  no_legs : ∃ f : Eigenform ℚ, IsAlgebraic f 0
  legs : ∃ f : Eigenform ℚ, IsAlgebraic f 11 ∧ ¬IsAlgebraic f 0 ∧ ∀ σ, HasExponents f.φ σ (11 / 2) (-(11 / 2))

end FiniteCoverTheory.Statement
