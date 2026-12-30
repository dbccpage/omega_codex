import Mathlib
import Gln.Functoriality.SmallRank.Statements.SerreFontaineMazur.OrdinaryWeightTwo
open NumberField IsDedekindDomain Complex
open scoped Classical
noncomputable section
namespace TotallyRealModularity
variable {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F)
section swan
variable (L : Type) [Field L] [NumberField L] [Algebra F L] (P : Ideal (𝓞 L))
variable (F) in
def ramGrp (i : ℕ) : Set Gal(L/F) := {σ | ∀ x : 𝓞 L, σ • x - x ∈ P ^ (i + 1)}
def torFix (l : ℕ) (S : Set Gal(L/F)) : Set (W.baseChange L).toAffine.Point :=
  {Q | l • Q = 0 ∧ ∀ σ ∈ S, WeierstrassCurve.Affine.Point.map (W' := W.toAffine) (σ : L →ₐ[F] L) Q = Q}
def swanConductorOfTorsionPoints (l : ℕ) : ℚ := ∑ᶠ i : ℕ, (Nat.card (ramGrp F L P (i + 1)) : ℚ) / Nat.card (ramGrp F L P 0) *
  (2 - Nat.log l (Nat.card (torFix W L l (ramGrp F L P (i + 1)))))
end swan
def IsCond (f : HeightOneSpectrum (𝓞 F) → ℕ) : Prop := ∀ v, (Good W v → f v = 0) ∧
  ((minEq W v).HasMultiplicativeReduction (v.adicCompletionIntegers F) → f v = 1) ∧
  ((minEq W v).HasAdditiveReduction (v.adicCompletionIntegers F) → ∀ l : ℕ, l.Prime → l ≠ 2 → (l : 𝓞 F) ∉ v.asIdeal →
    ∀ (L : Type) [Field L] [NumberField L] [Algebra F L] [IsGalois F L] (P : Ideal (𝓞 L)), P.IsPrime →
      P.LiesOver v.asIdeal → Nat.card (torFix W L l ∅) = l ^ 2 → (f v : ℚ) = 2 + swanConductorOfTorsionPoints W L P l)
def FunEq (f : HeightOneSpectrum (𝓞 F) → ℕ) : Prop := ∃ (L Λ : ℂ → ℂ) (w : ℂ), Differentiable ℂ L ∧ Differentiable ℂ Λ ∧
  (w = 1 ∨ w = -1) ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = W.LSeries s) ∧
  (∀ s : ℂ, 0 < s.re → Λ s = (((discr F).natAbs ^ 2 * ∏ᶠ v, q v ^ f v : ℕ) : ℂ) ^ (s / 2) *
    Gammaℂ s ^ Module.finrank ℚ F * L s) ∧ ∀ s, Λ (2 - s) = w * Λ s
def IsFixedByK0 (φ : GT.G F → ℂ) (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) : Prop :=
  ∀ k : GL (Fin 2) (v.adicCompletionIntegers F), k.val 1 0 ∈ IsLocalRing.maximalIdeal _ ^ n → ∀ g,
    φ (g * GT.jFin v (Matrix.GeneralLinearGroup.map (v.adicCompletionIntegers F).subtype k)) = φ g
def EigU (φ : GT.G F → ℂ) (v : HeightOneSpectrum (𝓞 F)) (c : ℂ) : Prop :=
  ∀ ϖ : (v.adicCompletion F)ˣ, Valued.v ϖ.val = WithZero.exp (-1 : ℤ) → ∀ g, GT.heckeU v ϖ φ g = c * φ g
def badReductionCoefficient (v : HeightOneSpectrum (𝓞 F)) : ℤ :=
  if (minEq W v).HasSplitMultiplicativeReduction (v.adicCompletionIntegers F) then 1
  else if (minEq W v).HasMultiplicativeReduction (v.adicCompletionIntegers F) then -1 else 0
def ModularLevel (f : HeightOneSpectrum (𝓞 F) → ℕ) : Prop := ∃ φ : GT.G F → ℂ, IsForm φ ∧ ∀ v, IsFixedByK0 φ v (f v) ∧
  (Good W v → IsSphericalHeckeEigenvector φ v (a W v)) ∧ (¬ Good W v → EigU φ v (badReductionCoefficient W v))
def FunctionalEquationWithConductor : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (W : WeierstrassCurve F) [W.IsElliptic],
  ∃ f, IsCond W f ∧ (Function.support f).Finite ∧ FunEq W f
def ModularityLevelEqConductor : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (W : WeierstrassCurve F) [W.IsElliptic],
  ∃ f, IsCond W f ∧ (Function.support f).Finite ∧ FunEq W f ∧ ModularLevel W f
def ConductorUnique : Prop := ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic] f f',
  IsCond W f → IsCond W f' → f = f'
end TotallyRealModularity
