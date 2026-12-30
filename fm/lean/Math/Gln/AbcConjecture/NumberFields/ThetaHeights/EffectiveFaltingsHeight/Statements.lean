module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaCone.Statement
public import Gln.AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.BracketIntegral
public import Gln.AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Main
public import Gln.AbcConjecture.NumberFields.ThetaHeights.FaltingsScheme.Main
public import Gln.AbcConjecture.NumberFields.ThetaHeights.Statements.Effective
public import Gln.AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.ThetaFunctionField

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights.FaltingsHeightExplicit

open NumberField IsDedekindDomain Height Module

def ThetaPresentationsWith (L : ℕ → ℕ) (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, ∀ hM : 0 < M, L g ∣ M →
    0 < N g M ∧ ThetaPresentationsAt g M hM (N g M)

def ThetaInputsWith (L : ℕ → ℕ) (N δ : ℕ → ℕ → ℕ) (b : ℕ → ℕ → ℝ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, ∀ hM : 0 < M, L g ∣ M →
    0 < N g M ∧ 0 < b g M ∧ ThetaPresentationsAt g M hM (N g M) ∧
      ThetaConstantLowerBoundAt g M (b g M) ∧ ThetaFieldConstantsAt g M hM ∧
      ThetaProjectionDegreeAt g M hM (δ g M) ∧ ThetaRatiosSeparateAt g M hM

def comparisonConstant (N δ : ℕ → ℕ → ℕ) (b : ℕ → ℕ → ℝ) (g M d : ℕ) : ℝ :=
  d * (Real.log ((N g M * (δ g M).factorial ^ (4 * g) : ℕ) : ℝ) -
    Real.log ((2 * Real.pi) ^ g * Real.sqrt (b g M)))

def FaltingsByThetaWith (L : ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, ∀ hM : 0 < M, L g ∣ M → ∀ d : ℕ,
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (K : Type) [Field K] [NumberField K] (i : K →+* ℂ) (y : Characteristic g M → K),
      finrank ℚ K = d → ProportionalTo i (thetaConstant M τ) y →
      (∃ ζ : K, IsPrimitiveRoot ζ (M ^ 2)) → ThetaRelationsDefinedOver K i τ M →
      ∀ (F : Type) [Field F] [Algebra K F] (ρ : MvPolynomial (Characteristic g M) K →ₐ[K] F),
        IsThetaCone K i τ M F ρ → ∀ m : TopFormModel K (thetaFunctionField hM ρ) g, m.Regular →
          m.relFaltingsHeight ≤ ((2 * logHeight y + C g M d : ℝ) : EReal)

def discriminantConstant (D d : ℕ) : ℝ :=
  D * d * (Real.log D + Real.log D.factorial)

def UnramifiedDiscriminantWith (C : ℕ → ℕ → ℝ) : Prop :=
  ∀ D d : ℕ, ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L], finrank ℚ K = d → finrank K L ≤ D →
    ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ w : HeightOneSpectrum (𝓞 K), w ∉ S → ((D.factorial : ℕ) : 𝓞 K) ∉ w.asIdeal →
        Algebra.IsUnramifiedIn (𝓞 L) w.asIdeal) →
      Real.log |(discr L : ℝ)| ≤
        finrank K L * (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) +
          C D d

def ThetaLevelFieldWith (D : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ M : ℕ, 0 < M → 8 ∣ M → ∀ g d : ℕ, 0 < D M g d ∧
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety K)
      (σ : K →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ) (S : Finset (HeightOneSpectrum (𝓞 K))),
      finrank ℚ K = d → A.dim = g → Siegel Ω → A.IsPrincipalTorusAt σ Ω →
      (∀ w ∉ S, A.HasGoodReductionAt w) →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L)
        (j : L →ₐ[K] AlgebraicClosure ℚ) (i : L →+* ℂ) (y : Characteristic A.dim M → L),
        IsGalois K L ∧ finrank K L ≤ D M g d ∧ i.comp (algebraMap K L) = σ ∧
        ProportionalTo i (thetaConstant M Ω) y ∧ (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) ∧
        A.TorsionRationalOver (4 * M ^ 2) j ∧ ∀ w : HeightOneSpectrum (𝓞 K), w ∉ S →
          (((D M g d).factorial : ℕ) : 𝓞 K) ∉ w.asIdeal → Algebra.IsUnramifiedIn (𝓞 L) w.asIdeal

def thetaLevelDegree (M g d : ℕ) : ℕ :=
  ((4 * M ^ 2) ^ (2 * g)).factorial * (d * (4 * M ^ 2)) + 4 * M ^ 2

def SchemeTopWith (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (g n d : ℕ) (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety K),
    finrank ℚ K = d → A.dim = g → A.IsPrincipallyPolarised →
    ∀ S : Finset (HeightOneSpectrum (𝓞 K)), (∀ w ∉ S, A.HasGoodReductionAt w) →
    ∀ m : TopFormModel K A.functionField g, m.Regular →
      m.relFaltingsHeight ≤ (((g + 1 / (n + 1 : ℝ)) *
        (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) + C g n d : ℝ) :
          EReal)

def schemeConstant (M₀ : ℕ → ℕ → ℕ) (Cθ : ℕ → ℕ → ℕ → ℕ → ℕ) (D : ℕ → ℕ → ℕ → ℕ)
    (Cd : ℕ → ℕ → ℝ) (g n d : ℕ) : ℕ :=
  ⌈(g + 1 / (n + 1 : ℝ)) * |Cd (D (8 * M₀ g n) g d) d| +
    ∑ d' ∈ Finset.range (D (8 * M₀ g n) g d * d + 1), (Cθ g n (8 * M₀ g n) d' : ℝ)⌉₊

def FaltingsByThetaWithOf : Prop :=
  ∀ (L R : ℕ → ℕ) (N δ : ℕ → ℕ → ℕ) (b : ℕ → ℕ → ℝ), ThetaInputsWith L N δ b →
    (∀ g, 0 < R g) → (∀ (g M : ℕ) (hM : 0 < M), R g ∣ M → ThetaFieldAlgebraicInL g M hM) →
      FaltingsByThetaWith (fun g => L g * R g) (comparisonConstant N δ b)

def UnramifiedDiscriminantExplicit : Prop := UnramifiedDiscriminantWith discriminantConstant

def ThetaLevelFieldExplicit : Prop := ThetaLevelFieldWith thetaLevelDegree

def SchemeTopWithOf : Prop :=
  ∀ (M₀ : ℕ → ℕ → ℕ) (Cθ : ℕ → ℕ → ℕ → ℕ → ℕ) (D : ℕ → ℕ → ℕ → ℕ) (Cd : ℕ → ℕ → ℝ),
    TopFaltingsWith M₀ Cθ → ThetaLevelFieldWith D → ThetaFunctionFieldOfTorsion →
      FaltingsHeightBaseChange → UnramifiedDiscriminantWith Cd → FunctionFieldConstants →
        ThetaRelationsDefinedOverOfTorsion → SchemeTopWith (schemeConstant M₀ Cθ D Cd)

end AbcNumberFields.ThetaHeights.FaltingsHeightExplicit
