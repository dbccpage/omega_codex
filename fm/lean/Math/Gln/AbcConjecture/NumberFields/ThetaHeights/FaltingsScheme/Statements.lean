module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.FaltingsScheme.Defs
public import Gln.AbcConjecture.NumberFields.ThetaHeights.TameDiscriminant.Statement

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open NumberField IsDedekindDomain Module MvPolynomial

def FaltingsSchemeTop : Prop :=
  ∀ (g : ℕ) (ε : ℝ), 0 < ε → ∀ d : ℕ, ∃ C : ℝ,
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety K),
      finrank ℚ K = d → A.dim = g → A.IsPrincipallyPolarised →
      ∀ S : Finset (HeightOneSpectrum (𝓞 K)), (∀ w ∉ S, A.HasGoodReductionAt w) →
      ∀ m : TopFormModel K A.functionField g, m.Regular →
        m.relFaltingsHeight ≤ (((g + ε) *
          (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) + C : ℝ) : EReal)

def ThetaLevelField : Prop :=
  ∀ M : ℕ, 0 < M → 8 ∣ M → ∀ g d : ℕ, ∃ D : ℕ, 0 < D ∧
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety K)
      (σ : K →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ) (S : Finset (HeightOneSpectrum (𝓞 K))),
      finrank ℚ K = d → A.dim = g → Siegel Ω → A.IsPrincipalTorusAt σ Ω →
      (∀ w ∉ S, A.HasGoodReductionAt w) →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L)
        (j : L →ₐ[K] AlgebraicClosure ℚ) (i : L →+* ℂ) (y : Characteristic A.dim M → L),
        IsGalois K L ∧ finrank K L ≤ D ∧ i.comp (algebraMap K L) = σ ∧
        ProportionalTo i (thetaConstant M Ω) y ∧ (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) ∧
        A.TorsionRationalOver (4 * M ^ 2) j ∧ ∀ w : HeightOneSpectrum (𝓞 K), w ∉ S → ((D.factorial : ℕ) : 𝓞 K) ∉ w.asIdeal →
          Algebra.IsUnramifiedIn (𝓞 L) w.asIdeal

def ThetaFunctionFieldOfTorsion : Prop :=
  ∀ (M : ℕ) (hM : 0 < M), 8 ∣ M →
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety K)
      (σ : K →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ), Siegel Ω → A.IsPrincipalTorusAt σ Ω →
    ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] (j : L →ₐ[K] AlgebraicClosure ℚ)
      (i : L →+* ℂ) (y : Characteristic A.dim M → L), i.comp (algebraMap K L) = σ →
      ProportionalTo i (thetaConstant M Ω) y → A.TorsionRationalOver (4 * M ^ 2) j →
    ∃ (F : Type) (_ : Field F) (_ : Algebra L F) (ρ : MvPolynomial (Characteristic A.dim M) L →ₐ[L] F)
      (φ : A.functionField →+* thetaFunctionField hM ρ), IsThetaCone L i Ω M F ρ ∧
      IsCompositum (algebraMap K L) (algebraMap K A.functionField)
        (algebraMap L (thetaFunctionField hM ρ)) φ

def BaseChangeModel : Prop :=
  ∀ (g : ℕ) (K L E E' : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    IsCompositum (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    ∀ m : TopFormModel K E g, ∃ m' : TopFormModel L E' g,
      (∀ j, (m'.coord j : E') = φ (m.coord j)) ∧ (m'.coeff : E') = φ m.coeff ∧
      ∀ s : L →+* ℂ, m'.archSqNorm s = m.archSqNorm (s.comp (algebraMap K L))

def EmbeddingSumBaseChange : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (f : (K →+* ℂ) → ℝ),
    ∑ s : L →+* ℂ, f (s.comp (algebraMap K L)) = (finrank K L : ℝ) * ∑ s : K →+* ℂ, f s

def FinLogNormSumBaseChange : Prop :=
  ∀ (g : ℕ) (K L E E' : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    IsCompositum (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    (∀ x : E, IsIntegral K x → x ∈ Set.range (algebraMap K E)) →
    ∀ (m : TopFormModel K E g) (m' : TopFormModel L E' g), m.Regular → m'.Regular →
      (∀ j, (m'.coord j : E') = φ (m.coord j)) → (m'.coeff : E') = φ m.coeff →
      m'.finLogNormSum ≤ ((finrank K L : ℝ) : EReal) * m.finLogNormSum

def FinLogNormBaseChangeAt : Prop :=
  ∀ (g : ℕ) (K L E E' : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    IsCompositum (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    (∀ x : E, IsIntegral K x → x ∈ Set.range (algebraMap K E)) →
    ∀ (m : TopFormModel K E g) (m' : TopFormModel L E' g), m.Regular → m'.Regular →
      (∀ j, (m'.coord j : E') = φ (m.coord j)) → (m'.coeff : E') = φ m.coeff →
      ∀ (w : HeightOneSpectrum (𝓞 K)) (w' : HeightOneSpectrum (𝓞 L)),
        w'.asIdeal.under (𝓞 K) = w.asIdeal →
        m'.finLogNorm w' = (((w'.asIdeal.ramificationIdx (𝓞 K) * w'.asIdeal.inertiaDeg (𝓞 K) : ℕ) : ℝ) :
          EReal) * m.finLogNorm w

def FinsumPlacesBaseChange : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (f : HeightOneSpectrum (𝓞 K) → EReal) (f' : HeightOneSpectrum (𝓞 L) → EReal),
    (∀ (w : HeightOneSpectrum (𝓞 K)) (w' : HeightOneSpectrum (𝓞 L)), w'.asIdeal.under (𝓞 K) = w.asIdeal →
      f' w' = (((w'.asIdeal.ramificationIdx (𝓞 K) * w'.asIdeal.inertiaDeg (𝓞 K) : ℕ) : ℝ) : EReal) * f w) →
    ((∑' w', (f' w').toENNReal : ENNReal) : EReal) - ((∑' w', (-f' w').toENNReal : ENNReal) : EReal) =
      ((finrank K L : ℝ) : EReal) *
        (((∑' w, (f w).toENNReal : ENNReal) : EReal) - ((∑' w, (-f w).toENNReal : ENNReal) : EReal))

def FinLogNormSumBaseChangeOf : Prop :=
  FinLogNormBaseChangeAt → FinsumPlacesBaseChange → FinLogNormSumBaseChange

def FunctionFieldConstants : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety F) (x : A.functionField), IsIntegral F x →
    x ∈ Set.range (algebraMap F A.functionField)

def FaltingsHeightBaseChange : Prop :=
  ∀ (g : ℕ) (K L E E' : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    IsCompositum (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    (∀ x : E, IsIntegral K x → x ∈ Set.range (algebraMap K E)) →
    ∀ m : TopFormModel K E g, m.Regular → ∃ m' : TopFormModel L E' g, m'.Regular ∧
      ((finrank K L : ℝ) : EReal) * m.relFaltingsHeight ≤ m'.relFaltingsHeight

def FaltingsHeightBaseChangeOf : Prop :=
  BaseChangeModel → EmbeddingSumBaseChange → FinLogNormSumBaseChange → FaltingsHeightBaseChange

def UnramifiedDiscriminantBound : Prop :=
  ∀ D d : ℕ, ∃ C : ℝ, ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L], finrank ℚ K = d → finrank K L ≤ D →
    ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ w : HeightOneSpectrum (𝓞 K), w ∉ S → ((D.factorial : ℕ) : 𝓞 K) ∉ w.asIdeal →
        Algebra.IsUnramifiedIn (𝓞 L) w.asIdeal) →
      Real.log |(discr L : ℝ)| ≤
        finrank K L * (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) + C

def UnramifiedDiscriminantBoundOf : Prop := TameDiscriminantBound → UnramifiedDiscriminantBound

end AbcNumberFields.ThetaHeights
