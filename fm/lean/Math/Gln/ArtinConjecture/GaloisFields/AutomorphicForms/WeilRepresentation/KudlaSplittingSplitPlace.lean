import Gln.ArtinConjecture.GaloisFields.Statements.WeilRepresentation.KudlaSplitting
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.KudlaSplitting
open Matrix MeasureTheory ArtinGalois.UnitaryWeilRepresentation
open scoped Classical

def pp {m n : Type} [Fintype m] [Fintype n] {R : Type} [MeasurableSpace R] (μ : Measure R) : Measure (m → n → R) :=
  Measure.pi fun _ => Measure.pi fun _ => μ

def IsSchwartzBruhat {X : Type} [TopologicalSpace X] (φ : X → ℂ) : Prop := IsLocallyConstant φ ∧ HasCompactSupport φ

section Defs
variable {F : Type} [Field F] {N : ℕ}

def firstFactorAddChar (ψ : Psi (F × F) RingEquiv.prodComm) : AddChar F ℂ := ψ.ψ.compAddMonoidHom (AddMonoidHom.inl F F)

def firstFactorChar (χ : (F × F)ˣ →* ℂˣ) : Fˣ →* ℂˣ := χ.comp (Units.map (MonoidHom.prod (MonoidHom.id F) 1))

def Q1 (Q : Matrix (Fin N) (Fin N) (F × F)) : Matrix (Fin N) (Fin N) F := Q.map Prod.fst

def firstFactorGL (g : GL (Fin N ⊕ Fin N) (F × F)) : GL (Fin N ⊕ Fin N) F :=
  Units.map (RingHom.fst F F).mapMatrix.toMonoidHom g

def pair (x₁ x₂ : Matrix (Fin N) (Fin N) F) : Matrix (Fin N) (Fin N) (F × F) := fun i j => (x₁ i j, x₂ i j)

def abA (ab : F → ℝ) (a : F × F) : ℝ := ab a.1 * ab a.2

def Lin (χ₁ : Fˣ →* ℂˣ) (ab : F → ℝ) (g : GL (Fin N ⊕ Fin N) F) (Φ : Matrix (Fin N) (Fin N ⊕ Fin N) F → ℂ) :
    Matrix (Fin N) (Fin N ⊕ Fin N) F → ℂ :=
  fun X => (χ₁ (GeneralLinearGroup.det g) : ℂ) * (ab g.1.det : ℂ) ^ ((N : ℂ) / 2) * Φ (X * g.1)

def mOp (χ : (F × F)ˣ →* ℂˣ) (ab : F × F → ℝ) (a : GL (Fin N) (F × F)) (φ : Matrix (Fin N) (Fin N) (F × F) → ℂ) :
    Matrix (Fin N) (Fin N) (F × F) → ℂ :=
  fun x => (χ (GeneralLinearGroup.det a) : ℂ) * (ab a.1.det : ℂ) ^ ((N : ℂ) / 2) * φ (x * a.1)

def nOp (ψ : Psi (F × F) RingEquiv.prodComm) (Q : Matrix (Fin N) (Fin N) (F × F)) (half : F × F)
    (b : Matrix (Fin N) (Fin N) (F × F)) (φ : Matrix (Fin N) (Fin N) (F × F) → ℂ) : Matrix (Fin N) (Fin N) (F × F) → ℂ :=
  fun x => ψ.ψ (half * trace (b * dag RingEquiv.prodComm x * Q * x)) * φ x

def wOp [MeasurableSpace F] (ψ : Psi (F × F) RingEquiv.prodComm) (Q : Matrix (Fin N) (Fin N) (F × F)) (μ : Measure (F × F))
    (γ : ℂ) (t : F × F) (φ : Matrix (Fin N) (Fin N) (F × F) → ℂ) : Matrix (Fin N) (Fin N) (F × F) → ℂ :=
  fun x => γ * ∫ y, φ y * ψ.ψ (t * trace (dag RingEquiv.prodComm y * Q * x)) ∂(Measure.pi fun _ => Measure.pi fun _ => μ)

def PartialFourierTransform₅ [MeasurableSpace F] (ψ₀ : AddChar F ℂ) (μF : Measure F) (Q₁ : Matrix (Fin N) (Fin N) F)
    (φ : Matrix (Fin N) (Fin N) (F × F) → ℂ) (X : Matrix (Fin N) (Fin N ⊕ Fin N) F) : ℂ :=
  ∫ x₂, φ (pair (Q₁⁻¹ * X.toCols₁) (Matrix.of x₂)) * ψ₀ (trace ((Matrix.of x₂)ᵀ * X.toCols₂)) ∂(pp μF)

def InversePartialFourier [MeasurableSpace F] (ψ₀ : AddChar F ℂ) (μF : Measure F) (Q₁ : Matrix (Fin N) (Fin N) F)
    (Φ : Matrix (Fin N) (Fin N ⊕ Fin N) F → ℂ) (x : Matrix (Fin N) (Fin N) (F × F)) : ℂ :=
  ∫ z, Φ (fromCols (Q₁ * x.map Prod.fst) (Matrix.of z)) * ψ₀ (-trace ((x.map Prod.snd)ᵀ * Matrix.of z)) ∂(pp μF)

def FTm [MeasurableSpace F] {m n : ℕ} (ψ₀ : AddChar F ℂ) (μF : Measure F) (φ : Matrix (Fin m) (Fin n) F → ℂ)
    (y : Matrix (Fin m) (Fin n) F) : ℂ :=
  ∫ x, φ x * ψ₀ (∑ i, ∑ j, x i j * y i j) ∂(pp μF)
end Defs

def LinMul : Prop := ∀ (F : Type) [Field F] (N : ℕ) (χ₁ : Fˣ →* ℂˣ) (ab : F → ℝ), (∀ x y, ab (x * y) = ab x * ab y) →
  (∀ x, x ≠ 0 → 0 < ab x) → ∀ (g h : GL (Fin N ⊕ Fin N) F) (Φ : Matrix (Fin N) (Fin N ⊕ Fin N) F → ℂ),
    Lin χ₁ ab (g * h) Φ = Lin χ₁ ab g (Lin χ₁ ab h Φ)

def LinearActionPreservesSchwartzBruhat : Prop := ∀ (F : Type) [NontriviallyNormedField F] (N : ℕ) (χ₁ : Fˣ →* ℂˣ) (ab : F → ℝ)
  (g : GL (Fin N ⊕ Fin N) F) (Φ : Matrix (Fin N) (Fin N ⊕ Fin N) F → ℂ), IsSchwartzBruhat Φ → IsSchwartzBruhat (Lin χ₁ ab g Φ)

def ModDet : Prop := ∀ (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [LocallyCompactSpace F] [CharZero F]
  [MeasurableSpace F] [BorelSpace F] (μF : Measure F) (ab : F → ℝ), μF.IsAddHaarMeasure → IsModulus μF ab →
  ∀ (m n : Type) [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n],
    (∀ a : GL n F, (pp μF : Measure (m → n → F)).map (fun x i j => (Matrix.of x * a.1) i j) =
      ENNReal.ofReal (ab a.1.det ^ Fintype.card m)⁻¹ • pp μF) ∧
    ∀ b : GL m F, (pp μF : Measure (m → n → F)).map (fun x i j => (b.1 * Matrix.of x) i j) =
      ENNReal.ofReal (ab b.1.det ^ Fintype.card n)⁻¹ • pp μF

def ModEx : Prop := ∀ (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [LocallyCompactSpace F] [CharZero F]
  [MeasurableSpace F] [BorelSpace F] (μF : Measure F), μF.IsAddHaarMeasure → ∃ ab : F → ℝ, IsModulus μF ab

def HaarProd : Prop := ∀ (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [LocallyCompactSpace F] [CharZero F]
  [MeasurableSpace F] [BorelSpace F] (μF : Measure F) (μ : Measure (F × F)) (ab : F → ℝ), μF.IsAddHaarMeasure →
  μ.IsAddHaarMeasure → IsModulus μF ab → (∃ k : ℝ, 0 < k ∧ μ = ENNReal.ofReal k • μF.prod μF) ∧ IsModulus μ (abA ab)

def PairMeas : Prop := ∀ (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [LocallyCompactSpace F] [CharZero F]
  [MeasurableSpace F] [BorelSpace F] (μF : Measure F) (N : ℕ), μF.IsAddHaarMeasure →
    (pp (μF.prod μF) : Measure (Fin N → Fin N → F × F)) =
      ((pp μF : Measure (Fin N → Fin N → F)).prod (pp μF)).map (fun p i j => pair (N := N) (Matrix.of p.1) (Matrix.of p.2) i j)

def PadicFourierSchwartzBruhat : Prop := ∀ (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [LocallyCompactSpace F] [CharZero F]
  [MeasurableSpace F] [BorelSpace F] (ψ₀ : AddChar F ℂ) (μF : Measure F), Continuous ψ₀ → ψ₀ ≠ 1 → μF.IsAddHaarMeasure →
  ∀ (m n : ℕ) (φ : Matrix (Fin m) (Fin n) F → ℂ), IsSchwartzBruhat φ → IsSchwartzBruhat (FTm ψ₀ μF φ)

def PadicFourierInversion : Prop := ∀ (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [LocallyCompactSpace F] [CharZero F]
  [MeasurableSpace F] [BorelSpace F] (ψ₀ : AddChar F ℂ) (μF : Measure F), Continuous ψ₀ → ψ₀ ≠ 1 → μF.IsAddHaarMeasure →
  ∀ (m n : ℕ), ∃ c : ℝ, 0 < c ∧ ∀ φ : Matrix (Fin m) (Fin n) F → ℂ, IsSchwartzBruhat φ →
    (∀ x, FTm ψ₀ μF (FTm ψ₀ μF φ) x = c * φ (-x)) ∧
    ∫⁻ y, ‖FTm ψ₀ μF φ y‖ₑ ^ 2 ∂(pp μF) = ENNReal.ofReal c * ∫⁻ x, ‖φ x‖ₑ ^ 2 ∂(pp μF)

section At
variable (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [LocallyCompactSpace F] [CharZero F]
  [MeasurableSpace F] [BorelSpace F] (N : ℕ) (ψ : Psi (F × F) RingEquiv.prodComm) (χ : (F × F)ˣ →* ℂˣ)
  (Q : Matrix (Fin N) (Fin N) (F × F)) (μF : Measure F) (μ : Measure (F × F)) (ab : F → ℝ)

def Hyp : Prop := PsiCont ψ ∧ IsSplitU RingEquiv.prodComm N χ ∧ Continuous (fun a : (F × F)ˣ => (χ a : ℂ)) ∧
  IsHermForm RingEquiv.prodComm Q ∧ μF.IsAddHaarMeasure ∧ μ.IsAddHaarMeasure ∧ IsModulus μF ab

def IntertwinerInverseAt : Prop := ∃ c : ℝ, 0 < c ∧
  (∀ φ : Matrix (Fin N) (Fin N) (F × F) → ℂ, IsSchwartzBruhat φ → IsSchwartzBruhat (PartialFourierTransform₅ (firstFactorAddChar ψ) μF (Q1 Q) φ) ∧
    InversePartialFourier (firstFactorAddChar ψ) μF (Q1 Q) (PartialFourierTransform₅ (firstFactorAddChar ψ) μF (Q1 Q) φ) = fun x => (c : ℂ) * φ x) ∧
  ∀ Φ : Matrix (Fin N) (Fin N ⊕ Fin N) F → ℂ, IsSchwartzBruhat Φ → IsSchwartzBruhat (InversePartialFourier (firstFactorAddChar ψ) μF (Q1 Q) Φ) ∧
    PartialFourierTransform₅ (firstFactorAddChar ψ) μF (Q1 Q) (InversePartialFourier (firstFactorAddChar ψ) μF (Q1 Q) Φ) = fun X => (c : ℂ) * Φ X

def IntertwinerPlancherelAt : Prop := ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
  (∀ φ : Matrix (Fin N) (Fin N) (F × F) → ℂ, IsSchwartzBruhat φ →
    ∫⁻ X, ‖PartialFourierTransform₅ (firstFactorAddChar ψ) μF (Q1 Q) φ X‖ₑ ^ 2 ∂(pp μF) = ENNReal.ofReal c₁ * ∫⁻ x, ‖φ x‖ₑ ^ 2 ∂(pp μ)) ∧
  ∀ Φ : Matrix (Fin N) (Fin N ⊕ Fin N) F → ℂ, IsSchwartzBruhat Φ →
    ∫⁻ x, ‖InversePartialFourier (firstFactorAddChar ψ) μF (Q1 Q) Φ x‖ₑ ^ 2 ∂(pp μ) = ENNReal.ofReal c₂ * ∫⁻ X, ‖Φ X‖ₑ ^ 2 ∂(pp μF)

def LinUniAt : Prop := ∀ (g : GL (Fin N ⊕ Fin N) F) (Φ : Matrix (Fin N) (Fin N ⊕ Fin N) F → ℂ), IsSchwartzBruhat Φ →
  ∫⁻ X, ‖Lin (firstFactorChar χ) ab g Φ X‖ₑ ^ 2 ∂(pp μF) = ∫⁻ X, ‖Φ X‖ₑ ^ 2 ∂(pp μF)

def IntertwinerLeviAt : Prop := ∀ (g : GL (Fin N ⊕ Fin N) (F × F)) (a : GL (Fin N) (F × F)),
  g.1 = fromBlocks a.1 0 0 (dag RingEquiv.prodComm (a⁻¹).1) → ∀ φ : Matrix (Fin N) (Fin N) (F × F) → ℂ, IsSchwartzBruhat φ →
    PartialFourierTransform₅ (firstFactorAddChar ψ) μF (Q1 Q) (mOp χ (abA ab) a φ) = Lin (firstFactorChar χ) ab (firstFactorGL g) (PartialFourierTransform₅ (firstFactorAddChar ψ) μF (Q1 Q) φ)

def IntertwinerUnipotentAt : Prop := ∀ (half : F × F), half * 2 = 1 → ∀ (g : GL (Fin N ⊕ Fin N) (F × F)) (b : Matrix (Fin N) (Fin N) (F × F)),
  dag RingEquiv.prodComm b = b → g.1 = fromBlocks 1 b 0 1 → ∀ φ : Matrix (Fin N) (Fin N) (F × F) → ℂ, IsSchwartzBruhat φ →
    PartialFourierTransform₅ (firstFactorAddChar ψ) μF (Q1 Q) (nOp ψ Q half b φ) = Lin (firstFactorChar χ) ab (firstFactorGL g) (PartialFourierTransform₅ (firstFactorAddChar ψ) μF (Q1 Q) φ)

def IntertwinerWeylAt : Prop := ∃ γ : ℂ, γ ≠ 0 ∧ ∀ g : GL (Fin N ⊕ Fin N) (F × F), g.1 = J N →
  ∀ φ : Matrix (Fin N) (Fin N) (F × F) → ℂ, IsSchwartzBruhat φ →
    PartialFourierTransform₅ (firstFactorAddChar ψ) μF (Q1 Q) (wOp ψ Q μ γ 1 φ) = Lin (firstFactorChar χ) ab (firstFactorGL g) (PartialFourierTransform₅ (firstFactorAddChar ψ) μF (Q1 Q) φ)
end At

def IntertwinerInverse : Prop := PadicFourierSchwartzBruhat → PadicFourierInversion → ∀ (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [LocallyCompactSpace F]
  [CharZero F] [MeasurableSpace F] [BorelSpace F] (N : ℕ) ψ χ Q (μF : Measure F) (μ : Measure (F × F)) ab,
  Hyp F N ψ χ Q μF μ ab → IntertwinerInverseAt F N ψ Q μF
def IntertwinerPlancherel : Prop := PadicFourierSchwartzBruhat → PadicFourierInversion → ModDet → HaarProd → PairMeas → ∀ (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
  [LocallyCompactSpace F] [CharZero F] [MeasurableSpace F] [BorelSpace F] (N : ℕ) ψ χ Q (μF : Measure F) (μ : Measure (F × F)) ab,
  Hyp F N ψ χ Q μF μ ab → IntertwinerPlancherelAt F N ψ Q μF μ
def LinUni : Prop := ModDet → ∀ (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [LocallyCompactSpace F]
  [CharZero F] [MeasurableSpace F] [BorelSpace F] (N : ℕ) ψ χ Q (μF : Measure F) (μ : Measure (F × F)) ab,
  Hyp F N ψ χ Q μF μ ab → LinUniAt F N χ μF ab
def TpM : Prop := ModDet → ∀ (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [LocallyCompactSpace F]
  [CharZero F] [MeasurableSpace F] [BorelSpace F] (N : ℕ) ψ χ Q (μF : Measure F) (μ : Measure (F × F)) ab,
  Hyp F N ψ χ Q μF μ ab → IntertwinerLeviAt F N ψ χ Q μF ab
def TpN : Prop := ∀ (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [LocallyCompactSpace F]
  [CharZero F] [MeasurableSpace F] [BorelSpace F] (N : ℕ) ψ χ Q (μF : Measure F) (μ : Measure (F × F)) ab,
  Hyp F N ψ χ Q μF μ ab → IntertwinerUnipotentAt F N ψ χ Q μF ab
def TpW : Prop := PadicFourierSchwartzBruhat → PadicFourierInversion → ModDet → HaarProd → PairMeas → ∀ (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
  [LocallyCompactSpace F] [CharZero F] [MeasurableSpace F] [BorelSpace F] (N : ℕ) ψ χ Q (μF : Measure F) (μ : Measure (F × F)) ab,
  Hyp F N ψ χ Q μF μ ab → IntertwinerWeylAt F N ψ χ Q μF μ ab

def SplitJ : Prop := ModEx → LinMul → LinearActionPreservesSchwartzBruhat → HaarProd → IntertwinerInverse → IntertwinerPlancherel → LinUni → TpM → TpN → TpW → PadicFourierSchwartzBruhat → PadicFourierInversion → ModDet →
  PairMeas → KudlaSplittingSplitUnitary
end ArtinGalois.KudlaSplitting
