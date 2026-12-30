import Gln.AnabelianGeometry.Foundations.Statements.PurityGLn.CuspidalEigensystems
noncomputable section
open Classical Polynomial
namespace PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {l : ℕ} [Fact l.Prime] {r : ℕ}
def GaussCosetSum (x : P ka K) (π : Kˣ) (ψ : AddChar K (LadicAlgebraicClosure₂ l)) (N : ℕ) (b : ℤ) (φ : Fam ka K r → LadicAlgebraicClosure₂ l) (g : Fam ka K r) : LadicAlgebraicClosure₂ l :=
  ∑ᶠ (c : GL (Fin r) K ⧸ Subgroup.closure {h | Cong x N h}) (_ : (∀ i j, (π : K) ^ N * (c.out⁻¹).val i j ∈ x.1) ∧ x.1.valuation c.out.val.det = x.1.valuation (π : K) ^ b),
    ψ (c.out⁻¹).val.trace * φ (g * Pi.mulSingle x c.out)
def GaussSumGammaFactorIdentity := ForAllFunctionFieldsAndRanks fun ka K _ _ _ l _ sq r => ∀ (σ σ' : Gal K l r) (A : Sat ka K (LadicAlgebraicClosure₂ l)) (x : P ka K) (π : Kˣ) (ψ : AddChar K (LadicAlgebraicClosure₂ l)) Y Y', σ.IsIrreducibleFiniteOrderDet ka → (∀ g, (σ'.ρ g).val = (σ.ρ g⁻¹).val.transpose) → MatchesAlmostEverywhere₃ σ A →
  B.IsUnif x (π : K) → (∀ y ∈ x.1, ψ y = 1) → (∃ y ∈ x.1, ψ (y / π) ≠ 1) → σ.HasInertiaInvariantRoots x Y → σ'.HasInertiaInvariantRoots x Y' → ∃ a : ℤ, ∀ N : ℕ, 1 ≤ N → ∃ c : LadicAlgebraicClosure₂ l, c ≠ 0 ∧
    ∀ (S : ValuationSubringSet K) (φ : Fam ka K r → LadicAlgebraicClosure₂ l), S.Finite → Eig sq S φ A → (∀ g h, IsAdelicFamily g → Cong x N h → φ (g * Pi.mulSingle x h) = φ g) → ∀ (e : ℤ) g, IsAdelicFamily g →
      ∑ i ∈ Finset.range (r + 1), Cv.EulerPolynomialCoeff (Y'.map (sq ^ (2 * x.deg) / ·)) i * sq ^ ((r + 1 : ℤ) * x.deg * (e - i)) * GaussCosetSum x π ψ N (e - i) φ g = c * Cv.EulerPolynomialCoeff Y (e - a) * φ g
def FiniteClassesTameOverCover := ForAllFunctionFieldsAndRanks fun ka K _ _ _ l _ _ r => ∀ (p M : ℕ) (S : ValuationSubringSet K) (N : OpenNormalSubgroup (GK K)), p.Prime → (p : K) = 0 → 1 ≤ M → S.Finite → ∃ (n : ℕ) (τ : Fin n → Gal K l r),
  ∀ σ : Gal K l r, σ.IsIrreducibleFiniteOrderDet ka → σ.Ram ka ⊆ S → (∀ g, (σ.ρ g).val.det ^ M = 1) → (∀ g ∈ ProductFormulaTraceTheory.WildInertiaOver p S, g ∈ N → σ.ρ g = 1) → ∃ i, σ.Iso (τ i)
def TameEulerCharacteristicDegree : Prop := ∀ (l p : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K], ProductFormulaTraceTheory.IsFunctionFieldCharPrimeToEll l p ka K → ∀ (H : Subgroup (GK K)) (Z : ValuationSubringSet K), ProductFormulaTraceTheory.IsOpenGaloisSubgroup₂ H → Z.Finite → (∃ V ∈ Z, V ≠ ⊤) → ∃ e : ℤ,
  ∀ d (f : ProductFormulaTraceTheory.MatrixValuedFunction (GK K) (LadicAlgebraicClosure₂ l) d) B B', ProductFormulaTraceTheory.IsEllAdicRepUnramifiedOff H Z f → (∀ g ∈ H, g ∈ ProductFormulaTraceTheory.WildInertiaOver p Z → f g = 1) → ProductFormulaTraceTheory.TraceSumsEqPowerSumDifference p H Z f B B' → (B.card : ℤ) - B'.card = d * e
def BB := ForAllFunctionFieldsAndRanks fun ka K _ _ _ l _ _ r => ∀ (p : ℕ) (S : Finset (P ka K)) (N : OpenNormalSubgroup (GK K)), p.Prime → (p : K) = 0 → ∃ b : ℕ, ∀ (σ : Gal K l r) A io, IsPureOffSet σ S A io →
  (∀ g ∈ ProductFormulaTraceTheory.WildInertiaOver p (B2.sS S), g ∈ N → σ.ρ g = 1) → ∀ B B', A.IsPartialLFunction₄ (B2.sS S) B B' → (∀ x ∈ B, x ∉ B') → B.card ≤ b
def BoundedSeparatedVectorsPacking : Prop := ∀ (X I : Type) [Fintype X] (v : I → X → ℂ) (C : ℝ), (∀ i, ∑ x, ‖v i x‖ ^ 2 ≤ C) → (∀ i j, i ≠ j → 1 ≤ ∑ x, ‖v i x - v j x‖ ^ 2) → Finite I
def CosetSumImplications : Prop := (ProductFormulaTraceTheory.LFunctionRationality → ProductFormulaTraceTheory.E1 → ProductFormulaTraceTheory.E2 → ProductFormulaTraceTheory.FieldOfCoverExists → InducedMatrixStatement → K0 → LFunctionRootPoleBounds → TameEulerCharacteristicDegree → BB) ∧ (FunctionFieldLFunctionRoots.WeilDifferentialExists → CuspFormHypothesesConjunction → LC → K0 → W2 → BB → BoundedSeparatedVectorsPacking → FiniteClassesTameOverCover)
end PadicSections.G.PurityGeneralLinear
