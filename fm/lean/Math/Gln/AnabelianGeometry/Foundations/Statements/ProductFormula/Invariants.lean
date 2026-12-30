import Gln.AnabelianGeometry.Foundations.Statements.ProductFormula.Roots
noncomputable section
open Classical Polynomial Kronecker
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE HR
def FunctionFieldValuationSubringFact : Prop := ∀ (l p : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K], IsFunctionFieldCharPrimeToEll l p ka K → {V : ValuationSubring K | V ≠ ⊤ ∧ ∃ s : ClosureValuationSubring K, below s = V}.Infinite
def TowerTraceImplicationOfTrace : Prop := T2 → F6 → TowerTraceImplication
def InvariantsImplication : Prop := FunctionFieldValuationSubringFact → TowerOfCoverImplication
section
variable {l : ℕ} [Fact l.Prime] {G : Type} {d : ℕ}
abbrev IntegersModPrimePower (l : ℕ) [Fact l.Prime] (j : ℕ) := PadicAlgClosureIntegers₅ l ⧸ Ideal.span {(l : PadicAlgClosureIntegers₅ l) ^ (j + 1)}
def rd (R : Type) [CommRing R] [Algebra (PadicAlgClosureIntegers₅ l) R] (f : MatrixValuedFunction G (PadicAlgClosureIntegers₅ l) d) : MatrixValuedFunction G R d := fun g => (f g).map (algebraMap _ R)
def tn {R : Type} [CommRing R] {d' : ℕ} (f : MatrixValuedFunction G R d) (f' : MatrixValuedFunction G R d') : MatrixValuedFunction G R (d * d') := fun g => Matrix.reindex finProdFinEquiv finProdFinEquiv (f g ⊗ₖ f' g)
end
def P0 : Prop := ∀ (l p : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K], IsFunctionFieldCharPrimeToEll l p ka K → ∀ r, Nat.card ka = p ^ r → ∃ b : B.HPlace ka K ≃ {o : PlaceOrbitQuotient (⊤ : Subgroup (GK K)) // o.out ≠ ⊤}, ∀ x, below (b x).1.out = x.1 ∧
  ∀ s : ClosureValuationSubring K, below s = x.1 → (∃ g, act g s = (b x).1.out) ∧ dg p ⊤ s = r * x.deg ∧ ∀ g, FrobAt g s ↔ Fr p g s (r * x.deg)
def P1 : Prop := ∀ (l p : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K], IsFunctionFieldCharPrimeToEll l p ka K → ∀ r (Z : ValuationSubringSet K) d (f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d) (A : Sat ka K (PadicAlgClosure₃ l)) B, Nat.card ka = p ^ r → IsEllAdicRepUnramifiedOff ⊤ Z f → TraceSumsEqPowerSumDifference p ⊤ Z f B 0 →
  (∀ x : P ka K, x.1 ∉ Z → ∃ g, FunctionFieldLFunctionRoots.IsFrobeniusOverPlace x g ∧ A x = (f g⁻¹).charpoly.roots) → ∃ B₀, A.IsPartialLFunction₄ Z B₀ 0 ∧ pp B = expand _ r (pp B₀)
def P2 : Prop := ∀ (l p : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K], IsFunctionFieldCharPrimeToEll l p ka K → ∀ (H : Subgroup (GK K)) (Z : ValuationSubringSet K) d (f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d), IsOpenGaloisSubgroup₂ H → IsEllAdicRepUnramifiedOff H Z f → ∀ B B', TraceSumsEqPowerSumDifference p H Z f B B' → IsLFunctionQuotient p H Z (k1 f) (pp B) (pp B')
def P3 : Prop := ∀ (l p : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K], IsFunctionFieldCharPrimeToEll l p ka K → (∀ j, IsLocalRing (IntegersModPrimePower l j)) ∧ ∀ (H : Subgroup (GK K)) (Z : ValuationSubringSet K) d (σ : MatrixValuedFunction (GK K) (PadicAlgClosureIntegers₅ l) d), IsOpenGaloisSubgroup₂ H → IsEllAdicRepUnramifiedOff H Z (rd (PadicAlgClosure₃ l) σ) → (∀ j, IsOpenKernelRepresentation H (InertiaOff₂ Z) (rd (IntegersModPrimePower l j) σ)) ∧
  ∀ d' (W : MatrixValuedFunction (GK K) (PadicAlgClosureIntegers₅ l) d') c B B', IsEllAdicRepUnramifiedOff H Z (rd (PadicAlgClosure₃ l) W) → {o : PlaceOrbitQuotient H | c o.out ≠ 0}.Finite → TraceSumsEqPowerSumDifference p H Z (rd (PadicAlgClosure₃ l) σ) B 0 → TraceSumsEqPowerSumDifference p H Z (tn (rd (PadicAlgClosure₃ l) σ) (rd (PadicAlgClosure₃ l) W)) B' 0 →
    (∀ j, TopTermTwistingFormula p H Z (rd (IntegersModPrimePower l j) σ) (rd (IntegersModPrimePower l j) W) c) → B'.card = d' * B.card ∧ B'.prod = B.prod ^ d' * dv p H (rd (PadicAlgClosure₃ l) W) c
def P4 := All fun l _ ka K _ _ _ C _ S _ _ => ∃ m₀ : OpenNormalSubgroup (GK K) → ℕ, ∀ (Rr : ValuationSubringSet K) d (σ : MatrixValuedFunction (GK K) (PadicAlgClosureIntegers₅ l) d), Rr.Finite → Disjoint Rr S → (∃ V ∈ Rr, V ≠ ⊤) → IsEllAdicRepUnramifiedOff ⊤ Rr (rd (PadicAlgClosure₃ l) σ) →
  ∃ b : ValuationSubring K → ℤ, ∀ N : OpenNormalSubgroup (GK K), ∀ m, m₀ N ≤ m → ∀ ch D, IsArtinSchreierCharacter l ka C S m ch D → ∃ (c₀ : GK K → PadicAlgClosureIntegers₅ l) (D' : ClosureValuationSubring K → ℤ), (∀ g, (c₀ g.1 : PadicAlgClosure₃ l) = (ch.ρ g).val.det) ∧
    (∀ (x : P ka K) s, below s = x.1 → D' s = D x) ∧ WildCharacterFrame C.p Rr S (WildInertiaOver C.p S ∩ N) c₀ D' ∧ ∀ j d' (W : MatrixValuedFunction (GK K) (IntegersModPrimePower l j) d'), IsOpenKernelRepresentation ⊤ (InertiaOff₂ S ∪ WildInertiaOver C.p S ∩ N) W →
      TopTermTwistingFormula C.p ⊤ (Rr ∪ S) (rd (IntegersModPrimePower l j) (sc c₀ σ)) W fun s => d * D' s + if s ≠ ⊤ ∧ below s ∈ Rr then b (below s) else 0
def P6 : Prop := ∀ (l p : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K], IsFunctionFieldCharPrimeToEll l p ka K → ∀ (H : Subgroup (GK K)) d (f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d) s Y, IsOpenGaloisSubgroup₂ H → IsMultiplicativeOn₄ H f → s ≠ ⊤ → IsInertiaInvariantRoots p H f s Y → (∀ g ∈ H, ∀ Y', IsInertiaInvariantRoots p H f (act g s) Y' ↔ Y' = Y) ∧ Y.card ≤ d ∧
  (Y.card = d → Y = (f (fr p H s)⁻¹).charpoly.roots ∧ ∀ g ∈ H, InertAt g s → f g = 1) ∧ ((∃ g ∈ H, ∃ c : PadicAlgClosure₃ l, InertAt g s ∧ c ≠ 1 ∧ f g = c • 1) → Y = 0) ∧
  ∀ d' (W : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d'), IsMultiplicativeOn₄ H W → (∀ g ∈ H, InertAt g s → W g = 1) → IsInertiaInvariantRoots p H (tn f W) s (Y.bind fun y => (W (fr p H s)⁻¹).charpoly.roots.map (y * ·))
def ProductFormulaFirstImplication : Prop := E1 → F0 → P0 → P1
def ProductFormulaInductionImplication : Prop := E1 → E2 → P2 → P3
def ProductFormulaTwistImplication : Prop := E1 → E2 → PrimePowerCharacterReciprocity → ArtinSchreierExistence → P0 → P3 → R1u → CoefficientRingFirstCondition → CoefficientRingSecondCondition → CoefficientRingThirdCondition → CoefficientRingFourthCondition → P4
def UniformProductFormulaImplication₂ : Prop := E1 → RepresentationOffPlacesProperty → LFunctionRationality → LFunctionDuality → D3 → F0 → P0 → P1 → P3 → P4 → P6 → UniformProductFormulaForAll
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
