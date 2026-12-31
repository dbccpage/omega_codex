import Gln.AnabelianGeometry.Foundations.Statements.ProductFormula.UnramifiedCharacters
noncomputable section
open Classical Polynomial Kronecker
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE HR
section
variable {l : ℕ} [Fact l.Prime] (p : ℕ) {K : Type} [Field K] (H H₁ : Subgroup (GK K)) (Z : ValuationSubringSet K) {d : ℕ} (f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d) (F : GK K) (n : ℕ)
def GeometricGaloisSubgroup₇ : Subgroup (GK K) := H ⊓ fixingSubgroup (GK K) (kSet (K := K) p)
def Kf (s : ClosureValuationSubring K) (g : GK K) : Prop := g ∈ GeometricGaloisSubgroup₇ p H ∧ act (g * F) s = s
def fs : PadicAlgClosure₃ l := ∑ᶠ (o : PlaceOrbitQuotient (GeometricGaloisSubgroup₇ p H)) (_ : IsPlaceOff Z o.out ∧ ∃ g, Kf p H F o.out g), (f (epsilon (Kf p H F o.out) * F)⁻¹).trace
def TT (T : GeometricCocycles₂ p H Z f →ₗ[PadicAlgClosure₃ l] GeometricCocycles₂ p H Z f) : Prop := ∀ z g, (T z).1 g = (du f F).mulVec (z.1 (F⁻¹ * g * F))
def LefschetzTraceFormula : Prop := Module.Finite (PadicAlgClosure₃ l) (GeometricCocycles₂ p H Z f) ∧ ∀ T, TT p H Z f F T → fs p H Z f F = (p : PadicAlgClosure₃ l) ^ n * ((du f F).trace - LinearMap.trace _ _ T)
def IsUnramifiedNormalTower : Prop := IsOpenGaloisSubgroup₂ H₁ ∧ H₁ ≤ H ∧ (∀ g ∈ H, ∀ h ∈ H₁, g * h * g⁻¹ ∈ H₁) ∧ H.carrier ∩ InertiaOff₂ Z ⊆ H₁ ∧ Z.Finite ∧ IsEllAdicRepUnramifiedOff H Z f ∧ F ∈ H ∧ 1 ≤ n ∧ ∀ x ∈ kSet (K := K) p, F x = x ^ p ^ n
def IsIntegralCongruentOne : Prop := ∀ g ∈ H, ∀ i j, ‖f g i j‖ ≤ 1 ∧ (g ∈ H₁ → ‖(f g - 1) i j‖ < 1)
end
def T0 : Prop := ∀ (l p : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K], IsFunctionFieldCharPrimeToEll l p ka K → ∀ (H : Subgroup (GK K)) (Z : ValuationSubringSet K), IsOpenGaloisSubgroup₂ H → Z.Finite → ∃ (k L : Type) (_ : Field k) (_ : Field L) (_ : Algebra k L) (_ : Algebra L (Cl K)) (S : Set (B.HPlace k L))
  (b : B.HPlace k L ≃ {o : PlaceOrbitQuotient (GeometricGaloisSubgroup₇ p H) // o.out ≠ ⊤}) (res : GeometricGaloisSubgroup₇ p H →* towerGaloisGroup₂ k L (Cl K) l S), IsAlgClosed k ∧ PadicSections.V.IsAlgebraicOverFiniteField k ∧ B.IsFunField k L ∧ Algebra.IsAlgebraic L (Cl K) ∧
  (∀ y, IsSeparableFixedBy (GeometricGaloisSubgroup₇ p H) y ↔ y ∈ (algebraMap L (Cl K)).range) ∧ (∀ y, y ∈ kSet (K := K) p ↔ ∃ c : k, y = algebraMap L _ (algebraMap k L c)) ∧
  (∀ x, (b x).1.out.comap (algebraMap L (Cl K)) = x.1 ∧ (x ∈ S ↔ below (b x).1.out ∈ Z)) ∧ S.Finite ∧ Continuous res ∧ Function.Surjective res ∧ (∀ g y, (res g y : Cl K) = g.1 y) ∧
  (∀ g : GeometricGaloisSubgroup₇ p H, g.1 ∈ InertiaOff₂ Z → res g = 1) ∧ (∀ U : OpenNormalSubgroup (GeometricGaloisSubgroup₇ p H), IsPGroup l (GeometricGaloisSubgroup₇ p H ⧸ U.toSubgroup) → (∀ g : GeometricGaloisSubgroup₇ p H, g.1 ∈ InertiaOff₂ Z → g ∈ U) → res.ker ≤ U.toSubgroup) ∧
  ∀ (F : GK K) n, 1 ≤ n → (∀ x ∈ kSet (K := K) p, F x = x ^ p ^ n) → (∀ h, h ∈ H ↔ F * h * F⁻¹ ∈ H) → ∃ ph, twFrob (l := l) (S := S) (A := Cl K) (p ^ n) ph ∧ ∀ y, (ph y : Cl K) = F y
def T1 : Prop := ∀ (l p : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K], IsFunctionFieldCharPrimeToEll l p ka K → ∀ (H H₁ : Subgroup (GK K)) (Z : ValuationSubringSet K) d (f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d) F n, IsUnramifiedNormalTower p H H₁ Z f F n → IsIntegralCongruentOne H H₁ f → 3 ≤ {o : PlaceOrbitQuotient (GeometricGaloisSubgroup₇ p H₁) | o.out ≠ ⊤ ∧ below o.out ∈ Z}.ncard → LefschetzTraceFormula p H₁ Z f F n
def T2 : Prop := ∀ (l p : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K], IsFunctionFieldCharPrimeToEll l p ka K → ∀ (H H₁ : Subgroup (GK K)) (Z : ValuationSubringSet K) d (f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d) F n, IsUnramifiedNormalTower p H H₁ Z f F n → (∃ T, TT p H₁ Z f F T) ∧ ∀ r : ℕ, Nat.card {x // x ∈ kSet (K := K) p ∧ ∀ g ∈ H, g x = x} = p ^ r → sn p H Z (fun g => (f g).trace) n = r * fs p H Z f F
def T3 : Prop := ∀ (l p : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K], IsFunctionFieldCharPrimeToEll l p ka K → ∀ (H H₁ : Subgroup (GK K)) (Z : ValuationSubringSet K) d (f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d) F n, IsUnramifiedNormalTower p H H₁ Z f F n → ((GeometricGaloisSubgroup₇ p H₁).relIndex (GeometricGaloisSubgroup₇ p H) : PadicAlgClosure₃ l) * fs p H Z f F = ∑ᶠ γ : GeometricGaloisSubgroup₇ p H ⧸ (GeometricGaloisSubgroup₇ p H₁).subgroupOf (GeometricGaloisSubgroup₇ p H), fs p H₁ Z f (γ.out.1 * F)
def T5 : Prop := ∀ (l p : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K], IsFunctionFieldCharPrimeToEll l p ka K → ∀ (H H₁ : Subgroup (GK K)) (Z : ValuationSubringSet K) d (f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d) F n, IsUnramifiedNormalTower p H H₁ Z f F n → Module.Finite (PadicAlgClosure₃ l) (GeometricCocycles₂ p H₁ Z f) → Module.Finite (PadicAlgClosure₃ l) (GeometricCocycles₂ p H Z f) ∧ ∀ T (T₁ : GeometricGaloisSubgroup₇ p H ⧸ (GeometricGaloisSubgroup₇ p H₁).subgroupOf (GeometricGaloisSubgroup₇ p H) → _), TT p H Z f F T →
  (∀ γ, TT p H₁ Z f (γ.out.1 * F) (T₁ γ)) → ((GeometricGaloisSubgroup₇ p H₁).relIndex (GeometricGaloisSubgroup₇ p H) : PadicAlgClosure₃ l) * ((du f F).trace - LinearMap.trace _ _ T) = ∑ᶠ γ, ((du f (γ.out.1 * F)).trace - LinearMap.trace _ _ (T₁ γ))
def T6 : Prop := ∀ (l p : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K], IsFunctionFieldCharPrimeToEll l p ka K → ∀ (H H₁ : Subgroup (GK K)) (Z : ValuationSubringSet K) d (f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d) F n, IsUnramifiedNormalTower p H H₁ Z f F n → IsIntegralCongruentOne H H₁ f → (∃ V ∈ Z, V ≠ ⊤) → ∀ Z', Z ⊆ Z' → Z'.Finite → LefschetzTraceFormula p H₁ Z' f F n → LefschetzTraceFormula p H₁ Z f F n
def FrobeniusTraceOfCurveTraceFormula : Prop := CurveTraceFormula.Stmt → T0 → T1
def TowerTraceImplication : Prop := E1 → CuspInertiaGeneratorsBasis → T6
def TowerOfCoverImplication : Prop := E1 → RepresentationOffPlacesProperty → T1 → T2 → T3 → T5 → T6 → TM
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
