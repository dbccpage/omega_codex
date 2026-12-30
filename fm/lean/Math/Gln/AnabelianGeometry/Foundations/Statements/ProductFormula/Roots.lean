import Gln.AnabelianGeometry.Foundations.Statements.ProductFormula.TowerOfCover
import Gln.AnabelianGeometry.Foundations.Statements.ProductFormula.Derivations
noncomputable section
open Classical Polynomial Kronecker
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE HR
def F0 : Prop := ∀ (l r : ℕ) [Fact l.Prime], 1 ≤ r → (∀ A : Multiset (PadicAlgClosure₃ l), 0 ∉ A → ∃ B, 0 ∉ B ∧ pp B = expand _ r (pp A)) ∧ (∀ B : Multiset (PadicAlgClosure₃ l), 0 ∉ B → (∀ n, ¬ r ∣ n → psm B n = 0) → ∃ A, 0 ∉ A ∧ pp B = expand _ r (pp A)) ∧
  ∀ A B : Multiset (PadicAlgClosure₃ l), 0 ∉ A → 0 ∉ B → pp B = expand _ r (pp A) → B.card = r * A.card ∧ (∀ b, b ∈ B ↔ b ^ r ∈ A) ∧ (∀ n, psm B n = if r ∣ n then r * psm A (n / r) else 0) ∧
    ∀ c : PadicAlgClosure₃ l, pp (B.map (c / ·)) = expand _ r (pp (A.map (c ^ r / ·)))
def F1 : Prop := ∀ (l p : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K], IsFunctionFieldCharPrimeToEll l p ka K → ∀ (H : Subgroup (GK K)) (Z : ValuationSubringSet K) d (f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d), IsOpenGaloisSubgroup₂ H → IsEllAdicRepUnramifiedOff H Z f → ∃ F ∈ H, ∃ r, 1 ≤ r ∧ (∀ x ∈ kSet (K := K) p, F x = x ^ p ^ r) ∧ Nat.card {x // x ∈ kSet (K := K) p ∧ ∀ g ∈ H, g x = x} = p ^ r ∧ (∀ s ≠ ⊤, r ∣ dg p H s) ∧
  (∀ b ∈ (du f F).charpoly.roots, ‖b‖ = 1) ∧ ∀ [Module.Finite (PadicAlgClosure₃ l) (GeometricCocycles₂ p H Z f)] T, TT p H Z f F T → ∀ b ∈ T.charpoly.roots, ‖b‖ = 1
def F5 : Prop := ∀ (l p : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K], IsFunctionFieldCharPrimeToEll l p ka K → ∀ (H H₁ : Subgroup (GK K)) (Z : ValuationSubringSet K) d (f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d) F n, IsUnramifiedNormalTower p H H₁ Z f F n → ∀ z ∈ GeometricCocycles₂ p H₁ Z f, ∃ z' ∈ GeometricCocycles₂ p H Z f, ∃ v, ∀ g ∈ GeometricGaloisSubgroup₇ p H₁,
  z' g = ∑ᶠ γ : GeometricGaloisSubgroup₇ p H ⧸ (GeometricGaloisSubgroup₇ p H₁).subgroupOf (GeometricGaloisSubgroup₇ p H), (du f γ.out.1).mulVec (z (γ.out.1⁻¹ * g * γ.out.1)) + ((du f g).mulVec v - v)
def F6 : Prop := ∀ (l p : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K], IsFunctionFieldCharPrimeToEll l p ka K → ∀ (H : Subgroup (GK K)) (s : ClosureValuationSubring K), IsOpenGaloisSubgroup₂ H → s ≠ ⊤ → ∃ t : GK K → PadicAlgClosure₃ l, ∀ φ : GK K → PadicAlgClosure₃ l, ContinuousOn φ (H ⊓ InertiaGroupAt s : Subgroup _) →
  (∀ g ∈ H ⊓ InertiaGroupAt s, ∀ h ∈ H ⊓ InertiaGroupAt s, φ (g * h) = φ g + φ h) → (∃ c, ∀ g ∈ H ⊓ InertiaGroupAt s, φ g = c * t g) ∧ ∀ g ∈ H, ∀ n, Fr p g s n → ∀ i ∈ H ⊓ InertiaGroupAt s, φ (g * i * g⁻¹) = (p : PadicAlgClosure₃ l) ^ n * φ i
def F4 : Prop := ∀ (l p : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K], IsFunctionFieldCharPrimeToEll l p ka K → ∀ (H : Subgroup (GK K)) (Z : ValuationSubringSet K) d (f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d), IsOpenGaloisSubgroup₂ H → IsEllAdicRepUnramifiedOff H Z f → ∀ (R : ValuationSubringSet K) (n : ℕ) (s : Fin n → ClosureValuationSubring K), Z.Finite → R ⊆ Z → (∃ V ∈ Z \ R, V ≠ ⊤) → (∀ i, s i ≠ ⊤ ∧ below (s i) ∈ R ∧ ∀ j, ∀ g ∈ GeometricGaloisSubgroup₇ p H, act g (s i) = s j → i = j) →
  ∃ τ : Fin n → GK K, (∀ i, τ i ∈ H ⊓ InertiaGroupAt (s i)) ∧ ∀ a : Fin n → Fin d → PadicAlgClosure₃ l, ∃ z ∈ GeometricCocycles₂ p H Z f, ∀ i v, (∀ g ∈ H, InertAt g (s i) → (f g).mulVec v = v) → z (τ i) ⬝ᵥ v = a i ⬝ᵥ v
def F3 : Prop := ∀ (l p : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K], IsFunctionFieldCharPrimeToEll l p ka K → ∀ (H : Subgroup (GK K)) (Z : ValuationSubringSet K) d (f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d), IsOpenGaloisSubgroup₂ H → IsEllAdicRepUnramifiedOff H Z f → ∀ (R : ValuationSubringSet K) (Y : ClosureValuationSubring K → Multiset (PadicAlgClosure₃ l)) F (r : ℕ) [Module.Finite (PadicAlgClosure₃ l) (GeometricCocycles₂ p H Z f)] T, IsUnramifiedNormalTower p H H Z f F r →
  Nat.card {x // x ∈ kSet (K := K) p ∧ ∀ g ∈ H, g x = x} = p ^ r → (∀ s ≠ ⊤, r ∣ dg p H s ∧ IsInertiaInvariantRoots p H f s (Y s)) → R ⊆ Z → (∃ V ∈ Z \ R, V ≠ ⊤) →
  TT p H Z f F T → (∀ v, (∀ g ∈ barPart p H, Matrix.vecMul v (f g) = v) → v = 0) →
  lc p H R Y * expand _ r (pp ((du f F).charpoly.roots.map ((p : PadicAlgClosure₃ l) ^ r * ·))) ∣ expand _ r (pp (T.charpoly.roots.map ((p : PadicAlgClosure₃ l) ^ r * ·)))
def CocycleTraceImplication : Prop := E1 → RepresentationOffPlacesProperty → CuspInertiaGeneratorsBasis → F1 → F5 → F6 → F4
def CocycleRootsImplication : Prop := E1 → F4 → F6 → F3
def TraceFormulaOfCocycleTrace : Prop := TM → D3 → F0 → F1 → F3 → LFunctionRationality
section
variable {l : ℕ} [Fact l.Prime] (p : ℕ) {K : Type} [Field K] (H N : Subgroup (GK K)) (y : GK K → PadicAlgClosure₃ l)
def mn (s : ClosureValuationSubring K) (g : GK K) : PadicAlgClosure₃ l := (∑ᶠ i : ↥(H ⊓ InertiaGroupAt s) ⧸ N.subgroupOf (H ⊓ InertiaGroupAt s), y (g * i.out.1)) / N.relIndex (H ⊓ InertiaGroupAt s)
def sa (n : ℕ) : PadicAlgClosure₃ l := ∑ᶠ (o : PlaceOrbitQuotient H) (_ : o.out ≠ ⊤ ∧ dg p H o.out ∣ n), dg p H o.out * mn H N y o.out ((fr p H o.out)⁻¹ ^ (n / dg p H o.out))
def iy (H' : Subgroup (GK K)) (g : GK K) : PadicAlgClosure₃ l := ∑ᶠ (c : H ⧸ H'.subgroupOf H) (_ : c.out.1⁻¹ * g * c.out.1 ∈ H'), y (c.out.1⁻¹ * g * c.out.1)
end
def C1 : Prop := ∀ (l p : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K], IsFunctionFieldCharPrimeToEll l p ka K → ∀ (H : Subgroup (GK K)) (N : OpenNormalSubgroup (GK K)) d (f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d) s Y, N.toSubgroup ≤ H → IsMultiplicativeOn₄ H f → (∀ g ∈ N, f g = 1) → s ≠ ⊤ → IsInertiaInvariantRoots p H f s Y →
  (∀ b ∈ Y, ‖b‖ = 1) ∧ ∀ k, psm Y k = mn H N.toSubgroup (fun g => (f g).trace) s ((fr p H s)⁻¹ ^ k)
def C2 : Prop := ∀ (l p : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K], IsFunctionFieldCharPrimeToEll l p ka K → ∀ (H H' : Subgroup (GK K)) (N : OpenNormalSubgroup (GK K)) (y : GK K → PadicAlgClosure₃ l) n, N.toSubgroup ≤ H' → H' ≤ H → 1 ≤ n →
  (∀ g ∈ H', ∀ h ∈ H', y (h * g * h⁻¹) = y g ∧ (h ∈ N → y (g * h) = y g)) → sa p H N.toSubgroup (iy H y H') n = sa p H' N.toSubgroup y n
def C3 : Prop := ∀ (l p : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K], IsFunctionFieldCharPrimeToEll l p ka K → ∀ (H : Subgroup (GK K)) (N : OpenNormalSubgroup (GK K)) (χ : GK K → PadicAlgClosure₃ l), N.toSubgroup ≤ H → IsMultiplicativeOn₄ H (o1 χ) → (∀ g ∈ N, χ g = 1) → ∃ B B' : Multiset (PadicAlgClosure₃ l), (∀ b ∈ B + B', ‖b‖ = 1) ∧
  ∀ n, 1 ≤ n → sa p H N.toSubgroup χ n = psm B' n - psm B n ∧ sa p H N.toSubgroup (fun g => χ g⁻¹) n = psm (B'.map ((p : PadicAlgClosure₃ l) / ·)) n - psm (B.map ((p : PadicAlgClosure₃ l) / ·)) n
def C4 : Prop := ∀ (l p : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K], IsFunctionFieldCharPrimeToEll l p ka K → ∀ (H : Subgroup (GK K)) (N : OpenNormalSubgroup (GK K)) d (f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d), N.toSubgroup ≤ H → IsMultiplicativeOn₄ H f → (∀ g ∈ N, f g = 1) →
  ∃ (n : ℕ) (H' : Fin n → Subgroup (GK K)) (χ : Fin n → GK K → PadicAlgClosure₃ l) (A : Finset (Fin n)), (∀ i, N.toSubgroup ≤ H' i ∧ H' i ≤ H ∧ IsMultiplicativeOn₄ (H' i) (o1 (χ i)) ∧ ∀ g ∈ N, χ i g = 1) ∧
    ∀ g ∈ H, (f g).trace = ∑ i ∈ A, iy H (χ i) (H' i) g - ∑ i ∈ Aᶜ, iy H (χ i) (H' i) g
def FrobeniusCountImplication : Prop := FunctionFieldLFunctionRoots.HeckeLFunctionRoots → FunctionFieldLFunctionRoots.ArtEnv → FunctionFieldLFunctionRoots₂.HeckeReciprocalRoots → Rec → E1 → FieldOfCoverExists → F0 → C3
def FrobeniusCountOfMonomiality : Prop := B1 → Monomiality → C4
def DualityOfFrobeniusCounts : Prop := E1 → F0 → C1 → C2 → C3 → C4 → D1
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
