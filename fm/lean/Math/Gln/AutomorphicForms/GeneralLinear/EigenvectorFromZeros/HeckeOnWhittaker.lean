import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.OperatorPolynomialDefs
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.AutomorphicGluing
import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.MirabolicFourierCoefficients

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.EigenvectorFromZeros
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

def tl {m : ℕ} (l : Fin (m + 1) → ℤ) : Fin m → ℤ := fun i => l i.succ
def IsEventuallyGeometricInFirst {m : ℕ} (α : ℂ) (J B : ℤ) (c : (Fin m → ℤ) → ℂ) (s : (Fin (m + 1) → ℤ) → ℂ) : Prop :=
  (∀ l, J ≤ l 0 → s l = α ^ l 0 * c (tl l)) ∧ ∀ t, c t ≠ 0 → Antitone t ∧ ∀ i, 0 ≤ t i ∧ t i ≤ B
def IntegralLastRowDeterminantSet {k : Type} [Field k] [NumberField k] {m : ℕ} (v : Pl k) (M : (Ad k)ˣ) (j : ℕ) : Set (GL (Fin (m + 1)) (v.adicCompletion k)) :=
  {x | IntegralLastRowIndicator v M (fun a b => x.val a b) ≠ 0 ∧ ‖x.val.det‖ = (q v ^ j)⁻¹}

def SubgroupHeckeOperatorsCommute : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (u : Pl k) ϖ (i j : ℕ) (F : G k (m + 1) → ℂ), Unif u ϖ → i ≤ m → j ≤ m → IsSmallerCompactInvariant u F → ep u ϖ i (ep u ϖ j F) = ep u ϖ j (ep u ϖ i F)
def St_Apo : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (m : ℕ) (X : Dat k m) c P Φ₀, X.HeckePolynomialWhittakerData c P Φ₀ → ∀ g ∈ CentreMirabolicLocus X.S, X.A g = pe (fun i : Fin m => ep X.v X.ϖ (i.val + 1)) P (X.wi Φ₀).A g
def HeckeSumOnWhittakerFunction : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (m : ℕ) (v : Pl k) ϖ (c : k) (F : G k (m + 1) → ℂ) (y : G k (m + 1)), Unif v ϖ → IsUnramifiedCharacterOff c {v}ᶜ → Continuous F → IsInvariantRationalUnipotentFromRow (m + 1) F → IsSmallerCompactInvariant v F → gv v y = 1 →
  (∀ l, ¬ Antitone l → sq v ϖ c F y l = 0) ∧ ∀ i ≤ m, sq v ϖ c (ep v ϖ i F) y = ElementaryShiftOnSequences i (sq v ϖ c F y)
def CompleteHomogeneousOnDeltaSequence : Prop := ∀ (m j : ℕ) (l : Fin (m + 1) → ℤ), hp ElementaryShiftOnSequences (m + 1) j d0 l = if l 0 = j ∧ ∀ i, i ≠ 0 → l i = 0 then 1 else 0
def St_tail : Prop := ∀ (m i : ℕ) (α : ℂ) (J B : ℤ) c (s : (Fin (m + 1) → ℤ) → ℂ), α ≠ 0 → IsEventuallyGeometricInFirst α J B c s →
  IsEventuallyGeometricInFirst α (max (J + 1) (B + 2)) (B + 1) (fun t => ElementaryShiftOnSequences (i + 1) c t + α⁻¹ * ElementaryShiftOnSequences i c t) (ElementaryShiftOnSequences (i + 1) s)
def HeckePolynomialOnRaySequence : Prop := ∀ (m : ℕ) (α : ℂ) (P : MvPolynomial (Fin (m + 1)) ℂ), α ≠ 0 →
  (∀ β : Fin (m + 1) → ℂ, Function.Injective β → MvPolynomial.eval (fun i : Fin (m + 1) => (Finset.univ.val.map β).esymm (i.val + 1)) P ≠ 0) →
  ∃ (l₀ : Fin (m + 1) → ℤ) (c : ℂ), c ≠ 0 ∧ ∀ n : ℕ, pe (fun i : Fin (m + 1) => ElementaryShiftOnSequences (i.val + 1)) P (firstCoordPowerSequence α) (fun i => l₀ i + if i = 0 then (n : ℤ) else 0) = c * α ^ n
def GluedFunctionWhittakerValues : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (m : ℕ) (X : Dat k (m + 1)) c P Φ₀ (Φ' : G k (m + 1 + 1) → ℂ), X.HeckePolynomialWhittakerData c P Φ₀ → Continuous Φ' → (∀ g ∈ CentreMirabolicLocus X.S, Φ' g = X.A g) → ColumnMeansVanishOn c (CentreMirabolicLocus X.S) Φ' ∧
  ∀ y ∈ CentreMirabolicLocus X.S, gv X.v y = 1 → ∀ l, sq X.v X.ϖ c Φ' y l = pe (fun i : Fin (m + 1) => ElementaryShiftOnSequences (i.val + 1)) P (firstCoordPowerSequence X.α) l * co c 0 Φ₀ y
def St_uniq : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (m : ℕ) (S : Finset (Pl k)) (M : (Ad k)ˣ) (c : k) (Θ : G k (m + 1) → ℂ), c ≠ 0 → IsModulus₂ S M → Continuous Θ → IsInvariantRationalUnipotentFromRow (m + 1) Θ → Lev Set.univ M Θ → ColumnMeansVanishOn c (CentreMirabolicLocus S) Θ →
  (∀ g ∈ CentreMirabolicLocus S, co c 0 Θ g = 0) → Θ = 0
def LocalIwasawaMirabolicDecomposition : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (S : Finset (Pl k)) (v : Pl k) ϖ, Unif v ϖ → v ∈ S → ∀ g ∈ CentreMirabolicLocus (m := m) S, ∃ y ∈ CentreMirabolicLocus (m := m) S, gv v y = 1 ∧ ∃ (z : (v.adicCompletion k)ˣ) (b : Fin m → (v.adicCompletion k)) (n κ : GL (Fin m) (v.adicCompletion k))
  (l : Fin m → ℤ), Uni n ∧ κ ∈ KO v m ∧ g = y * finitePlaceEmbedding v (blockScalarDiagonal (m + 1) z * col m b * up m.le_succ (n * dg (fun i => ϖ ^ l i) * κ))
def St_herm : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (v : Pl k) ϖ (M : (Ad k)ˣ) (j : ℕ), Unif v ϖ → ‖pv v M.val‖ < 1 → ∃ R : Finset (GL (Fin (m + 1 + 1)) (v.adicCompletion k)),
  (∀ x ∈ IntegralLastRowDeterminantSet v M j, ∃! x₀, x₀ ∈ R ∧ K1 v M (x₀⁻¹ * x)) ∧ (∀ x₀ ∈ R, x₀ ∈ IntegralLastRowDeterminantSet v M j ∧ ∃ (b : Fin (m + 1) → (v.adicCompletion k)) (n : GL (Fin (m + 1)) (v.adicCompletion k)) (ν : Fin (m + 1) → ℤ), (∀ i, ‖b i‖ ≤ 1) ∧ Uni n ∧ 0 ≤ ν ∧
    ∑ i, ν i = j ∧ x₀ = (RankinSelbergDefinitions.col (m + 1) b : GL (Fin (m + 1 + 1)) (v.adicCompletion k)) * up (m + 1).le_succ (n * dg fun i => ϖ ^ ν i) ∧ ((∀ i, i ≠ 0 → ν i = 0) → n ∈ KO v (m + 1))) ∧
  ((R.filter fun x₀ => ‖x₀.val 0 0‖ = (q v ^ j)⁻¹).card : ℝ) = q v ^ (j * (m + 1))

end GeneralLinearForms.EigenvectorFromZeros
