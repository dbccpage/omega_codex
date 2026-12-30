import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.MultisetFromDifferences

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.IwahoriForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

def dl {k : Type} [Field k] [NumberField k] {n : ℕ} (φ : G k n → ℂ) : G k n → ℂ := fun g => φ (wl n * transposeInverse₃ g * wl n)
def IsIwahoriFixed {k : Type} [Field k] [NumberField k] (v : Pl k) {n : ℕ} (φ : G k n → ℂ) : Prop :=
  ∀ x ∈ KO v n, (∀ a b, b < a → Valued.v (x.val a b) < 1) → ∀ y, φ (y * finitePlaceEmbedding v x) = φ y

def IwahoriExponentsProperty : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (f g : Form k) β, Same f g → HasIwahoriExponents v g β → HasIwahoriExponents v f β
def ExponentMultisetUnique : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] (v : Pl k) (f : Form k) (α β : List ℂ), HasIwahoriExponents v f α → HasIwahoriExponents v f β → (α : Multiset ℂ) = β
def St_uni : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] (v : Pl k) (f g : Form k) (α β : List ℂ), HasIwahoriExponents v f α → HasIwahoriExponents v g β → Same f g → (α : Multiset ℂ) = β
def ConjugateIsCuspForm : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (φ : G k n → ℂ), IsCuspForm φ → IsCuspForm fun g => conj (φ g)
def ConjugateSatakeParameters : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (φ : G k n → ℂ), (∀ a, Sat v φ a → Sat v (fun g => conj (φ g)) (a.map fun z => conj z)) ∧
  ∀ i c, IsUOperatorEigenfunction v i φ c → IsUOperatorEigenfunction v i (fun g => conj (φ g)) (conj c)
def DualIsCuspForm : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (φ : G k n → ℂ), IsCuspForm φ → IsCuspForm (dl φ)
def DualInvolutionLocalProperties : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (x : GL (Fin n) (v.adicCompletion k)),
  (wl n * transposeInverse₃ (finitePlaceEmbedding v x) * wl n : G k n) = finitePlaceEmbedding v (wl n * transposeInverse₃ x * wl n) ∧ (x ∈ KO v n → wl n * transposeInverse₃ x * wl n ∈ KO v n) ∧
  ∀ a b : Fin n, (wl n * transposeInverse₃ x * wl n).val a b = x⁻¹.val (Fin.rev b) (Fin.rev a)
def DualSatakeParameters : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (φ : G k n → ℂ) a, φ ≠ 0 → Sat v φ a → Sat v (dl φ) (a.map fun z => z⁻¹)

end GeneralLinearForms.IwahoriForms
