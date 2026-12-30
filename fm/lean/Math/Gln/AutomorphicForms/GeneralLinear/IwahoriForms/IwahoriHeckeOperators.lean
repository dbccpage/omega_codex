import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.TemperedWeakProducts
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.LocalZetaIntegral

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.IwahoriForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassAdmissibility GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation

section
variable {k : Type} [Field k] [NumberField k] (v : Pl k) {n m : ℕ}
def lf {ι : Type} (c : ι → 𝓞 k ⧸ v.asIdeal) : ι → v.adicCompletion k := fun a => algebraMap (𝓞 k) _ (c a).out
def IwahoriHeckeOperator₆ (ϖ : (v.adicCompletion k)ˣ) (i : ℕ) (F : G k n → ℂ) : G k n → ℂ := fun g => ∑ᶠ b : Blk n i → 𝓞 k ⧸ v.asIdeal, F (g * finitePlaceEmbedding v (uni (lf v b) * blockScalarDiagonal i ϖ))
def IwahoriHeckeOperator₇ (ϖ : (v.adicCompletion k)ˣ) (i : ℕ) (F : G k (m + 1) → ℂ) : G k (m + 1) → ℂ := fun g => ∑ᶠ c : Fin m → 𝓞 k ⧸ v.asIdeal,
  ∑ᶠ h ∈ MulAction.orbit (KO v m) ((blockScalarDiagonal i ϖ : GL (Fin m) _) : _ ⧸ KO v m), F (g * finitePlaceEmbedding v (col m (lf v c) * up m.le_succ h.out))
def NormalizedWhittakerSequence [AdeleTopologyProperties k] (c : k) (ϖ : (v.adicCompletion k)ˣ) (F : G k (m + 1) → ℂ) (y : G k (m + 1)) (l : Fin m → ℤ) : ℂ :=
  co c 0 F (y * finitePlaceEmbedding v (up m.le_succ (dg fun j => ϖ ^ l j))) * (√(q v) : ℂ) ^ (twoRhoPairing l + ∑ j, l j)
end

def IwahoriOperatorPreservesFixed : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) ϖ (i : ℕ) (F : G k n → ℂ), Unif v ϖ → i ≤ n → IsIwahoriFixed v F → IsIwahoriFixed v (IwahoriHeckeOperator₆ v ϖ i F) ∧ IwahoriHeckeOperator₆ v ϖ i F ∈ spn {v} F ∧ ∀ ϖ', Unif v ϖ' → IwahoriHeckeOperator₆ v ϖ' i F = IwahoriHeckeOperator₆ v ϖ i F
def IwahoriOperatorsCommute₂ : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) ϖ (i j : ℕ) (F : G k n → ℂ), Unif v ϖ → i ≤ n → j ≤ n → IsIwahoriFixed v F → IwahoriHeckeOperator₆ v ϖ i (IwahoriHeckeOperator₆ v ϖ j F) = IwahoriHeckeOperator₆ v ϖ j (IwahoriHeckeOperator₆ v ϖ i F)
def RayDependsOnClassOnly : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (f g : Form k) z, Same f g → Ray v g z → Ray v f z

end GeneralLinearForms.IwahoriForms
