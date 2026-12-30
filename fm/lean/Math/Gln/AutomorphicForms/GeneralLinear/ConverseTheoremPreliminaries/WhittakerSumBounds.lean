import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.CuspFormCompleteness
import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.ParameterLists
import Gln.AutomorphicForms.GeneralLinear.IsobaricUniqueness.IsobaricSums
import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.PartialLFunctions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

section
variable {k : Type} [Field k] [NumberField k] {m : ℕ}
def GgU (A : G k (m + 1) → G k m → ℂ) : Prop := ∃ r : ℝ, ∀ (C' C : ℝ) (N : ℕ), ∃ (M : (Ad k)ˣ) (B : ℝ), ∀ o' ∈ BoundedEntriesSet₂ C', ∀ y t o, Uni y →
  o ∈ BoundedEntriesSet₂ C → ‖A o' (y * dg t * o)‖ ≤ B * ∏ i, gz N M (rt t i).val * Real.exp (-r * ln (rt t i))
def uw (a : G k m → ℂ) (W : G k (m + 1) → ℂ) (g : G k (m + 1)) : ℂ := sumOverUnipotentCosets (rs (fun x => W (x * g)) a) 1
def nm {n : ℕ} (y : GL (Fin n) (EE k)) : ℝ := ‖y.val‖ + ‖y.inv‖
end

def ArchimedeanIwasawaBounds : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ), ∃ C : ℝ, ∀ y : GL (Fin (m + 1)) (EE k), ∃ (z : (EE k)ˣ) (u o : GL (Fin (m + 1)) (EE k))
  (h : GL (Fin m) (EE k)), y = blockScalarDiagonal (m + 1) z * u * up m.le_succ h * o ∧ IsUnipotentTrivialColumns₂ m u ∧ jE o ∈ (BoundedEntriesSet₂ 1 : Set (G k (m + 1))) ∧
    ‖z.val‖ + ‖z.inv‖ ≤ C * nm y ∧ nm h ≤ C * nm y ^ 2
def RationalConjugateCountBound : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (K : Set (G k m)), IsCompact K → ∃ (C : ℝ) (r : ℕ), ∀ h : GL (Fin m) (EE k),
  |lnd (jE h)| ≤ C + r * Real.log (1 + nm h) ∧ ∃ s : Finset (GL (Fin m) k), (s.card : ℝ) ≤ C * (1 + nm h) ^ r ∧
    ∀ γ, (jE h)⁻¹ * rat γ * jE h ∈ K → γ ∈ s
def UnipotentCosetSumMajorant : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (A : G k (m + 1) → G k m → ℂ) (C' : ℝ), GgU A → (∀ o', Continuous (A o') ∧ IsUnipotentEquivariant₃ 1 (A o')) →
  ∃ (C : ℝ) (r : ℕ), ∀ h : GL (Fin m) (EE k), ∑' γ : RationalUnipotentCosets k m, ⨆ o' ∈ (BoundedEntriesSet₂ C' : Set (G k (m + 1))), ‖A o' (rat γ.out * jE h)‖ₑ ≤
    ENNReal.ofReal (C * (1 + nm h) ^ r)
def CongruenceSubgroupWeakApproximation : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (T : Finset (Pl k)) (M : (Ad k)ˣ), IsClopen {g : G k n | Cong T M g} ∧ Cong T M (1 : G k n) ∧
  ∀ g : G k n, (∃ γ, Cong T M (rat γ * g)) ∧ (Cong T M g → Cong T M g⁻¹ ∧ ∀ h, Cong T M h → Cong T M (g * h))
def St_ap : Prop := ∀ (ι V : Type) [Countable ι] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (c : ι → ℂ)
  (l : ι → V →ₗ[ℝ] ℝ) (l₀ : V →ₗ[ℝ] ℝ), Summable c → (∀ x, ∑' i, c i * exp (l i x * I) = 0) → ∑' i, (if l i = l₀ then c i else 0) = 0
def WhittakerSumNonvanishing : Prop := ∀ (k : Type) [Field k] [NumberField k] (T : Finset (Pl k)) (m : ℕ) (W : G k (m + 1) → ℂ) (a : G k m → ℂ), Fam T 1 W → IsWhittakerTypeWeight T 1 a →
  (∀ g, Summable fun γ : RationalUnipotentCosets k m => W (up m.le_succ (rat γ.out) * g) * a (rat γ.out)) → uw a W = 0 → ∀ g, W g * a 1 = 0

end GeneralLinearForms.ConverseTheoremPreliminaries
