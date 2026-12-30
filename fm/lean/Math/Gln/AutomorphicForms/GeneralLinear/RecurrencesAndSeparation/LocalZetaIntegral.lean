import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.WhittakerRecurrences
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.RationalFunction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.RecurrencesAndSeparation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

open GeneralLinearForms.LocalZetaFunction
section
variable {k : Type} [Field k] [NumberField k] (v : Pl k) {n : ℕ}
def IsBoundedWhittakerType (Λ : GL (Fin n) (v.adicCompletion k) → ℂ) : Prop := (∀ y g, Uni y → Λ (y * g) = psi (ev v (sup 0 y)) * Λ g) ∧ ∃ C, ∀ g, ‖Λ g‖ ≤ C
def AveragesToDiagonalUnitFixed (t : (v.adicCompletion k)) (ν : GL (Fin n) (v.adicCompletion k) →₀ ℂ) : Prop := ∀ Λ, HasLevelAlong v (MonoidHom.id _) t Λ → ∀ u : (v.adicCompletion k)ˣ, Valued.v u.val = 1 →
  ∀ g, act ν Λ (g * blockScalarDiagonal 1 u) = act ν Λ g
def IsFiniteSumOfRaySeries (ϖ : (v.adicCompletion k)ˣ) (t : (v.adicCompletion k)) (𝓘 : (GL (Fin n) (v.adicCompletion k) → ℂ) → ℂ → ℂ) : Prop := ∃ (N : ℕ) (m : Fin N → ℤ) (ν : Fin N → GL (Fin n) (v.adicCompletion k) →₀ ℂ)
  (N' : ℕ) (m' : Fin N' → ℤ) (ν' : Fin N' → GL (Fin n) (v.adicCompletion k) →₀ ℂ) (σ : ℝ), (∀ i, AveragesToDiagonalUnitFixed v t (ν i)) ∧ ∀ Λ, IsBoundedWhittakerType v Λ → HasLevelAlong v (MonoidHom.id _) t Λ → ∀ s : ℂ, σ < s.re →
    𝓘 Λ s = ∑ i, qs v s ^ m i * ∑' j : ℕ, qs v s ^ j * (√(q v) ^ (j * (n - 1)) * act (ν i) Λ (blockScalarDiagonal 1 (ϖ ^ j))) + ∑ i, qs v s ^ m' i * act (ν' i) Λ 1
def Gd (θ : (Fin n → (v.adicCompletion k)) → ℂ) : Prop := IsLocallyConstant θ ∧ HasCompactSupport θ ∧ ∃ r : ℝ, 0 < r ∧ ∀ d, θ d ≠ 0 → ∀ i, i.val ≠ 0 → r ≤ ‖d i‖
variable {v}
def TorusZetaIntegral (μ : Measure (v.adicCompletion k)) (θ : (Fin n → (v.adicCompletion k)) → ℂ) (Λ : GL (Fin n) (v.adicCompletion k) → ℂ) (s : ℂ) : ℂ :=
  ∫ d, (if h : ∀ i, d i ≠ 0 then Λ (dg fun i => Units.mk0 (d i) (h i)) else 0) * θ d * ∏ i : Fin n, exp ((s - (n + 1) / 2 + i.val) * Real.log ‖d i‖) ∂Measure.pi fun _ => μ
def TriangularZetaIntegral₂ (μ : Measure (v.adicCompletion k)) (Θ : (Tri n → (v.adicCompletion k)) → ℂ) (Λ : GL (Fin n) (v.adicCompletion k) → ℂ) (s : ℂ) : ℂ :=
  ∫ b, ex0 Λ (of.symm (tri b)) * Θ b * ∏ i : Fin n, exp ((s - (n + 1) / 2 + i.val) * Real.log ‖b (dgT i)‖) ∂Measure.pi fun _ => μ
def PsU (n : ℕ) (t : (v.adicCompletion k)) : Mx n (v.adicCompletion k) → ℂ := fun x => if ∀ a b, ‖x a b - (if a = b ∧ a.val ≠ 0 then 1 else 0)‖ ≤ if a.val = 0 then 1 else ‖t‖ then 1 else 0
end

def RaySeriesSumClosure : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) ϖ (t : (v.adicCompletion k)), IsFiniteSumOfRaySeries v (n := n) ϖ t (fun _ _ => 0) ∧
  (∀ 𝓘 𝓘', IsFiniteSumOfRaySeries v (n := n) ϖ t 𝓘 → IsFiniteSumOfRaySeries v ϖ t 𝓘' → IsFiniteSumOfRaySeries v ϖ t fun Λ s => 𝓘 Λ s + 𝓘' Λ s) ∧ (∀ 𝓘 (c : ℂ) (m : ℤ), IsFiniteSumOfRaySeries v (n := n) ϖ t 𝓘 → IsFiniteSumOfRaySeries v ϖ t fun Λ s => c * qs v s ^ m * 𝓘 Λ s) ∧
  (∀ 𝓘, ∀ κ ∈ KO v n, IsFiniteSumOfRaySeries v ϖ t 𝓘 → IsFiniteSumOfRaySeries v ϖ t fun Λ s => 𝓘 (fun g => Λ (g * κ)) s) ∧
  ∀ (𝓘 𝓘' : (GL (Fin n) (v.adicCompletion k) → ℂ) → ℂ → ℂ) (σ : ℝ), (∀ Λ, IsBoundedWhittakerType v Λ → HasLevelAlong v (MonoidHom.id _) t Λ → ∀ s : ℂ, σ < s.re → 𝓘' Λ s = 𝓘 Λ s) → IsFiniteSumOfRaySeries v (n := n) ϖ t 𝓘 → IsFiniteSumOfRaySeries v ϖ t 𝓘'
def PartialFourierSchwartzBruhat : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (ι κ : Type) [Fintype ι] [Fintype κ] (Θ : (ι → (v.adicCompletion k)) × (κ → (v.adicCompletion k)) → ℂ), IsLocallyConstant Θ → HasCompactSupport Θ →
  IsLocallyConstant (fun p : (ι → (v.adicCompletion k)) × (κ → (v.adicCompletion k)) => ∫ o, Θ (p.1, o) * psi (ev v (∑ j, o j * p.2 j)) ∂Measure.pi fun _ => μ) ∧
  HasCompactSupport fun p : (ι → (v.adicCompletion k)) × (κ → (v.adicCompletion k)) => ∫ o, Θ (p.1, o) * psi (ev v (∑ j, o j * p.2 j)) ∂Measure.pi fun _ => μ
def ZetaIntegralFiniteDecomposition : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (n : ℕ) (t : (v.adicCompletion k)), t ≠ 0 → ∀ Ψ ∈ TsF (v.adicCompletion k) n, ∃ (N : ℕ) (κ : Fin N → GL (Fin n) (v.adicCompletion k)) (Θ : Fin N → (Tri n → (v.adicCompletion k)) → ℂ),
  (∀ i, κ i ∈ KO v n ∧ IsLocallyConstant (Θ i) ∧ HasCompactSupport (Θ i)) ∧ ∀ Λ, (∃ C, ∀ g, ‖Λ g‖ ≤ C) → HasLevelAlong v (MonoidHom.id _) t Λ → ∀ s : ℂ, ((n : ℝ) + 1) / 2 ≤ s.re →
    LocalGodementJacquetZeta μ (MonoidHom.id _) Ψ Λ s 1 = ∑ i, TriangularZetaIntegral₂ μ (Θ i) (fun g => Λ (g * κ i)) s
def ZetaIntegralUnipotentReduction : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (n : ℕ) (t : (v.adicCompletion k)) (Θ : (Tri n → (v.adicCompletion k)) → ℂ), t ≠ 0 → IsLocallyConstant Θ → HasCompactSupport Θ → ∃ θ, Gd v θ ∧
  ∀ Λ, IsBoundedWhittakerType v Λ → HasLevelAlong v (MonoidHom.id _) t Λ → ∀ s : ℂ, ((n : ℝ) + 1) / 2 ≤ s.re → TriangularZetaIntegral₂ μ Θ Λ s = TorusZetaIntegral μ θ Λ s
def TorusIntegralRaySeries : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (n : ℕ) ϖ (t : (v.adicCompletion k)) θ, 0 < n → Unif v ϖ → t ≠ 0 → Gd v θ → IsFiniteSumOfRaySeries v (n := n) ϖ t (TorusZetaIntegral μ θ)
def LocalZetaIntegralRaySeries : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (n : ℕ) ϖ (t : (v.adicCompletion k)), 0 < n → Unif v ϖ → t ≠ 0 → ∀ Ψ ∈ TsF (v.adicCompletion k) n, IsFiniteSumOfRaySeries v ϖ t fun Λ s => LocalGodementJacquetZeta μ (MonoidHom.id _) Ψ Λ s 1
def ZetaIntegralRightTranslate : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (n : ℕ) (H : Type) [Group H] (j : GL (Fin n) (v.adicCompletion k) →* H) (Φ : H → ℂ) (h : GL (Fin n) (v.adicCompletion k)) (e : ℤ), Valued.v h.val.det = WithZero.exp (-e) →
  ∀ Ψ ∈ TsF (v.adicCompletion k) n, lt h⁻¹ Ψ ∈ TsF (v.adicCompletion k) n ∧ ∀ s g, LocalGodementJacquetZeta μ j Ψ Φ s (g * j h) = (√(q v) : ℂ) ^ (e * (n - 1)) * qs v s ^ (-e) * LocalGodementJacquetZeta μ j (lt h⁻¹ Ψ) Φ s g
def WhittakerZetaIntegralRaySeries : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (f : Form k) φ ϖ g₀, Unif v ϖ → InCuspidalClass f φ → ∀ Ψ ∈ TsF (v.adicCompletion k) f.n,
  ∃ (y : G k f.n) (N : ℕ) (m : Fin N → ℤ) (φ' : Fin N → G k f.n → ℂ) (N' : ℕ) (m' : Fin N' → ℤ) (c' : Fin N' → ℂ) (σ : ℝ), gv v y = 1 ∧ (∀ i, φ' i ∈ spn {v} φ ∧ IsFixedByDiagonalUnits v (φ' i)) ∧
    ∀ s : ℂ, σ < s.re → LocalGodementJacquetZeta μ (finitePlaceEmbedding v) Ψ (co 1 0 φ) s g₀ = ∑ i, qs v s ^ m i * ∑' j : ℕ, qs v s ^ j * sq v 1 ϖ (φ' i) y j + ∑ i, c' i * qs v s ^ m' i
def ZetaIntegralWhittakerExpansion : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (f : Form k) φ, InCuspidalClass f φ → ∀ Ψ ∈ TsF (v.adicCompletion k) f.n,
  ∃ (N : ℕ) (g : Fin N → G k f.n) (e : Fin N → G k f.n → ℂ), (∀ r, e r ∈ spn {v} φ) ∧ ∀ (s : ℂ) x, ((f.n : ℝ) + 1) / 2 ≤ s.re →
    LocalGodementJacquetZeta μ (finitePlaceEmbedding v) Ψ φ s x = ∑ r, LocalGodementJacquetZeta μ (finitePlaceEmbedding v) Ψ (co 1 0 φ) s (g r) * e r x

end GeneralLinearForms.RecurrencesAndSeparation
