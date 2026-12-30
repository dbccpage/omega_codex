import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.RankInduction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

section
variable {K : Type} [NormedField K] {n : ℕ}
structure Lc2 (Kp : ∀ n, Subgroup (GL (Fin n) K)) : Prop where
  dg : ∀ n (t : Fin n → Kˣ), (∀ i, ‖(t i).val‖ = 1) → dg t ∈ Kp n
  perm : ∀ n (σ : Equiv.Perm (Fin n)) (g : GL (Fin n) K), g.val = σ.permMatrix K → g ∈ Kp n
  up : ∀ n, ∀ κ ∈ Kp n, up n.le_succ κ ∈ Kp (n + 1)
  nt : ∃ a : K, 1 < ‖a‖
def dh (t : Fin n → Kˣ) : ℝ := ∏ i : Fin n, ‖(t i).val‖ ^ (((n : ℝ) - 1) / 2 - i.val)
def IsIwasawaHalfModulus (J : Subgroup (GL (Fin n) K)) (D : GL (Fin n) K → ℝ) : Prop := Continuous D ∧
  ∀ (y : GL (Fin n) K) (t : Fin n → Kˣ), ∀ κ ∈ J, Uni y → D (y * dg t * κ) = dh t
def HarishChandraXi₄ (D : GL (Fin n) K → ℝ) (ν : Measure (GL (Fin n) K)) (g : GL (Fin n) K) : ℝ := ∫ κ, D (κ * g) ∂ν
def mn (g : GL (Fin n) K) (i : Fin n) (s : Fin i → Fin n) : K := (g.val.submatrix (fun a : Fin i => ⟨n - i + a, by omega⟩) s).det
def bt (g : GL (Fin n) K) : ℝ := ∏ i : Fin n, ‖mn g i (Fin.castLE i.2.le)‖
end
section
variable {k : Type} [Field k] [NumberField k] {n : ℕ} (v : Pl k)
def XiB (ψ : G k n → ℂ) : Prop := IsOpen {x | ∀ g, ψ (g * finitePlaceEmbedding v x) = ψ g} ∧ ∀ D ν (l : (G k n → ℂ) →ₗ[ℂ] ℂ), IsIwasawaHalfModulus (KO v n) D → IsHaarProbabilityOn (KO v n) ν →
  IsOpen {x : GL (Fin n) (v.adicCompletion k) | ∀ h : GL (Fin n) (v.adicCompletion k), l (fun g => ψ (g * finitePlaceEmbedding v (x * h))) = l fun g => ψ (g * finitePlaceEmbedding v h)} →
    ∃ C, ∀ h, ‖l fun g => ψ (g * finitePlaceEmbedding v h)‖ ≤ C * HarishChandraXi₄ D ν h
end

def St_lc2 : Prop := Lc2 OO ∧ ∀ (k : Type) [Field k] [NumberField k] (v : Pl k), Lc2 (KO v)
def St_inv : Prop := ∀ (K : Type) [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] (μ : Measure K) Kp Ts, Lc μ Kp Ts → Lc2 Kp → ∀ n ν (F : GL (Fin n) K → ℝ≥0∞), IsHaarProbabilityOn (Kp n) ν → Measurable F →
  (∀ (y : GL (Fin n) K) (t : Fin n → Kˣ) (g : GL (Fin n) K), Uni y → F (y * dg t * g) = ENNReal.ofReal (dh t ^ 2) * F g) →
  ∀ g : GL (Fin n) K, ∫⁻ κ, F (κ * g) ∂ν = ∫⁻ κ, F κ ∂ν
def St_prob : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ), 0 < n → ∃ μ : Measure (G k n ⧸ RationalTimesCentre k n), IsProbabilityMeasure μ ∧ SMulInvariantMeasure (G k n) _ μ
def St_coef : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (ψ : G k n → ℂ) (μ : Measure (G k n ⧸ RationalTimesCentre k n)), IsCuspForm ψ → IsProbabilityMeasure μ →
  SMulInvariantMeasure (G k n) _ μ → ∃ l : (G k n → ℂ) →ₗ[ℂ] ℂ, (∀ h : G k n, l (fun g => ψ (g * h)) = ∫ y, ψ (y.out⁻¹ * h) * star (ψ y.out⁻¹) ∂μ) ∧
    Continuous (fun h : G k n => l fun g => ψ (g * h)) ∧ ∀ x : G k n, (∀ g, ψ (g * x) = ψ g) → ∀ h : G k n,
      l (fun g => ψ (g * (x * h))) = l fun g => ψ (g * h)

end GeneralLinearForms.GodementJacquet
