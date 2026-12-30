import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.Defs

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

def St_chr : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k), ∃ ρ, Chr (fun x : v.adicCompletion k => psi (ev v x)) ρ
def St_stab : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (H : Type) [Group H]
  (j : GL (Fin n) (v.adicCompletion k) →* H) (Φ : H → ℂ) χ ρ (t : v.adicCompletion k) (Λ Λ' : Set (Mx n (v.adicCompletion k))) (C : ℝ), Chr χ ρ → t ≠ 0 → ‖t‖ < 1 →
  HasLevelAlong v j t Φ → (∀ h, ‖Φ h‖ ≤ C) → Big t ρ Λ → Big t ρ Λ' → ∀ (β : Mx n (v.adicCompletion k) → ℂ), (∃ B, ∀ x, ‖β x‖ ≤ B) → Measurable β →
  (∀ x, ∀ κ ∈ PrincipalCongruenceSubgroup₉ v n t, β (of.symm (of x * κ.val)) = β x) → ∀ g, LocalMatrixIntegral μ j (fun x => TruncatedTraceCharacter χ Λ x * β x) Φ g = LocalMatrixIntegral μ j (fun x => TruncatedTraceCharacter χ Λ' x * β x) Φ g
def St_ball : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) χ ρ (t : v.adicCompletion k) (R : ℝ), Chr χ ρ → ‖t‖ ≤ 1 → 0 < R →
  TruncatedTraceCharacter χ {x : Mx n (v.adicCompletion k) | ‖x‖ ≤ R} ∈ TsF (v.adicCompletion k) n ∧ (ρ ≤ ‖t‖ * R → Big t ρ {x : Mx n (v.adicCompletion k) | ‖x‖ ≤ R}) ∧
  (‖t‖ * R ≤ ρ → ∀ κ ∈ PrincipalCongruenceSubgroup₉ v n t, ∀ x, TruncatedTraceCharacter χ {x : Mx n (v.adicCompletion k) | ‖x‖ ≤ R} (of.symm (κ.val * of x)) = TruncatedTraceCharacter χ {x | ‖x‖ ≤ R} x ∧
    TruncatedTraceCharacter χ {x : Mx n (v.adicCompletion k) | ‖x‖ ≤ R} (of.symm (of x * κ.val)) = TruncatedTraceCharacter χ {x | ‖x‖ ≤ R} x)
def St_conj : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (H : Type) [Group H]
  (j : GL (Fin n) (v.adicCompletion k) →* H) (Φ : H → ℂ) χ ρ (t : v.adicCompletion k) (C : ℝ) (h : GL (Fin n) (v.adicCompletion k)), Chr χ ρ → t ≠ 0 →
  HasLevelAlong v j t Φ → (∀ h, ‖Φ h‖ ≤ C) → ∀ᶠ R : ℝ in atTop, ∀ (e : ℤ) g,
    LocalMatrixIntegral μ j (restrictToDetValuation e (TruncatedTraceCharacter χ {x | ‖x‖ ≤ R})) (fun g => Φ (g * j h)) g = LocalMatrixIntegral μ j (restrictToDetValuation e (TruncatedTraceCharacter χ {x | ‖x‖ ≤ R})) Φ (g * j h)
def TruncatedZetaOperatorStability : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (H : Type) [Group H]
  (j : GL (Fin n) (v.adicCompletion k) →* H) (Φ : H → ℂ) χ ρ (t : v.adicCompletion k) (C R R' : ℝ), Chr χ ρ → t ≠ 0 → ‖t‖ < 1 →
  HasLevelAlong v j t Φ → (∀ h, ‖Φ h‖ ≤ C) → ρ ≤ ‖t‖ * R → ρ ≤ ‖t‖ * R' → ∀ (e : ℤ) g,
    LocalMatrixIntegral μ j (restrictToDetValuation e (TruncatedTraceCharacter χ {x | ‖x‖ ≤ R})) Φ g = LocalMatrixIntegral μ j (restrictToDetValuation e (TruncatedTraceCharacter χ {x | ‖x‖ ≤ R'})) Φ g
def TruncatedOperatorFiniteSum : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (t : v.adicCompletion k) (e : ℤ), t ≠ 0 →
  ∀ Ψ ∈ TsF (v.adicCompletion k) n, ∃ m : GL (Fin n) (v.adicCompletion k) →₀ ℂ, (∀ y ∈ m.support, Valued.v y.val.det = WithZero.exp (-e)) ∧
    ∀ (H : Type) [Group H] (j : GL (Fin n) (v.adicCompletion k) →* H) (Φ : H → ℂ), HasLevelAlong v j t Φ → ∀ g, LocalMatrixIntegral μ j (restrictToDetValuation e Ψ) Φ g = m.sum fun y c => c * Φ (g * j y)
def IntegralOperatorLevel : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (t : v.adicCompletion k) (H : Type) [Group H]
  (j : GL (Fin n) (v.adicCompletion k) →* H) (Φ : H → ℂ) (Ψ : Mx n (v.adicCompletion k) → ℂ), ‖t‖ ≤ 1 → (∀ κ ∈ PrincipalCongruenceSubgroup₉ v n t, ∀ x, Ψ (of.symm (κ.val * of x)) = Ψ x) → HasLevelAlong v j t (LocalMatrixIntegral μ j Ψ Φ)
def St_ser : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (H : Type) [Group H]
  (j : GL (Fin n) (v.adicCompletion k) →* H) (Φ : H → ℂ) (t : v.adicCompletion k) (C : ℝ), t ≠ 0 → HasLevelAlong v j t Φ → (∀ h, ‖Φ h‖ ≤ C) → ∀ Ψ ∈ TsF (v.adicCompletion k) n,
  (∃ e₀ : ℤ, ∀ e < e₀, restrictToDetValuation e Ψ = 0) ∧ ∀ (s : ℂ) g, ((n : ℝ) + 1) / 2 ≤ s.re →
    HasSum (fun e : ℤ => exp (-(s - (n + 1) / 2) * e * Real.log (q v)) * LocalMatrixIntegral μ j (restrictToDetValuation e Ψ) Φ g) (LocalGodementJacquetZeta μ j Ψ Φ s g)
def CommutingJointEigenvector : Prop := ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V] (ι : Type) (T : ι → Module.End ℂ V),
  (∀ a b, Commute (T a) (T b)) → ∃ x : V, x ≠ 0 ∧ ∃ c : ι → ℂ, ∀ a, T a x = c a • x
def LevelIffLocalLevel : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (M : (Ad k)ˣ) (φ : G k n → ℂ), Lev {v} M φ ↔ HasLevelAlong v (finitePlaceEmbedding v) (pv v M.val) φ

end GeneralLinearForms.LocalZetaFunction
