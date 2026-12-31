import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.LocalGroups.FiniteIndexMean
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.ZetaIntegral.CompactSupportIntegrable

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.LocalIwasawaIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_kl GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc GeneralLinearForms.Proofs₂.SchwartzBruhatInvariance GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_avg GeneralLinearForms.Proofs₂.WhittakerZetaIntegral₂ GeneralLinearForms.Proofs₂.ClassAdmissibilityAction

theorem nu_avg {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [MeasurableSpace Γ] [BorelSpace Γ] (ν : Measure Γ) [IsProbabilityMeasure ν] (J : Subgroup Γ) (hae : ∀ᵐ κ ∂ν, κ ∈ J)
    (hinv : ∀ κ ∈ J, ν.map (· * κ) = ν) (ε : Γ →₀ ℂ) (εs : ∀ y ∈ ε.support, y ∈ J) (ε1 : ∀ (F : Γ → ℂ) g, (∀ y ∈ J, F (g * y) = F g) → act ε F g = F g)
    (φ : Γ → ℂ) (hφ : Integrable φ ν) (hK : ∀ κ ∈ J, ∀ g, act ε φ (g * κ) = act ε φ g) : ∫ κ, φ κ ∂ν = act ε φ 1 := by
  have tr : ∀ y ∈ J, ∫ κ, φ (κ * y) ∂ν = ∫ κ, φ κ ∂ν ∧ Integrable (fun κ => φ (κ * y)) ν := fun y hy => by
    have me := (Homeomorph.mulRight y).measurableEmbedding
    have h1 := me.integral_map (μ := ν) φ
    have e : ν.map (Homeomorph.mulRight y) = ν := hinv y hy
    rw [e] at h1
    refine ⟨h1.symm, ?_⟩
    have h2 := (me.integrable_map_iff (μ := ν) (g := φ)).1 (by rw [e]; exact hφ)
    exact h2
  have s1 : ∑ y ∈ ε.support, ε y = 1 := by
    have := ε1 (fun _ => 1) 1 (fun _ _ => rfl)
    simpa [act, Finsupp.sum] using this
  have a1 : ∫ κ, act ε φ κ ∂ν = ∫ κ, φ κ ∂ν := by
    unfold act Finsupp.sum
    rw [integral_finset_sum _ fun y hy => (tr y (εs y hy)).2.const_mul _]
    simp only [integral_const_mul]
    rw [Finset.sum_congr rfl fun y hy => by rw [(tr y (εs y hy)).1], ← Finset.sum_mul, s1, one_mul]
  have a2 : ∫ κ, act ε φ κ ∂ν = act ε φ 1 := by
    have : ∀ᵐ κ ∂ν, act ε φ κ = act ε φ 1 := hae.mono fun κ hκ => by
      have := hK κ hκ 1
      rwa [one_mul] at this
    rw [integral_congr_ae this]; simp
  rw [← a1, a2]

end GeneralLinearForms.Proofs₂.LocalIwasawaIntegral
