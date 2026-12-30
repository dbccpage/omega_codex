import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.InvariantMeasure.FinitelyManyClasses
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.DeterminantSlices.TranslationInvariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.OpenFinitePart
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.Proofs₂.EulerFactorisationIwasawaSplitting GeneralLinearForms.Proofs₂.LogDeterminantNearIdentity GeneralLinearForms.Proofs₂.NearIdentityTestVectors

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem uni_rat (γ : GL (Fin m) k) (h : Uni γ) : Uni (rat γ : G k m) := fun a b hab => by
  have : (rat γ : G k m).val a b = algebraMap k (Ad k) (γ.val a b) := rfl
  rw [this, h a b hab]
  split_ifs <;> simp

theorem rinv [AdeleTopologyProperties k] (hright : St_right) (hm : St_mat) (G₀ : G k m → ℂ) (hG : Measurable G₀) (hZ : IsInvariantUnipotentTrivialColumns 0 G₀) (y : G k m) :
    (Integrable (fun g => G₀ (g * y)) (qm k m 0) ↔ Integrable G₀ (qm k m 0)) ∧ ∫ g, G₀ (g * y) ∂qm k m 0 = ∫ g, G₀ g ∂qm k m 0 := by
  have h := GeneralLinearForms.Proofs₂.SliceTranslationInvariance.main (G k m) (G k m) (qm k m 0) (qm k m 0) (fun g => G₀ (g * y)) G₀ 1 one_pos
    (hG.comp (continuous_id.mul continuous_const).measurable) hG (fun h hh _ => by
      rw [ENNReal.ofReal_one, one_mul]
      exact (hright k m 0 (fun g => h (G₀ g)) (hh.comp hG) (fun γ g hγ => by
        show h (G₀ (rat γ * g)) = h (G₀ g)
        rw [hZ _ g (((hm _ m).z0 _).2.1.1 (uni_rat γ (((hm _ m).z0 γ).1.2 hγ)))])).1 y)
  exact ⟨h.1, by simpa using h.2⟩

theorem mem_tr (hc : AdelicGLComponentProperties k m) (M : (Ad k)ˣ) (κ g : G k m) (hκ : Near Set.univ 0 1 κ) : g ∈ FinitePartPreimage (D M κ) ↔ g * κ⁻¹ ∈ FinitePartPreimage (D M 1) := by
  have e : fin (g * κ⁻¹) = fin g * κ⁻¹ := by rw [fin_mul hc, fin_id hc κ⁻¹ (by rw [map_inv, infinite_component_eq_one_of_near_zero hκ, inv_one])]
  show fin g ∈ D M κ ↔ fin (g * κ⁻¹) ∈ D M 1
  rw [e]
  constructor
  · rintro ⟨y, σ, hy, hy1, hσ, e'⟩
    exact ⟨y, κ * σ * κ⁻¹, hy, hy1, normal hc hκ hσ, by rw [e']; group⟩
  · rintro ⟨y, σ, hy, hy1, hσ, e'⟩
    have hn := normal hc (near_inv hc hκ) hσ
    rw [inv_inv] at hn
    have e2 : fin g = y * 1 * σ * κ := by rw [← e']; group
    exact ⟨y, κ⁻¹ * σ * κ, hy, hy1, hn, by rw [e2]; group⟩

end GeneralLinearForms.Proofs₂.OpenFinitePart
