import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.SimpleSupercuspidalTypes
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.NeighbourhoodVolume.FinitePlaceNets
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.Factorization.MaximalCompact

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalAdditiveCharacterLevel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries

variable {k : Type} [Field k] [NumberField k]

theorem lt_one_iff (hB : AdeleComponentProperties k) (v : Pl k) (x : v.adicCompletion k) : ‖x‖ < 1 ↔ Valued.v x < 1 := by
  have h := ((hB.nrm v (1 : v.adicCompletion k)).2.2 x).1
  rw [norm_one, map_one] at h
  rw [← not_le, ← not_le, h]

theorem characterLevel_at (hB : AdeleComponentProperties k) (D : (Ad k)ˣ) (hD : IsDif D) (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) (hϖ : Unif v ϖ) :
    HasAddCharConductorMaximalIdeal v (Units.map (pv v : Ad k →* v.adicCompletion k) D * ϖ⁻¹) := by
  have key : ∀ y : v.adicCompletion k,
      ev v ((Units.map (pv v : Ad k →* v.adicCompletion k) D * ϖ⁻¹ : (v.adicCompletion k)ˣ).val * y) =
        D.val * ev v ((ϖ⁻¹).val * y) := by
    intro y
    rw [GeneralLinearForms.Proofs₂.MirabolicFactorization.ev_mul hB, Units.val_mul, mul_assoc]; rfl
  have hϖ1 : ‖ϖ.val‖ < 1 := by
    rw [lt_one_iff hB, hϖ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  have hϖ0 : 0 < ‖ϖ.val‖ := norm_pos_iff.2 ϖ.ne_zero
  refine ⟨fun x hx => ?_, ?_⟩
  · have hx' : ‖x‖ ≤ ‖ϖ.val‖ := GeneralLinearForms.Proofs₂.NeighbourhoodVolumeLowerBound.le_unif hB v ϖ hϖ x ((lt_one_iff hB v x).1 hx)
    have hy : ‖(ϖ⁻¹).val * x‖ ≤ 1 := by
      rw [norm_mul, Units.val_inv_eq_inv_val, norm_inv, inv_mul_le_iff₀ hϖ0, mul_one]
      exact hx'
    have h1 := (hD.2.2 v ((ϖ⁻¹).val * x)).2 hy 1 (by rw [norm_one])
    rw [mul_one] at h1
    rw [key]
    exact h1
  · by_contra hc
    simp only [not_exists, not_and, not_not] at hc
    have h1 : ∀ x : v.adicCompletion k, ‖x‖ ≤ 1 → psi (D.val * ev v ((ϖ⁻¹).val * x)) = 1 := fun x hx => by
      rw [← key]; exact hc x hx
    have h2 := (hD.2.2 v (ϖ⁻¹).val).1 h1
    rw [Units.val_inv_eq_inv_val, norm_inv] at h2
    have h3 : 1 < ‖ϖ.val‖⁻¹ := (one_lt_inv₀ hϖ0).2 hϖ1
    linarith

theorem lvs (hB : AdeleComponentProperties k) (hd : ∃ D : (Ad k)ˣ, IsDif D) : ∃ δ ϖ : ∀ v : Pl k, (v.adicCompletion k)ˣ, Lvs δ ϖ := by
  obtain ⟨D, hD⟩ := hd
  choose ϖ hϖ using fun v : Pl k => GeneralLinearForms.Proofs₂.UniformiserCompatibilityProof.unif_exists v
  exact ⟨fun v => Units.map (pv v : Ad k →* v.adicCompletion k) D * (ϖ v)⁻¹, ϖ,
    fun v => ⟨characterLevel_at hB D hD v (ϖ v) (hϖ v), hϖ v⟩⟩

theorem main : St_base → ExistsLocalLevelsAndUniformisers := fun hb k _ _ => lvs (hb.bas k) (hb.dif k)

end GeneralLinearForms.Proofs₂.LocalAdditiveCharacterLevel
