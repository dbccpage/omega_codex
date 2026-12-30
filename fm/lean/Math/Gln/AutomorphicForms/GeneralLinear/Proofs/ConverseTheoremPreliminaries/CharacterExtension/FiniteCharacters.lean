import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.IdeleClassCharacters
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Approximation.RankOneComponents
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.SameField.CharactersOfDeterminant

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IdeleClassCharacterCuspForm
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries

theorem main : St_base → IdeleClassCharacterIsCuspForm := by
  intro hB k _ _ χ hχ
  have hp := hB.uniformiserAndDetCompatibility₂
  have hb := hB.bas k
  let φ : G k 1 →* ℂ := GeneralLinearForms.Proofs₂.AdelicWeakApproximation.ph χ
  have hφ : ∀ g, φ g = χ (GeneralLinearGroup.det g) := fun g => rfl
  have hφ1 : ∀ z : (Ad k)ˣ, φ (blockScalarDiagonal 1 z) = χ z := fun z => by rw [hφ, GeneralLinearForms.Proofs₂.TwistCentralCharacter.det_dia_one₃]
  have hrat : ∀ γ : GL (Fin 1) k, φ (GeneralLinearGroup.map (algebraMap k (Ad k)) γ) = 1 := fun γ => by
    rw [hφ, Matrix.GeneralLinearGroup.map_det]; exact hχ.triv _
  have hcusp : IsCuspForm (φ : G k 1 → ℂ) := {
    cont := hχ.cont.comp Matrix.GeneralLinearGroup.continuous_det
    inv := fun γ g => by rw [map_mul, hrat, one_mul]
    cen := fun z => ⟨χ z, fun g => by rw [map_mul, hφ1]⟩
    bdd := ⟨1, fun g => (hχ.abs _).le⟩
    cusp := fun i hi hin => by omega
    ne := fun h => by
      have := congrFun h 1
      simp at this }
  refine ⟨hcusp, fun v e he => ?_⟩
  have hj : ∀ (t : (v.adicCompletion k)ˣ) (j : ℤ), Valued.v t.val = WithZero.exp (-j) →
      φ (finitePlaceEmbedding v (blockScalarDiagonal 1 t)) = e ^ j := fun t j h => he t j h
  have hko : ∀ h ∈ KO v 1, φ (finitePlaceEmbedding v h) = 1 := by
    intro h hh
    rw [← GeneralLinearForms.Proofs₂.TwistCentralCharacter.dia_one_det_eq_self h, hj _ 0 (GeneralLinearForms.Proofs₂.L_c69.valuation_det_integralGL hb v h hh), zpow_zero]
  have hKOinv : ∀ h ∈ KO v 1, ∀ g, φ (g * finitePlaceEmbedding v h) = φ g := fun h hh g => by
    rw [map_mul, hko h hh, mul_one]
  show Sat v (φ : G k 1 → ℂ) {e}
  refine ⟨Multiset.card_singleton _, hKOinv, fun ϖ' h' i hi g => ?_⟩
  have h6 := (hp k 1 v).2.2.2.2.2 φ ϖ' hKOinv g
  interval_cases i
  · rw [h6.2]; simp [Multiset.esymm]
  · rw [h6.1, map_mul, hj ϖ' 1 h', zpow_one]
    simp [Multiset.esymm, Multiset.powersetCard_one, mul_comm]

end GeneralLinearForms.Proofs₂.IdeleClassCharacterCuspForm
