import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.TemperedLift.ComplexParameter
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.QuadraticCharacter
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.VectorWithLevel

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TemperedLiftTheorem
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.Proofs₂.TemperedLiftComplexParameter
open GeneralLinearForms.Proofs₂.ParameterBaseChange (ev_of)

theorem main : QuadraticCMExtensionExists → TotallyRealArchimedeanIdentification → TotallyComplexArchimedeanIdentification → AdelicAnalysis.AdelesLocallyCompact → St_sd → ArchimedeanParameters.St_pi → CMQuadraticCharacterExists → ExistsCMCharacterOfWeights → InductionPlaceByPlaceComparison → TotallyRealRankOneCharacter → RealInfinitesimalCharacterUnique → ArchimedeanModels.PrincipalSeriesModelExists → ArchimedeanParameters.St_cs → WhittakerAtOneNonvanishing → WhittakerExponentBound.St_cS → RankinSelbergIntegrals.SatakeTheoryBasicProperties → ArchimedeanParameters.St_th := by
  intro hFi hR hC hadl hsd hpi heta hchl hIC _ _ hmod hcs hnz hcS hapi f0 fA fL F _ _ _ l hl
  obtain ⟨K, _, _, _, _, _, _, hfin⟩ := hFi F
  have : AdeleTopologyProperties F := hadl F
  have : AdeleTopologyProperties K := hadl K
  obtain ⟨A, hA⟩ := hR F
  obtain ⟨A', _⟩ := hC K
  obtain ⟨⟨μ, hμ⟩, ⟨μ', hμ'⟩⟩ := hsd
  have hj : ∀ (n : ℕ) (τ : F →+* ℂ) (e : (InfinitePlace.mk τ).Completion ≃+* ℝ), (jA A τ : GL (Fin n) ℝ →* G F n) = infinitePlaceEmbedding _ e := fun n τ e => (hA n τ).2 e
  obtain ⟨π, t, hP⟩ := hpi f0 fA fL F K A A' μ μ' hμ hμ' hfin
  obtain ⟨T₀, η, κ, hOdd, hQ, hLη⟩ := heta f0 fA fL F K A A' μ μ' hμ hμ' hfin hj
  obtain ⟨χ, _, _, hχT, hχL⟩ := hchl K A' μ' (fun w => (l (π.symm w) : ℤ)) hμ'
  have hfinB : {w : Pl K | ¬ ∃ a, Sat w χ.φ a ∧ ∀ z ∈ a, ‖z‖ = 1}.Finite := hχT
  let b : Sys K := fun w => if e : ∃ a, Sat w χ.φ a ∧ ∀ z ∈ a, ‖z‖ = 1 then e.choose else 0
  have hb : ∀ w ∉ hfinB.toFinset, Sat w χ.φ (b w) ∧ ∀ z ∈ b w, ‖z‖ = 1 := by
    intro w hw
    have e : ∃ a, Sat w χ.φ a ∧ ∀ z ∈ a, ‖z‖ = 1 := by
      by_contra hn; exact hw (hfinB.mem_toFinset.2 hn)
    simp only [b, dif_pos e]; exact e.choose_spec
  obtain ⟨M, N, V, T, V', T', fd, fd', _, _, _, _, _, _, hB, hOv, hN, h6, h6', hS, hS'⟩ := hcS F K 2 ∅ hfinB.toFinset Nat.prime_two
  have hb' : ∀ w ∉ V' ∪ T', Sat w χ.φ (b w) ∧ ∀ z ∈ b w, ‖z‖ = 1 := fun w hw => hb w fun h => hw (hB h)
  have hup : ∀ v ∉ V ∪ T, ∀ w : Pl K, w.under (𝓞 F) = v → w ∉ V' ∪ T' := fun v hv w hw h => hv (hw ▸ (hOv w).1 h)
  obtain ⟨⟨r, f, x⟩, hY⟩ := fA F K N (V ∪ T) (V' ∪ T') (fun _ hre _ => hre F (Or.inl inferInstance)) (hfin ▸ Nat.prime_two) hN h6 h6' hS hS' χ b (fun w hw => (hb' w hw).1)
  refine core hmod hcs hnz hapi F A μ hμ hj (V ∪ T) (ind K b) (fun v hv z hz => nrm_ind b v (fun w hw => (hb' w (hup v hv w hw)).2) z hz) r f x hY l hl ?_
  intro L hL τ
  have h := hIC F K A A' μ μ' π t hμ hμ' hfin hP η κ T₀ χ ⟨r, f, x⟩ (fun w => [((l (π.symm w) : ℤ), 0)]) L hOdd.1 hQ hLη
    (ev_of (V ∪ T) fun v hv => ⟨b, fun w hw => (hb' w (hup v hv w hw)).1, hY v hv⟩) hχL hL τ
  rw [h]
  simp only [Equiv.symm_apply_apply]
  exact rAB (l τ)

end GeneralLinearForms.Proofs₂.TemperedLiftTheorem
