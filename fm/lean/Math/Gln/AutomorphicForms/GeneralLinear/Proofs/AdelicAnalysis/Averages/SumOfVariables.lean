import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Averages.Translation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicAverages
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k]

def SumIndexMeasurableEquiv {ι κ κ' : Type} (e : ι ≃ κ ⊕ κ') : (κ → Ad k) × (κ' → Ad k) ≃ᵐ (ι → Ad k) :=
  (MeasurableEquiv.sumPiEquivProdPi fun _ : κ ⊕ κ' => Ad k).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : ι => Ad k) e.symm)

theorem Pe_apply_eq_sum_elim_comp {ι κ κ' : Type} (e : ι ≃ κ ⊕ κ') (p : (κ → Ad k) × (κ' → Ad k)) :
    SumIndexMeasurableEquiv e p = Sum.elim p.1 p.2 ∘ e := by
  funext i
  have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ι => Ad k) e.symm
    ((MeasurableEquiv.sumPiEquivProdPi fun _ : κ ⊕ κ' => Ad k).symm p) (e i)
  simp only [Equiv.symm_apply_apply] at h
  simp only [SumIndexMeasurableEquiv, MeasurableEquiv.trans_apply, h, Function.comp_apply]
  rcases e i with a | b <;> rfl

theorem measurePreserving_sumIndexMeasurableEquiv [(muA k).IsAddHaarMeasure] {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ'] (e : ι ≃ κ ⊕ κ') :
    MeasurePreserving (SumIndexMeasurableEquiv (k := k) e) ((muP k κ).prod (muP k κ')) (muP k ι) :=
  (measurePreserving_sumPiEquivProdPi_symm (X := fun _ : κ ⊕ κ' => Ad k) fun _ => muA k).trans
    (measurePreserving_piCongrLeft (α := fun _ : ι => Ad k) (fun _ => muA k) e.symm)

theorem Pe_preimage {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ'] (e : ι ≃ κ ⊕ κ') :
    (SumIndexMeasurableEquiv (k := k) e) ⁻¹' DD k ι = DD k κ ×ˢ DD k κ' := by
  ext p
  simp only [Set.mem_preimage, Pe_apply_eq_sum_elim_comp, Set.mem_prod, Set.mem_univ_pi, Function.comp_apply]
  rw [e.forall_congr_left, Sum.forall]
  simp

theorem continuous_sum_elim_comp_equiv {ι κ κ' : Type} (e : ι ≃ κ ⊕ κ') :
    Continuous fun p : (κ → Ad k) × (κ' → Ad k) => Sum.elim p.1 p.2 ∘ e := by
  refine continuous_pi fun i => ?_
  simp only [Function.comp_apply]
  rcases e i with a | b
  · exact (continuous_apply a).comp continuous_fst
  · exact (continuous_apply b).comp continuous_snd

theorem average_sumIndex_eq_iterated [(muA k).IsAddHaarMeasure]
    (hb : ∃ R, D0 k ⊆ box R) (hc : ∀ R : ℝ, IsCompact (box (k := k) R)) {ι : Type} [Fintype ι]
    (κ κ' : Type) [Fintype κ] [Fintype κ'] (e : ι ≃ κ ⊕ κ') (F : (ι → Ad k) → ℂ) (hF : Continuous F) :
    avg F = avg fun x => avg fun y => F (Sum.elim x y ∘ e) := by
  have : (muP k κ).IsAddHaarMeasure := by unfold muP; infer_instance
  have : (muP k κ').IsAddHaarMeasure := by unfold muP; infer_instance
  obtain ⟨K1, hK1, h1'⟩ := isCompact_of_domain_subset_box (ι := κ) hb hc
  obtain ⟨K2, hK2, h2'⟩ := isCompact_of_domain_subset_box (ι := κ') hb hc
  unfold avg
  rw [← (measurePreserving_sumIndexMeasurableEquiv (k := k) e).setIntegral_preimage_emb (SumIndexMeasurableEquiv e).measurableEmbedding F (DD k ι), Pe_preimage]
  simp only [Pe_apply_eq_sum_elim_comp]
  exact setIntegral_prod (fun p : (κ → Ad k) × (κ' → Ad k) => F (Sum.elim p.1 p.2 ∘ e))
    (iOn (hF.comp (continuous_sum_elim_comp_equiv e)) (hK1.prod hK2) (Set.prod_mono h1' h2'))

end GeneralLinearForms.Proofs₂.AdelicAverages
