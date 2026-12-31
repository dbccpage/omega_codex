import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.HaarMeasure.RowHaarCharacter

open NumberField Filter MeasureTheory Matrix
open scoped ENNReal NNReal Topology
open RamanujanSelberg

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicRowHaarMeasure
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}

theorem haarCharacter_diagonal (hL : AdelicAnalysis.IdeleLogNormProperties k) (hS : AdelicAnalysis.St_scal) (hA : AdelicAnalysis.St_avg) (hM : ReductionTheory.St_mat) (t : Fin n → (Ad k)ˣ) :
    (chi (dg t : G k n) : ℝ) = Real.exp (lnd (dg t : G k n)) := by
  have := isAddHaarMeasure_adeleMeasure (k := k) hA
  have := (hA k (Fin n)).haar
  obtain ⟨K, hKc, hK0⟩ := exists_compact_mem_nhds (0 : Ad k)
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  have hpos : 0 < muA k K := Measure.measure_pos_of_mem_nhds _ hK0
  have hfin : muA k K < ∞ := hKc.measure_lt_top
  have hpre : (phi (dg t : G k n)) ⁻¹' (Set.univ.pi fun _ : Fin n => K) =
      Set.univ.pi fun i => (fun y => (t i).val * y) ⁻¹' K := by
    ext x
    simp [phi_apply, dg, Matrix.vecMul_diagonal, mul_comm]
  have h1 := addEquivAddHaarChar_smul_preimage (muP k (Fin n)) (X := Set.univ.pi fun _ : Fin n => K)
    (phi (dg t : G k n))
  rw [hpre] at h1
  unfold muP at h1
  rw [Measure.pi_pi, Measure.pi_pi] at h1
  have hi : ∀ i, muA k ((fun y => (t i).val * y) ⁻¹' K) = ENNReal.ofReal (Real.exp (-ln (t i))) * muA k K := by
    intro i
    rw [← Measure.map_apply (measurable_const_mul _) hKm, hS k (t i)]
    rfl
  simp only [hi, Finset.prod_mul_distrib] at h1
  have hm0 : (∏ _i : Fin n, muA k K) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => hpos.ne'
  have hmT : (∏ _i : Fin n, muA k K) ≠ ∞ := ENNReal.prod_ne_top fun _ _ => hfin.ne
  rw [ENNReal.smul_def, smul_eq_mul, ← mul_assoc] at h1
  have h2 : (chi (dg t : G k n) : ℝ≥0∞) * ∏ i, ENNReal.ofReal (Real.exp (-ln (t i))) = 1 := by
    have h1' := h1
    conv_rhs at h1' => rw [← one_mul (∏ _i : Fin n, muA k K)]
    exact (ENNReal.mul_left_inj hm0 hmT).mp h1'
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum] at h2
  have h3 := congrArg ENNReal.toReal h2
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.coe_toReal, ENNReal.toReal_one] at h3
  have hl : lnd (dg t : G k n) = ∑ i, ln (t i) := by
    unfold lnd
    rw [(hM (Ad k) n).dg.2.1 t, ideleLogNorm_prod₂ hL]
  rw [hl]
  rw [Finset.sum_neg_distrib, Real.exp_neg] at h3
  have he := Real.exp_pos (∑ i, ln (t i))
  field_simp at h3
  linarith

theorem chi_le (hO : ReductionTheory.ReductionTheoryDef3) (hA : AdelicAnalysis.St_avg) (C : ℝ) : ∃ B : ℝ, ∀ o ∈ (BoundedEntriesSet₂ C : Set (G k n)), (chi o : ℝ) ≤ B := by
  have := (hA k (Fin n)).haar
  obtain ⟨K, hKc, hK0⟩ := exists_compact_mem_nhds (0 : Fin n → Ad k)
  have hpos : 0 < muP k (Fin n) K := Measure.measure_pos_of_mem_nhds _ hK0
  have hKf : muP k (Fin n) K < ∞ := hKc.measure_lt_top
  have hcpt : IsCompact ((fun p : (Fin n → Ad k) × G k n => p.1 ᵥ* p.2.val) '' (K ×ˢ (BoundedEntriesSet₂ C : Set (G k n)))) :=
    (hKc.prod ((hO k n).cpt C)).image
      (Continuous.matrix_vecMul continuous_fst (Units.continuous_val.comp continuous_snd))
  have hSf := hcpt.measure_lt_top (μ := muP k (Fin n))
  refine ⟨(muP k (Fin n) ((fun p : (Fin n → Ad k) × G k n => p.1 ᵥ* p.2.val) '' (K ×ˢ (BoundedEntriesSet₂ C : Set (G k n)))) /
    muP k (Fin n) K).toReal, fun o ho => ?_⟩
  have h1 := addEquivAddHaarChar_smul_preimage (muP k (Fin n))
    (X := (fun p : (Fin n → Ad k) × G k n => p.1 ᵥ* p.2.val) '' (K ×ˢ (BoundedEntriesSet₂ C : Set (G k n)))) (phi o)
  have hsub : K ⊆ phi o ⁻¹' ((fun p : (Fin n → Ad k) × G k n => p.1 ᵥ* p.2.val) '' (K ×ˢ (BoundedEntriesSet₂ C : Set (G k n)))) :=
    fun x hx => ⟨(x, o), ⟨hx, ho⟩, rfl⟩
  rw [ENNReal.smul_def, smul_eq_mul] at h1
  have h2 : (chi o : ℝ≥0∞) * muP k (Fin n) K ≤
      muP k (Fin n) ((fun p : (Fin n → Ad k) × G k n => p.1 ᵥ* p.2.val) '' (K ×ˢ (BoundedEntriesSet₂ C : Set (G k n)))) := by
    rw [← h1]
    exact mul_le_mul' (le_of_eq rfl) (measure_mono hsub)
  have h3 := (ENNReal.le_div_iff_mul_le (Or.inl hpos.ne') (Or.inl hKf.ne)).mpr h2
  have h4 := ENNReal.toReal_mono (ENNReal.div_lt_top hSf.ne hpos.ne').ne h3
  rwa [ENNReal.coe_toReal] at h4

end GeneralLinearForms.Proofs₂.AdelicRowHaarMeasure
