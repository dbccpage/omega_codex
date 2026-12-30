import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.Kernels.ModulusBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Restriction.UnitaryPoint

open Filter Complex Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwasawaMeasureInvariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanModels GeneralLinearForms.Proofs₂.BorelSubgroupHaarMeasure

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem measurable_diagonalModulus [MeasurableSpace 𝕜] [BorelSpace 𝕜] : Measurable (DiagonalModulus : GL (Fin n) 𝕜 → ℝ) := by
  unfold DiagonalModulus BorelSubgroupHaarMeasure.cR wr
  exact ((Finset.measurable_prod _ fun i _ => ((continuous_modulus_rclike.measurable.comp (cont_ent i i).measurable).pow_const _)).inv).mul
    (Finset.measurable_prod _ fun i _ => (continuous_modulus_rclike.measurable.comp (cont_ent i i).measurable).inv)

theorem entryBounded_mono {C C' : ℝ} (h : C ≤ C') {x : GL (Fin n) 𝕜} (hx : HasEntriesBoundedBy C x) : HasEntriesBoundedBy C' x :=
  fun a b => ⟨(hx a b).1.trans h, (hx a b).2.trans h⟩

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanRankinSelberg.IwasawaDecompositionBounds₂ → ArchimedeanRankinSelberg.St_hg → ArchimedeanRankinSelberg.IwasawaProductMeasureFormula → ArchimedeanModels.UnitaryIntegralInvariance := by
  intro hch hiw hhg hink 𝕜 _ _ _ μ n ν h hμ hν hcont hh g
  have hp : IsProbabilityMeasure ν := hν.1
  have hsc := GeneralLinearForms.Proofs₂.HaarMeasureScaling₂.main 𝕜 μ hμ
  obtain ⟨hKc, hK1, hKg, hdec, huniq⟩ := hiw 𝕜 n
  obtain ⟨_, _, hGinv, _, _⟩ := hhg 𝕜 μ hμ n
  obtain ⟨c, hc, H1⟩ := hink 𝕜 μ hμ n ν hν
  obtain ⟨hfc, hne, hUT, _⟩ := GeneralLinearForms.Proofs₂.BorelSubgroupHaarMeasure.main GeneralLinearForms.Proofs₂.HaarMeasureScaling₂.main hch 𝕜 μ hμ n
  have a1 : SigmaFinite μ := inferInstance
  have a2 : SFinite ((Measure.pi fun _ : Fin n => μ).withDensity BorelSubgroupHaarMeasure.W) := inferInstance
  have a3 : SFinite ((Measure.pi fun _ : BorelSubgroupHaarMeasure.UpperEntryIndex n => μ).prod ((Measure.pi fun _ : Fin n => μ).withDensity BorelSubgroupHaarMeasure.W)) := inferInstance
  have hsf : SFinite (mB μ n) := by rw [BorelSubgroupHaarMeasure.borelMeasure_eq_map_prod]; infer_instance
  have H3 : ∀ p : GL (Fin n) 𝕜, IsUpperTriangularGL p → (mB μ n).map (· * p) = ENNReal.ofReal (DiagonalModulus p) • mB μ n := fun p hp =>
    Measure.ext_of_lintegral _ fun F hF => by
      rw [lintegral_map hF (measurable_mul_const p), lintegral_smul_measure]; exact right_int μ hsc hp hF
  have H3' : ∀ p : GL (Fin n) 𝕜, IsUpperTriangularGL p → 0 < DiagonalModulus p := fun p hp => realConstant_pos (upperTriangular_diag_ne_zero hp)
  have H4 : ∀ g : GL (Fin n) 𝕜, ∃ p o, IsUpperTriangularGL p ∧ IsUnitaryGL o ∧ g = p * o := fun g => by
    obtain ⟨C, hC⟩ := GeneralLinearForms.Proofs₂.JacquetRestrictionBound.exists_entry_bound_gl g
    obtain ⟨y, t, o, hy, ho, e, _⟩ := hdec g C hC
    exact ⟨y * dg t, o, (upperTriangular_unipotent_mul_diagonal t hy).1, ho, e⟩
  have hhP : ∀ p g, IsUpperTriangularGL p → h (p * g) = DiagonalModulus p * h g := fun p g hp => by
    obtain ⟨y, t, hy, e, ht⟩ := exists_unipotent_mul_diagonal_of_upperTriangular hp
    have : DiagonalModulus p = BorelSubgroupHaarMeasure.cR fun i => (t i).val := by unfold DiagonalModulus; congr 1; funext i; exact (ht i).symm
    rw [this, ← delta_eq, e]; exact hh y t g hy
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 0 < mB μ n {x | HasEntriesBoundedBy (N : ℝ) x} := by
    by_contra hcon
    push Not at hcon
    apply hne
    rw [← Measure.measure_univ_eq_zero]
    have : (Set.univ : Set (GL (Fin n) 𝕜)) ⊆ ⋃ N : ℕ, {x | HasEntriesBoundedBy (N : ℝ) x} := fun x _ => by
      obtain ⟨C, hC⟩ := GeneralLinearForms.Proofs₂.JacquetRestrictionBound.exists_entry_bound_gl x
      exact Set.mem_iUnion.2 ⟨⌈C⌉₊, entryBounded_mono (Nat.le_ceil C) hC⟩
    exact measure_mono_null this (measure_iUnion_null fun N => le_antisymm (hcon N) zero_le)
  let S : Set (GL (Fin n) 𝕜) := (fun z : GL (Fin n) 𝕜 × GL (Fin n) 𝕜 => z.1 * z.2) '' ({x | HasEntriesBoundedBy (N : ℝ) x} ×ˢ {o | IsUnitaryGL o})
  have hSc : IsCompact S := ((isCompact_entryBounded (N : ℝ)).prod hKc).image continuous_mul
  have hSm : MeasurableSet S := hSc.measurableSet
  have hSr : ∀ x o, IsUnitaryGL o → x ∈ S → x * o ∈ S := by
    rintro _ o ho ⟨⟨b, o'⟩, ⟨hb, ho'⟩, rfl⟩
    exact ⟨(b, o' * o), ⟨hb, (hKg o' ho').2.2.2 o ho⟩, (mul_assoc _ _ _).symm⟩
  have hSi : ∀ x o, IsUnitaryGL o → (x * o ∈ S ↔ x ∈ S) := fun x o ho =>
    ⟨fun hx => by simpa using hSr _ _ (hKg o ho).2.2.1 hx, hSr x o ho⟩
  let w : GL (Fin n) 𝕜 → ℝ := S.indicator fun _ => 1
  have hw : Measurable w := measurable_const.indicator hSm
  have hw0 : ∀ x, 0 ≤ w x := fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x
  have hwJ : ∀ x o, IsUnitaryGL o → w (x * o) = w x := fun x o ho => by
    simp only [w, Set.indicator_apply, hSi x o ho]
  obtain ⟨M, hM⟩ := exists_bound_cR (𝕜 := 𝕜) (n := n) (max (n * N : ℝ) 1) (le_max_right _ _)
  have hbd : ∀ p ∈ S, IsUpperTriangularGL p → DiagonalModulus p ≤ M := by
    rintro _ ⟨⟨b, o⟩, ⟨hb, ho⟩, rfl⟩ hp
    obtain ⟨y, t, hy, e, ht⟩ := exists_unipotent_mul_diagonal_of_upperTriangular hp
    obtain ⟨y', t', o', hy', ho', e', hb'⟩ := hdec b N hb
    have hu := huniq y y' t t' 1 (o' * o) hy hy' hK1 ((hKg o' ho').2.2.2 o ho) (by
      rw [mul_one, ← e]; show b * o = _; rw [e', mul_assoc])
    refine hM _ (upperTriangular_diag_ne_zero hp) fun i => ?_
    rw [← ht i, hu i]
    exact ⟨(le_max_left _ _).trans ((hb' i).trans (le_max_left _ _)), (le_max_right _ _).trans ((hb' i).trans (le_max_left _ _))⟩
  have hwI : Integrable w (mB μ n) := (integrable_indicator_iff hSm).2 (integrableOn_const hSc.measure_lt_top.ne)
  have hI : Integrable (fun x => DiagonalModulus x * w x) (mB μ n) := by
    refine (hwI.const_mul M).mono' (measurable_diagonalModulus.mul hw).aestronglyMeasurable ?_
    filter_upwards [hUT] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (H3' x hx).le (hw0 x))]
    by_cases hxS : x ∈ S
    · exact mul_le_mul_of_nonneg_right (hbd x hxS hx) (hw0 x)
    · simp [w, hxS]
  have hk : ∫ x, DiagonalModulus x * w x ∂mB μ n ≠ 0 := by
    refine ((integral_pos_iff_support_of_nonneg_ae ?_ hI).2 ?_).ne'
    · filter_upwards [hUT] with x hx
      exact mul_nonneg (H3' x hx).le (hw0 x)
    · have hsub : {x : GL (Fin n) 𝕜 | HasEntriesBoundedBy (N : ℝ) x} ⊆ Function.support (fun x => DiagonalModulus x * w x) ∪ {x | ¬ IsUpperTriangularGL x} := by
        intro x hx
        by_cases hu : IsUpperTriangularGL x
        · left
          have hxS : x ∈ S := ⟨(x, 1), ⟨hx, hK1⟩, mul_one x⟩
          have : w x = 1 := by simp [w, hxS]
          show DiagonalModulus x * w x ≠ 0
          rw [this, mul_one]; exact (H3' x hu).ne'
        · right; exact hu
      have h2 := (measure_mono (μ := mB μ n) hsub).trans (measure_union_le _ _)
      rw [ae_iff.1 hUT, add_zero] at h2
      exact hN.trans_le h2
  have hb : ∀ g, Integrable (fun o => h (o * g)) ν := fun g => by
    have hcg : Continuous fun o => h (o * g) := hcont.comp (continuous_mul_const g)
    obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hcg.continuousOn
    exact Integrable.of_bound hcg.aestronglyMeasurable C (hν.2.1.mono fun o ho => hC o ho)
  exact abs (P := IsUpperTriangularGL) (J := IsUnitaryGL) hc H1 (fun g => (hGinv g).2) H3 (fun p hp => (H3' p hp).le) H4 hUT hw hw0 hwJ hI hk h hcont.measurable hhP hb g

end GeneralLinearForms.Proofs₂.IwasawaMeasureInvariance
