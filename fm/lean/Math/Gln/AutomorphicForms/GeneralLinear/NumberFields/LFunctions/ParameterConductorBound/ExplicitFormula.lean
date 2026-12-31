import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.SpectraSumsTwists

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Zeros QuaternionForms QuaternionForms.Cone LanglandsGroupTheory
open GaussianFoundations.SlidingFunctions.Consequences (transform)
open scoped Classical ComplexConjugate ContDiff

noncomputable section
namespace GeneralLinearForms.B

theorem s_obeys : St_obeys := by
  intro Z κ S hc ρ
  obtain ⟨⟨𝓔, h1, h2⟩, h3⟩ := id hc
  obtain ⟨ι, _, σ, hσ, e⟩ := ρ.char_eq_sum
  obtain ⟨_, -, -, -, r, -, hr, -⟩ := hc.exists_terms ρ
  obtain ⟨b, mb, bb, hb⟩ := hc.full.exists_local ρ.continuous_char.measurable ρ.norm_char_le
  choose m hm using h3
  have irr (k) : (σ k).char ∈ Irr Z := ⟨_, hσ k, rfl⟩
  have ik (σ : URep Z) : Integrable (fun g : Z.ker => σ.char g) (Zeros.haar Z) :=
    (σ.continuous_char.comp continuous_subtype_val).integrable_of_hasCompactSupport (.of_compactSpace _)
  have F : LFun.Formula b ρ.dim r fun t => ((∑ k, fun t => m (σ k).char (-t)) t : ℕ) := by
    refine Zeta.Obeys.formula ⟨mb, bb, ?_, fun {φ} d c s => ?_⟩
    · simp only [Finset.sum_apply, Nat.cast_sum, Finset.sum_div, ← hm]
      exact summable_sum fun k _ => by simpa [Function.comp_def] using (Equiv.neg ℝ).summable_iff.2 (S.summable (σ k).char)
    · have : IsFiniteMeasure (primeMeasure.restrict (tsupport φ)) := ⟨by simpa using primeMeasure_lt_top c s⟩
      have i : Integrable φ primeMeasure := by
        obtain ⟨C, hC⟩ := d.continuous.bounded_above_of_compact_support c
        exact (integrableOn_iff_integrable_of_support_subset (subset_tsupport φ)).1 (Integrable.of_bound d.continuous.aestronglyMeasurable C (.of_forall hC))
      have j : Integrable (fun z => (φ (Z.pos z) : ℂ)) κ := (Zeta.integrable_crosses h1 (d.continuous.comp Z.continuous_pos)
        ((Z.isProperMap_pos.isCompact_preimage c).of_isClosed_subset (isClosed_tsupport _) (Zeta.tsupport_pos φ))
        ((Zeta.tsupport_pos φ).trans (Set.preimage_mono s))).ofReal
      convert hasSum_sum fun k (_ : k ∈ Finset.univ) => Zeta.explicit_irr h1 h2 (irr k) d c s using 1
      · simp [hm, Finset.sum_mul]
      · rw [← hb φ d.continuous.measurable i ((subset_tsupport φ).trans s), ← hr, Finset.sum_sub_distrib, ← Finset.sum_mul,
          ← integral_finsetSum _ fun k _ => ik _, ← integral_finsetSum _ fun k _ =>
            j.mul_bdd (σ k).continuous_char.aestronglyMeasurable (.of_forall (σ k).norm_char_le)]
        simp [e, Finset.mul_sum]
  refine ⟨b, r, _, ⟨mb, bb, fun {s} ms s0 fs => ?_, r, _, hr, F⟩, ?_, hr, F, ?_⟩
  · have mp := map_restrict hc.full ms s0
    have mz := Z.measurable_pos ms
    have : IsFiniteMeasure (primeMeasure.restrict s) := ⟨by simpa using fs.lt_top⟩
    have : IsFiniteMeasure (κ.restrict (Z.pos ⁻¹' s)) :=
      (Measure.isFiniteMeasure_map_iff Z.measurable_pos.aemeasurable).1 (mp ▸ this)
    have k := hb (s.indicator 1) (measurable_one.indicator ms) ((integrable_indicator_iff ms).2 (integrable_const _)) (Set.support_indicator_subset.trans s0)
    rw [integral_sub (g := fun z => b (Z.pos z)) (.of_bound ρ.continuous_char.aestronglyMeasurable _ (.of_forall ρ.norm_char_le))
      (.of_bound (mb.comp Z.measurable_pos).aestronglyMeasurable _ (.of_forall fun z => bb _)),
      ← integral_map Z.measurable_pos.aemeasurable mb.aestronglyMeasurable, mp, ← integral_indicator ms, ← integral_indicator mz, sub_eq_zero]
    convert k using 3 <;> simp [Set.indicator_apply, apply_ite ofReal]
  · simpa [hr] using norm_integral_le_of_norm_le_const (μ := Zeros.haar Z) (.of_forall fun g : Z.ker => ρ.norm_char_le g)
  · rw [e]
    refine Finset.sum_hom_rel (r := Spec S) (s_spec Z S).1 fun k φ n h => (s_spec Z S).2.1 _ _ _ _ (fun f d c => ?_) h
    exact ⟨flowTestFunctions.re_mem d c ⟨σ k, 1, by ext; simp [URep.coeff, URep.char]⟩, by simpa only [hm] using SlidingFunctions.Consequences.hasSum_character S (irr k) d c⟩

end GeneralLinearForms.B
