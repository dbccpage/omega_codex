import Gln.ArtinConjecture.GaloisFields.LFunctions.NestedIntegrals.SumOverTuples
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Nest
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ExpansionCollapseAssembly ArtinGalois.GroupPermutationAssembly ArtinGalois.NestingAssembly
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (M : Set B.Form)

theorem kind_mem_of_mem_levels {P : Finset (Kind B)} {d : KindTuple B} (hd : d ∈ LL c P) : ∀ a, d.2 a ∈ P := by
  simp only [LL, Finset.mem_sigma, Fintype.mem_piFinset] at hd
  exact hd.2

theorem integrable_gD (e₂ : ℝ) (hga : Integrable (ga W i e₂)) (k : ℕ) : Integrable (gD W i e₂ (k := k)) := by
  unfold gD
  rw [volume_pi]
  exact Integrable.fintype_prod (f := fun _ => ga W i e₂) fun _ => hga

section core
variable {P : Finset (Kind B)} (hy : Hy W c i M P) (e₂ : ℝ) (hga : Integrable (ga W i e₂)) {k : ℕ}
  (Ψ : List (Ptc B) → List (Grp B) → ℂ)
  (hm : ∀ d₀ ∈ LL c P, ∀ d' ∈ Fintype.piFinset (fun _ : Fin k => LL c P),
    Measurable fun p : (Fin d₀.1 → ℝ) × (Fin k → ℝ) × ((j : Fin k) → Fin (d' j).1 → ℝ) =>
      Ψ (l1 W i M d₀.2 p.1) (gsD W i M p.2.1 d' p.2.2))
  (hb : ∃ K, ∀ d₀ ∈ LL c P, ∀ d' ∈ Fintype.piFinset (fun _ : Fin k => LL c P), ∀ t₀ θ t',
    (∀ a, t₀ a ∈ rng W c i (d₀.2 a)) → (∀ j a, t' j a ∈ rng W c i ((d' j).2 a)) →
      ‖Ψ (l1 W i M d₀.2 t₀) (gsD W i M θ d' t')‖ ≤ K)
include hy hga hm hb

theorem core_both {d₀ : KindTuple B} (hd₀ : d₀ ∈ LL c P) {d' : Fin k → KindTuple B} (hd' : d' ∈ Fintype.piFinset (fun _ : Fin k => LL c P)) :
    Integrable (fun t => w1 W c i M d₀.2 t * ∫ θ, gD W i e₂ θ *
      ∫ t', wD W c i M d' t' * Ψ (l1 W i M d₀.2 t) (gsD W i M θ d' t') ∂productBoxMeasure W c i d') (bm W c i d₀.2) ∧
    ∫ t, w1 W c i M d₀.2 t * (∫ θ, gD W i e₂ θ *
      ∫ t', wD W c i M d' t' * Ψ (l1 W i M d₀.2 t) (gsD W i M θ d' t') ∂productBoxMeasure W c i d') ∂bm W c i d₀.2 =
    ∫ θ, gD W i e₂ θ * ∫ p, w1 W c i M d₀.2 p.1 * (wD W c i M d' p.2 * Ψ (l1 W i M d₀.2 p.1) (gsD W i M θ d' p.2))
      ∂((bm W c i d₀.2).prod (productBoxMeasure W c i d')) := by
  obtain ⟨K, hK⟩ := hb
  obtain ⟨F, hF0, hF⟩ := w1_bd W c i M hy
  obtain ⟨G, hG0, hG⟩ := norm_nestedWeight_le_prod W c i M hy
  have hd'j : ∀ j, d' j ∈ LL c P := Fintype.mem_piFinset.1 hd'
  have hw1 := w1_meas W c i M hy d₀.2 (kind_mem_of_mem_levels c hd₀)
  have hwD := measurable_nestedWeight W c i M hy d' hd'j
  have hΨ := hm d₀ hd₀ d' hd'
  have hHm : Measurable fun p : (Fin d₀.1 → ℝ) × (Fin k → ℝ) × ((j : Fin k) → Fin (d' j).1 → ℝ) =>
      w1 W c i M d₀.2 p.1 * (wD W c i M d' p.2.2 * Ψ (l1 W i M d₀.2 p.1) (gsD W i M p.2.1 d' p.2.2)) :=
    (hw1.comp measurable_fst).mul ((hwD.comp measurable_snd.snd).mul hΨ)
  have hHm2 : Measurable fun p : (Fin d₀.1 → ℝ) × (Fin k → ℝ) × ((j : Fin k) → Fin (d' j).1 → ℝ) =>
      wD W c i M d' p.2.2 * Ψ (l1 W i M d₀.2 p.1) (gsD W i M p.2.1 d' p.2.2) :=
    (hwD.comp measurable_snd.snd).mul hΨ
  have hbd : ∀ t ∈ {t : Fin d₀.1 → ℝ | ∀ a, t a ∈ rng W c i (d₀.2 a)}, ∀ θ : Fin k → ℝ,
      ∀ t' ∈ {t' : (j : Fin k) → Fin (d' j).1 → ℝ | ∀ j a, t' j a ∈ rng W c i ((d' j).2 a)},
      ‖wD W c i M d' t' * Ψ (l1 W i M d₀.2 t) (gsD W i M θ d' t')‖ ≤ (∏ j, G (d' j).1) * K := by
    intro t ht θ t' ht'
    rw [norm_mul]
    exact mul_le_mul (hG d' hd'j t' ht') (hK d₀ hd₀ d' hd' t θ t' ht ht') (norm_nonneg _)
      (Finset.prod_nonneg fun j _ => hG0 _)
  refine ⟨?_, ?_⟩
  · exact int_outer (μ := bm W c i d₀.2) (ν := volume) (ρ := productBoxMeasure W c i d')
      (Integrable.of_bound hw1.aestronglyMeasurable (F d₀.1)
        (by filter_upwards [ae_mem_range_boxMeasure W c i d₀.2] with t ht using hF _ (kind_mem_of_mem_levels c hd₀) t ht))
      (integrable_gD W i e₂ hga k) hHm2 (ae_mem_range_boxMeasure W c i d₀.2) (ae_mem_range_nestedMeasure W c i d') hbd
  · have hmerge := merge (μ := bm W c i d₀.2) (ν := volume) (ρ := productBoxMeasure W c i d') (integrable_gD W i e₂ hga k)
      (H := fun t θ t' => w1 W c i M d₀.2 t * (wD W c i M d' t' * Ψ (l1 W i M d₀.2 t) (gsD W i M θ d' t')))
      (hHm.comp (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))).aestronglyMeasurable
      (Eventually.of_forall fun t => (hHm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      (ae_mem_range_boxMeasure W c i d₀.2) (ae_mem_range_nestedMeasure W c i d') (C := F d₀.1 * ((∏ j, G (d' j).1) * K))
      (fun t ht θ t' ht' => by
        rw [norm_mul]
        exact mul_le_mul (hF _ (kind_mem_of_mem_levels c hd₀) t ht) (hbd t ht θ t' ht') (norm_nonneg _) (hF0 _))
    rw [← hmerge]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    simp only
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t' => ?_)
    simp only
    ring

theorem core :
    nuQ W c i M P (fun l => DD W c i M e₂ P k (Ψ l)) =
      ∑ d ∈ Fintype.piFinset (fun _ : Fin (k + 1) => LL c P), cm (d 0).1 * cD (Fin.tail d) *
        (((2 * Real.pi : ℂ) ^ k)⁻¹ * ∫ θ : Fin k → ℝ, gD W i e₂ θ *
          ∫ p, w1 W c i M (d 0).2 p.1 * (wD W c i M (Fin.tail d) p.2 *
            Ψ (l1 W i M (d 0).2 p.1) (gsD W i M θ (Fin.tail d) p.2))
            ∂((bm W c i (d 0).2).prod (productBoxMeasure W c i (Fin.tail d)))) := by
  refine Eq.trans ?_ (sum_cons (LL c P) (fun d₀ d' => cm d₀.1 * cD d' *
        (((2 * Real.pi : ℂ) ^ k)⁻¹ * ∫ θ : Fin k → ℝ, gD W i e₂ θ *
          ∫ p, w1 W c i M d₀.2 p.1 * (wD W c i M d' p.2 *
            Ψ (l1 W i M d₀.2 p.1) (gsD W i M θ d' p.2))
            ∂((bm W c i d₀.2).prod (productBoxMeasure W c i d'))))).symm
  unfold nuQ
  refine Finset.sum_congr rfl fun d₀ hd₀ => ?_
  unfold DD
  have hsum : ∀ t : Fin d₀.1 → ℝ, w1 W c i M d₀.2 t * ∑ d' ∈ Fintype.piFinset (fun _ : Fin k => LL c P),
      cD d' * (((2 * Real.pi : ℂ) ^ k)⁻¹ * ∫ θ : Fin k → ℝ, gD W i e₂ θ *
        ∫ t', wD W c i M d' t' * Ψ (l1 W i M d₀.2 t) (gsD W i M θ d' t') ∂productBoxMeasure W c i d') =
      ∑ d' ∈ Fintype.piFinset (fun _ : Fin k => LL c P), (cD d' * ((2 * Real.pi : ℂ) ^ k)⁻¹) *
        (w1 W c i M d₀.2 t * ∫ θ : Fin k → ℝ, gD W i e₂ θ *
          ∫ t', wD W c i M d' t' * Ψ (l1 W i M d₀.2 t) (gsD W i M θ d' t') ∂productBoxMeasure W c i d') := by
    intro t
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d' _ => by ring
  rw [integral_congr_ae (Eventually.of_forall hsum)]
  rw [integral_finsetSum _ fun d' hd' => ((core_both W c i M hy e₂ hga Ψ hm hb hd₀ hd').1.const_mul _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun d' hd' => ?_
  rw [integral_const_mul, (core_both W c i M hy e₂ hga Ψ hm hb hd₀ hd').2]
  ring

end core
end ArtinGaloisProofs.A6Nest
