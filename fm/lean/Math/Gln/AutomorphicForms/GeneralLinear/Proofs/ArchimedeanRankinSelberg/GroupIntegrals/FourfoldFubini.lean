import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.BlockMeasures

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.IteratedGeneralLinearIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

section abs
variable {α β γ δ Ω : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ] [MeasurableSpace Ω]

theorem lcomm (a : Measure α) (b : Measure β) (c : Measure γ) [SFinite a] [SFinite b] [SFinite c] :
    MeasurePreserving (fun p : α × β × γ => (p.2.1, p.1, p.2.2)) (a.prod (b.prod c)) (b.prod (a.prod c)) := by
  have h1 := (measurePreserving_prodAssoc a b c).symm
  have h2 : MeasurePreserving (Prod.map Prod.swap id) ((a.prod b).prod c) ((b.prod a).prod c) :=
    (Measure.measurePreserving_swap (μ := a) (ν := b)).prod (MeasurePreserving.id c)
  have h3 := measurePreserving_prodAssoc b a c
  exact (h3.comp (h2.comp h1))

theorem measurePreserving_fourfold_rearrange (a : Measure α) (b : Measure β) (c : Measure γ) (d : Measure δ) [SFinite a] [SFinite b] [SFinite c] [SFinite d] :
    MeasurePreserving (fun p : γ × α × δ × β => (p.2.1, p.2.2.2, p.1, p.2.2.1)) (c.prod (a.prod (d.prod b))) (a.prod (b.prod (c.prod d))) := by
  have h1 : MeasurePreserving (Prod.map id (Prod.map id Prod.swap)) (c.prod (a.prod (d.prod b))) (c.prod (a.prod (b.prod d))) :=
    (MeasurePreserving.id c).prod ((MeasurePreserving.id a).prod (Measure.measurePreserving_swap (μ := d) (ν := b)))
  have h2 := lcomm c a (b.prod d)
  have h3 : MeasurePreserving (Prod.map id (fun p : γ × β × δ => (p.2.1, p.1, p.2.2))) (a.prod (c.prod (b.prod d))) (a.prod (b.prod (c.prod d))) :=
    (MeasurePreserving.id a).prod (lcomm c b d)
  exact (h3.comp (h2.comp h1))

theorem fubini_integral_prod_four (a : Measure α) (b : Measure β) (c : Measure γ) (d : Measure δ) [SFinite a] [SFinite b] [SFinite c] [SFinite d]
    (f : α × β × γ × δ → ℂ) (hf : Integrable f (a.prod (b.prod (c.prod d)))) :
    ∫ p, f p ∂(a.prod (b.prod (c.prod d))) = ∫ x, ∫ y, ∫ z, ∫ w, f (x, y, z, w) ∂d ∂c ∂b ∂a := by
  rw [integral_prod _ hf]
  apply integral_congr_ae
  filter_upwards [hf.prod_right_ae] with x hx
  rw [integral_prod _ hx]
  apply integral_congr_ae
  filter_upwards [hx.prod_right_ae] with y hy
  exact integral_prod _ hy

theorem core (a : Measure α) (b : Measure β) (c : Measure γ) (d : Measure δ) [SFinite a] [SFinite b] [SFinite c] [SFinite d]
    (ν : Measure Ω) (φ : α × β × γ × δ → Ω) (hφ : Measurable φ) (ρ : α × β × γ × δ → ℝ) (hρ : Measurable ρ) (hρ0 : ∀ p, 0 ≤ ρ p)
    (hm : ((a.prod (b.prod (c.prod d))).withDensity fun p => ENNReal.ofReal (ρ p)).map φ = ν) (A : Ω → ℂ) (hA : Integrable A ν) :
    ∫ x, A x ∂ν = ∫ z, ∫ x, ∫ w, ∫ y, (ρ (x, y, z, w) : ℂ) * A (φ (x, y, z, w)) ∂b ∂d ∂a ∂c := by
  subst hm
  have hm' : Measurable fun p => ENNReal.ofReal (ρ p) := hρ.ennreal_ofReal
  have hlt : ∀ᵐ p ∂(a.prod (b.prod (c.prod d))), ENNReal.ofReal (ρ p) < ∞ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hA1 := (integrable_map_measure hA.aestronglyMeasurable hφ.aemeasurable).1 hA
  have hA2 := (integrable_withDensity_iff_integrable_smul' hm' hlt).1 hA1
  rw [integral_map hφ.aemeasurable hA.aestronglyMeasurable, integral_withDensity_eq_integral_toReal_smul hm' hlt]
  have e : (fun p => (ENNReal.ofReal (ρ p)).toReal • (A ∘ φ) p) = fun p => (ρ p : ℂ) * A (φ p) := by
    funext p; rw [ENNReal.toReal_ofReal (hρ0 p), Complex.real_smul]; rfl
  rw [e] at hA2
  have e' : (fun p => (ENNReal.ofReal (ρ p)).toReal • A (φ p)) = fun p => (ρ p : ℂ) * A (φ p) := e
  rw [e']
  have mp := measurePreserving_fourfold_rearrange a b c d
  have hA3 := (mp.integrable_comp hA2.aestronglyMeasurable).2 hA2
  rw [← mp.map_eq, integral_map mp.measurable.aemeasurable (mp.map_eq ▸ hA2.aestronglyMeasurable)]
  exact fubini_integral_prod_four c a d b _ hA3
end abs

end GeneralLinearForms.Proofs₂.IteratedGeneralLinearIntegral
