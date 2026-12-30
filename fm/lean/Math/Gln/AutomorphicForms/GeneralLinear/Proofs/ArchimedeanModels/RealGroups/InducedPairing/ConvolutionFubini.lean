import Mathlib

open MeasureTheory Filter Complex
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.InducedPairingConvolution

theorem int_of_cont {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] (m : Measure Y) [IsFiniteMeasure m]
    {C : Set Y} (hC : IsCompact C) (hm : ∀ᵐ y ∂m, y ∈ C) {G : Y → ℂ} (hG : Continuous G) : Integrable G m := by
  obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn hG.continuousOn
  exact Integrable.of_bound hG.aestronglyMeasurable M (hm.mono fun y hy => hM y hy)

variable {H : Type} [TopologicalSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] [Mul H] [ContinuousMul H]
  {ι : Type} [Fintype ι] (ν : Measure H)

def BB (T : (ι → H) → ℂ) (ψ : ι → H → ℂ) : ℂ := ∫ o, T o * ∏ i, conj (ψ i (o i)) ∂Measure.pi fun _ : ι => ν

variable {ν} [IsProbabilityMeasure ν] {K : Set H}

theorem ae_pi (hK : ∀ᵐ o ∂ν, o ∈ K) : ∀ᵐ o ∂(Measure.pi fun _ : ι => ν), o ∈ Set.pi Set.univ fun _ : ι => K := by
  have : ∀ i : ι, ∀ᵐ o ∂(Measure.pi fun _ : ι => ν), o i ∈ K := fun i => (Measure.quasiMeasurePreserving_eval (μ := fun _ : ι => ν) i).ae hK
  exact (ae_all_iff.2 this).mono fun o ho i _ => ho i

theorem continuous_auxiliary {ψ : ι → H → ℂ} (hψ : ∀ i, Continuous (ψ i)) (s : Finset ι) : Continuous fun o : ι → H => ∏ i ∈ s, conj (ψ i (o i)) :=
  continuous_finsetProd _ fun i _ => Complex.continuous_conj.comp ((hψ i).comp (continuous_apply i))

theorem integrable_mul_prod_conj (hc : IsCompact K) (hK : ∀ᵐ o ∂ν, o ∈ K) {T : (ι → H) → ℂ} (hT : Continuous T) {ψ : ι → H → ℂ} (hψ : ∀ i, Continuous (ψ i)) :
    Integrable (fun o => T o * ∏ i, conj (ψ i (o i))) (Measure.pi fun _ : ι => ν) :=
  int_of_cont _ (isCompact_univ_pi fun _ => hc) (ae_pi hK) (hT.mul (continuous_auxiliary hψ _))

theorem prod_conj_update_eq_mul_erase (ψ : ι → H → ℂ) (i : ι) (χ : H → ℂ) (o : ι → H) :
    ∏ j, conj (Function.update ψ i χ j (o j)) = conj (χ (o i)) * ∏ j ∈ Finset.univ.erase i, conj (ψ j (o j)) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem fubini_convolution_pairing (hc : IsCompact K) (hK : ∀ᵐ o ∂ν, o ∈ K) (lam : Measure H) [IsFiniteMeasure lam] {S : Set H} (hS : IsCompact S) (hl : ∀ᵐ x ∂lam, x ∈ S)
    {c : H → ℂ} (hcc : Continuous c) {T : (ι → H) → ℂ} (hT : Continuous T) {ψ : ι → H → ℂ} (hψ : ∀ i, Continuous (ψ i)) (i : ι) :
    BB ν T (Function.update ψ i fun g => ∫ x, c x * ψ i (g * x) ∂lam) = ∫ x, conj (c x) * BB ν T (Function.update ψ i fun g => ψ i (g * x)) ∂lam := by
  unfold BB
  simp only [prod_conj_update_eq_mul_erase]
  have hint : Integrable (Function.uncurry fun (o : ι → H) (x : H) => T o * (conj (c x * ψ i (o i * x)) * ∏ j ∈ Finset.univ.erase i, conj (ψ j (o j))))
      ((Measure.pi fun _ : ι => ν).prod lam) := by
    refine int_of_cont _ ((isCompact_univ_pi fun _ : ι => hc).prod hS) ?_ ?_
    · have h1 : ∀ᵐ p ∂((Measure.pi fun _ : ι => ν).prod lam), p.1 ∈ Set.pi Set.univ fun _ : ι => K := Measure.quasiMeasurePreserving_fst.ae (ae_pi hK)
      have h2 : ∀ᵐ p ∂((Measure.pi fun _ : ι => ν).prod lam), p.2 ∈ S := Measure.quasiMeasurePreserving_snd.ae hl
      filter_upwards [h1, h2] with p a b using ⟨a, b⟩
    · refine (hT.comp continuous_fst).mul ((Complex.continuous_conj.comp ((hcc.comp continuous_snd).mul ((hψ i).comp ?_))).mul ((continuous_auxiliary hψ _).comp continuous_fst))
      exact ((continuous_apply i).comp continuous_fst).mul continuous_snd
  calc ∫ o, T o * (conj (∫ x, c x * ψ i (o i * x) ∂lam) * ∏ j ∈ Finset.univ.erase i, conj (ψ j (o j))) ∂(Measure.pi fun _ : ι => ν)
      = ∫ o, ∫ x, T o * (conj (c x * ψ i (o i * x)) * ∏ j ∈ Finset.univ.erase i, conj (ψ j (o j))) ∂lam ∂(Measure.pi fun _ : ι => ν) := by
        refine integral_congr_ae (Eventually.of_forall fun o => ?_)
        show _ = ∫ x, _ ∂lam
        rw [integral_const_mul, integral_mul_const, integral_conj]
    _ = ∫ x, ∫ o, T o * (conj (c x * ψ i (o i * x)) * ∏ j ∈ Finset.univ.erase i, conj (ψ j (o j))) ∂(Measure.pi fun _ : ι => ν) ∂lam := integral_integral_swap hint
    _ = _ := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        show _ = conj (c x) * ∫ o, _ ∂_
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun o => ?_)
        simp only [map_mul]; ring

end GeneralLinearForms.Proofs₂.InducedPairingConvolution
