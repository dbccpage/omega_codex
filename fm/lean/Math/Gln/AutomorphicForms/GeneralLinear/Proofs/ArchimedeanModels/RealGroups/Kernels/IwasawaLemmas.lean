import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.WhittakerModel
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.HaarMeasures.BorelMeasure
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.HaarMeasure.Scaling

open Filter Complex Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwasawaMeasureInvariance

section abs
variable {Γ : Type} [Group Γ] [MeasurableSpace Γ] [MeasurableMul₂ Γ] {m lam ν : Measure Γ} [SFinite lam] [IsProbabilityMeasure ν]
  {P J : Γ → Prop} {Δ w : Γ → ℝ}

theorem psi (H3 : ∀ p, P p → lam.map (· * p) = ENNReal.ofReal (Δ p) • lam) (H3' : ∀ p, P p → 0 ≤ Δ p)
    (H4 : ∀ g, ∃ p o, P p ∧ J o ∧ g = p * o) (H5 : ∀ᵐ p ∂lam, P p)
    (hw : Measurable w) (hwJ : ∀ x o, J o → w (x * o) = w x) (hI : Integrable (fun x => Δ x * w x) lam)
    (h : Γ → ℂ) (hm : Measurable h) (hh : ∀ p g, P p → h (p * g) = Δ p * h g) (x : Γ) :
    Integrable (fun b => h (b * x) * w (b * x)) lam ∧ ∫ b, h (b * x) * w (b * x) ∂lam = ((∫ x, Δ x * w x ∂lam : ℝ) : ℂ) * h x := by
  obtain ⟨p, o, hp, ho, rfl⟩ := H4 x
  let f : Γ → ℂ := fun b => h (b * o) * w (b * o)
  have hfm : Measurable f := (hm.comp (measurable_mul_const o)).mul (Complex.measurable_ofReal.comp (hw.comp (measurable_mul_const o)))
  have hae : f =ᵐ[lam] fun b => ((Δ b * w b : ℝ) : ℂ) * h o := by
    filter_upwards [H5] with b hb
    show h (b * o) * w (b * o) = _
    rw [hh b o hb, hwJ b o ho]; push_cast; ring
  have hfi : Integrable f lam := (hI.ofReal.mul_const (h o)).congr hae.symm
  have hfv : ∫ b, f b ∂lam = ((∫ x, Δ x * w x ∂lam : ℝ) : ℂ) * h o := by
    rw [integral_congr_ae hae, integral_mul_const, integral_complex_ofReal]
  have e : (fun b => h (b * (p * o)) * w (b * (p * o))) = fun b => f (b * p) := by
    funext b; show _ = h (b * p * o) * w (b * p * o); rw [mul_assoc]
  rw [e]
  have hmp : Measurable (· * p : Γ → Γ) := measurable_mul_const p
  constructor
  · refine (integrable_map_measure hfm.aestronglyMeasurable hmp.aemeasurable).1 ?_
    rw [H3 p hp]; exact hfi.smul_measure ENNReal.ofReal_ne_top
  · rw [← integral_map hmp.aemeasurable hfm.aestronglyMeasurable, H3 p hp, integral_smul_measure, hfv,
      ENNReal.toReal_ofReal (H3' p hp), hh p o hp, Complex.real_smul]
    ring

theorem abs {c : ℝ} (hc : 0 < c) (H1 : (lam.prod ν).map (fun x => x.1 * x.2) = ENNReal.ofReal c • m)
    (H2 : ∀ g, m.map (· * g) = m)
    (H3 : ∀ p, P p → lam.map (· * p) = ENNReal.ofReal (Δ p) • lam) (H3' : ∀ p, P p → 0 ≤ Δ p)
    (H4 : ∀ g, ∃ p o, P p ∧ J o ∧ g = p * o) (H5 : ∀ᵐ p ∂lam, P p)
    (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) (hwJ : ∀ x o, J o → w (x * o) = w x) (hI : Integrable (fun x => Δ x * w x) lam)
    (hk : ∫ x, Δ x * w x ∂lam ≠ 0)
    (h : Γ → ℂ) (hm : Measurable h) (hh : ∀ p g, P p → h (p * g) = Δ p * h g)
    (hb : ∀ g, Integrable (fun o => h (o * g)) ν) (g : Γ) : ∫ o, h (o * g) ∂ν = ∫ o, h o ∂ν := by
  let F : Γ → ℂ := fun x => h x * w x
  have hF : Measurable F := hm.mul (Complex.measurable_ofReal.comp hw)
  have key : ∀ g, (c : ℂ) * ∫ x, F (x * g) ∂m = ((∫ x, Δ x * w x ∂lam : ℝ) : ℂ) * ∫ o, h (o * g) ∂ν := by
    intro g
    have hFg : Measurable fun x => F (x * g) := hF.comp (measurable_mul_const g)
    have hmul : Measurable fun z : Γ × Γ => z.1 * z.2 := measurable_fst.mul measurable_snd
    have hn : ∀ x, ∫ b, ‖F (b * x)‖ ∂lam = (∫ x, Δ x * w x ∂lam) * ‖h x‖ := by
      intro x
      have := (psi H3 H3' H4 H5 hw hwJ hI (fun x => (‖h x‖ : ℂ)) (Complex.measurable_ofReal.comp hm.norm)
        (fun p g hp => by rw [hh p g hp, norm_mul, Complex.norm_real, Real.norm_of_nonneg (H3' p hp)]; push_cast; rfl) x).2
      apply Complex.ofReal_injective
      rw [← integral_complex_ofReal, Complex.ofReal_mul, ← this]
      congr 1; funext b
      show ((‖h (b * x) * w (b * x)‖ : ℝ) : ℂ) = _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 _)]; push_cast; rfl
    have hint : Integrable (fun z : Γ × Γ => F (z.1 * z.2 * g)) (lam.prod ν) := by
      refine (integrable_prod_iff' (hFg.comp hmul).aestronglyMeasurable).2 ⟨ae_of_all _ fun o => ?_, ?_⟩
      · show Integrable (fun b => F (b * o * g)) lam
        simp only [mul_assoc]
        exact (psi H3 H3' H4 H5 hw hwJ hI h hm hh (o * g)).1
      · show Integrable (fun o => ∫ b, ‖F (b * o * g)‖ ∂lam) ν
        simp only [mul_assoc, hn]
        exact (hb g).norm.const_mul _
    calc (c : ℂ) * ∫ x, F (x * g) ∂m = ∫ x, F (x * g) ∂(ENNReal.ofReal c • m) := by
          rw [integral_smul_measure, ENNReal.toReal_ofReal hc.le, Complex.real_smul]
      _ = ∫ z, F (z.1 * z.2 * g) ∂(lam.prod ν) := by
          rw [← H1, integral_map hmul.aemeasurable hFg.aestronglyMeasurable]
      _ = ∫ o, ∫ b, F (b * o * g) ∂lam ∂ν := integral_prod_symm _ hint
      _ = ∫ o, ((∫ x, Δ x * w x ∂lam : ℝ) : ℂ) * h (o * g) ∂ν := by
          congr 1; funext o
          simp only [mul_assoc]
          exact (psi H3 H3' H4 H5 hw hwJ hI h hm hh (o * g)).2
      _ = _ := integral_const_mul _ _
  have e1 : ∫ x, F (x * g) ∂m = ∫ x, F (x * 1) ∂m := by
    simp only [mul_one]
    conv_rhs => rw [← H2 g]
    rw [integral_map (measurable_mul_const g).aemeasurable hF.aestronglyMeasurable]
  have k1 := key g
  rw [e1, key 1] at k1
  simp only [mul_one] at k1
  exact (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hk) k1).symm
end abs

end GeneralLinearForms.Proofs₂.IwasawaMeasureInvariance
