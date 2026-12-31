import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialSeries.ExponentialEvaluation
import Gln.ArtinConjecture.GaloisFields.Analysis.ContourShifts.CutoffContourIntegral
import Gln.ArtinConjecture.GaloisFields.LFunctions.CoefficientwiseIntegrals.TruncatedData
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LegCutIntegral
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGaloisProofs.FormalExponentialFacts

variable {B : Base}

def ev {X : Type} (z : X) : MvPowerSeries B.P (X → ℂ) →+* MvPowerSeries B.P ℂ :=
  MvPowerSeries.map (Pi.evalRingHom (fun _ : X => ℂ) z)

theorem coeff_ev {X : Type} (z : X) (Φ : MvPowerSeries B.P (X → ℂ)) (μ : B.P →₀ ℕ) :
    MvPowerSeries.coeff μ (ev z Φ) = MvPowerSeries.coeff μ Φ z := by
  rw [ev, MvPowerSeries.coeff_map]; rfl

theorem ev_res_comm {X : Type} (z : X) (Q : B.P → Prop) (Φ : MvPowerSeries B.P (X → ℂ)) :
    ev z (ArtinGalois.LabelledConfigurationBounds.res Q Φ) = ArtinGalois.LabelledConfigurationBounds.res Q (ev z Φ) := by
  ext μ
  rw [coeff_ev]
  show (if ∀ p ∈ μ.support, Q p then MvPowerSeries.coeff μ Φ else 0) z =
    if ∀ p ∈ μ.support, Q p then MvPowerSeries.coeff μ (ev z Φ) else 0
  split_ifs <;> simp [coeff_ev]

theorem ev_lin_eq_lin {X : Type} (z : X) (l : B.P → X → ℂ) : ev z (lin l) = lin fun p => l p z := by
  ext μ
  rw [coeff_ev]
  show (∑ p ∈ μ.support, if μ = Finsupp.single p 1 then l p else 0) z =
    ∑ p ∈ μ.support, if μ = Finsupp.single p 1 then l p z else 0
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> rfl

theorem ev_quad_eq_quad {X : Type} (z : X) : ev z (quad : MvPowerSeries B.P (X → ℂ)) = quad := by
  ext μ
  rw [coeff_ev]
  show (∑ p ∈ μ.support, if μ = Finsupp.single p 1 + Finsupp.single (bar p) 1 then (1 : X → ℂ) else 0) z =
    ∑ p ∈ μ.support, if μ = Finsupp.single p 1 + Finsupp.single (bar p) 1 then (1 : ℂ) else 0
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> rfl

theorem evalAt_expSeries {X : Type} (z : X) (l : B.P → X → ℂ) : ev z (QuadraticExpSeries l) = QuadraticExpSeries fun p => l p z := by
  ext μ
  rw [coeff_ev]
  exact (ArtinGalois.MeanValueTheory.exponentialEvaluation_holds B.toPlaces ℂ).2.2.2.2 X l μ z

def rs (Q : B.P → Prop) (b : B.P → ℂ) : B.P → ℂ := fun p => if Q p then b p else 0

theorem mono_res (Q : B.P → Prop) (b : B.P → ℂ) (F : MvPowerSeries B.P ℂ) (μ : B.P →₀ ℕ) :
    mono b μ * MvPowerSeries.coeff μ (ArtinGalois.LabelledConfigurationBounds.res Q F) = mono (rs Q b) μ * MvPowerSeries.coeff μ F := by
  show mono b μ * (if ∀ p ∈ μ.support, Q p then MvPowerSeries.coeff μ F else 0) = _
  split_ifs with h
  · congr 1
    exact Finsupp.prod_congr fun p hp => by simp [rs, h p hp]
  · push Not at h
    obtain ⟨p, hp, hq⟩ := h
    have : mono (rs Q b) μ = 0 := by
      unfold mono Finsupp.prod
      exact Finset.prod_eq_zero hp (by simp [rs, hq, zero_pow (Finsupp.mem_support_iff.mp hp)])
    rw [this]; simp

theorem SeriesEvaluation₂.res {Q : B.P → Prop} {b : B.P → ℂ} {F : MvPowerSeries B.P ℂ} {v : ℂ} (h : HasAbsConvergentEval (rs Q b) F v) :
    HasAbsConvergentEval b (ArtinGalois.LabelledConfigurationBounds.res Q F) v := by
  unfold HasAbsConvergentEval at *
  simp only [mono_res]
  exact h

theorem eta_zero {v : ℝ} (h : 1 ≤ v) : η₀ v = 0 := by
  unfold η₀
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

theorem integrable_kk_of_cutInt (hCI : ArtinGalois.LabelledConfigurationBounds.CutInt) {σ : ℝ} (hσ : 0 < σ) : Integrable fun t : ℝ => kk (σ + t * I) := by
  obtain ⟨G, hGd, -, hk, hK⟩ := hCI.2
  obtain ⟨K, hK2⟩ := hK 2 σ
  exact (ArtinGaloisProofs.A6Cut.line_integrable hGd.continuous hσ (K := K) fun α h => hK2 α h).congr
    (ae_of_all _ fun t => (hk _ (by simpa using hσ)).symm)

theorem mk_int (hCI : ArtinGalois.LabelledConfigurationBounds.CutInt) {σ : ℝ} (hσ : 0 < σ) {m : ℝ} (hm : 0 < m) :
    Integrable (fun t : ℝ => (m : ℂ) ^ ((σ : ℂ) + t * I) * kk (σ + t * I)) ∧
    ∫ t : ℝ, ‖(m : ℂ) ^ ((σ : ℂ) + t * I) * kk (σ + t * I)‖ = m ^ σ * ∫ t : ℝ, ‖kk (σ + t * I)‖ := by
  have hn : ∀ t : ℝ, ‖(m : ℂ) ^ ((σ : ℂ) + t * I) * kk (σ + t * I)‖ = m ^ σ * ‖kk (σ + t * I)‖ := fun t => by
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hm]; simp
  refine ⟨?_, by simp_rw [hn]; exact integral_const_mul _ _⟩
  refine ((integrable_kk_of_cutInt hCI hσ).norm.const_mul (m ^ σ)).mono' ?_ (ae_of_all _ fun t => (hn t).le)
  exact (Continuous.aestronglyMeasurable (Continuous.const_cpow (by fun_prop)
    (Or.inl (by exact_mod_cast hm.ne')))).mul (integrable_kk_of_cutInt hCI hσ).aestronglyMeasurable

end ArtinGaloisProofs.LegCutIntegral
