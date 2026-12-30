import Gln.ArtinConjecture.GaloisFields.LFunctions.AuxiliaryIntegrals.OneFactor
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Aux
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.LabelledConfigurationBounds

variable {B : Base} {c : Consts} {W : TowerWithFamilies B}

theorem prod_bias_mem (hMo : ArtinGalois.MeanValueSeriesProperties.Mono) (hMx : ArtinGalois.MeanValueSeriesProperties.FormalExponentialProperties) (hCV : ArtinGalois.MeanValueIntermediateSteps.LengthTruncationCompatibility) (hP : ArtinGalois.MeanValueSeriesProperties.Poly) (ax : W.Ax c)
    (i : W.Fam) (hι : 0 < W.ι i) (hι' : W.ι i ≤ 2 * c.y) (e₂ : ℝ) (hY : 0 < W.T i ^ e₂) (o : W.Ω i) :
    ∀ la : List (B.P → ℂ), (∀ a ∈ la, (Function.support a).Finite ∧ ∀ p, a p ≠ 0 → W.X i ^ (1 / 2 : ℝ) < nm p) →
      (fun x => (la.map fun a => bias W c i e₂ a (o, x)).prod) ∈ W.LenK i ((Real.exp 1 * W.T i ^ e₂) ^ la.length) := by
  intro la
  induction la with
  | nil =>
    intro _
    simp only [List.map_nil, List.prod_nil, List.length_nil, pow_zero]
    exact ArtinGaloisProofs.A6Wick.one_mem W i
  | cons a la ih =>
    intro h
    obtain ⟨ha, hX⟩ := h a List.mem_cons_self
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    exact ArtinGaloisProofs.A6Poly.mul_mem_compactLengthSpace W hMo ax.pl i (bias_mem hMo hMx hCV ax i hι hι' e₂ hY a ha hX hP o)
      (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem all_i (hT : ArtinGalois.MeanValueTheory.BasicEstimatesConjunction) (ax : W.Ax c) (i : W.Fam) (hι : 0 < W.ι i) (hι' : W.ι i ≤ 2 * c.y) (e₂ : ℝ)
    (hY1 : 1 ≤ W.T i ^ e₂)
    (hS : ∀ (a : B.P → ℂ) (o : W.Ω i) (g : W.K → ℂ) (l M : ℝ) (Θ : B.P → ℂ), 1 ≤ l → g ∈ W.LenK i l →
      (Function.support a).Finite → (∀ p, a p ≠ 0 → W.X i ^ (1 / 2 : ℝ) < nm p) → (∀ p, pl p ∈ W.S → a p = 0) →
      (∀ p, ‖a p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)) →
      (∀ p, ‖Θ p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)) → Summable (fun p => ‖sh Θ (3 * W.ι i / 2 : ℝ) p‖ ^ 2) →
      W.placewiseMean i (fun x => g x * bias W c i e₂ a (o, x)) Θ =
        (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, ((W.T i ^ e₂ : ℝ) : ℂ) ^ ((4 * W.ι i : ℝ) + t * I) * kk ((4 * W.ι i : ℝ) + t * I) *
          W.nu c i (W.ι i) fun cf => pr a (W.J cf) * D (sh (W.J cf) ((4 * W.ι i : ℝ) + t * I)) Θ *
            W.placewiseMean i g (Θ + sh (W.J cf) ((4 * W.ι i : ℝ) + t * I))) :
    ∀ (la : List (B.P → ℂ)) (o : W.Ω i) (g : W.K → ℂ) (l M : ℝ) (Θ : B.P → ℂ), 1 ≤ l → g ∈ W.LenK i l →
      (∀ a ∈ la, (Function.support a).Finite ∧ (∀ p, a p ≠ 0 → W.X i ^ (1 / 2 : ℝ) < nm p) ∧
        (∀ p, pl p ∈ W.S → a p = 0) ∧ ∀ p, ‖a p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)) →
      (∀ p, ‖Θ p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)) → Summable (fun p => ‖sh Θ (3 * W.ι i / 2 : ℝ) p‖ ^ 2) →
      W.placewiseMean i (fun x => g x * (la.map fun a => bias W c i e₂ a (o, x)).prod) Θ =
        aux W c i e₂ la.length fun gs => ((la.zip gs).map fun y => pr y.1 (W.J y.2.2)).prod * ArtinGalois.AuxiliaryFactorMean.crossD W Θ gs *
          W.placewiseMean i g (Θ + TotalGroupData W gs) := by
  obtain ⟨⟨hMo, hMx, hP, -, -, -, -⟩, -, -, -, -, -, hCV⟩ := hT
  have hιϑ : W.ι i ≤ c.ϑ / 2 := by unfold Consts.y at hι'; linarith [ArtinGaloisProofs.ConfigMeasureFubini.theta_pos c]
  have hY : 0 < W.T i ^ e₂ := by linarith
  have heY : 1 ≤ Real.exp 1 * W.T i ^ e₂ := one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one) hY1
  obtain ⟨Cb, hCb0, hCb⟩ := exists_contourMajorant_le_rpow ax i
  intro la
  induction la with
  | nil =>
    intro o g l M Θ _ _ _ _ _
    simp [aux, ArtinGalois.AuxiliaryFactorMean.crossD, TotalGroupData]
  | cons a la ih =>
    intro o g l M Θ hl hg hla hΘ hΘs
    obtain ⟨ha, hX, hSa, hab⟩ := hla a List.mem_cons_self
    have hla' := fun b (hb : b ∈ la) => hla b (List.mem_cons_of_mem _ hb)
    have hPm := prod_bias_mem hMo hMx hCV hP ax i hι hι' e₂ hY o la fun b hb => ⟨(hla' b hb).1, (hla' b hb).2.1⟩
    have hgP := ArtinGaloisProofs.A6Poly.mul_mem_compactLengthSpace W hMo ax.pl i hg hPm
    have hl' : 1 ≤ l * (Real.exp 1 * W.T i ^ e₂) ^ la.length := one_le_mul_of_one_le_of_one_le hl (one_le_pow₀ heY)
    have e1 : (fun x => g x * ((a :: la).map fun a => bias W c i e₂ a (o, x)).prod) =
        fun x => (g * fun x => (la.map fun a => bias W c i e₂ a (o, x)).prod) x * bias W c i e₂ a (o, x) := by
      funext x
      simp only [List.map_cons, List.prod_cons, Pi.mul_apply]
      ring
    rw [e1, hS a o _ _ M Θ hl' hgP ha hX hSa hab hΘ hΘs, List.length_cons, aux]
    congr 1
    congr 1
    funext t
    congr 1
    refine nu_congrP ax i _ _ _ fun k π tv hπ hk => ?_
    have hon := onC_cfl i π hπ tv
    have hlen : (lineConfiguration₂ W i π tv).length ≤ c.R := (length_cfl i π tv).le.trans hk
    set cf := lineConfiguration₂ W i π tv with hcf
    set u : ℂ := ((4 * W.ι i : ℝ) : ℂ) + t * I with hu
    have hure : u.re = 4 * W.ι i := by simp [hu]
    have hRC : (0 : ℝ) ≤ c.R * Cb := by positivity
    have hM2 : M ≤ |M| + c.R * Cb := by have := le_abs_self M; linarith
    have hM3 : M + c.R * Cb ≤ |M| + c.R * Cb := by have := le_abs_self M; linarith
    have hΘ' : ∀ p, ‖(Θ + sh (W.J cf) u) p‖ ≤ (|M| + c.R * Cb) * (nm p : ℝ) ^ (-c.ϑ / 2) := fun p =>
      (th_ball hMo ax i hι hιϑ hΘ hCb0 hCb hon hlen (by rw [hure]; linarith) p).trans
        (mul_le_mul_of_nonneg_right hM3 (by positivity))
    have hΘs' := summable_shiftedSource_norm_sq hMo ax i hι hΘs hon hlen hure
    have e2 : (fun gs => (((a :: la).zip ((u, cf) :: gs)).map fun y => pr y.1 (W.J y.2.2)).prod *
        ArtinGalois.AuxiliaryFactorMean.crossD W Θ ((u, cf) :: gs) * W.placewiseMean i g (Θ + TotalGroupData W ((u, cf) :: gs))) =
        fun gs => (pr a (W.J cf) * D (sh (W.J cf) u) Θ) * (((la.zip gs).map fun y => pr y.1 (W.J y.2.2)).prod *
          ArtinGalois.AuxiliaryFactorMean.crossD W (Θ + sh (W.J cf) u) gs * W.placewiseMean i g ((Θ + sh (W.J cf) u) + TotalGroupData W gs)) := by
      funext gs
      simp only [List.zip_cons_cons, List.map_cons, List.prod_cons, ArtinGalois.AuxiliaryFactorMean.crossD, TotalGroupData, List.sum_cons, add_assoc]
      ring
    show pr a (W.J cf) * D (sh (W.J cf) u) Θ *
        W.placewiseMean i (g * fun x => (la.map fun a => bias W c i e₂ a (o, x)).prod) (Θ + sh (W.J cf) u) =
      aux W c i e₂ la.length (fun gs => (((a :: la).zip ((u, cf) :: gs)).map fun y => pr y.1 (W.J y.2.2)).prod *
        ArtinGalois.AuxiliaryFactorMean.crossD W Θ ((u, cf) :: gs) * W.placewiseMean i g (Θ + TotalGroupData W ((u, cf) :: gs)))
    rw [e2, aux_smul ax i e₂, ← ih o g l (|M| + c.R * Cb) (Θ + sh (W.J cf) u) hl hg
      (fun b hb => ⟨(hla' b hb).1, (hla' b hb).2.1, (hla' b hb).2.2.1, fun p =>
        ((hla' b hb).2.2.2 p).trans (mul_le_mul_of_nonneg_right hM2 (by positivity))⟩) hΘ' hΘs']
    rfl

end ArtinGaloisProofs.A6Aux
