import Gln.ArtinConjecture.GaloisFields.Analysis.HermitianConeKernel.KernelBounds
set_option autoImplicit false
open Set Filter Topology Complex Matrix MeasureTheory
open scoped ContDiff ComplexOrder Classical
noncomputable section
namespace ArtinGaloisProofs.z6ker
open ArtinGalois.Z

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem continuousOn_kc_right (s : ℂ) {x : X.H} (hx : x ∈ X.cone) : ContinuousOn (fun x' => ArtinGalois.ConeSegmentHomotopy.kc X s x x') X.cone := by
  have h1 : ContinuousOn (fun x' : X.H => cexp (s * ((Real.log (X.detProduct₂ x') : ℝ) : ℂ))) X.cone :=
    Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
      ((ArtinGaloisProofs.z6quo.continuous_dete₂ X).continuousOn.log fun y hy => (ArtinGaloisProofs.z6quo.coneDeterminant_pos_of_mem X hy).ne')))
  have h2 : Continuous (fun x' : X.H => cexp (phi X s x x')) := by
    refine Complex.continuous_exp.comp (continuous_const.sub ?_)
    exact continuous_finsetSum _ fun σ _ => continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun l _ =>
      (contDiff_hm_apply X σ i l).continuous.mul continuous_const
  exact (h1.mul h2.continuousOn).congr fun x' hx' => kc_eq_exp_mul_exp_phi X s hx hx'

theorem Q_cont {n : ℕ} {R : ∀ σ : X.Φ, Fin (X.d σ) → Fin (X.d σ) → MvPolynomial (Fin N × Fin N) ℂ}
    (hQ : ∀ x ∈ X.cone, ∀ x' ∈ X.cone, ∀ a b : X.δ, X.Q x x' 1 a b =
      ((∏ σ : X.Φ, (hm (x' σ)).det) ^ n)⁻¹ * ((∏ σ : X.Φ, ((hm (x σ)).det ^ n *
        MvPolynomial.eval (fun q => (hm (x' σ) * (hm (x σ))⁻¹) q.1 q.2) (R σ (b σ) (a σ)))) *
        ∏ σ ∈ Finset.univ.filter (fun σ => σ ∉ X.Φ), (1 : Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ) (a σ) (b σ)))
    {x : X.H} (hx : x ∈ X.cone) (a b : X.δ) : ContinuousOn (fun x' => X.Q x x' 1 a b) X.cone := by
  have hD : Continuous (fun x' : X.H => ∏ σ : X.Φ, (hm (x' σ)).det) :=
    continuous_finsetProd _ fun σ _ => (contDiff_det_hm X σ).continuous
  have hE : ∀ σ : X.Φ, Continuous (fun x' : X.H =>
      MvPolynomial.eval (fun q => (hm (x' σ) * (hm (x σ))⁻¹) q.1 q.2) (R σ (b σ) (a σ))) := fun σ => by
    refine (MvPolynomial.continuous_eval _).comp (continuous_pi fun q => ?_)
    simp only [Matrix.mul_apply]
    exact continuous_finsetSum _ fun l _ => (contDiff_hm_apply X σ q.1 l).continuous.mul continuous_const
  have hF : ContinuousOn (fun x' : X.H => ((∏ σ : X.Φ, (hm (x' σ)).det) ^ n)⁻¹ * ((∏ σ : X.Φ, ((hm (x σ)).det ^ n *
        MvPolynomial.eval (fun q => (hm (x' σ) * (hm (x σ))⁻¹) q.1 q.2) (R σ (b σ) (a σ)))) *
        ∏ σ ∈ Finset.univ.filter (fun σ => σ ∉ X.Φ), (1 : Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ) (a σ) (b σ))) X.cone := by
    refine ContinuousOn.mul ?_ (Continuous.continuousOn ?_)
    · exact ((hD.pow n).continuousOn).inv₀ fun x' hx' =>
        pow_ne_zero n (Finset.prod_ne_zero_iff.2 fun σ _ => det_ne X hx' σ)
    · exact (continuous_finsetProd _ fun σ _ => continuous_const.mul (hE σ)).mul continuous_const
  exact hF.congr fun x' hx' => hQ x hx x' hx' a b

theorem gIntP : ArtinGalois.ConeSegmentHomotopy.GindikinIntegrableOfGamma := by
  unfold ArtinGalois.ConeSegmentHomotopy.GindikinIntegrableOfGamma ArtinGalois.ConeSegmentHomotopy.GindikinIntegrable
  intro hGam K _ _ N X
  obtain ⟨n, R, hQ⟩ := Q_poly X
  choose D1 hD1 using fun σ b a => cl_eval' (E := X.H) (Pm := X.H) (R σ b a)
  set P1 : ℕ := N * Fintype.card X.Φ * n + ∑ σ, ∑ b, ∑ a, D1 σ b a
  obtain ⟨r, hr⟩ := hGam K N X P1
  refine ⟨r, fun s hs x hx a b => ?_⟩
  obtain ⟨ρ, hρ, hsub⟩ := nbhd X hx
  have hB : IsCompact (Metric.closedBall x ρ) := isCompact_closedBall x ρ
  have hxB : x ∈ Metric.closedBall x ρ := Metric.mem_closedBall_self hρ.le
  obtain ⟨c, hc, hk1⟩ := norm_iteratedFDeriv_kc_left_le X s hB hsub
  obtain ⟨C0, hC00, h0⟩ := hk1 0
  obtain ⟨CQ, hCQ, bQ⟩ := Q_bd X hQ hD1 hB hsub 0
  set dc : ℂ := (Matrix.of fun i j : X.ι => X.du x x 1 (0, X.e i) j.1 j.2.1 j.2.2).det
  have hdc : ∀ x' : X.H, (Matrix.of fun i j : X.ι => X.du x x' 1 (0, X.e i) j.1 j.2.1 j.2.2).det = dc := by
    intro x'; simp only [dc, ArtinGaloisProofs.GindikinIntegralSplit.det_du_eq_prod_det]
  have hmeas := ArtinGaloisProofs.z6quo.cone_meas X
  have hint := (hr s.re c hs hc).const_mul (C0 * ‖dc‖ * CQ)
  refine Integrable.mono' hint ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ hmeas
    have e : (fun x' => ((X.detProduct₂ x' / X.detProduct₂ x : ℝ) : ℂ) ^ s * cexp (-∑ σ, (X.u x x' 1 σ).trace) *
        (Matrix.of fun i j : X.ι => X.du x x' 1 (0, X.e i) j.1 j.2.1 j.2.2).det * X.Q x x' 1 a b) =
        fun x' => ArtinGalois.ConeSegmentHomotopy.kc X s x x' * dc * X.Q x x' 1 a b := funext fun x' => by rw [hdc]; rfl
    rw [e]
    exact ((continuousOn_kc_right X s hx).mul continuousOn_const).mul (Q_cont X hQ hx a b)
  · refine (ae_restrict_iff' hmeas).2 (Filter.Eventually.of_forall fun x' hx' => ?_)
    have h1 := h0 x hxB x' hx'
    rw [norm_iteratedFDeriv_zero, pow_zero, mul_one] at h1
    have h2 := bQ x hxB x' hx' a b
    rw [norm_iteratedFDeriv_zero] at h2
    rw [hdc, norm_mul, norm_mul]
    change ‖ArtinGalois.ConeSegmentHomotopy.kc X s x x'‖ * ‖dc‖ * ‖X.Q x x' 1 a b‖ ≤ _
    calc ‖ArtinGalois.ConeSegmentHomotopy.kc X s x x'‖ * ‖dc‖ * ‖X.Q x x' 1 a b‖
        ≤ (C0 * X.detProduct₂ x' ^ s.re * Real.exp (-c * ∑ σ, ∑ i, x' σ i i)) * ‖dc‖ * (CQ * X.sz x' ^ P1) := by
          have hpos : 0 ≤ C0 * X.detProduct₂ x' ^ s.re * Real.exp (-c * ∑ σ, ∑ i, x' σ i i) * ‖dc‖ :=
            mul_nonneg (mul_nonneg (mul_nonneg hC00 (Real.rpow_nonneg (ArtinGaloisProofs.z6quo.coneDeterminant_pos_of_mem X hx').le _))
              (Real.exp_pos _).le) (norm_nonneg _)
          gcongr
      _ = C0 * ‖dc‖ * CQ * (X.sz x' ^ P1 * X.detProduct₂ x' ^ s.re * Real.exp (-c * ∑ σ, ∑ i, x' σ i i)) := by ring

end ArtinGaloisProofs.z6ker
