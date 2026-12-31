import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.TriangularIntegrals.LeftIntegral

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LeftTriangularIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanRankinSelberg

lemma torusDiag_one {𝕜 : Type} [RCLike 𝕜] {r : ℕ} : dg (1 : Fin r → 𝕜ˣ) = 1 := by
  apply Units.ext; simp [dg]

theorem main : JacquetFunctionals.St_flat → JacquetFunctionals.St_k1 → JacquetFunctionals.St_k2 → ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → PrincipalSeriesLowerTriangularValues → PrincipalSeriesTriangularBound → St_tor → LeftTriangularIntegrandBound := by
  intro hflat _ hk2 hch hflw htb0 htor 𝕜 _ _ _ μ hμ n r hr ν hν X W hXl hXp hW f hf
  obtain ⟨hWc, hWψ, c, B, M, hG⟩ := hW
  obtain ⟨ε, hε, hgap⟩ := gap X hXl hXp
  have hcn : ∀ (x : CharacterEntry) (t : 𝕜ˣ), ‖ch x t‖ = md t.val ^ x.2.re := fun x t => (((hch 𝕜).2.2.2.1 x).2.2 t t).2.2.2.2.1
  haveI := hμ.1
  haveI := hν.1
  set κ : Fin r → ℝ := fun i => (xr r X i).2.re + i.val - ((r : ℝ) + 1) / 2 - ((n : ℝ) - r) / 2 - (c : ℝ) / dd 𝕜 + 1 with hκ
  refine ⟨∑ i, |κ i|, ε, hε, fun σ h1 h2 => ?_⟩
  set v : Fin r → ℂ := fun i => (σ (Fin.rev i) : ℂ) with hv
  obtain ⟨Fs, _, _, hFI, hFv⟩ := hflat 𝕜 r X v f hf
  set F := Fs 1 with hFd
  set X' := auxiliaryItem₄ X ((1 : ℂ) • v) with hX'd
  have hX' : ∀ a, (xr r X' a).2.re = (xr r X a).2.re + σ a := by
    intro a; rw [hX'd, xr_shift_apply]; simp [hv, Fin.rev_rev]
  obtain ⟨hl', hp'⟩ := length_shl_and_pairwise_re_lt X hXl ((1 : ℂ) • v) (fun i j hij => by
    have g1 := hgap i j hij
    have g2 := (abs_lt.mp (h2 (Fin.rev j) (Fin.rev i))).2
    simp only [hv, Pi.smul_apply, smul_eq_mul, one_mul, Complex.ofReal_re]
    linarith)
  have hFo : ∀ o, IsUnitaryGL o → F (wl r * o) = f (wl r * o) := by
    intro o ho
    have := hFv 1 1 1 (wl r * o) uni_one ((hk2 𝕜 r).2.1 _ _ GeneralLinearForms.Proofs₂.TelescopingExponentProduct₂.unitary_longElement ho).2.2
    rw [torusDiag_one, one_mul, one_mul] at this
    rw [hFd, this]
    simp [mp, md]
  have hFc : Continuous F := GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation.continuous_of_smoothAt_id (hFI 1).1
  have hfc : Continuous f := GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation.continuous_of_smoothAt_id hf.1
  obtain ⟨Bf, hBf⟩ := (hk2 𝕜 r).1.exists_bound_of_continuousOn hFc.continuousOn
  obtain ⟨C, hC⟩ := htb0 𝕜 μ hμ.1 r ν hν X' hl' hp'
  have T0 := hC F (hFI 1) Bf (fun o ho => hBf o ho) (fun h => ENNReal.ofReal (WeightedWhittakerNorm hr.le W h)) (measurable_Ar hr.le W hWc).ennreal_ofReal
    (fun y h hy => by rw [Ar_unipotent_mul hr.le W hWψ y h hy])
  set q : Fin r → ℝ := fun i => (X'.getD (r - 1 - i.val) 0).2.re + i.val - ((r : ℝ) + 1) / 2 with hq
  set e : Fin r → ℝ := fun i => q i - ((n : ℝ) - r) / 2 - (c : ℝ) / dd 𝕜 + 1 with he
  have hee : ∀ i, e i = σ i + κ i := by
    intro i
    have := hX' i
    unfold xr at this
    simp only [he, hq, hκ, this]; unfold xr; ring
  obtain ⟨Nt, hNt⟩ := htor 𝕜 μ hμ.1 r (∑ i, |e i|)
  have I := hNt e (fun i => ⟨by
    rw [hee]
    have a1 := h1 i
    have a2 : |κ i| ≤ ∑ i, |κ i| := Finset.single_le_sum (f := fun i => |κ i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have a3 := neg_abs_le (κ i)
    linarith, (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |e i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))⟩)
  set K := B (r * (2 * c + Nt)) with hK
  have J := (I.const_mul K).lintegral_lt_top
  refine ⟨(G_meas hr.le W hWc X f hfc σ).aestronglyMeasurable, ?_⟩
  show ∫⁻ p, ‖UnfoldedZetaIntegrand hr.le W X f p * ∏ a, (md (p.2 (dgT a)) ^ σ a : ℝ)‖ₑ ∂(ν.prod (Measure.pi fun _ => μ)) < ∞
  refine lt_of_le_of_lt ((lint1 hflw hcn μ ν hν hr.le (by omega) W X X' f F σ (hFI 1) hX' hFo).trans T0) ?_
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  have hin : ∫⁻ o, ∫⁻ t : Fin r → 𝕜, ENNReal.ofReal (WeightedWhittakerNorm hr.le W (gm (of.symm (diagonal t)) * o)) * ENNReal.ofReal (∏ i : Fin r, md (t i) ^ ((X'.getD (r - 1 - i.val) 0).2.re + i.val - ((r : ℝ) + 1) / 2)) ∂(Measure.pi fun _ => μ) ∂ν ≤
      ∫⁻ _ : GL (Fin r) 𝕜, (∫⁻ t : Fin r → 𝕜, ENNReal.ofReal (K * ∏ i, md (t i) ^ (e i - 1) * ((1 + ‖t i‖) ^ Nt)⁻¹) ∂(Measure.pi fun _ => μ)) ∂ν := by
    refine lintegral_mono_ae ?_
    filter_upwards [hν.2.1] with o ho
    refine lintegral_mono_ae ?_
    filter_upwards [ae_ne (r := r) μ] with t ht
    rw [← ENNReal.ofReal_mul (Ar_nonneg _ _ _)]
    exact ENNReal.ofReal_le_ofReal (step3 hr W c B M hG Nt t ht o ho ((hk2 𝕜 r).2.1 o o ho ho).1 q)
  refine lt_of_le_of_lt hin ?_
  rw [lintegral_const, measure_univ, mul_one]
  exact J

end GeneralLinearForms.Proofs₂.LeftTriangularIntegral
