import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.FactorisableVectors
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.FunctionalEquation.Global

open NumberField IsDedekindDomain RamanujanSelberg Complex MeasureTheory Matrix Filter
open scoped Classical ENNReal Matrix.Norms.Operator
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.ArchimedeanWhittaker
open GeneralLinearForms.Proofs₂.GammaGlobalFunctionalEquation

namespace GeneralLinearForms.Proofs₂.FunctionalEquationBoundedInStrips

theorem exists_functional_equation_bounded_strips (hom : ReductionTheory.ReductionTheoryDef3) (hln : AdelicAnalysis.AllIdeleLogNormProperties) (hmat : ReductionTheory.St_mat) (hunim : ReductionTheory.ReductionTheoryDef5) (hright : ReductionTheory.St_right) (htrans : ReductionTheory.St_trans) (hlap : St_lap) (hfeR : GlobalIntegralUnfoldingFarRight)
    (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (c : k) (Φ : G k (m + 1) → ℂ) (Ξ : G k m → ℂ) χ (r : ℕ) u₁ (hc : c ≠ 0) (hGd : Gd u₁ c Φ) (hGd' : Gd u₁ c (Φ ∘ transposeInverse₃))
    (hMG : HasModerateGrowthOfOrder r Ξ) (hMG' : HasModerateGrowthOfOrder r (Ξ ∘ transposeInverse₃)) (hInv : IsInvariantRationalUnipotentFromRow m Ξ) (hχ : IsChar χ) :
    ∃ (E : ℂ → ℂ) (σ : ℝ), IsEntireBoundedInStrips E ∧ ∀ s : ℂ, σ < s.re → E s = UnfoldedPairIntegral c Φ Ξ χ s ∧ E (1 - s) = UnfoldedPairIntegral c (Φ ∘ transposeInverse₃) (Ξ ∘ transposeInverse₃) (ci χ) s := by
  obtain ⟨hlc, hlm, hlr⟩ := (hom k m).lnd
  have hti : Continuous (transposeInverse₃ : G k m → G k m) := (hunim k m).2.1
  have hl1 : ln (1 : (Ad k)ˣ) = 0 := by
    have := (hln k).mul 1 1
    rw [mul_one] at this; linarith
  have hlt : ∀ h : G k m, lnd (transposeInverse₃ h) = -lnd h := by
    intro h
    unfold lnd
    rw [det_transposeInv]
    have := (hln k).mul (GeneralLinearGroup.det h) (GeneralLinearGroup.det h)⁻¹
    rw [mul_inv_cancel, hl1] at this
    linarith
  have hInv' : IsInvariantRationalUnipotentFromRow m (Ξ ∘ transposeInverse₃) := by
    intro γ g _
    show Ξ (transposeInverse₃ (rat γ * g)) = Ξ (transposeInverse₃ g)
    rw [transposeInv_mul_distrib]
    have : transposeInverse₃ (rat γ : G k m) = rat (transposeInverse₃ γ) := (map_transposeInv_comm _ γ).symm
    rw [this]
    exact hInv _ _ (((hmat k m).z0 _).2.2.2.2.1)
  have hχ' : IsChar (ci χ) := ⟨hχ.cont.comp continuous_inv, fun z => hχ.abs _, fun x => by
    show χ (Units.map _ x)⁻¹ = 1
    rw [← map_inv]; exact hχ.triv _⟩
  obtain ⟨σ₁, h₁⟩ := hfeR k m c Φ Ξ χ r u₁ hc hGd hMG hInv hχ
  obtain ⟨σ₂, h₂⟩ := hfeR k m c (Φ ∘ transposeInverse₃) (Ξ ∘ transposeInverse₃) (ci χ) r u₁ hc hGd' hMG' hInv' hχ'
  set F : G k m → ℂ := fun h => Φ (up m.le_succ h) * GammaMultiplicativity.tw Ξ χ h with hF
  have hFt : ∀ h, (Φ ∘ transposeInverse₃) (up m.le_succ h) * GammaMultiplicativity.tw (Ξ ∘ transposeInverse₃) (ci χ) h = F (transposeInverse₃ h) := by
    intro h
    show Φ (transposeInverse₃ (up m.le_succ h)) * (Ξ (transposeInverse₃ h) * χ (GeneralLinearGroup.det h)⁻¹) = Φ (up m.le_succ (transposeInverse₃ h)) * (Ξ (transposeInverse₃ h) * χ (GeneralLinearGroup.det (transposeInverse₃ h)))
    rw [inverseTranspose_up hmat, det_transposeInv]
  have hup : Continuous (up m.le_succ : G k m → G k (m + 1)) := by
    apply Continuous.units_map
    exact continuous_const.add ((continuous_const.matrix_mul (continuous_id.sub continuous_const)).matrix_mul continuous_const)
  have hdet : Continuous fun h : G k m => GeneralLinearGroup.det h :=
    Continuous.units_map (Matrix.detMonoidHom (n := Fin m) (R := Ad k)) (continuous_id.matrix_det)
  have hFc : Continuous F := (hGd.cont.comp hup).mul (hMG.1.mul (hχ.cont.comp hdet))
  have hFi : IsInvariantRationalUnipotentFromRow m F := by
    intro γ g hγ
    show Φ (up m.le_succ (rat γ * g)) * (Ξ (rat γ * g) * χ (GeneralLinearGroup.det (rat γ * g))) = Φ (up m.le_succ g) * (Ξ g * χ (GeneralLinearGroup.det g))
    have e1 : up m.le_succ (rat γ : G k m) = rat (up m.le_succ γ) := (((hmat k (m + 1)).map (Ad k) (algebraMap k (Ad k))).2.1 m m.le_succ γ).symm
    have e2 : χ (GeneralLinearGroup.det (rat γ : G k m)) = 1 := by
      have e : GeneralLinearGroup.det (rat γ : G k m) = Units.map (algebraMap k (Ad k)).toMonoidHom (GeneralLinearGroup.det γ) := by
        ext
        simp [rat, GeneralLinearGroup.map, RingHom.map_det, RingHom.mapMatrix_apply]
      rw [e, hχ.triv]
    rw [map_mul, e1, hGd.inv _ _ (((hmat k (m + 1)).z0 _).2.2.2.2.1), hInv γ g hγ, map_mul, map_mul, e2, one_mul]
  have hE : ∀ w : ℂ, Continuous fun g : G k m => exp (w * lnd g) := fun w =>
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hlc))
  have tr : ∀ w : ℂ, (Integrable (fun h => F (transposeInverse₃ h) * exp (w * lnd h)) (qm k m m) ↔ Integrable (fun h => F h * exp (-w * lnd h)) (qm k m m)) ∧
      ∫ h, F (transposeInverse₃ h) * exp (w * lnd h) ∂qm k m m = ∫ h, F h * exp (-w * lnd h) ∂qm k m m := by
    intro w
    have hG : Continuous fun h => F h * exp (-w * lnd h) := hFc.mul (hE _)
    have e : (fun h => F (transposeInverse₃ h) * exp (w * lnd h)) = fun h => (fun h => F h * exp (-w * lnd h)) (transposeInverse₃ h) := by
      funext h
      simp only [hlt]; congr 2; push_cast; ring
    have := htrans _ _ (qm k m m) (qm k m m) (fun h => (fun h => F h * exp (-w * lnd h)) (transposeInverse₃ h)) (fun h => F h * exp (-w * lnd h)) 1 one_pos (hG.comp hti).measurable hG.measurable
      (fun φ hφ _ => by
        rw [ENNReal.ofReal_one, one_mul]
        exact ((hright k m m (fun h => φ (F h * exp (-w * lnd h))) (hφ.comp hG.measurable) (fun γ g hγ => by
          show φ (F (rat γ * g) * exp (-w * lnd (rat γ * g))) = _
          rw [hFi γ g hγ, hlm, hlr, zero_add])).2 le_rfl))
    rw [e]
    exact ⟨this.1, by rw [this.2]; simp⟩
  have int1 : ∀ w : ℂ, σ₁ - 1 / 2 < w.re → Integrable (fun h => F h * exp (w * lnd h)) (qm k m m) ∧ ∫ h, F h * exp (w * lnd h) ∂qm k m m = UnfoldedPairIntegral c Φ Ξ χ (w + 1 / 2) := by
    intro w hw
    have := h₁ (w + 1 / 2) (by simp only [add_re, one_div, inv_re, re_ofNat, normSq_ofNat]; norm_num at hw ⊢; linarith)
    rwa [add_sub_cancel_right] at this
  have int2 : ∀ w : ℂ, σ₂ - 1 / 2 < w.re → Integrable (fun h => F h * exp (-w * lnd h)) (qm k m m) ∧ ∫ h, F h * exp (-w * lnd h) ∂qm k m m = UnfoldedPairIntegral c (Φ ∘ transposeInverse₃) (Ξ ∘ transposeInverse₃) (ci χ) (w + 1 / 2) := by
    intro w hw
    have := h₂ (w + 1 / 2) (by simp only [add_re, one_div, inv_re, re_ofNat, normSq_ofNat]; norm_num at hw ⊢; linarith)
    rw [add_sub_cancel_right] at this
    simp only [hFt] at this
    exact ⟨(tr w).1.mp this.1, by rw [← (tr w).2]; exact this.2⟩
  have hA : MeasurableSet {h : G k m | 0 ≤ lnd h} := (isClosed_le continuous_const hlc).measurableSet
  have nrm : ∀ (w : ℂ) (h : G k m), ‖F h * exp (w * lnd h)‖ = ‖F h‖ * Real.exp (w.re * lnd h) := fun w h => by
    rw [norm_mul, Complex.norm_exp]; simp
  have ip : ∀ σ : ℝ, Integrable (fun h => F h * exp (σ * lnd h)) ((qm k m m).restrict {h : G k m | 0 ≤ lnd h}) := by
    intro σ
    have h0 := (int1 ((max σ σ₁ : ℝ) : ℂ) (by rw [ofReal_re]; have := le_max_right σ σ₁; linarith)).1
    refine (h0.restrict (s := {h : G k m | 0 ≤ lnd h})).norm.mono' ((hFc.mul (hE _)).aestronglyMeasurable) ?_
    refine (ae_restrict_iff' hA).mpr (Eventually.of_forall fun h hh => ?_)
    rw [nrm, nrm, ofReal_re, ofReal_re]
    have hh' : 0 ≤ lnd h := hh
    gcongr
    exact le_max_left _ _
  have im : ∀ σ : ℝ, Integrable (fun h => F h * exp (σ * lnd h)) ((qm k m m).restrict {h : G k m | 0 ≤ lnd h}ᶜ) := by
    intro σ
    have h0 := (int2 ((max (-σ) σ₂ : ℝ) : ℂ) (by rw [ofReal_re]; have := le_max_right (-σ) σ₂; linarith)).1
    refine (h0.restrict (s := {h : G k m | 0 ≤ lnd h}ᶜ)).norm.mono' ((hFc.mul (hE _)).aestronglyMeasurable) ?_
    refine (ae_restrict_iff' hA.compl).mpr (Eventually.of_forall fun h hh => ?_)
    rw [nrm, nrm, ofReal_re, neg_re, ofReal_re]
    have hh' : lnd h < 0 := not_le.mp hh
    have h1 : -σ ≤ max (-σ) σ₂ := le_max_left _ _
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    nlinarith
  have dp := hlap _ ((qm k m m).restrict {h : G k m | 0 ≤ lnd h}) lnd F hlc.measurable ip
  have dm := hlap _ ((qm k m m).restrict {h : G k m | 0 ≤ lnd h}ᶜ) lnd F hlc.measurable im
  have bd : ∀ a b : ℝ, ∃ C, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖(∫ h in {h : G k m | 0 ≤ lnd h}, F h * exp ((s - 1 / 2) * lnd h) ∂qm k m m) + ∫ h in {h : G k m | 0 ≤ lnd h}ᶜ, F h * exp ((s - 1 / 2) * lnd h) ∂qm k m m‖ ≤ C := by
    intro a b
    refine ⟨(∫ h in {h : G k m | 0 ≤ lnd h}, ‖F h * exp (((b - 1 / 2 : ℝ) : ℂ) * lnd h)‖ ∂qm k m m) + ∫ h in {h : G k m | 0 ≤ lnd h}ᶜ, ‖F h * exp (((a - 1 / 2 : ℝ) : ℂ) * lnd h)‖ ∂qm k m m, fun s h1 h2 => ?_⟩
    have hre : (s - 1 / 2 : ℂ).re = s.re - 1 / 2 := by
      simp only [sub_re, one_div, inv_re, re_ofNat, normSq_ofNat]; norm_num
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine norm_integral_le_of_norm_le (ip _).norm ?_
      refine (ae_restrict_iff' hA).mpr (Eventually.of_forall fun h hh => ?_)
      rw [nrm, nrm, ofReal_re, hre]
      have hh' : 0 ≤ lnd h := hh
      gcongr
    · refine norm_integral_le_of_norm_le (im _).norm ?_
      refine (ae_restrict_iff' hA.compl).mpr (Eventually.of_forall fun h hh => ?_)
      rw [nrm, nrm, ofReal_re, hre]
      have hh' : lnd h < 0 := not_le.mp hh
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply Real.exp_le_exp.mpr
      nlinarith
  have hsub : Differentiable ℂ fun s : ℂ => s - 1 / 2 := differentiable_id.sub_const _
  refine ⟨fun s => (∫ h in {h : G k m | 0 ≤ lnd h}, F h * exp ((s - 1 / 2) * lnd h) ∂qm k m m) + ∫ h in {h : G k m | 0 ≤ lnd h}ᶜ, F h * exp ((s - 1 / 2) * lnd h) ∂qm k m m, max σ₁ σ₂,
    ⟨(dp.comp hsub).add (dm.comp hsub), bd⟩, fun s hs => ?_⟩
  have hs1 : σ₁ - 1 / 2 < (s - 1 / 2).re := by
    have := lt_of_le_of_lt (le_max_left σ₁ σ₂) hs
    simp only [sub_re, one_div, inv_re, re_ofNat, normSq_ofNat]; norm_num; linarith
  have hs2 : σ₂ - 1 / 2 < (s - 1 / 2).re := by
    have := lt_of_le_of_lt (le_max_right σ₁ σ₂) hs
    simp only [sub_re, one_div, inv_re, re_ofNat, normSq_ofNat]; norm_num; linarith
  constructor
  · show (∫ h in {h : G k m | 0 ≤ lnd h}, F h * exp ((s - 1 / 2) * lnd h) ∂qm k m m) + ∫ h in {h : G k m | 0 ≤ lnd h}ᶜ, F h * exp ((s - 1 / 2) * lnd h) ∂qm k m m = _
    rw [integral_add_compl hA (int1 _ hs1).1, (int1 _ hs1).2, sub_add_cancel]
  · show (∫ h in {h : G k m | 0 ≤ lnd h}, F h * exp ((1 - s - 1 / 2) * lnd h) ∂qm k m m) + ∫ h in {h : G k m | 0 ≤ lnd h}ᶜ, F h * exp ((1 - s - 1 / 2) * lnd h) ∂qm k m m = _
    have e : (1 - s - 1 / 2 : ℂ) = -(s - 1 / 2) := by ring
    rw [e, integral_add_compl hA (int2 _ hs2).1, (int2 _ hs2).2, sub_add_cancel]

end GeneralLinearForms.Proofs₂.FunctionalEquationBoundedInStrips
