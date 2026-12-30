import Gln.AutomorphicForms.GeneralLinear.Proofs.PoincareParseval.LowerBound.Transpose

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PoincareParseval_low0
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.PoincareParseval

open GeneralLinearForms.Proofs₂.PoincareParseval_cut GeneralLinearForms.ArchimedeanWhittaker

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {𝕜 : Type} [RCLike 𝕜] {P : AdelicFactorPlace k 𝕜} {m : ℕ}

omit [AdeleTopologyProperties k] in
theorem logNormDet_archimedean_embedding (A : PlaceFactorProperties P m) (hP : P.Inf) (x : GL (Fin m) 𝕜) : lnd (P.j x) = ld x := by
  unfold lnd ld
  rw [A.dg.2.2.1, hP.ln, GeneralLinearGroup.val_det_apply]

omit [AdeleTopologyProperties k] in
theorem continuous_logDet_infinitePlace (B : St_base) (A : PlaceFactorProperties P m) (hP : P.Inf) : Continuous (ld : GL (Fin m) 𝕜 → ℝ) :=
  ((B.om k m).lnd.1.comp A.cont.1).congr (logNormDet_archimedean_embedding A hP)

omit [AdeleTopologyProperties k] in
theorem ten_cj_eq_cj_ten (A : PlaceFactorProperties P m) (ν : Measure (GL (Fin m) 𝕜)) (α f : GL (Fin m) 𝕜 → ℂ) (b : G k m → ℂ) :
    P.placeTensor (AdaptedFunctions.cj ν (MonoidHom.id _) α f) b = AdaptedFunctions.cj ν P.j α (P.placeTensor f b) := by
  funext h
  simp only [AdelicFactorPlace.placeTensor, AdaptedFunctions.cj, ← integral_mul_const, map_mul, A.pj, A.off.1, A.off.2.2.1, mul_one, MonoidHom.id_apply, mul_assoc]

theorem mellin_convolution_transpose (B : St_base) (hn : PoincareParseval.UnipotentQuotientFiniteMeasure) (A : PlaceFactorProperties P m) (hP : P.Inf) [LocallyCompactSpace (GL (Fin m) 𝕜)] [SecondCountableTopology (GL (Fin m) 𝕜)] {ν : Measure (GL (Fin m) 𝕜)} (hν : IsBiInvariantHaarMeasure ν)
    {α : GL (Fin m) 𝕜 → ℂ} (hα : IsContinuousCompactSupport₅ α) {F φ : G k m → ℂ} (hF : Continuous F) (ne : ConverseTheoremPreliminaries.IsUnipotentEquivariant₃ 1 F) (cn : HasCompactSupportModUnipotent F) (hφ : Continuous φ) (bφ : ∃ C, ∀ g, ‖φ g‖ ≤ C) (iφ : IsInvariantRationalUnipotentFromRow 0 φ) (s : ℂ) :
    ∫ h, AdaptedFunctions.cj ν P.j α F h * φ h * exp (s * lnd h) ∂qm k m 0 = ∫ h, F h * exp (s * lnd h) * AdaptedFunctions.cj ν P.j (fun x => α x⁻¹ * exp (s * ld x)) φ h ∂qm k m 0 := by
  obtain ⟨h1, h2, h3⟩ := hν
  have O := B.om k m
  have := adj B hn ν A.cont.1 (β := fun x => α x * exp (s * ld x⁻¹)) (A := fun h => F h * exp (s * lnd h))
    ⟨hα.1.mul (continuous_const.mul (continuous_ofReal.comp ((continuous_logDet_infinitePlace B A hP).comp continuous_inv))).cexp, hα.2.mul_right⟩
    (hF.mul (continuous_const.mul (continuous_ofReal.comp O.lnd.1)).cexp) (fun y g hy => by simp only [ne y g hy, logNormDet_unipotent_mul₅ B hy, mul_assoc])
    (by obtain ⟨Ω, a, b⟩ := cn; exact ⟨Ω, a, fun g hg => b g (left_ne_zero_of_mul hg)⟩) hφ bφ iφ
  simp only [inv_inv] at this
  rw [← this]
  refine integral_congr_ae (ae_of_all _ fun h => ?_)
  simp only [AdaptedFunctions.cj]
  rw [mul_right_comm, ← integral_mul_const]
  congr 2
  funext x
  have e : lnd h = ld x⁻¹ + lnd (h * P.j x) := by
    rw [← logNormDet_archimedean_embedding A hP, add_comm, ← O.lnd.2.1, map_inv, mul_inv_cancel_right]
  rw [e]; push_cast; rw [mul_add, exp_add]; ring

theorem fac (B : St_base) (hn : PoincareParseval.UnipotentQuotientFiniteMeasure) (A : PlaceFactorProperties P m) (hP : P.Inf) [LocallyCompactSpace (GL (Fin m) 𝕜)] [SecondCountableTopology (GL (Fin m) 𝕜)] {ν : Measure (GL (Fin m) 𝕜)} (hν : IsBiInvariantHaarMeasure ν)
    {u : List ℂ} {α α' : GL (Fin m) 𝕜 → ℂ} (hα : IsKernelPair₂ ν u α α') {F φ : G k m → ℂ} (hF : Continuous F) (ne : ConverseTheoremPreliminaries.IsUnipotentEquivariant₃ 1 F) (cn : HasCompactSupportModUnipotent F) (hφ : Continuous φ) (bφ : ∃ C, ∀ g, ‖φ g‖ ≤ C) (iφ : IsInvariantRationalUnipotentFromRow 0 φ)
    {l : Multiset ℂ} (hl : WkI ν P.j l φ) (s : ℂ) : ∫ h, AdaptedFunctions.cj ν P.j α' F h * φ h * exp (s * lnd h) ∂qm k m 0 =
      (u.map fun a => (l.map fun z => a - z - s).prod).prod * ∫ h, AdaptedFunctions.cj ν P.j α F h * φ h * exp (s * lnd h) ∂qm k m 0 := by
  rw [mellin_convolution_transpose B hn A hP hν hα.1 hF ne cn hφ bφ iφ, mellin_convolution_transpose B hn A hP hν hα.2.1 hF ne cn hφ bφ iφ, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun h => ?_)
  have := hν.1
  have e := hl.2 _ (hα.2.2 l s) h
  have c : ∀ {β : GL (Fin m) 𝕜 → ℂ}, IsContinuousCompactSupport₅ β → IsContinuousCompactSupport₅ fun x => β x⁻¹ * exp (s * ld x) := fun hβ =>
    ⟨(cc_inv hβ).1.mul (continuous_const.mul (continuous_ofReal.comp (continuous_logDet_infinitePlace B A hP))).cexp, (cc_inv hβ).2.mul_right⟩
  simp only [AdaptedFunctions.cj, sub_mul, mul_assoc] at e ⊢
  have i1 := integrable_mul_rightTranslate_along_hom ν A.cont.1 (c hα.1) hφ h
  have i2 := integrable_mul_rightTranslate_along_hom ν A.cont.1 (c hα.2.1) hφ h
  simp only [mul_assoc] at i1 i2
  rw [integral_sub i2 (i1.const_mul _), integral_const_mul, sub_eq_zero] at e
  rw [e]; ring

theorem weightedNorm_eq_lintegral_tensor (B : St_base) (A : PlaceFactorProperties P m) (hP : P.Inf) {b : G k m → ℂ} (hb : Continuous b) {ω : ℝ → ℝ} (hω : Continuous ω) {f : GL (Fin m) 𝕜 → ℂ} (hf : Continuous f) :
    nw (P.lam b) ω f = ∫⁻ h, ‖P.placeTensor f b h‖ₑ ^ 2 * ENNReal.ofReal (ω (ld (P.π h))) ^ 2 ∂qm k m 0 := by
  have m1 : Measurable fun g : GL (Fin m) 𝕜 => (‖f g‖ₑ * ENNReal.ofReal (ω (ld g))) ^ 2 :=
    (hf.measurable.enorm.mul (hω.comp (continuous_logDet_infinitePlace B A hP)).measurable.ennreal_ofReal).pow_const 2
  unfold nw AdelicFactorPlace.lam
  rw [lintegral_map m1 A.cont.2.1.measurable, lintegral_withDensity_eq_lintegral_mul _ (f := fun h => ‖b (P.off h)‖ₑ ^ 2) ((hb.comp A.cont.2.2).measurable.enorm.pow_const 2)
    (g := fun h => (‖f (P.π h)‖ₑ * ENNReal.ofReal (ω (ld (P.π h)))) ^ 2) (m1.comp A.cont.2.1.measurable)]
  refine lintegral_congr fun h => ?_
  simp only [AdelicFactorPlace.placeTensor, Pi.mul_apply, enorm_mul]
  ring

theorem ofReal_weight_add_sq_le_exp_sq_mul {a' a L : ℝ} {ω : ℝ → ℝ} (h : IsModerateWeight a' a ω) (h1 : -1 / 2 < a') (h2 : a' ≤ a) (h3 : a < 0) {x y : ℝ} (hy : |y| ≤ L) :
    ENNReal.ofReal (ω (x + y)) ^ 2 ≤ ENNReal.ofReal (Real.exp L) ^ 2 * ENNReal.ofReal (ω x) ^ 2 := by
  rw [← mul_pow, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine pow_le_pow_left' (ENNReal.ofReal_le_ofReal ((h.2.2 x y).trans ?_)) 2
  rw [mul_comm]
  obtain ⟨p, q⟩ := abs_le.1 hy
  refine mul_le_mul_of_nonneg_right (max_le ?_ ?_) (h.2.1 x).le <;> refine Real.exp_le_exp.2 ?_ <;> rcases le_total y 0 with r | r <;> nlinarith

omit [AdeleTopologyProperties k] in
theorem lnd_eq_ld_add_lnd_off (B : St_base) (A : PlaceFactorProperties P m) (hP : P.Inf) (h : G k m) : lnd h = ld (P.π h) + lnd (P.off h) := by
  rw [← logNormDet_archimedean_embedding A hP, add_comm, ← (B.om k m).lnd.2.1, A.off.2.2.2.2]

end GeneralLinearForms.Proofs₂.PoincareParseval_low0
