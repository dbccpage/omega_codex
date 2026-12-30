import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.Kernels.IntegrandBounds

open Filter Complex RamanujanSelberg Matrix MeasureTheory Finset
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.KernelIntegralHolomorphy
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.Proofs₂.RightTriangularIntegral

variable {𝕜 : Type} [RCLike 𝕜] (hch : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules) [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) [BorelSpace 𝕜ˣ] (ν : Measure 𝕜ˣ)
  (hν : ∀ k : 𝕜ˣ → ℂ, (IUc μ k ↔ Integrable k ν) ∧ UnitsIntegral μ k = ∫ t, k t ∂ν)
  (hcv : ∀ k k' : 𝕜ˣ → ℂ, IsRapidDecayAtZeroAndInfinity k → IsRapidDecayAtZeroAndInfinity k' → IUc μ k ∧ IsRapidDecayAtZeroAndInfinity (cvU μ k k'))
include hch hν hcv

theorem step (hint : JacquetFunctionals.St_hint) (A : 𝕜ˣ → ℂ) (hA : IsRapidDecayAtZeroAndInfinity A) (x : CharacterEntry) (w : ℂ) (G : ℂ → 𝕜ˣ → ℂ) (hG : Good G) :
    Good fun z => cvU μ (fun t => A t / ArchimedeanWhittaker.ch (x.1, x.2 + z * w) t) (G z) := by
  have kdH : ∀ z : ℂ, IsRapidDecayAtZeroAndInfinity fun t => A t / ArchimedeanWhittaker.ch (x.1, x.2 + z * w) t := fun z => ((hch 𝕜).2.2.2.2.2.2.2 A hA).2.1 _
  have eq : ∀ (z : ℂ) (t : 𝕜ˣ), cvU μ (fun t => A t / ArchimedeanWhittaker.ch (x.1, x.2 + z * w) t) (G z) t = ∫ u, A u / ArchimedeanWhittaker.ch (x.1, x.2 + z * w) u * G z (t / u) ∂ν :=
    fun z t => (hν _).2
  have bI : ∀ R σ : ℝ, Integrable (fun u : 𝕜ˣ => ‖A u‖ * md u.val ^ (-(x.2.re + σ - R * ‖w‖)) + ‖A u‖ * md u.val ^ (-(x.2.re + σ + R * ‖w‖))) ν :=
    fun R σ => (integrable_norm_mul_modulus_rpow hch μ ν hν hcv A hA _).add (integrable_norm_mul_modulus_rpow hch μ ν hν hcv A hA _)
  refine ⟨fun z => (hcv _ _ (kdH z) (hG.kernelCondition_of_family z)).2.1, fun t z₀ => ?_, fun R σ => ?_⟩
  · obtain ⟨C, hC⟩ := hG.2.2 (‖z₀‖ + 1) 0
    have := hint 𝕜ˣ ν (fun u z => A u / ArchimedeanWhittaker.ch (x.1, x.2 + z * w) u * G z (t / u)) _ z₀ 1 one_pos ((bI (‖z₀‖ + 1) 0).const_mul (C * md t.val ^ (0 : ℝ)))
      (fun z _ => ((kdH z).1.mul ((hG.1 z).comp (continuous_const.div' continuous_id))).aestronglyMeasurable)
      (fun u => ((dH hch A x w u).mul (hG.2.1 (t / u))).differentiableOn)
      (fun u z hz => bdI hch μ ν hν hcv A x w G (‖z₀‖ + 1) 0 C hC z (by
        rw [mem_ball_iff_norm] at hz
        have := norm_add_le (z - z₀) z₀
        rw [sub_add_cancel] at this
        linarith) t u)
    have e : (fun z => cvU μ (fun t => A t / ArchimedeanWhittaker.ch (x.1, x.2 + z * w) t) (G z) t) = fun z => ∫ u, A u / ArchimedeanWhittaker.ch (x.1, x.2 + z * w) u * G z (t / u) ∂ν :=
      funext fun z => eq z t
    rw [e]; exact this
  · obtain ⟨C, hC⟩ := hG.2.2 R σ
    refine ⟨C * ∫ u : 𝕜ˣ, (‖A u‖ * md u.val ^ (-(x.2.re + σ - R * ‖w‖)) + ‖A u‖ * md u.val ^ (-(x.2.re + σ + R * ‖w‖))) ∂ν, fun z hz t => ?_⟩
    beta_reduce
    rw [eq]
    refine (norm_integral_le_of_norm_le ((bI R σ).const_mul (C * md t.val ^ σ)) (Eventually.of_forall fun u => bdI hch μ ν hν hcv A x w G R σ C hC z hz t u)).trans (le_of_eq ?_)
    rw [integral_const_mul]; ring

theorem ind (hint : JacquetFunctionals.St_hint) (kk : ℤ → 𝕜ˣ → ℂ) (hkk : ∀ j, IsRapidDecayAtZeroAndInfinity (kk j)) (i : ℤ) (k₀ : 𝕜ˣ → ℂ) (hk₀ : IsRapidDecayAtZeroAndInfinity k₀) (T : List CharacterEntry → 𝕜ˣ → ℂ) (T0 : T [] = k₀)
    (T1 : ∀ y L, T (y :: L) = cvU μ (fun t => kk (i + y.1) t / ArchimedeanWhittaker.ch y t) (T L)) : ∀ (L : List CharacterEntry) (c : List ℂ), Good fun z => T (zs L c z) := by
  intro L
  induction L with
  | nil => intro c; simp only [zs, List.zipWith_nil_left, T0]; exact good_const k₀ hk₀
  | cons y L ih =>
    intro c
    cases c with
    | nil => simp only [zs, List.zipWith_nil_right, T0]; exact good_const k₀ hk₀
    | cons w c =>
      have e : ∀ z, zs (y :: L) (w :: c) z = (y.1, y.2 + z * w) :: zs L c z := fun z => rfl
      simp only [e, T1]
      exact step hch μ ν hν hcv hint (kk (i + y.1)) (hkk _) y w _ (ih c)

omit hch hν hcv [BorelSpace 𝕜] [BorelSpace 𝕜ˣ] [MeasurableSpace 𝕜] in
theorem main : JacquetFunctionals.St_hint → ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanWhittakerIntegrals.UnitsIntegralIsHaar → ArchimedeanWhittakerIntegrals.FactorKernelDecayContourShift → ArchimedeanWhittakerIntegrals.UnitsConvolutionRules → ShiftedKernelsEntire := by
  intro hint hch hhu hkd hcv 𝕜 _ _ _ μ hμ i k₀ L c hk₀ _
  obtain ⟨hb, ν, _, hν⟩ := hhu 𝕜 μ hμ
  have hcv' : ∀ k k' : 𝕜ˣ → ℂ, IsRapidDecayAtZeroAndInfinity k → IsRapidDecayAtZeroAndInfinity k' → IUc μ k ∧ IsRapidDecayAtZeroAndInfinity (cvU μ k k') := fun k k' h h' => ⟨(hcv 𝕜 μ hμ k k' h h').1, (hcv 𝕜 μ hμ k k' h h').2.1⟩
  have gL := ind hch μ ν hν hcv' hint leftFactorKernel (fun j => (hkd 𝕜 j).1) i k₀ hk₀ (leftListKernel μ i k₀) rfl (fun _ _ => rfl) L c
  have gR := ind hch μ ν hν hcv' hint rightFactorKernel (fun j => (hkd 𝕜 j).2.1) i k₀ hk₀ (rightListKernel μ i k₀) rfl (fun _ _ => rfl) L c
  refine ⟨fun t => ⟨gL.2.1 t, gR.2.1 t⟩, fun R σ => ?_⟩
  obtain ⟨C1, h1⟩ := gL.2.2 R σ
  obtain ⟨C2, h2⟩ := gR.2.2 R σ
  refine ⟨max C1 C2, fun z hz t => ⟨(h1 z hz t).trans ?_, (h2 z hz t).trans ?_⟩⟩
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (modulus_units_val_pos t).le _)
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (modulus_units_val_pos t).le _)

end GeneralLinearForms.Proofs₂.KernelIntegralHolomorphy
