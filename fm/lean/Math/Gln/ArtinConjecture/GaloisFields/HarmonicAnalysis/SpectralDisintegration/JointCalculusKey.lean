import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.SpectralDisintegration.CalculusPowersKey
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
open NumberField Filter Complex MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.SpectralDisintegrationKey
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.HeckeFunctionalCalculus ArtinGalois.AutomorphicHeckeAnalysis.Kx ArtinGalois.AutomorphicHeckeAnalysis.JointSpectralRepresentation

theorem calc_pow' {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {Y : Type} [MeasurableSpace Y]
    (Ψ : (Y → ℂ) → H →L[ℂ] H) (h1 : Ψ 1 = 1) (hmul : ∀ m m', IsBoundedMeasurable₃ m → IsBoundedMeasurable₃ m' → Ψ (m * m') = Ψ m * Ψ m')
    {f : Y → ℂ} (hf : IsBoundedMeasurable₃ f) (n : ℕ) : Ψ (f ^ n) = Ψ f ^ n := by
  cases n with
  | zero => simpa using h1
  | succ n => exact calc_pow Ψ hmul hf n

variable {k : Type} [Field k] [NumberField k] {r : ℕ} [IsTotallyComplex k]

theorem ident (LocalMomentDerivative : MomentsDetermineMeasure) (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) (Φ : (Dat k → ℂ) → FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z)
    (Rop : (RamanujanSelberg.G k r → ℂ) → FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z) (hC : IsCalc Z Sg Φ Rop)
    (hS2 : ∀ v, Z.L2 Sg v → ∃ ν d, Z.IsMixedSpectralMeasure Sg v v ν d)
    (hInv : ∀ G, IsBoundedMeasurable₃ G → ∀ f ∈ SphericalClosedSpan Z Sg, Φ G f ∈ SphericalClosedSpan Z Sg) [CompleteSpace (SphericalClosedSpan Z Sg)]
    (G₀ : Dat k → ℝ) (xi : ℝ → Dat k) (hG₀ : Measurable G₀) (hxi : Measurable xi) (hG₀b : ∀ x, |G₀ x| ≤ 2)
    (hxG : ∀ x, xi (G₀ x) = x)
    (Ψ : ((Bool → ℂ) → ℂ) → SphericalClosedSpan Z Sg →L[ℂ] SphericalClosedSpan Z Sg) (μ : SphericalClosedSpan Z Sg → Measure (Bool → ℂ))
    (A0 : SphericalClosedSpan Z Sg →L[ℂ] SphericalClosedSpan Z Sg) (hA0 : ∀ a, (A0 a : FundamentalDomainL2 Z) = Φ (fun x => (G₀ x : ℂ)) a) (hA0s : star A0 = A0)
    (h1 : Ψ 1 = 1) (hμf : ∀ w, IsFiniteMeasure (μ w)) (hμb : ∀ w, ∀ᵐ y ∂μ w, ‖y false‖ ≤ ‖A0‖)
    (hn : ∀ m, IsBoundedMeasurable₃ m → ∀ w, ‖Ψ m w‖ ^ 2 = ∫ y, ‖m y‖ ^ 2 ∂μ w)
    (hst : ∀ m, IsBoundedMeasurable₃ m → Ψ (star m) = star (Ψ m)) (hsmul : ∀ (c : ℂ) m, IsBoundedMeasurable₃ m → Ψ (c • m) = c • Ψ m)
    (hmul : ∀ m m', IsBoundedMeasurable₃ m → IsBoundedMeasurable₃ m' → Ψ (m * m') = Ψ m * Ψ m')
    (hadd : ∀ m m', IsBoundedMeasurable₃ m → IsBoundedMeasurable₃ m' → Ψ (m + m') = Ψ m + Ψ m')
    (hco : ∀ m, IsBoundedMeasurable₃ m → IsBoundedMeasurable₃ (fun y => y false * m y) → Ψ (fun y => y false * m y) = A0 * Ψ m) :
    ∀ G, IsBoundedMeasurable₃ G → ∀ a : SphericalClosedSpan Z Sg, (Ψ (fun y => G (xi (y false).re)) a : FundamentalDomainL2 Z) = Φ G a := by
  set Gc : Dat k → ℂ := fun x => (G₀ x : ℂ) with hGcdef
  have hGc : IsBoundedMeasurable₃ Gc := ⟨Complex.measurable_ofReal.comp hG₀, 2, fun x => by
    simpa [hGcdef, Complex.norm_real] using hG₀b x⟩
  set R : ℝ := max 2 ‖A0‖
  set s : Set (Bool → ℂ) := {y | ‖y false‖ ≤ R} with hsdef
  have hsm : MeasurableSet s := measurableSet_le (measurable_pi_apply false).norm measurable_const
  have hs_ae : ∀ w, ∀ᵐ y ∂μ w, y ∈ s := fun w => by
    filter_upwards [hμb w] with y hy using hy.trans (le_max_right _ _)
  have hind : Ψ (s.indicator (1 : (Bool → ℂ) → ℂ)) = 1 := calc_ind Ψ μ h1 hn hadd hsmul s hsm hs_ae
  have hbind : IsBoundedMeasurable₃ (s.indicator (1 : (Bool → ℂ) → ℂ)) :=
    ⟨measurable_const.indicator hsm, 1, fun y => by by_cases h : y ∈ s <;> simp [h]⟩
  set cl : (Bool → ℂ) → ℂ := fun y => y false * s.indicator (1 : (Bool → ℂ) → ℂ) y with hcldef
  have hcl : IsBoundedMeasurable₃ cl := by
    refine ⟨(measurable_pi_apply false).mul hbind.1, R, fun y => ?_⟩
    by_cases h : y ∈ s
    · have h' : ‖y false‖ ≤ R := h
      simp [hcldef, Set.indicator_of_mem h, h']
    · simp [hcldef, h]; exact (le_max_left _ _).trans' (by norm_num)
  have hΨcl : Ψ cl = A0 := by rw [hcldef, hco _ hbind hcl, hind, mul_one]
  have hΨcls : Ψ (star cl) = A0 := by rw [hst cl hcl, hΨcl, hA0s]
  have hmono : ∀ n m : ℕ, Ψ (cl ^ n * (star cl) ^ m) = A0 ^ (n + m) := fun n m => by
    rw [hmul _ _ (boundedMeasurable_pow hcl n) (boundedMeasurable_pow (star_boundedMeasurable hcl) m), calc_pow' Ψ h1 hmul hcl, calc_pow' Ψ h1 hmul (star_boundedMeasurable hcl),
      hΨcl, hΨcls, pow_add]
  have hpowCalculus : ∀ (N : ℕ) (a : SphericalClosedSpan Z Sg), ((A0 ^ (N + 1)) a : FundamentalDomainL2 Z) = Φ (Gc ^ (N + 1)) a := by
    intro N a
    induction N with
    | zero => simp [hA0]
    | succ N ih =>
      rw [pow_succ' A0 (N + 1), ContinuousLinearMap.mul_apply, hA0, ih, pow_succ' Gc (N + 1),
        hC.1 _ _ hGc (boundedMeasurable_pow hGc _), ContinuousLinearMap.mul_apply]
  have hdiag : ∀ (v : RamanujanSelberg.G k r → ℂ) (hv : Z.L2 Sg v) (G : Dat k → ℂ), IsBoundedMeasurable₃ G →
      inner ℂ (hv.2.2.2.toLp v : FundamentalDomainL2 Z) ((Ψ (fun y => G (xi (y false).re)) ⟨_, gen_mem Z hv⟩ : SphericalClosedSpan Z Sg) : FundamentalDomainL2 Z) =
        inner ℂ (hv.2.2.2.toLp v : FundamentalDomainL2 Z) (Φ G (hv.2.2.2.toLp v)) := by
    intro v hv G hG
    set a : SphericalClosedSpan Z Sg := ⟨_, gen_mem Z hv⟩
    obtain ⟨ν, d, hsp⟩ := hS2 v hv
    haveI := hsp.1
    haveI := hμf a
    have c5 : ∀ G', IsBoundedMeasurable₃ G' → ∫ x, G' x * d x ∂ν = inner ℂ (hv.2.2.2.toLp v) (Φ G' (hv.2.2.2.toLp v)) :=
      fun G' hG' => hC.2.2.2.2 v v ν d G' hv hv hsp hG'
    have hpi : ∀ m, IsBoundedMeasurable₃ m → inner ℂ (a : FundamentalDomainL2 Z) ((Ψ m a : SphericalClosedSpan Z Sg) : FundamentalDomainL2 Z) = ∫ y, m y ∂μ a := fun m hm => by
      rw [← Submodule.coe_inner]
      exact psi_inner Ψ (μ a) a h1 (fun m' hm' => hn m' hm' a) hadd hsmul m hm
    have hpow : ∀ N : ℕ, inner ℂ (a : FundamentalDomainL2 Z) ((A0 ^ N) a : FundamentalDomainL2 Z) = ∫ x, (Gc x) ^ N * d x ∂ν := by
      intro N
      cases N with
      | zero =>
        simp only [pow_zero, ContinuousLinearMap.one_apply, one_mul]
        have hm0 := hsp.2.2.2.2 [] [] (by simp)
        simp only [evW, hkW, List.map_nil, List.prod_nil, List.foldr_nil, star_one, one_mul] at hm0
        rw [hm0, show (a : FundamentalDomainL2 Z) = hv.2.2.2.toLp v from rfl, inner_toLp]
        refine integral_congr_ae (Eventually.of_forall fun g => ?_)
        simp [mul_comm]
      | succ N =>
        rw [hpowCalculus N a]
        have := c5 (Gc ^ (N + 1)) (boundedMeasurable_pow hGc _)
        simp only [Pi.pow_apply] at this
        rw [this]
    set P : Measure ℂ := (μ a).map (fun y => y false)
    have hPm : Measurable fun y : Bool → ℂ => y false := measurable_pi_apply false
    haveI : IsFiniteMeasure P := Measure.isFiniteMeasure_map _ _
    have hPb : ∀ᵐ z ∂P, ‖z‖ ≤ R := by
      rw [ae_map_iff hPm.aemeasurable (measurableSet_le measurable_norm measurable_const)]
      exact hs_ae a
    have hmom := LocalMomentDerivative (Dat k) P ν d G₀ R hsp.2.1 hsp.2.2.1 hG₀ (fun x => (hG₀b x).trans (le_max_left _ _)) hPb
      (fun n m => by
        rw [integral_map (f := fun z : ℂ => z ^ n * (starRingEnd ℂ) z ^ m) hPm.aemeasurable
          (by fun_prop : Continuous fun z : ℂ => z ^ n * (starRingEnd ℂ) z ^ m).aestronglyMeasurable]
        have e1 : ∫ y, y false ^ n * (starRingEnd ℂ) (y false) ^ m ∂μ a = ∫ y, (cl ^ n * (star cl) ^ m) y ∂μ a := by
          refine integral_congr_ae ?_
          filter_upwards [hs_ae a] with y hy
          simp [hcldef, hy]
        rw [e1, ← hpi _ (mul_boundedMeasurable (boundedMeasurable_pow hcl n) (boundedMeasurable_pow (star_boundedMeasurable hcl) m)), hmono, hpow])
    have hGm : IsBoundedMeasurable₃ (fun z : ℂ => G (xi z.re)) := by
      obtain ⟨hGm, B, hB⟩ := hG
      exact ⟨hGm.comp (hxi.comp Complex.measurable_re), B, fun z => hB _⟩
    have hGy : IsBoundedMeasurable₃ (fun y : Bool → ℂ => G (xi (y false).re)) := by
      obtain ⟨hGm, B, hB⟩ := hG
      exact ⟨hGm.comp (hxi.comp (Complex.measurable_re.comp hPm)), B, fun y => hB _⟩
    rw [hpi _ hGy, ← c5 G hG]
    have := hmom _ hGm
    rw [integral_map hPm.aemeasurable hGm.1.aestronglyMeasurable] at this
    rw [this]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [hxG]
  intro G hG
  set S : Set (FundamentalDomainL2 Z) := {f | ∃ (u : RamanujanSelberg.G k r → ℂ) (hu : Z.L2 Sg u), f = hu.2.2.2.toLp u}
  have hSW : ∀ x ∈ S, x ∈ SphericalClosedSpan Z Sg := by rintro _ ⟨u, hu, rfl⟩; exact gen_mem Z hu
  set Aq : FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z := (SphericalClosedSpan Z Sg).subtypeL ∘L (Ψ (fun y => G (xi (y false).re))) ∘L ((SphericalClosedSpan Z Sg).orthogonalProjection)
  have hAq : ∀ x (hx : x ∈ SphericalClosedSpan Z Sg), Aq x = (Ψ (fun y => G (xi (y false).re)) ⟨x, hx⟩ : FundamentalDomainL2 Z) := by
    intro x hx
    simp only [Aq, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
    rw [Submodule.orthogonalProjection_mem_subspace_eq_self (K := SphericalClosedSpan Z Sg) ⟨x, hx⟩]
  have hdiagS : ∀ x ∈ S, inner ℂ ((Aq - Φ G) x) x = 0 := by
    rintro _ ⟨v, hv, rfl⟩
    rw [ContinuousLinearMap.sub_apply, inner_sub_left, hAq _ (gen_mem Z hv), ← inner_conj_symm,
      hdiag v hv G hG, inner_conj_symm, sub_self]
  have polarization_condition := polar_zero S (gen_lin Z) (Aq - Φ G) hdiagS
  have hext := ext_closure S Aq (Φ G) (fun x hx y hy => by
      have := polarization_condition y hy x hx
      rwa [ContinuousLinearMap.sub_apply, inner_sub_left, sub_eq_zero] at this)
    (fun x hx => by simp only [Aq, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]; exact Submodule.coe_mem _)
    (fun x hx => hInv G hG x hx)
  intro a
  rw [← hAq a a.2]
  exact hext a a.2

end ArtinGaloisProofs.SpectralDisintegrationKey
