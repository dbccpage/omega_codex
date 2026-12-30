import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.BorelJacquet.Basic
open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate InnerProductSpace Topology Matrix.Norms.Operator Classical GeneralLinearForms.MultOne
noncomputable section
namespace GeneralLinearForms.BorelJacquet
open GeneralLinearForms.MultOne (IsInvariant CuspRep)
open GeneralLinearForms.Spectrum (IsUnitary Central IsCell Reps m1 sc IsContinuousCompactSupport₄ rightConvolution₆ IsSubrep space)
open GeneralLinearForms.RankinSelbergDefinitions (AdelicBoundedContinuous IsCuspidalFunction₂ Lev Near AdeleTopologyProperties IsSmoothVector₃ gv lnd jE glInfiniteComponent)
open GeneralLinearForms.ConverseTheoremPreliminaries (cv)
open GeneralLinearForms.GodementJacquet (HasModerateGrowthOfOrder IsRapidlyDecreasingOnBands)
open GeneralLinearForms.KernelsHeckeCharacters (Ker)
open GeneralLinearForms.Main.Top
attribute [local instance 100] LieRing.ofAssociativeRing
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} {η : (Ad k)ˣ →* ℂ} {r : ℕ} {e : Fin r → Lie k n} {μ : Measure (G k n ⧸ RationalTimesCentre k n)}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {U : G k n →* H ≃ₗᵢ[ℂ] H} {J : (G k n → ℂ) →ₗ[ℂ] H}

namespace GoodKernels
open GeneralLinearForms.MultOne (chi chi_cont chi_ne chi_mul chi_norm tw_apply)
open GeneralLinearForms.ClassicalMaassForms (tw)
open GeneralLinearForms.ConverseTheoremPreliminaries (IsPositiveScalarInvariant mu0)
open GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_cjC (bd)
open scoped Pointwise ENNReal

theorem chi_conj (u : ℝ) (g : G k n) : conj (chi u g) = chi (-u) g := by
  simp only [chi, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]; congr 1; push_cast; ring
theorem chi_neg (u : ℝ) (g : G k n) : chi u g * chi (-u) g = 1 := by
  rw [← chi_conj, Complex.mul_conj', chi_norm]; simp
theorem key (u : ℝ) (α : G k n → ℝ) (f : G k n → ℂ) :
    rightConvolution₆ (twistedNormalizedKernel u α) f = (((∫ x, α x ∂Measure.haar)⁻¹ : ℝ) : ℂ) • tw (-u) (cv α (tw u f)) := funext fun g => by
  simp only [Pi.smul_apply, smul_eq_mul, tw_apply, cv, rightConvolution₆, chi_mul, ← integral_mul_const, ← integral_const_mul]
  refine congrArg _ (funext fun y => ?_)
  change α y * chi u y / _ * _ = _
  rw [Complex.ofReal_inv]
  linear_combination (-(α y * chi u y * ((∫ x, α x ∂Measure.haar : ℝ) : ℂ)⁻¹ * f (g * y))) * chi_neg u g
theorem key' (u : ℝ) {α : G k n → ℝ} (h : ∀ y, 0 ≤ α y) (f : G k n → ℂ) (g : G k n) :
    ‖rightConvolution₆ (twistedNormalizedKernel u α) f g‖ = (∫ x, α x ∂Measure.haar)⁻¹ * ‖cv α (tw u f) g‖ := by
  rw [key, Pi.smul_apply, norm_smul, tw_apply, norm_mul, chi_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (integral_nonneg h))]
theorem pos {M : (Ad k)ˣ} {α : G k n → ℝ} (h : Ker M α) : 0 < ∫ x, α x ∂Measure.haar :=
  h.cont.integral_pos_of_hasCompactSupport_nonneg_nonzero h.cpt h.pos.2 h.pos.1.ne'
theorem cc (u : ℝ) {M : (Ad k)ˣ} {α : G k n → ℝ} (h : Ker M α) : IsContinuousCompactSupport₄ (twistedNormalizedKernel u α) ∧ ∫ y, ‖twistedNormalizedKernel u α y‖ ∂Measure.haar = 1 := by
  refine ⟨⟨((Complex.continuous_ofReal.comp h.cont).mul (chi_cont u)).div_const _, h.cpt.mono fun y hy e => hy (by simp [twistedNormalizedKernel, e])⟩, ?_⟩
  have : ∀ y, ‖twistedNormalizedKernel u α y‖ = α y / ∫ x, α x ∂Measure.haar := fun y => by
    change ‖α y * chi u y / _‖ = _
    rw [norm_div, norm_mul, chi_norm, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (h.pos.2 y), Real.norm_of_nonneg (pos h).le, mul_one]
  simp only [this, integral_div, div_self (pos h).ne']
theorem convolution_comm_rightTranslation {β : G k n → ℂ} {κ : G k n} (h : ∀ y, β (κ⁻¹ * y * κ) = β y) (f : G k n → ℂ) : rightConvolution₆ β (R κ f) = R κ (rightConvolution₆ β f) := funext fun g => by
  have := (everyPlace_unim_holds k n).1
  simp only [R, rightConvolution₆]
  rw [eq_comm, ← integral_mul_right_eq_self _ κ, ← integral_mul_left_eq_self _ κ⁻¹]
  simp only [h, ← mul_assoc, mul_inv_cancel_right]
theorem cen {β f : G k n → ℂ} (h : Central η f) : Central η (rightConvolution₆ β f) := fun z g => by
  simp only [rightConvolution₆, mul_assoc, h z, mul_left_comm _ (η z)]; exact integral_const_mul _ _
theorem cuspidal_smul (c : ℂ) {f : G k n → ℂ} (h : IsCuspidalFunction₂ f) : IsCuspidalFunction₂ (c • f) := ⟨fun γ g e => congrArg (c * ·) (h.1 γ g e), fun i a b g =>
  (integral_const_mul c _).trans (mul_eq_zero_of_right c (h.2 i a b g))⟩

def cB (u : ℝ) : AdelicBoundedContinuous k n := .ofNormedAddCommGroup (chi u) (chi_cont u) 1 fun g => (chi_norm u g).le
theorem smoothVector_smul₂ (c : ℂ) {w : AdelicBoundedContinuous k n} (h : IsSmoothVector₃ w) : IsSmoothVector₃ (c • w) := (ContDiffOn.const_smul c h).congr fun x (hx : IsUnit x) => by
  simp only [RankinSelbergDefinitions.orb, dif_pos hx, map_smul]
theorem smoothVector_mul {w w' : AdelicBoundedContinuous k n} (h : IsSmoothVector₃ w) (h' : IsSmoothVector₃ w') : IsSmoothVector₃ (w * w') := (ContDiffOn.mul h h').congr fun x (hx : IsUnit x) => by
  simp only [RankinSelbergDefinitions.orb, dif_pos hx]; rfl
theorem sm_cB₂ (h7 : InvariantSmoothingKernelsSmallSupport k n) (u : ℝ) : IsSmoothVector₃ (cB u : AdelicBoundedContinuous k n) := by
  obtain ⟨N, hN, h⟩ := s_KernelsHeckeCharacters_St_nz k n (chi u) 1 (chi_cont u) (chi_ne u 1)
  obtain ⟨α, ⟨⟨M, hM⟩, -, s⟩, sα⟩ := h7 N hN
  obtain ⟨w, e, s⟩ := s (cB u)
  have e' : ∀ g, cv α (chi u) g = (∫ y, α y * chi u y ∂Measure.haar) * chi u g := fun g => by
    simp only [cv, chi_mul, ← integral_mul_const, mul_assoc, mul_comm (chi u g)]
  have c0 : ∫ y, α y * chi u y ∂Measure.haar ≠ 0 := fun c => h M α hM sα (by
    rw [show cv α (chi u) = 0 from funext fun g => by rw [e', c, zero_mul]; rfl]; simp [cv])
  convert smoothVector_smul₂ (∫ y, α y * chi u y ∂Measure.haar)⁻¹ s using 1
  ext g
  change chi u g = _ * w g
  rw [(congrFun e g).trans (e' g), inv_mul_cancel_left₀ c0]
theorem bc (h7 : InvariantSmoothingKernelsSmallSupport k n) (u : ℝ) {α : G k n → ℝ} (h : IsConjugationInvariantSmoothingKernel α) (w : AdelicBoundedContinuous k n) : ∃ w' : AdelicBoundedContinuous k n, ⇑w' = rightConvolution₆ (twistedNormalizedKernel u α) w ∧ IsSmoothVector₃ w' ∧ ‖w'‖ ≤ ‖w‖ := by
  obtain ⟨w', e, s⟩ := h.2.2 (w * cB u)
  have e' : ⇑((((∫ x, α x ∂Measure.haar)⁻¹ : ℝ) : ℂ) • (w' * cB (-u)) : AdelicBoundedContinuous k n) = rightConvolution₆ (twistedNormalizedKernel u α) w := by
    rw [key, show cv α (tw u w) = w' from e.symm]; rfl
  refine ⟨_, e', smoothVector_smul₂ _ (smoothVector_mul s (sm_cB₂ h7 _)), (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun g => ?_⟩
  obtain ⟨c, c1⟩ := cc u h.1.choose_spec
  rw [e']
  exact (bd (c.1.integrable_of_hasCompactSupport c.2) _ _ fun y _ => w.norm_coe_le_norm _).trans_eq (by rw [c1, one_mul])

theorem loc {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] {Φ Ψ : A → ℂ} (h : ContDiffOn ℝ (⊤ : ℕ∞) Ψ {x | IsUnit x}) {x : Aˣ}
    (e : ∀ᶠ y in 𝓝 x, Φ y.val = Ψ y.val) : ContDiffWithinAt ℝ (⊤ : ℕ∞) Φ {x | IsUnit x} x.val := by
  have := FiniteDimensional.complete ℝ A
  refine (h _ x.isUnit).congr_of_eventuallyEq (mem_nhdsWithin_of_mem_nhds ?_) e.self_of_nhds
  filter_upwards [Units.isOpenEmbedding_val.isOpenMap.image_mem_nhds e]
  rintro _ ⟨y, hy, rfl⟩
  exact hy
theorem smooth {β f : G k n → ℂ} (c : IsContinuousCompactSupport₄ β) (h : ∀ w : AdelicBoundedContinuous k n, ∃ w' : AdelicBoundedContinuous k n, ⇑w' = rightConvolution₆ β w ∧ IsSmoothVector₃ w' ∧ ‖w'‖ ≤ ‖w‖) (cf : Continuous f) :
    IsSmooth (rightConvolution₆ β f) := fun g => by
  refine ⟨fun x => if h : IsUnit x then rightConvolution₆ β f (g * atInf h.unit) else 0, ?_, fun x => by simp⟩
  rintro _ ⟨x, rfl⟩
  obtain ⟨W, cW, hW⟩ := exists_compact_mem_nhds (g * atInf x)
  obtain ⟨a, a1, -, ac, -⟩ := exists_continuous_one_zero_of_isCompact (cW.mul c.2) isClosed_empty (Set.disjoint_empty _)
  have ca : Continuous fun y => a y • f y := a.continuous.smul cf
  obtain ⟨B, hB⟩ := ca.bounded_above_of_compact_support ac.smul_right
  obtain ⟨w, e, s, -⟩ := h (.ofNormedAddCommGroup _ ca B hB)
  refine loc ((BoundedContinuousFunction.evalCLM ℝ g).contDiff.comp_contDiffOn s) ?_
  filter_upwards [(continuous_const.mul (adelicAnalysis_aux_three_holds k n).cont.2.1).continuousAt.preimage_mem_nhds hW] with y hy
  simp only [Function.comp, RankinSelbergDefinitions.orb, dif_pos y.isUnit, IsUnit.unit_of_val_units]
  refine Eq.trans ?_ (congrFun e (g * jE y)).symm
  refine Proofs₂.GlobalArchimedeanVectors_cjC.cong _ _ fun z hz => ?_
  change _ = a _ • f _
  rw [show a (g * jE y * z) = 1 from a1 (Set.mul_mem_mul hy (subset_tsupport _ hz))]
  exact (one_smul ℝ _).symm

theorem godement_twisted_kernel_convolution_bound_and_symm (b : Base η μ U J) {u : ℝ} (hu : ∀ f : G k n → ℂ, Central η f → IsPositiveScalarInvariant (tw u f)) {M : (Ad k)ˣ} {α : G k n → ℝ} (h : Ker M α) :
    ∃ C : ℝ, ∀ w : AdelicBoundedContinuous k n, IsCuspidalFunction₂ w → Central η ⇑w → (∀ g, ‖rightConvolution₆ (twistedNormalizedKernel u α) w g‖ ≤ C * ∫ x, ‖w x‖ ∂m1 k n) ∧
    ∀ w' : AdelicBoundedContinuous k n, IsCuspidalFunction₂ w' → Central η ⇑w' → sc (rightConvolution₆ (twistedNormalizedKernel u α) w) w' = sc w (rightConvolution₆ (twistedNormalizedKernel u α) w') := by
  obtain ⟨C, hC⟩ := s_KernelsHeckeCharacters_godementBound k n M α b.hn h
  have E := s_ClassicalMaassForms_St_Etw k n u
  have p : (mu0 k n Set.univ)⁻¹ * mu0 k n Set.univ = 1 := b.ms.1.measure_univ
  have p0 : mu0 k n Set.univ ≠ 0 := fun e => by simp [e] at p
  have p1 : mu0 k n Set.univ ≠ ⊤ := fun e => by simp [e] at p
  have : IsFiniteMeasure (mu0 k n) := ⟨p1.lt_top⟩
  refine ⟨(∫ x, α x ∂Measure.haar)⁻¹ * (|C| * (mu0 k n Set.univ).toReal), fun w cu z => ⟨fun g => ?_, fun w' cu' z' => ?_⟩⟩
  · have := (hC _ ((E w).1 w.continuous) ((E w).2.2.2.2.1 cu) (hu w z) g).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_abs_self C)) _)
    rw [← ofReal_integral_norm_eq_lintegral_enorm ((w * cB u).integrable _), ← ENNReal.ofReal_mul (abs_nonneg C), ← ofReal_norm,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (abs_nonneg C) (integral_nonneg fun _ => norm_nonneg _))] at this
    rw [key' u h.pos.2, mul_assoc, m1, integral_smul_measure, mul_assoc, ENNReal.toReal_inv, smul_eq_mul,
      mul_inv_cancel_left₀ (ENNReal.toReal_ne_zero.2 ⟨p0, p1⟩)]
    exact mul_le_mul_of_nonneg_left (this.trans_eq (congrArg _ (congrArg _ (funext (E w).2.1)))) (inv_pos.2 (pos h)).le
  · have := (s_KernelsHeckeCharacters_St_sa2 k n (tw u w) (star (w' * cB u)) b.hn ((E w).1 w.continuous) ((E w).2.2.2.2.1 cu).1 (hu w z)
      ((w * cB u).integrable _) (fun γ g e => congrArg conj (((E w').2.2.2.2.1 cu').1 γ g e)) fun x g => congrArg conj (hu w' z' x g)).2.2 M α h
    have e : ∀ g, cv α (star (w' * cB u) : AdelicBoundedContinuous k n) g = conj (cv α (tw u w') g) := fun g => by
      simp only [cv, ← integral_conj, map_mul, Complex.conj_ofReal]; rfl
    have e' : ∀ g, (star (w' * cB u) : AdelicBoundedContinuous k n) g = conj (w' g) * chi (-u) g := fun g => by rw [← chi_conj, ← map_mul]; rfl
    simp only [e, e', tw_apply u w] at this
    simp only [sc, m1, integral_smul_measure, key, Pi.smul_apply, smul_eq_mul, tw_apply (-u), map_mul, Complex.conj_ofReal, chi_conj, neg_neg,
      mul_assoc, mul_left_comm (w _) (Complex.ofReal _), integral_const_mul]
    congr 2
    convert this using 3 <;> ring
end GoodKernels

theorem borelJacquet_good_kernels (b : Base η μ U J) (h3 : St_lie k n) (h7 : InvariantSmoothingKernelsSmallSupport k n) (h8 : ConvolutionGrowthAndRapidDecay k n) :
    St_good n η := by
  obtain ⟨u, hu⟩ := Spectrum.exists_u b.hn b.hη
  refine ⟨u, fun α h => ?_⟩
  obtain ⟨M, hM⟩ := h.1
  have E := s_ClassicalMaassForms_St_Etw k n
  have sm : ∀ f, Continuous f → IsSmoothWithLevel (rightConvolution₆ (twistedNormalizedKernel u α) f) ∧ (IsCuspidalFunction₂ f → IsCuspidalFunction₂ (rightConvolution₆ (twistedNormalizedKernel u α) f)) ∧ (Central η f → Central η (rightConvolution₆ (twistedNormalizedKernel u α) f)) := fun f c => by
    obtain ⟨-, l, cu, -⟩ := s_KernelsHeckeCharacters_St_cv1 k n M α _ hM ((E u f).1 c)
    refine ⟨⟨GoodKernels.smooth (GoodKernels.cc u hM).1 (GoodKernels.bc h7 u h) c, (h3.2.1 M _ ?_).1⟩, fun a => ?_, GoodKernels.cen⟩ <;> rw [GoodKernels.key]
    · exact fun y g hy => congrArg (_ * ·) ((E (-u) _).2.2.2.2.2.1 M l y g hy)
    · exact GoodKernels.cuspidal_smul _ ((E (-u) _).2.2.2.2.1 (cu ((E u f).2.2.2.2.1 a)))
  refine ⟨GoodKernels.cc u hM, fun κ f hκ => GoodKernels.convolution_comm_rightTranslation (fun y => ?_) f, sm, GoodKernels.bc h7 u h, fun s f mg cu z => ?_, GoodKernels.godement_twisted_kernel_convolution_bound_and_symm b hu hM⟩
  · rw [twistedNormalizedKernel, twistedNormalizedKernel, h.2.1 κ y hκ, lnd, lnd, map_mul, map_mul, map_inv, inv_mul_cancel_comm]
  · have i := inv_pos.2 (GoodKernels.pos hM)
    obtain ⟨⟨C, hC⟩, -⟩ := (godement_jacquet_aux_four k n _ ((h8 s M α _ hM ⟨(E u f).1 mg.1, mg.2.imp fun C hC g => ((E u f).2.1 g).trans_le (hC g)⟩).2
      ((E u f).2.2.2.2.1 cu))).2.2.2 b.hn fun a g => mul_left_cancel₀ i.ne' (by
        rw [← GoodKernels.key' u hM.pos.2, ← GoodKernels.key' u hM.pos.2, GoodKernels.cen z, norm_mul, b.hη.2.1, one_mul])
    exact ⟨.ofNormedAddCommGroup _ (h3.2.2.1 _ (sm f mg.1).1).1 _ fun g =>
      (GoodKernels.key' u hM.pos.2 f g).trans_le (mul_le_mul_of_nonneg_left (hC g) i.le), rfl⟩
end GeneralLinearForms.BorelJacquet
