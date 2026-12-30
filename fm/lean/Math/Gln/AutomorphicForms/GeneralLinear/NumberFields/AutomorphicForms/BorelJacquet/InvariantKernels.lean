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

namespace InvariantKernels
open GeneralLinearForms.Proofs₂ GeneralLinearForms.Proofs₂.NearIdentityTestVectors GeneralLinearForms.Proofs₂.ConvolutionKernelExistence GeneralLinearForms.Proofs₂.ConvolutionKernelProperties
open scoped Pointwise

theorem smoothVector_of_contDiff {A V : Type} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [NormedAddCommGroup V] [NormedSpace ℂ V]
    {π : Aˣ →* (V →L[ℂ] V)} {v : V} {T : A → V} (hT : ContDiff ℝ (⊤ : ℕ∞) T) (h : ∀ᶠ x in 𝓝 (1 : Aˣ), π x v = T (x⁻¹).val) : SmoothVectorOrbitMap.IsSmoothVector₂ π v := fun r => by
  have := FiniteDimensional.complete ℝ A
  refine (((contDiff_infty.1 hT r).contDiffAt).comp (1 : A) (contDiffAt_ringInverse ℝ (1 : Aˣ))).congr_of_eventuallyEq ?_
  filter_upwards [Units.isOpenEmbedding_val.isOpenMap.image_mem_nhds h]
  rintro _ ⟨x, hx, rfl⟩
  rw [SmoothVectorOrbitMap.orb_unit, Function.comp, Ring.inverse_unit]; exact hx

theorem T_eq (X : Lie k n) : T X = ∑ w, (X * star X).trace.1 w + ∑ w, ((X * star X).trace.2 w).re := by
  simp only [T, S, ComplexPlacesSumSq, trace, diag, mul_apply, Matrix.star_apply, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Complex.re_sum]
  congr 1 <;> rw [eq_comm, Finset.sum_comm] <;> refine Finset.sum_congr rfl fun a _ => ?_ <;> rw [Finset.sum_comm] <;> simp [sq]

theorem T_conj (o : (Lie k n)ˣ) (ho : o.val ∈ unitary (Lie k n)) (X : Lie k n) : T ((o⁻¹).val * X * o.val) = T X := by
  have e : (o⁻¹).val = star o.val := Units.inv_eq_of_mul_eq_one_right ho.2
  have : (star o.val * X * o.val * star (star o.val * X * o.val)).trace = (X * star X).trace := by
    rw [star_mul, star_mul, star_star, mul_assoc, ← mul_assoc o.val, ho.2, one_mul, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, ho.2, one_mul]
  rw [T_eq, T_eq, e, this]

theorem pt_conj (r : ℝ) (o : (Lie k n)ˣ) (ho : o.val ∈ unitary (Lie k n)) (Z : (Lie k n)ˣ) : pt r (o⁻¹ * Z * o) = pt r Z := by
  have h : ∀ Y : (Lie k n)ˣ, (o⁻¹ * Y * o).val - 1 = (o⁻¹).val * (Y.val - 1) * o.val := fun Y => by
    rw [Units.val_mul, Units.val_mul, mul_sub, sub_mul, mul_one, Units.inv_mul]
  rw [pt_eq, pt_eq, h, show (o⁻¹ * Z * o)⁻¹ = o⁻¹ * Z⁻¹ * o by group, h, T_conj o ho, T_conj o ho]

theorem conj_mem_HM_of_mem_KO (Cm : AdelicAnalysis.AdelicGLComponentProperties k n) (M : (Ad k)ˣ) {κ y : G k n} (h : ∀ v, gv v κ ∈ KO v n) (hy : y ∈ FiniteLevelSubgroup Cm M) : κ⁻¹ * y * κ ∈ FiniteLevelSubgroup Cm M :=
  (mem_HM_iff Cm).2 fun v => by
    obtain ⟨a, b⟩ := (mem_HM_iff Cm).1 hy v
    rw [map_mul, map_mul, map_inv]
    refine ⟨mul_mem (mul_mem (inv_mem (h v)) a) (h v), ?_⟩
    have c := (Cm.ko v _).1 (h v)
    rw [show ((gv v κ)⁻¹ * gv v y * gv v κ).val - 1 = ((gv v κ)⁻¹).val * ((gv v y).val - 1) * (gv v κ).val by
      rw [Units.val_mul, Units.val_mul, mul_sub, sub_mul, mul_one, Units.inv_mul]]
    exact (mb.mul (mb.mul (fun i j => (c i j).2) b) fun i j => (c i j).1).mono (by simp)

theorem at2_conj (Cm : AdelicAnalysis.AdelicGLComponentProperties k n) (M : (Ad k)ˣ) (r : ℝ) (κ y : G k n) (h : InMax κ) : at2 Cm M r (κ⁻¹ * y * κ) = at2 Cm M r y := by
  have : κ⁻¹ * y * κ ∈ FiniteLevelSubgroup Cm M ↔ y ∈ FiniteLevelSubgroup Cm M := ⟨fun hy => by
    simpa [mul_assoc] using conj_mem_HM_of_mem_KO Cm M (κ := κ⁻¹) (fun v => by rw [map_inv]; exact inv_mem (h.2 v)) hy, conj_mem_HM_of_mem_KO Cm M h.2⟩
  simp only [at2, this, map_mul, map_inv, pt_conj r (glInfiniteComponent κ) h.1]

theorem smooth (h6 : St_par k n) (Cm : AdelicAnalysis.AdelicGLComponentProperties k n) (M : (Ad k)ˣ) {r : ℝ} (hc : HasCompactSupport (at2 Cm M r)) (hr : ∀ X : Lie k n, T X < r → ‖X‖ ≤ 1 / 2)
    (w : AdelicBoundedContinuous k n) : ∃ w' : AdelicBoundedContinuous k n, ⇑w' = cv (at2 Cm M r) w ∧ IsSmoothVector₃ w' := by
  have := FiniteDimensional.complete ℝ (Lie k n)
  have := FiniteDimensional.proper ℝ (Lie k n)
  have hF := contDiff_and_hasCompactSupport_FF (A := Lie k n) T_smooth hr
  obtain ⟨W, cW, hW⟩ := exists_compact_mem_nhds (1 : G k n)
  obtain ⟨c, c1, -, cc, -⟩ := exists_continuous_one_zero_of_isCompact (cW.mul hc) isClosed_empty (Set.disjoint_empty _)
  obtain ⟨Θ, hΘ, e⟩ := h6 w (fun y => if y ∈ FiniteLevelSubgroup Cm M then c y else 0) _ ⟨Continuous.if (fun a ha => by
      rw [show frontier {y | y ∈ FiniteLevelSubgroup Cm M} = ∅ from (isClopen_HM Cm M).frontier_eq] at ha; exact ha.elim)
      (Complex.continuous_ofReal.comp c.continuous) continuous_const,
    cc.mono fun y hy h => hy (by simp [h])⟩ hF.1 hF.2
  have key : ∀ x : (Lie k n)ˣ, jE x ∈ W → ∀ g, Θ (x⁻¹).val g = cv (at2 Cm M r) w (g * jE x) := fun x hx g => by
    rw [e, rightConvolution₆, cv, ← integral_mul_left_eq_self _ (jE x)]
    refine congrArg _ (funext fun y => ?_)
    rw [← mul_assoc g, map_mul infPart, infPart_eq, (Cm.jE x).1, Units.val_mul, Units.inv_mul_cancel_left]
    congr 1
    simp only [(FiniteLevelSubgroup Cm M).mul_mem_cancel_left (jE_mem_HM Cm M x)]
    by_cases h : at2 Cm M r y = 0
    · rw [h]
      split_ifs with h'
      · rw [at2, if_pos h'] at h
        rw [show ArchimedeanBumpKernel T r (glInfiniteComponent y).val = 0 from h, Complex.ofReal_zero, mul_zero]
      · simp
    · rw [c1 (Set.mul_mem_mul hx (subset_tsupport _ h)), at2, if_pos (mem_and_ne_zero_of_kernel_ne_zero h).1, if_pos (mem_and_ne_zero_of_kernel_ne_zero h).1]
      exact one_mul _
  have k1 : ∀ g, Θ 1 g = cv (at2 Cm M r) w g := fun g => by
    simpa only [inv_one, Units.val_one, map_one, mul_one] using key 1 (by rw [map_one]; exact mem_of_mem_nhds hW) g
  refine ⟨Θ 1, funext k1, smooth_iff_orbit_smooth.2 (smoothVector_of_contDiff hΘ ?_)⟩
  filter_upwards [Cm.cont.2.1.continuousAt.preimage_mem_nhds (show W ∈ 𝓝 (jE (1 : (Lie k n)ˣ)) by rwa [map_one])] with x hx
  ext g
  exact (k1 _).trans (key x hx g).symm
end InvariantKernels

theorem invariantSmoothingKernelsSmallSupport_of (hn : 0 < n) (h6 : St_par k n) :
    InvariantSmoothingKernelsSmallSupport k n := by
  intro N hN
  have b := s_converseTheoremPreliminaries_St_base
  obtain ⟨ε, M, e0, hM, h⟩ := (b.cmp k n).nhd' N hN
  set e := min ε (1 / 2) with he
  have ep : 0 < e := lt_min e0 (by norm_num)
  have e2 : e ≤ 1 / 2 := min_le_right _ _
  have mp : (0 : ℝ) < n + 1 := by positivity
  have q1 : e / (n + 1) ≤ 1 := by rw [div_le_one mp]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have q0 : 0 < e / (n + 1) := div_pos ep mp
  have hr : ∀ X : Lie k n, Proofs₂.ConvolutionKernelProperties.T X < (e / (n + 1)) ^ 2 → ‖X‖ ≤ e := fun X hX => by
    refine (Proofs₂.ConvolutionKernelProperties.opNorm_le_mul_sqrt_sumSq X).trans ?_
    refine (mul_le_mul_of_nonneg_left ((Real.sqrt_le_left q0.le).2 hX.le) (Nat.cast_nonneg n)).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ mp]; linarith
  obtain ⟨h1, h2⟩ := Proofs₂.ConvolutionKernelProperties.isKernel_and_near_of_ne_zero (b.bas k) b.box (b.cmp k n) M (by positivity) (pow_le_one₀ q0.le q1) e2 hr
  exact ⟨_, ⟨⟨M, h1⟩, InvariantKernels.at2_conj _ M _, InvariantKernels.smooth h6 _ M h1.cpt fun X hX => (hr X hX).trans e2⟩,
    fun y hy => h y ⟨(h2 y hy).1.trans (min_le_left _ _), (h2 y hy).2⟩⟩
end GeneralLinearForms.BorelJacquet
