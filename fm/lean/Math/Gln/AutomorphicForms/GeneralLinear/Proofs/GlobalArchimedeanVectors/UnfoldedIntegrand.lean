import Gln.AutomorphicForms.GeneralLinear.Proofs.GlobalArchimedeanVectors.KernelOperator

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_pkg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_cjC GeneralLinearForms.Proofs₂.RankinSelbergWhittakerCutoff GeneralLinearForms.Proofs₂.LogDeterminantNearIdentity
open scoped Pointwise

theorem bump {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (R : Set E) (hR : IsCompact R) (h0 : (0 : E) ∉ R) :
    ∃ Φ : E → ℝ, ContDiff ℝ ∞ Φ ∧ HasCompactSupport Φ ∧ Φ 0 = 0 ∧ (∀ y, 0 ≤ Φ y) ∧ ∀ y ∈ R, Φ y = 1 := by
  obtain ⟨r, r0, hr⟩ := Metric.mem_nhds_iff.1 (hR.isClosed.isOpen_compl.mem_nhds h0)
  obtain ⟨s, s0, hs⟩ := hR.isBounded.subset_closedBall_lt 0 (0 : E)
  let b₁ : ContDiffBump (0 : E) := ⟨s, s + 1, s0, by linarith⟩
  let b₂ : ContDiffBump (0 : E) := ⟨r / 2, r, by linarith, by linarith⟩
  refine ⟨fun y => b₁ y * (1 - b₂ y), b₁.contDiff.mul (contDiff_const.sub b₂.contDiff), b₁.hasCompactSupport.mul_right, ?_, fun y => ?_, fun y h => ?_⟩
  · have : b₂ (0 : E) = 1 := b₂.one_of_mem_closedBall (Metric.mem_closedBall_self (by show 0 ≤ r / 2; linarith))
    simp only [this, sub_self, mul_zero]
  · exact mul_nonneg b₁.nonneg (sub_nonneg.2 b₂.le_one)
  · have e1 : b₁ y = 1 := b₁.one_of_mem_closedBall (hs h)
    have e2 : b₂ y = 0 := b₂.zero_of_le_dist (not_lt.1 fun e => hr e h)
    simp only [e1, e2, sub_zero, mul_one]

theorem continuous_lastRow₅ {R : Type} [CommRing R] [TopologicalSpace R] {n : ℕ} (pos : 0 < n) : Continuous (lastRow₄ : GL (Fin n) R → Fin n → R) := by
  have : (lastRow₄ : GL (Fin n) R → Fin n → R) = fun g => g.val ⟨n - 1, by omega⟩ := funext fun g => lastRow_eq_of_pos₂ pos g
  rw [this]
  exact continuous_pi fun j => Continuous.matrix_elem Units.continuous_val _ j

theorem lastRow_unipotent_mul₈ {R : Type} [CommRing R] {n : ℕ} (A : MatApi R n) (pos : 0 < n) (y g : GL (Fin n) R) (h : Uni y) : lastRow₄ (y * g) = lastRow₄ g := by
  rw [A.lrow, ((A.z0 y).2.2.2.2.2.1 pos).1 fun a b _ e => h a b e, ← A.lrow, one_mul]

theorem lastRow_ne_zero₃ {R : Type} [CommRing R] [Nontrivial R] {n : ℕ} (A : MatApi R n) (pos : 0 < n) (g : GL (Fin n) R) : lastRow₄ g ≠ 0 := fun e => by
  have := A.lrow g g⁻¹
  rw [e, mul_inv_cancel, zero_vecMul] at this
  exact one_ne_zero ((lastRow_one_last_eq_one pos).symm.trans (congrFun this _))

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} {M : (Ad k)ˣ} {α : G k n → ℝ}

def fU (S : Finset (Pl k)) (M : (Ad k)ˣ) (Φ : (Fin n → EE k) → ℝ) (w : AdelicBoundedContinuous k n) (x : ℝ) : G k n → ℝ≥0∞ :=
  {g | (∀ u ∉ S, NK u g) ∧ RankinSelbergIntegrals.cut M (lastRow₄ g)}.indicator fun g => ENNReal.ofReal (Φ (pinf ∘ lastRow₄ g) * ‖co 1 0 w g‖ ^ 2 * Real.exp (x * lnd g))

theorem set_meas (b : ConverseTheoremPreliminaries.St_base) (hnk : RankinSelbergIntegrals.UnipotentCompactSetClopen) (pos : 0 < n) (S : Finset (Pl k)) : MeasurableSet {g : G k n | (∀ u ∉ S, NK u g) ∧ RankinSelbergIntegrals.cut M (lastRow₄ g)} :=
  (hnk k n S).2.measurableSet.inter ((EqualRankTestFamily.cut_clopen (n := n) (b.bas k) M).2.preimage (continuous_lastRow₅ pos)).measurableSet

theorem measurable_fU (b : ConverseTheoremPreliminaries.St_base) (hnk : RankinSelbergIntegrals.UnipotentCompactSetClopen) (pos : 0 < n) (S : Finset (Pl k)) {Φ : (Fin n → EE k) → ℝ} (hΦ : Continuous Φ) (w : AdelicBoundedContinuous k n) (x : ℝ) : Measurable (fU S M Φ w x) :=
  (ENNReal.measurable_ofReal.comp (((hΦ.comp (continuous_pi fun i => (b.bas k).cont.1.comp ((continuous_apply i).comp (continuous_lastRow₅ pos)))).mul
    ((PairIntegralEqualRank.co_cont b.co1 1 0 w).norm.pow 2)).mul (Real.continuous_exp.comp (continuous_const.mul (BandIdentitySeriesBounds.continuous_logDet₃ b.ln)))).measurable).indicator (set_meas b hnk pos S)

theorem unfoldedIntegrand_invariant (b : ConverseTheoremPreliminaries.St_base) (pos : 0 < n) (S : Finset (Pl k)) (Φ : (Fin n → EE k) → ℝ) {w : AdelicBoundedContinuous k n} (hw : IsInvariantRationalUnipotentFromRow n w) (x : ℝ) : IsInvariantUnipotentTrivialColumns 0 (fU S M Φ w x) := fun y g hy => by
  have hu : Uni y := hy.1
  unfold fU
  simp only [Set.indicator, Set.mem_ofPred_eq, NK_unipotent_mul_iff b.mat _ y g hu, lastRow_unipotent_mul₈ (b.mat _ n) pos y g hu, log_norm_det_unipotent_mul b.mat b.ln y g hu,
    (b.co2 k n 1 w hw 0).2.1 y g (((b.mat _ n).z0 y).2.2.1.1 hu), norm_mul, (b.psi k).2.1, one_mul]

omit [AdeleTopologyProperties k] in
theorem invariant_diagonal_translate (b : ConverseTheoremPreliminaries.St_base) {β : Type} {f : G k n → β} (h : IsInvariantUnipotentTrivialColumns 0 f) (τ : Fin n → (Ad k)ˣ) : IsInvariantRationalUnipotentFromRow 0 fun g => f (dg τ * g) := fun γ g hγ => by
  have A := b.mat (Ad k) n
  have h1 : IsUnipotentTrivialColumns₂ 0 (rat γ : G k n) := (A.z0 _).2.1.1 ((A.z0 _).1.2 ((((b.mat k n).map _ (algebraMap k (Ad k))).2.2.2 γ).2.2.1 0 hγ))
  have h2 : (dg τ⁻¹ : G k n) = (dg τ)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← A.dg.1, inv_mul_cancel, dg1])
  have h3 := A.dg.2.2.2 0 τ⁻¹ _ h1
  rw [h2, inv_inv] at h3
  have := h _ (dg τ * g) h3
  rwa [mul_assoc, inv_mul_cancel_left, mul_assoc] at this

theorem fU_apply_eq_ofReal_norm_sq_mul_exp (b : ConverseTheoremPreliminaries.St_base) (pos : 0 < n) (K : KernelsHeckeCharacters.Ker M α) (S : Finset (Pl k)) (Φ : (Fin n → EE k) → ℝ) (w : AdelicBoundedContinuous k n) (x : ℝ) (τ : Fin n → (Ad k)ˣ)
    (h1 : τ ⟨n - 1, by omega⟩ = 1) (h2 : ∀ v, gv v (dg τ : G k n) = 1) (y : GL (Fin n) (EE k)) (z : G k n) (hz : α z ≠ 0) (hΦ : Φ (lastRow₄ (y * glInfiniteComponent z)) = 1) :
    fU S M Φ w x (dg τ * (jE y * z)) = ENNReal.ofReal (‖co 1 0 w (dg τ * (jE y * z))‖ ^ 2 * Real.exp (x * lnd (dg τ * (jE y * z)))) := by
  have C := b.cmp k n
  have hN := (K.fin z hz).2.2
  have e : ∀ v, gv v (dg τ * (jE y * z)) = gv v ((jE (glInfiniteComponent z))⁻¹ * z) := fun v => by
    simp only [map_mul, map_inv, h2, (C.jE _).2, one_mul, inv_one]
  have r : pinf ∘ lastRow₄ (dg τ * (jE y * z)) = lastRow₄ (y * glInfiniteComponent z) := by
    have := row_inf C b.mat pos τ (by rw [h1]; simp) 1 (jE y * z) (map_one _)
    rw [mul_one] at this
    rw [← lastRow_infiniteComponent (b.mat _ _), this, map_mul, (C.jE y).1]
  unfold fU
  rw [Set.indicator_of_mem, r, hΦ, one_mul]
  refine ⟨fun u _ => ⟨1, EulerFactorisationIwasawaSplitting.uni_one, by rw [one_mul, e]; exact (hN u).1⟩, (cut_iff (b.mat _ _) M _).2 fun v i => ?_⟩
  rw [e, lastRow_eq_of_pos₂ pos, lastRow_eq_of_pos₂ pos, norm_mul, ← TestFunctionGauge.norm_localPart_inv_mul_norm M v]
  exact mul_le_mul_of_nonneg_left ((hN v).2 _ i) (norm_nonneg _)

end GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_pkg
