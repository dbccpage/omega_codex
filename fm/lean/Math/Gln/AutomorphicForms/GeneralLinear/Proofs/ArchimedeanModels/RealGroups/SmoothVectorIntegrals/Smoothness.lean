import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.SmoothVectorIntegrals.EquivariantDerivative

open Filter Complex MeasureTheory Topology
open scoped ENNReal ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.SmoothVectorIntegrals

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
variable {H : Type} [TopologicalSpace H] [SecondCountableTopology H] [MeasurableSpace H] [OpensMeasurableSpace H]

structure Dat (lam : Measure H) (X : H → Rˣ) (a b : H → ℝ) : Prop where
  cX : Continuous fun x => (X x : R)
  a0 : ∀ x, 0 ≤ a x
  bX : ∀ x, be (X x) ≤ b x
  int : ∀ r : ℕ, Integrable (fun x => a x * b x ^ r) lam

variable {lam : Measure H} {X : H → Rˣ} {a b : H → ℝ}
variable {W W' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']

theorem Dat.b1 (d : Dat lam X a b) (x : H) : 1 ≤ b x := (one_le_be _).trans (d.bX x)

theorem cnt (d : Dat lam X a b) {Ψ : R → W'} (hΨ : Eqv Ψ) {T : H → W' →L[ℝ] W} (hT : Continuous T) (u : Rˣ) :
    Continuous fun x => T x (Ψ (u * X x)) := by
  refine hT.clm_apply (hΨ.cd.continuousOn.comp_continuous (continuous_const.mul d.cX) fun x => ?_)
  exact (u * X x).isUnit

theorem exists_norm_apply_le_of_equivariant (d : Dat lam X a b) {Ψ : R → W'} (hΨ : Eqv Ψ) {T : H → W' →L[ℝ] W} {q : ℕ} (hq : ∀ x, ‖T x‖ ≤ a x * b x ^ q) :
    ∃ (K : ℝ) (r : ℕ), 0 ≤ K ∧ ∀ (u : Rˣ) (x : H), ‖T x (Ψ (u * X x))‖ ≤ K * be u ^ r * (a x * b x ^ (q + r)) := by
  obtain ⟨K, r, hK, h⟩ := hΨ.bd
  refine ⟨K, r, hK, fun u x => ?_⟩
  have hb := d.b1 x
  have hu := one_le_be u
  have h1 : ‖Ψ (u * X x)‖ ≤ K * (be u * b x) ^ r := by
    rw [← Units.val_mul]
    refine (h _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [one_le_be (u * X x)]) ?_ _) hK)
    exact (unitSize_mul_le _ _).trans (mul_le_mul_of_nonneg_left (d.bX x) (by linarith))
  calc _ ≤ ‖T x‖ * ‖Ψ (u * X x)‖ := (T x).le_opNorm _
    _ ≤ (a x * b x ^ q) * (K * (be u * b x) ^ r) := mul_le_mul (hq x) h1 (norm_nonneg _) (mul_nonneg (d.a0 x) (by positivity))
    _ = _ := by rw [mul_pow, pow_add]; ring

theorem continuous_Tp (d : Dat lam X a b) {T : H → W' →L[ℝ] W} (hT : Continuous T) : Continuous fun x => ComposeMulOperator (X x : R) (T x) := by
  unfold ComposeMulOperator
  exact ((ContinuousLinearMap.compL ℝ R W' W).continuous.comp hT).clm_comp
    ((ContinuousLinearMap.compL ℝ R R W').flip.continuous.comp ((ContinuousLinearMap.mul ℝ R).flip.continuous.comp d.cX))

theorem norm_Tp_le_mul_pow_succ (d : Dat lam X a b) {T : H → W' →L[ℝ] W} {q : ℕ} (hq : ∀ x, ‖T x‖ ≤ a x * b x ^ q) (x : H) : ‖ComposeMulOperator (X x : R) (T x)‖ ≤ a x * b x ^ (q + 1) := by
  refine (norm_Tp_le _ _).trans ?_
  rw [pow_succ, ← mul_assoc]
  exact mul_le_mul (hq x) ((norm_val_le_unitSize _).trans (d.bX x)) (norm_nonneg _) (mul_nonneg (d.a0 x) (pow_nonneg (by linarith [d.b1 x]) _))

theorem itg (d : Dat lam X a b) {Ψ : R → W'} (hΨ : Eqv Ψ) {T : H → W' →L[ℝ] W} (hT : Continuous T) {q : ℕ} (hq : ∀ x, ‖T x‖ ≤ a x * b x ^ q) (u : Rˣ) :
    Integrable (fun x => T x (Ψ (u * X x))) lam := by
  obtain ⟨K, r, _, h⟩ := exists_norm_apply_le_of_equivariant d hΨ hq
  exact ((d.int _).const_mul _).mono' (cnt d hΨ hT u).aestronglyMeasurable (Eventually.of_forall (h u))

theorem der [CompleteSpace W] (d : Dat lam X a b) {Ψ : R → W'} (hΨ : Eqv Ψ) {T : H → W' →L[ℝ] W} (hT : Continuous T) {q : ℕ} (hq : ∀ x, ‖T x‖ ≤ a x * b x ^ q) (u0 : Rˣ) :
    HasFDerivAt (fun m : R => ∫ x, T x (Ψ (m * X x)) ∂lam) (∫ x, ComposeMulOperator (X x : R) (T x) (fderiv ℝ Ψ (u0 * X x)) ∂lam) u0 := by
  obtain ⟨K, r, hK, h⟩ := exists_norm_apply_le_of_equivariant d hΨ.fd (norm_Tp_le_mul_pow_succ d hq)
  have hs : (Units.val '' {u : Rˣ | be u < be u0 + 1}) ∈ 𝓝 (u0 : R) :=
    (Units.isOpenEmbedding_val.isOpenMap _ (isOpen_lt continuous_unitSize continuous_const)).mem_nhds ⟨u0, by simp, rfl⟩
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := fun m x => ComposeMulOperator (X x : R) (T x) (fderiv ℝ Ψ (m * X x))) (bound := fun x => K * (be u0 + 1) ^ r * (a x * b x ^ (q + 1 + r))) hs ?_ (itg d hΨ hT hq u0)
    (cnt d hΨ.fd (continuous_Tp d hT) u0).aestronglyMeasurable ?_ ((d.int _).const_mul _) ?_
  · filter_upwards [hs] with m hm
    obtain ⟨u, _, rfl⟩ := hm
    exact (cnt d hΨ hT u).aestronglyMeasurable
  · refine Eventually.of_forall fun x m hm => ?_
    obtain ⟨u, hu, rfl⟩ := hm
    refine (h u x).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [one_le_be u]) (le_of_lt hu) _) hK) ?_)
    exact mul_nonneg (d.a0 x) (pow_nonneg (by linarith [d.b1 x]) _)
  · refine Eventually.of_forall fun x m hm => ?_
    obtain ⟨u, _, rfl⟩ := hm
    rw [Tp_eq_comp_mul_flip]
    have h1 := (hΨ.da (u * X x)).hasFDerivAt
    rw [Units.val_mul] at h1
    exact (T x).hasFDerivAt.comp (u : R) (h1.comp (u : R) ((ContinuousLinearMap.mul ℝ R).flip (X x : R)).hasFDerivAt)

theorem key (d : Dat lam X a b) (n : ℕ) : ∀ (W W' : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W'] [CompleteSpace W]
    (Ψ : R → W') (_ : Eqv Ψ) (T : H → W' →L[ℝ] W) (_ : Continuous T) (q : ℕ) (_ : ∀ x, ‖T x‖ ≤ a x * b x ^ q),
    ContDiffOn ℝ n (fun m : R => ∫ x, T x (Ψ (m * X x)) ∂lam) {m | IsUnit m} := by
  induction n with
  | zero =>
    intro W W' _ _ _ _ _ Ψ hΨ T hT q hq
    rw [Nat.cast_zero, contDiffOn_zero]
    rintro _ ⟨u, rfl⟩
    exact (der d hΨ hT hq u).continuousAt.continuousWithinAt
  | succ n ih =>
    intro W W' _ _ _ _ _ Ψ hΨ T hT q hq
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen Units.isOpen]
    refine ⟨?_, fun h => absurd h (by simp), ?_⟩
    · rintro _ ⟨u, rfl⟩
      exact (der d hΨ hT hq u).differentiableAt.differentiableWithinAt
    · refine (ih (R →L[ℝ] W) (R →L[ℝ] W') (fderiv ℝ Ψ) hΨ.fd _ (continuous_Tp d hT) (q + 1) (norm_Tp_le_mul_pow_succ d hq)).congr ?_
      rintro _ ⟨u, rfl⟩
      exact (der d hΨ hT hq u).fderiv

theorem smooth [CompleteSpace W] (d : Dat lam X a b) {Ψ : R → W'} (hΨ : Eqv Ψ) {T : H → W' →L[ℝ] W} (hT : Continuous T) {q : ℕ} (hq : ∀ x, ‖T x‖ ≤ a x * b x ^ q) :
    ContDiffOn ℝ ∞ (fun m : R => ∫ x, T x (Ψ (m * X x)) ∂lam) {m | IsUnit m} :=
  contDiffOn_infty.2 fun n => key d n W W' Ψ hΨ T hT q hq

end GeneralLinearForms.Proofs₂.SmoothVectorIntegrals
