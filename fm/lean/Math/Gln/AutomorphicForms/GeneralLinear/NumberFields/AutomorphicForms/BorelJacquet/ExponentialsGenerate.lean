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

namespace ExponentialsGenerate
open NormedSpace
open scoped MatrixOrder ComplexOrder in
theorem log_field {F : Type} [RCLike F] (y : Matrix (Fin n) (Fin n) F) (h : IsUnit y) : ∃ X, star X = X ∧ exp X = star y * y :=
  ⟨_, @IsSelfAdjoint.log _ _ _ _ IsHermitian.instContinuousFunctionalCalculus _,
    @CFC.exp_log _ _ _ _ IsHermitian.instContinuousFunctionalCalculus _ _ _ _ ⟨star_mul_self_nonneg y, h.star.mul h⟩⟩

theorem log_prod (y : Lie k n) (h : IsUnit y) : ∃ X, star X = X ∧ exp X = star y * y := by
  let p (w) : mixedEmbedding.mixedSpace k →+* ℝ := (Pi.evalRingHom _ w).comp (RingHom.fst _ _)
  let q (w) : mixedEmbedding.mixedSpace k →+* ℂ := (Pi.evalRingHom _ w).comp (RingHom.snd _ _)
  choose A hA hA' using fun w => log_field _ (h.map (p w).mapMatrix)
  choose B hB hB' using fun w => log_field _ (h.map (q w).mapMatrix)
  let X : Lie k n := Matrix.of fun i j => (fun w => A w i j, fun w => B w i j)
  refine ⟨X, Matrix.ext fun i j => Prod.ext (funext fun w => ?_) (funext fun w => ?_),
    Matrix.ext fun i j => Prod.ext (funext fun w => ?_) (funext fun w => ?_)⟩
  · exact congrFun (congrFun (hA w) i) j
  · exact congrFun (congrFun (hB w) i) j
  · have a := map_exp (p w).mapMatrix (continuous_id.matrix_map ((continuous_apply w).comp continuous_fst)) X
    have b := map_mul (p w).mapMatrix (star y) y
    exact congrFun (congrFun ((a.trans (hA' w)).trans b.symm) i) j
  · have a := map_exp (q w).mapMatrix (continuous_id.matrix_map ((continuous_apply w).comp continuous_snd)) X
    have b := map_mul (q w).mapMatrix (star y) y
    exact congrFun (congrFun ((a.trans (hB' w)).trans b.symm) i) j

theorem inf_ex (X : Lie k n) : (infPart (ex X)).val = exp X := by rw [ex, inf_at]; rfl
theorem ex_add {X Y : Lie k n} (h : Commute X Y) : ex (X + Y) = ex X * ex Y := by
  rw [ex, ex, ex, ← map_mul]; congr 1; exact Units.ext (Matrix.exp_add_of_commute X Y h)
theorem ex_zero : ex (0 : Lie k n) = 1 := by
  rw [ex, ← map_one atInf]; congr 1; exact Units.ext exp_zero
theorem exp_neg_mul (X : Lie k n) : exp (-X) * exp X = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_left, neg_add_cancel, exp_zero]

theorem exp_nhds {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ x in 𝓝 (1 : A), ∃ X : A, ‖X‖ < ε ∧ exp X = x := by
  have a : HasStrictFDerivAt (exp : A → A) (ContinuousLinearEquiv.refl ℝ A : A →L[ℝ] A) 0 := hasStrictFDerivAt_exp_zero
  have b := a.map_nhds_eq_of_equiv
  rw [exp_zero] at b
  rw [← b]
  filter_upwards [image_mem_map (Metric.ball_mem_nhds 0 h)] with x ⟨X, hX, e⟩
  exact ⟨X, mem_ball_zero_iff.1 hX, e⟩
theorem exp_cont {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] (X : A) : Continuous fun t : ℝ => exp (t • X) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_exp_smul_const X t).continuousAt
end ExponentialsGenerate

open ExponentialsGenerate NormedSpace in
theorem exponentials_generate (hn : 0 < n) :
    St_gen k n := by
  have C := adelicAnalysis_aux_three_holds k n
  refine ⟨eq_top_iff.2 fun y _ => ?_, fun X => ⟨?_, ?_, fun s t => ?_, fun h => ?_⟩, fun M ε hε => ?_⟩
  · obtain ⟨X, hX, hy⟩ := log_prod _ (infPart y).isUnit
    obtain ⟨Z, hZ, rfl⟩ : ∃ Z : Lie k n, star Z = Z ∧ X = Z + Z :=
      ⟨(2⁻¹ : ℝ) • X, by rw [star_smul, hX, star_trivial], by rw [← add_smul]; norm_num⟩
    have : y = y * ex (-Z) * ex Z := by rw [mul_assoc, ← ex_add (Commute.refl Z).neg_left, neg_add_cancel, ex_zero, mul_one]
    rw [this]
    refine mul_mem (Submonoid.subset_closure (.inl ?_)) (Submonoid.subset_closure (.inr ⟨Z, rfl⟩))
    have u : star (infPart (y * ex (-Z))).val * (infPart (y * ex (-Z))).val = 1 := by
      have a := exp_neg_mul (-Z)
      rw [neg_neg] at a
      rw [map_mul, Units.val_mul, inf_ex, star_mul, star_exp, star_neg, hZ, mul_assoc, ← mul_assoc (star _), ← hy,
        Matrix.exp_add_of_commute _ _ (Commute.refl Z), mul_assoc, a, mul_one, exp_neg_mul]
    exact ⟨u, mul_eq_one_comm.1 u⟩
  · refine C.cont.2.1.comp (Units.continuous_iff.2 ⟨exp_cont X, ?_⟩)
    refine (exp_cont (-X)).congr fun t => ?_
    rw [smul_neg]
    exact (Units.inv_eq_of_mul_eq_one_left (exp_neg_mul _)).symm
  · rw [zero_smul, ex_zero]
  · rw [add_smul, ex_add (((Commute.refl X).smul_left s).smul_right t)]
  · have u : star (exp X) * exp X = 1 := by rw [star_exp, h, exp_neg_mul]
    exact ⟨⟨exp X, u, mul_eq_one_comm.1 u⟩, congrArg atInf (Units.ext rfl)⟩
  · have c : Tendsto (fun y : G k n => (infPart y).val) (𝓝 1) (𝓝 1) :=
      (Units.continuous_val.comp C.cont.1).tendsto' _ _ (by simp)
    filter_upwards [c.eventually (exp_nhds hε), C.opn 1 M one_pos] with y ⟨X, hX, e⟩ hy
    refine ⟨X, hX, fun φ l => funext fun g => ?_⟩
    have a : infPart (ex X) = infPart y := Units.ext ((inf_ex X).trans e)
    have b : ∀ v, gv v ((ex X)⁻¹ * y) = gv v y := fun v => by
      rw [map_mul, map_inv, show gv v (ex X) = 1 from (C.jE _).2 v, inv_one, one_mul]
    have := l ((ex X)⁻¹ * y) (g * ex X) ⟨?_, fun v hv => absurd trivial hv, fun v => by rw [b]; exact hy.2.2 v⟩
    · rwa [mul_assoc, mul_inv_cancel_left] at this
    · rw [← infPart_eq, map_mul, map_inv, a, inv_mul_cancel]; simp
end GeneralLinearForms.BorelJacquet
