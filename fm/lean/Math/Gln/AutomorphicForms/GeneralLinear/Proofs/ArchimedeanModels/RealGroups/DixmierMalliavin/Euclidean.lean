import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.DixmierMalliavin.BesselPotential

open MeasureTheory Complex FourierTransform SchwartzMap
open scoped Laplacian LineDeriv

noncomputable section
namespace GeneralLinearForms.Proofs₂.DixmierMalliavinEuclidean
open GeneralLinearForms.ArchimedeanModels

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem chain (T : V ≃L[ℝ] E) (x₀ : V) (F : E → ℂ) (hF : Differentiable ℝ F) (z v : V) :
    fderiv ℝ (fun y => F (T (y - x₀))) z v = fderiv ℝ F (T (z - x₀)) (T v) := by
  have h1 : HasFDerivAt (fun y : V => T (y - x₀)) (T : V →L[ℝ] E) z :=
    (T : V →L[ℝ] E).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const x₀)
  have h2 := (hF (T (z - x₀))).hasFDerivAt.comp z h1
  have h3 : fderiv ℝ (fun y => F (T (y - x₀))) z = (fderiv ℝ F (T (z - x₀))).comp (T : V →L[ℝ] E) := h2.fderiv
  rw [h3]; rfl

theorem step {d : ℕ} (T : V ≃L[ℝ] E) (x₀ : V) (b : OrthonormalBasis (Fin d) ℝ E) (Θ : 𝓢(E, ℂ)) :
    LpF (fun i => T.symm (b i)) (fun y => Θ (T (y - x₀))) = fun y => OneSubLaplacian Θ (T (y - x₀)) := by
  funext y
  unfold LpF OneSubLaplacian
  have e1 : ∀ i, (fun z => fderiv ℝ (fun y => Θ (T (y - x₀))) z (T.symm (b i))) = fun z => (∂_{b i} Θ) (T (z - x₀)) := fun i => by
    funext z
    rw [chain T x₀ Θ Θ.differentiable, T.apply_symm_apply, lineDerivOp_apply_eq_fderiv]
  have e2 : ∀ i, fderiv ℝ (fun z => fderiv ℝ (fun y => Θ (T (y - x₀))) z (T.symm (b i))) y (T.symm (b i)) =
      (∂_{b i} (∂_{b i} Θ)) (T (y - x₀)) := fun i => by
    rw [e1, chain T x₀ _ (∂_{b i} Θ).differentiable, T.apply_symm_apply, lineDerivOp_apply_eq_fderiv]
  simp only [e2]
  rw [laplacian_eq_sum b]
  simp

theorem iter {d : ℕ} (T : V ≃L[ℝ] E) (x₀ : V) (b : OrthonormalBasis (Fin d) ℝ E) (Θ : 𝓢(E, ℂ)) (m : ℕ) :
    (LpF fun i => T.symm (b i))^[m] (fun y => Θ (T (y - x₀))) = fun y => (OneSubLaplacian^[m] Θ) (T (y - x₀)) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, step, Function.iterate_succ_apply']

theorem main : LaplacianPowerFundamentalSolution := by
  intro V _ _ _ _ _ lam hlam x₀ N
  set d := Module.finrank ℝ V with hd
  let T : V ≃L[ℝ] EuclideanSpace ℝ (Fin d) := toEuclidean
  let b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) := EuclideanSpace.basisFun (Fin d) ℝ
  have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
  have hT : (lam.map T).IsAddHaarMeasure := T.isAddHaarMeasure_map lam
  set c := Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin d))) (lam.map T) with hc
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin d))) = c • lam.map T := Measure.isAddLeftInvariant_eq_smul _ _
  refine ⟨d, N + d + 1, fun i => T.symm (b i), fun y => (c : ℂ) * 𝓕 (pk (N + d + 1) : EuclideanSpace ℝ (Fin d) → ℂ) (T (y - x₀)), ?_, ?_⟩
  · have hG := G_smooth (E := EuclideanSpace ℝ (Fin d)) (N + d + 1) N (by rw [hfr]; omega)
    exact contDiff_const.mul (hG.comp (T.contDiff.comp (contDiff_id.sub contDiff_const)))
  · intro Φ hΦ hs
    have hs' : HasCompactSupport fun w : EuclideanSpace ℝ (Fin d) => Φ (x₀ + T.symm w) :=
      hs.comp_homeomorph (T.symm.toHomeomorph.trans (Homeomorph.addLeft x₀))
    have hc' : ContDiff ℝ (⊤ : ℕ∞) fun w : EuclideanSpace ℝ (Fin d) => Φ (x₀ + T.symm w) :=
      hΦ.comp (contDiff_const.add T.symm.contDiff)
    set Ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := hs'.toSchwartzMap hc' with hΨ
    have hΨa : ∀ w, Ψ w = Φ (x₀ + T.symm w) := fun w => rfl
    have e0 : Φ = fun y => Ψ (T (y - x₀)) := by
      funext y; rw [hΨa, T.symm_apply_apply]; congr 1; abel
    have e1 : Φ x₀ = Ψ 0 := by rw [hΨa]; simp
    rw [e1, euclid (N + d + 1) (by rw [hfr]; omega) Ψ, hvol, integral_smul_nnreal_measure]
    conv_rhs => rw [e0, iter T x₀ b Ψ]
    have hme : MeasurableEmbedding (T : V → EuclideanSpace ℝ (Fin d)) := T.toHomeomorph.measurableEmbedding
    rw [hme.integral_map]
    have := integral_sub_right_eq_self (μ := lam)
      (fun y => 𝓕 (pk (N + d + 1) : EuclideanSpace ℝ (Fin d) → ℂ) (T y) * (OneSubLaplacian^[N + d + 1] Ψ) (T y)) x₀
    simp only [mul_assoc, integral_const_mul]
    rw [this]
    rfl

end GeneralLinearForms.Proofs₂.DixmierMalliavinEuclidean
