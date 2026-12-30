import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.MeasureTheory.Measure.Haar.Unique

namespace FormsAsCovers.Infinity.True.ResonantSeries

open MeasureTheory SchwartzMap LineDeriv Laplacian
open scoped FourierTransform ContDiff Real

theorem exists_fundamental (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (K : ℕ) :
    ∃ (E : V → ℂ) (N : ℕ) (c : ℝ), ContDiff ℝ K E ∧ ∀ G : 𝓢(V, ℂ), G 0 = ∫ x, E x * (fun G : 𝓢(V, ℂ) => G + c • Δ G)^[N] G x := by
  let d := Module.finrank ℝ V + 1
  let m (ξ : V) : ℂ := (((1 + ‖ξ‖ ^ 2) ^ (K + d))⁻¹ : ℝ)
  have cont : Continuous m := Complex.continuous_ofReal.comp (Continuous.inv₀ (f := fun ξ : V => (1 + ‖ξ‖ ^ 2) ^ (K + d)) (by fun_prop) fun _ => by positivity)
  have int (j) (le : j ≤ K) : Integrable fun ξ => ‖ξ‖ ^ j * ‖m ξ‖ :=
    (integrable_rpow_neg_one_add_norm_sq (r := (2 * d : ℕ)) (Nat.cast_lt.2 (by omega))).mono' (by fun_prop) <| .of_forall fun ξ => by
      have : ‖ξ‖ ^ j ≤ (1 + ‖ξ‖ ^ 2) ^ K := (pow_le_pow_left₀ (norm_nonneg _) (by nlinarith [sq_nonneg (‖ξ‖ - 1)]) j).trans (pow_le_pow_right₀ (by simp) le)
      rw [show -((2 * d : ℕ) : ℝ) / 2 = -d by push_cast; ring, Real.rpow_neg (by positivity), Real.rpow_natCast, Real.norm_of_nonneg (by positivity),
        Complex.norm_of_nonneg (by positivity), pow_add _ K]
      grw [this]; exact le_of_eq (by field_simp)
  refine ⟨𝓕 m, K + d, (-(2 * π) ^ 2)⁻¹, Real.contDiff_fourier (N := K) fun j l => int j (mod_cast l), fun G => ?_⟩
  have step (N ξ) : 𝓕 ((fun G : 𝓢(V, ℂ) => G + (-(2 * π) ^ 2)⁻¹ • Δ G)^[N] G) ξ = ((1 + ‖ξ‖ ^ 2) ^ N : ℝ) * 𝓕 G ξ := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Function.iterate_succ_apply', laplacian_eq_fourierMultiplierCLM, inv_smul_smul₀ (by simp), fourierMultiplierCLM_apply, FourierAdd.fourier_add,
        FourierInvPair.fourier_fourierInv_eq, add_apply, smulLeftCLM_apply_apply (by fun_prop), ih]
      simp; ring
  replace step := step (K + d)
  generalize (fun G : 𝓢(V, ℂ) => G + (-(2 * π) ^ 2)⁻¹ • Δ G)^[K + d] G = H at *
  have flip := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ V) Real.continuous_fourierChar continuous_inner
    ((integrable_norm_iff cont.aestronglyMeasurable).1 (by simpa using int 0 K.zero_le)) (H.integrable (μ := volume))
  rw [flip_innerₗ] at flip
  refine .trans ?_ flip.symm
  conv_lhs => rw [← FourierPair.fourierInv_fourier_eq (F := 𝓢(V, ℂ)) G, fourierInv_coe, Real.fourierInv_eq]
  refine congrArg _ (funext fun ξ => ?_)
  change _ = m ξ * 𝓕 H ξ
  rw [step, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity)]; simp

theorem exists_parametrix {X I : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    [μ.IsAddHaarMeasure] (K : ℕ) (o : X) (M : Submodule ℝ (I → X → ℂ))
    (h : ∀ G ∈ M, (∀ i, ContDiff ℝ ∞ (G i) ∧ HasCompactSupport (G i)) ∧ ∀ v, (fun i x => fderiv ℝ (G i) x v) ∈ M) {G} (mem : G ∈ M) :
    ∃ E : X → ℂ, ContDiff ℝ K E ∧ ∃ H ∈ M, ∀ i, G i o = ∫ x, E x * H i x ∂μ := by
  let V := EuclideanSpace ℝ (Fin (Module.finrank ℝ X))
  have e : V ≃L[ℝ] X := toEuclidean.symm
  obtain ⟨E, N, c, smooth, eq⟩ := exists_fundamental V K
  let T : Submodule ℝ (I → 𝓢(V, ℂ)) :=
    { carrier := {S | ∃ H ∈ M, ∀ i v, S i v = H i (e v + o)}
      zero_mem' := ⟨0, zero_mem _, fun _ _ => rfl⟩
      add_mem' := fun ⟨_, a, p⟩ ⟨_, b, q⟩ => ⟨_, add_mem a b, fun i v => congrArg₂ (· + ·) (p i v) (q i v)⟩
      smul_mem' := fun c _ ⟨_, a, p⟩ => ⟨_, M.smul_mem c a, fun i v => congrArg (c • ·) (p i v)⟩ }
  have der (u : V) {S} : S ∈ T → (fun i => ∂_{u} (S i)) ∈ T := fun ⟨H, a, p⟩ => ⟨_, (h H a).2 (e u), fun i v => by
    rw [lineDerivOp_apply_eq_fderiv, show ⇑(S i) = _ from funext (p i)]
    exact DFunLike.congr_fun ((((h H a).1 i).1.differentiable (by simp) _).hasFDerivAt.comp v (e.hasFDerivAt.add_const o)).fderiv u⟩
  let S (i) : 𝓢(V, ℂ) := (((h G mem).1 i).2.comp_homeomorph (e.toHomeomorph.trans (.addRight o))).toSchwartzMap (((h G mem).1 i).1.comp (e.contDiff.add contDiff_const))
  obtain ⟨H, a, p⟩ : (fun i => (fun G : 𝓢(V, ℂ) => G + c • Δ G)^[N] (S i)) ∈ T := by
    clear eq
    induction N with
    | zero => exact ⟨G, mem, fun _ _ => rfl⟩
    | succ N ih =>
      convert add_mem ih (T.smul_mem c (T.sum_mem (t := .univ) fun j _ => der (stdOrthonormalBasis ℝ V j) (der (stdOrthonormalBasis ℝ V j) ih))) using 1
      funext i
      rw [Function.iterate_succ_apply', laplacian_eq_sum (stdOrthonormalBasis ℝ V)]; simp
  refine ⟨fun x => (volume.map e).addHaarScalarFactor μ • E (e.symm (x - o)), by fun_prop, H, a, fun i => ?_⟩
  simp only [smul_mul_assoc]
  rw [← integral_add_right_eq_self _ o]; simp only [NNReal.smul_def]
  rw [integral_smul, ← NNReal.smul_def, ← integral_smul_nnreal_measure, ← Measure.isAddLeftInvariant_eq_smul]
  refine .trans ?_ (e.toHomeomorph.measurableEmbedding.integral_map _).symm
  simpa [p, show S i 0 = G i (e 0 + o) from rfl] using eq (S i)

end FormsAsCovers.Infinity.True.ResonantSeries
