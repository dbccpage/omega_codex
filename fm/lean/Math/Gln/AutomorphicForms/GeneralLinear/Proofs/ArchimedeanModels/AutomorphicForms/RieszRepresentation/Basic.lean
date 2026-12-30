import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.AutomorphicForms.RieszRepresentation.DenseSubspace

open Filter Complex MeasureTheory
open scoped ComplexConjugate ENNReal Topology NNReal BoundedContinuousFunction

noncomputable section
namespace GeneralLinearForms.Proofs₂.RieszRepresentationAutomorphic
open GeneralLinearForms.Proofs₂.InducedPairingRepresentingVector (cs)
theorem main : GeneralLinearForms.ArchimedeanModels.RieszRepresentationWithSmoothing := by
  intro X _ _ _ ν _ V V₀ T T' Λ C C' hcl hle hC hT' hadj hC' hΛ
  set tl : (X →ᵇ ℂ) →L[ℂ] Lp ℂ 2 ν := BoundedContinuousFunction.toLp 2 ν ℂ with htl
  have inn : ∀ f g : X →ᵇ ℂ, (inner ℂ (tl f) (tl g) : ℂ) = ∫ x, g x * conj (f x) ∂ν := BoundedContinuousFunction.inner_toLp ν
  have nsq : ∀ f : X →ᵇ ℂ, ‖tl f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂ν := by
    intro f
    have h1 := inn f f
    rw [inner_self_eq_norm_sq_to_K] at h1
    have h2 : ∫ x, f x * conj (f x) ∂ν = ((∫ x, ‖f x‖ ^ 2 ∂ν : ℝ) : ℂ) := by
      have : (fun x => f x * conj (f x)) = fun x => ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
        funext x; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [this]; exact integral_ofReal
    rw [h2] at h1
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow]
    exact h1
  set Vol := ν.real Set.univ with hVol
  have hVol0 : 0 ≤ Vol := measureReal_nonneg
  have l1 : ∀ f : X →ᵇ ℂ, ∫ x, ‖f x‖ ∂ν ≤ √Vol * ‖tl f‖ := by
    intro f
    have h2 : Integrable (fun x => ‖f x‖ ^ 2) ν := by
      refine (integrable_const (‖f‖ ^ 2)).mono' (f.continuous.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun y => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (f.norm_coe_le_norm y) 2
    have h3 := cs ν (fun x => ‖f x‖) (f.integrable ν).norm h2
    rw [← nsq] at h3
    calc ∫ x, ‖f x‖ ∂ν ≤ √(Vol * ‖tl f‖ ^ 2) := Real.le_sqrt_of_sq_le h3
      _ = √Vol * ‖tl f‖ := by rw [Real.sqrt_mul hVol0, Real.sqrt_sq (norm_nonneg _)]
  set j : V₀ →ₗ[ℂ] Lp ℂ 2 ν := tl.toLinearMap ∘ₗ V₀.subtype with hj
  have hjv : ∀ a : V₀, j a = tl a.1 := fun _ => rfl
  have hb : ∀ b, ‖Λ b‖ ≤ √C' * ‖j b‖ := by
    intro b
    have h1 := hΛ b
    rw [← nsq] at h1
    calc ‖Λ b‖ ≤ √(C' * ‖tl b.1‖ ^ 2) := Real.le_sqrt_of_sq_le h1
      _ = √C' * ‖j b‖ := by rw [Real.sqrt_mul hC', Real.sqrt_sq (norm_nonneg _), hjv]
  obtain ⟨y, b, hbt, hyn, hy⟩ := riesz_dense j Λ (√C') (Real.sqrt_nonneg _) hb
  have hlip : ∀ a : V₀, ‖(T' a).1‖ ≤ C * √Vol * ‖j a‖ := fun a =>
    (hT' a).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (l1 a.1) hC)
  have hcau : CauchySeq fun m => (T' (b m)).1 := by
    have hc := hbt.cauchySeq
    rw [Metric.cauchySeq_iff] at hc ⊢
    intro ε hε
    have hpos : 0 < C * √Vol + 1 := by positivity
    obtain ⟨N, hN⟩ := hc (ε / (C * √Vol + 1)) (by positivity)
    refine ⟨N, fun m hm l hl => ?_⟩
    have h1 := hN m hm l hl
    rw [dist_eq_norm] at h1 ⊢
    have h2 := hlip (b m - b l)
    rw [map_sub, map_sub] at h2
    calc ‖(T' (b m)).1 - (T' (b l)).1‖ ≤ C * √Vol * ‖j (b m) - j (b l)‖ := h2
      _ ≤ (C * √Vol + 1) * ‖j (b m) - j (b l)‖ := by gcongr; linarith
      _ < (C * √Vol + 1) * (ε / (C * √Vol + 1)) := by gcongr
      _ = ε := by field_simp
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨p, hcl.mem_of_tendsto hp (Eventually.of_forall fun m => hle (T' (b m)).2), fun a => ?_, ?_⟩
  · have t1 : Tendsto (fun m => (inner ℂ (tl (T' (b m)).1) (tl a.1) : ℂ)) atTop (𝓝 (inner ℂ (tl p) (tl a.1))) :=
      ((tl.continuous.tendsto p).comp hp).inner tendsto_const_nhds
    have t2 : Tendsto (fun m => (inner ℂ (j (b m)) (j (T a)) : ℂ)) atTop (𝓝 (inner ℂ y (j (T a)))) := hbt.inner tendsto_const_nhds
    have e : ∀ m, (inner ℂ (tl (T' (b m)).1) (tl a.1) : ℂ) = inner ℂ (j (b m)) (j (T a)) := fun m => by
      rw [inn, hjv, hjv, inn]; exact (hadj a (b m)).symm
    simp only [e] at t1
    rw [← hy, ← inn]
    exact tendsto_nhds_unique t2 t1
  · have h1 : ‖p‖ ≤ C * √Vol * ‖y‖ := le_of_tendsto_of_tendsto' hp.norm (hbt.norm.const_mul (C * √Vol)) fun m => hlip (b m)
    exact h1.trans (mul_le_mul_of_nonneg_left hyn (by positivity))

end GeneralLinearForms.Proofs₂.RieszRepresentationAutomorphic
