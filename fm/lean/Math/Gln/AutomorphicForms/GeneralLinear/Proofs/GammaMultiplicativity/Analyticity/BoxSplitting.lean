import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.ZerosUnderRotations

open Complex Polynomial Filter
open scoped Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AnalyticBoxSplitting

lemma an {f : ℂ → ℂ} (hf : Differentiable ℂ f) : AnalyticOnNhd ℂ f Set.univ :=
  (hf.differentiableOn).analyticOnNhd isOpen_univ

lemma dX {q : ℝ} (hq : 1 < q) : Differentiable ℂ (fun s : ℂ => (q : ℂ) ^ (-s)) := by
  have : (q : ℂ) ≠ 0 := by exact_mod_cast (by linarith : q ≠ 0)
  exact (differentiable_id.neg).const_cpow (Or.inl this)

lemma dP {q : ℝ} (hq : 1 < q) (D : ℂ[X]) (ζ : ℂ) :
    Differentiable ℂ (fun s : ℂ => D.eval (ζ * (q : ℂ) ^ (-s))) :=
  D.differentiable.comp ((dX hq).const_mul ζ)

lemma dE (b : ℂ) : Differentiable ℂ (fun s : ℂ => exp (b * s)) :=
  (differentiable_id.const_mul b).cexp

lemma nz {q : ℝ} (hq : 1 < q) {D : ℂ[X]} (hD : D ≠ 0) {ζ : ℂ} (hζ : ζ ≠ 0) :
    ¬ ∀ s : ℂ, D.eval (ζ * (q : ℂ) ^ (-s)) = 0 := by
  intro h
  apply hD
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ζ * (q : ℂ) ^ n) ?_ ?_
  · intro m n hmn
    have h1 : (q : ℂ) ^ m = (q : ℂ) ^ n := mul_left_cancel₀ hζ hmn
    have h2 : q ^ m = q ^ n := by exact_mod_cast h1
    exact pow_right_injective₀ (by linarith) (by linarith) h2
  · intro n
    have := h (-(n : ℂ))
    simpa [Polynomial.IsRoot] using this

lemma cancel {q : ℝ} (hq : 1 < q) {D : ℂ[X]} (hD : D ≠ 0) {ζ : ℂ} (hζ : ζ ≠ 0) {A B : ℂ → ℂ}
    (hA : Differentiable ℂ A) (hB : Differentiable ℂ B)
    (h : ∀ s : ℂ, D.eval (ζ * (q : ℂ) ^ (-s)) * A s = D.eval (ζ * (q : ℂ) ^ (-s)) * B s) :
    ∀ s, A s = B s := by
  rcases (an (dP hq D ζ)).eq_zero_or_eq_zero_of_mul_eq_zero (an (hA.sub hB))
    (fun z _ => by simp only [Pi.sub_apply]; rw [mul_sub, h z, sub_self]) isPreconnected_univ with h0 | h0
  · exact absurd (fun s => h0 s (Set.mem_univ s)) (nz hq hD hζ)
  · intro s
    have := h0 s (Set.mem_univ s)
    simpa [sub_eq_zero] using this

lemma split (P Q : ℂ[X]) (hP : P ≠ 0) : ∃ D P' Q' : ℂ[X], D ≠ 0 ∧ P = D * P' ∧ Q = D * Q' ∧ IsCoprime P' Q' := by
  obtain ⟨P', hP'⟩ := EuclideanDomain.gcd_dvd_left P Q
  obtain ⟨Q', hQ'⟩ := EuclideanDomain.gcd_dvd_right P Q
  have hD : EuclideanDomain.gcd P Q ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hP'; exact hP hP'
  refine ⟨_, P', Q', hD, hP', hQ', EuclideanDomain.gcdA P Q, EuclideanDomain.gcdB P Q, ?_⟩
  have h := EuclideanDomain.gcd_eq_gcd_ab P Q
  apply mul_left_cancel₀ hD
  calc EuclideanDomain.gcd P Q * (EuclideanDomain.gcdA P Q * P' + EuclideanDomain.gcdB P Q * Q')
      = (EuclideanDomain.gcd P Q * P') * EuclideanDomain.gcdA P Q + (EuclideanDomain.gcd P Q * Q') * EuclideanDomain.gcdB P Q := by ring
    _ = EuclideanDomain.gcd P Q * 1 := by rw [← hP', ← hQ', ← h, mul_one]

theorem main : GeneralLinearForms.GammaMultiplicativity.ZerosUnderRotationsCoprime → GeneralLinearForms.GammaMultiplicativity.ZerosUnderRotationsNonzero := by
  intro hbox P Q G₁ G₂ q Z hq hP hQ hG₁ hG₂ n₁ n₂ hZ hZ1 h1 h2 z hz
  obtain ⟨D, P', Q', hD, rfl, rfl, hc⟩ := split P Q hP
  have hζ0 : ∀ ζ ∈ Z, ζ ≠ 0 := fun ζ hζ h0 => by
    have := hZ1 ζ hζ; rw [h0] at this; simp at this
  have key := hbox P' Q' G₁ G₂ q Z hq hc hG₁ hG₂ n₁ n₂ hZ hZ1 ?_ ?_ z hz
  · rw [rootMultiplicity_mul hP, rootMultiplicity_mul hQ,
      rootMultiplicity_eq_zero (p := P') key.1, rootMultiplicity_eq_zero (p := Q') key.2]
  · intro ζ hζ
    obtain ⟨j, c, b, dj, hc0, h⟩ := h1 ζ hζ
    refine ⟨j, c, b, hc0, ?_⟩
    refine cancel hq hD (hζ0 ζ hζ)
      (((dP hq P' ζ).mul dj).mul hG₂)
      ((((differentiable_const c).mul (dE b)).mul (dP hq Q' ζ)).mul hG₁) ?_
    intro s
    have := h s
    simp only [eval_mul] at this
    linear_combination this
  · intro ζ hζ
    obtain ⟨j, c, b, dj, hc0, h⟩ := h2 ζ hζ
    refine ⟨j, c, b, hc0, ?_⟩
    refine cancel hq hD (hζ0 ζ hζ)
      ((dP hq P' ζ).mul hG₂)
      (((((differentiable_const c).mul (dE b)).mul dj).mul (dP hq Q' ζ)).mul hG₁) ?_
    intro s
    have := h s
    simp only [eval_mul] at this
    linear_combination this

end GeneralLinearForms.Proofs₂.AnalyticBoxSplitting
