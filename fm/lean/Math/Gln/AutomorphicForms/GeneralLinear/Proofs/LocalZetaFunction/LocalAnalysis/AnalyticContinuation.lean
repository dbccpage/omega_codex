import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.LocalFunctionalEquation

open Filter Complex Polynomial
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaZerosAndPoles

theorem idt {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) {U : Set ℂ} (hU : IsOpen U) {z : ℂ} (hz : z ∈ U) (h : ∀ s ∈ U, f s = g s) : f = g :=
  AnalyticOnNhd.eq_of_eventuallyEq (fun w _ => hf.analyticAt w) (fun w _ => hg.analyticAt w) (z₀ := z) (Filter.eventually_of_mem (hU.mem_nhds hz) h)

theorem conj_eval_mul_conj_eq_map_eval (p : ℂ[X]) (ζ X : ℂ) : conj (p.eval (ζ * conj X)) = (p.map (starRingEnd ℂ)).eval (conj ζ * X) := by
  have : conj ζ * X = (starRingEnd ℂ) (ζ * conj X) := by simp
  rw [this, Polynomial.eval_map, Polynomial.eval₂_at_apply]

theorem hopen (σ : ℝ) : IsOpen {s : ℂ | σ < s.re} := isOpen_lt continuous_const Complex.continuous_re

theorem main : GeneralLinearForms.LocalZetaFunction.ZerosPolesFromFunctionalEquations := by
  intro Q ζ r₀ r₁ 𝒜 ℬ Z₀ Z₁ Z σ Pg Qg P Q' P' Q'' hQ hζ hr₀ hr₁ dZ₀ dZ₁ dZ hQg hQ' hQ'' ⟨s₀, hs₀, hA⟩ H
  have hQ0 : (Q : ℂ) ≠ 0 := by exact_mod_cast (by linarith : Q ≠ 0)
  set x : ℂ → ℂ := fun s => (Q : ℂ) ^ (-s) with hx
  have dx : Differentiable ℂ x := (differentiable_id.neg).const_cpow (Or.inl hQ0)
  have dT : ∀ (p : ℂ[X]) (a : ℂ), Differentiable ℂ fun s => p.eval (a * x s) := fun p a => p.differentiable.comp ((differentiable_const a).mul dx)
  have d1 : Differentiable ℂ fun s : ℂ => 1 - s := (differentiable_const 1).sub differentiable_id
  have dT1 : ∀ (p : ℂ[X]) (a : ℂ), Differentiable ℂ fun s => p.eval (a * x (1 - s)) := fun p a => (dT p a).comp d1
  have E1 : ∀ s, r₀ * Qg.eval (ζ * x s) * Z₁ s = Pg.eval (ζ * x s) * Z₀ s := by
    have := idt (f := fun s => r₀ * Qg.eval (ζ * x s) * Z₁ s) (g := fun s => Pg.eval (ζ * x s) * Z₀ s)
      (((differentiable_const r₀).mul (dT Qg ζ)).mul dZ₁) ((dT Pg ζ).mul dZ₀) (hopen σ) hs₀ (by
        intro s hs
        obtain ⟨h1, -, -, -, a1, -, a3, -, -, -⟩ := H s hs (x s) rfl
        simp only [a1, a3]; field_simp)
    exact fun s => congrFun this s
  have E2 : ∀ s, r₀ * Q'.eval (ζ * x s) * Z s = P.eval (ζ * x s) * Z₀ s := by
    have := idt (f := fun s => r₀ * Q'.eval (ζ * x s) * Z s) (g := fun s => P.eval (ζ * x s) * Z₀ s)
      (((differentiable_const r₀).mul (dT Q' ζ)).mul dZ) ((dT P ζ).mul dZ₀) (hopen σ) hs₀ (by
        intro s hs
        obtain ⟨-, -, h3, -, a1, -, -, -, a5, -⟩ := H s hs (x s) rfl
        simp only [a1, a5]; field_simp)
    exact fun s => congrFun this s
  have E3 : ∀ s, r₁ * (Qg.map (starRingEnd ℂ)).eval (conj ζ * x s) * Z₀ (1 - s) = (Pg.map (starRingEnd ℂ)).eval (conj ζ * x s) * Z₁ (1 - s) := by
    have := idt (f := fun s => r₁ * (Qg.map (starRingEnd ℂ)).eval (conj ζ * x s) * Z₀ (1 - s)) (g := fun s => (Pg.map (starRingEnd ℂ)).eval (conj ζ * x s) * Z₁ (1 - s))
      (((differentiable_const r₁).mul (dT _ _)).mul (dZ₀.comp d1)) ((dT _ _).mul (dZ₁.comp d1)) (hopen σ) hs₀ (by
        intro s hs
        obtain ⟨-, h2, -, -, -, a2, -, a4, -, -⟩ := H s hs (x s) rfl
        have h2' : (Qg.map (starRingEnd ℂ)).eval (conj ζ * x s) ≠ 0 := by rw [← conj_eval_mul_conj_eq_map_eval]; simpa using h2
        simp only [a2, a4, map_div₀, conj_eval_mul_conj_eq_map_eval]; field_simp)
    exact fun s => congrFun this s
  have E4 : ∀ s, r₁ * (Q''.map (starRingEnd ℂ)).eval (conj ζ * x s) * Z (1 - s) = (P'.map (starRingEnd ℂ)).eval (conj ζ * x s) * Z₁ (1 - s) := by
    have := idt (f := fun s => r₁ * (Q''.map (starRingEnd ℂ)).eval (conj ζ * x s) * Z (1 - s)) (g := fun s => (P'.map (starRingEnd ℂ)).eval (conj ζ * x s) * Z₁ (1 - s))
      (((differentiable_const r₁).mul (dT _ _)).mul (dZ.comp d1)) ((dT _ _).mul (dZ₁.comp d1)) (hopen σ) hs₀ (by
        intro s hs
        obtain ⟨-, -, -, h4, -, -, -, a4, -, a6⟩ := H s hs (x s) rfl
        have h4' : (Q''.map (starRingEnd ℂ)).eval (conj ζ * x s) ≠ 0 := by rw [← conj_eval_mul_conj_eq_map_eval]; simpa using h4
        simp only [a6, a4, map_div₀, conj_eval_mul_conj_eq_map_eval]; field_simp)
    exact fun s => congrFun this s
  have hZ₀ : Z₀ s₀ ≠ 0 := by
    obtain ⟨-, -, -, -, a1, -⟩ := H s₀ hs₀ (x s₀) rfl
    rw [a1]; exact mul_ne_zero hr₀ hA
  refine ⟨?_, ?_⟩
  · rintro rfl
    have hz : (fun s => Z₀ (1 - s)) = fun _ => 0 := idt (dZ₀.comp d1) (differentiable_const 0) (hopen σ) hs₀ (by
      intro s hs
      obtain ⟨-, h2, -⟩ := H s hs (x s) rfl
      have h2' : (Qg.map (starRingEnd ℂ)).eval (conj ζ * x s) ≠ 0 := by rw [← conj_eval_mul_conj_eq_map_eval]; simpa using h2
      have := E3 s
      simp only [Polynomial.map_zero, Polynomial.eval_zero, zero_mul] at this
      exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero hr₁ h2'))
    have := congrFun hz (1 - s₀)
    simp at this
    exact hZ₀ this
  ·
    have K : ∀ s, r₁ * (Q''.map (starRingEnd ℂ)).eval (conj ζ * x (1 - s)) * Qg.eval (ζ * x s) * P.eval (ζ * x s) = (P'.map (starRingEnd ℂ)).eval (conj ζ * x (1 - s)) * Q'.eval (ζ * x s) * Pg.eval (ζ * x s) := by
      have hne : ∀ᶠ s in 𝓝 s₀, Z₀ s ≠ 0 := dZ₀.continuous.continuousAt.eventually_ne hZ₀
      obtain ⟨U, hUs, hU, hsU⟩ := eventually_nhds_iff.1 hne
      have := idt (f := fun s => r₁ * (Q''.map (starRingEnd ℂ)).eval (conj ζ * x (1 - s)) * Qg.eval (ζ * x s) * P.eval (ζ * x s))
        (g := fun s => (P'.map (starRingEnd ℂ)).eval (conj ζ * x (1 - s)) * Q'.eval (ζ * x s) * Pg.eval (ζ * x s))
        ((((differentiable_const r₁).mul (dT1 _ _)).mul (dT _ _)).mul (dT _ _)) (((dT1 _ _).mul (dT _ _)).mul (dT _ _)) hU hsU (by
          intro s hs
          have e4 := E4 (1 - s)
          rw [sub_sub_cancel] at e4
          have e1 := E1 s
          have e2 := E2 s
          apply mul_right_cancel₀ (mul_ne_zero hr₀ (hUs s hs))
          linear_combination (r₀ * Q'.eval (ζ * x s) * Qg.eval (ζ * x s)) * 0 + (Qg.eval (ζ * x s) * r₁ * (Q''.map (starRingEnd ℂ)).eval (conj ζ * x (1 - s)) * r₀) * (-e2) + (r₀ * r₀ * Q'.eval (ζ * x s) * Qg.eval (ζ * x s)) * e4 + ((P'.map (starRingEnd ℂ)).eval (conj ζ * x (1 - s)) * Q'.eval (ζ * x s) * r₀) * e1)
      exact fun s => congrFun this s
    intro X hX
    have hζ0 : ζ ≠ 0 := by intro h; simp [h] at hζ
    have hlQ : (Real.log Q : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos hQ).ne'
    set s : ℂ := -(Complex.log (X / ζ)) / Real.log Q with hs
    have hxs : x s = X / ζ := by
      simp only [hx, hs]
      rw [Complex.cpow_def_of_ne_zero hQ0, ← Complex.ofReal_log (by linarith : (0:ℝ) ≤ Q)]
      have : (Real.log Q : ℂ) * -(-(Complex.log (X / ζ)) / Real.log Q) = Complex.log (X / ζ) := by field_simp
      rw [this, Complex.exp_log (div_ne_zero hX hζ0)]
    have hx1 : x (1 - s) = ζ / (Q * X) := by
      have : x (1 - s) = (Q : ℂ)⁻¹ * (x s)⁻¹ := by
        simp only [hx]
        rw [neg_sub, Complex.cpow_sub _ _ hQ0, Complex.cpow_one, Complex.cpow_neg, inv_inv]; field_simp
      rw [this, hxs]; field_simp
    have hζζ : conj ζ * ζ = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ]; simp
    have k := K s
    have a1 : ζ * x s = X := by rw [hxs]; field_simp
    have a2 : conj ζ * x (1 - s) = 1 / (Q * X) := by rw [hx1, ← mul_div_assoc, hζζ]
    rw [a1, a2] at k
    have c1 : ∀ p : ℂ[X], conj (p.eval (conj (1 / (Q * X)))) = (p.map (starRingEnd ℂ)).eval (1 / (Q * X)) := by
      intro p; have := conj_eval_mul_conj_eq_map_eval p 1 (1 / (Q * X)); simpa using this
    rw [c1, c1]
    linear_combination k

end GeneralLinearForms.Proofs₂.LocalZetaZerosAndPoles
