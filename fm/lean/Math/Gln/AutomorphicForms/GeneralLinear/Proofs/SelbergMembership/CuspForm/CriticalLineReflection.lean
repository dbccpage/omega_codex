import Gln.AutomorphicForms.GeneralLinear.SelbergClass.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SelbergMembership_one
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.SelbergMembership

theorem entire_mul_right_cancel {f g D : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (hD : Differentiable ℂ D) (h0 : D ≠ 0) (h : ∀ s, f s * D s = g s * D s) (s : ℂ) : f s = g s := by
  rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero (U := Set.univ) (f := fun s => f s - g s) (g := D) (fun z _ => (hf.sub hg).analyticAt z) (fun z _ => hD.analyticAt z)
    (fun z _ => by linear_combination h z) isPreconnected_univ with h1 | h1
  · exact sub_eq_zero.1 (h1 s trivial)
  · exact absurd (funext fun z => h1 z trivial) h0

theorem mul_ne_zero_of_differentiable {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (f0 : f ≠ 0) (g0 : g ≠ 0) : (fun s => f s * g s) ≠ 0 := fun h =>
  f0 (funext (entire_mul_right_cancel hf (differentiable_const 0) hg g0 fun s => by simpa using congrFun h s))

def st (f : ℂ → ℂ) (s : ℂ) : ℂ := conj (f (1 - conj s))

theorem st_diff {f : ℂ → ℂ} (hf : Differentiable ℂ f) : Differentiable ℂ (st f) := fun z => by
  have h1 : Differentiable ℂ fun s => f (1 - s) := hf.comp (by fun_prop)
  have h2 := DifferentiableAt.conj_conj (h1 (conj z))
  rw [Complex.conj_conj] at h2
  exact h2

theorem invGammaProd_differentiable (μ : Multiset ℂ) : Differentiable ℂ (ig μ) := by
  unfold ig
  induction μ using Multiset.induction_on with
  | empty => simp
  | cons x μ ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (Complex.differentiable_Gammaℝ_inv.comp (by fun_prop : Differentiable ℂ fun s => s + x)).mul ih

theorem invGammaProd_ne_zero_of_re_pos (μ : Multiset ℂ) (h : ∀ x ∈ μ, 0 ≤ x.re) (s : ℂ) (hs : 0 < s.re) : ig μ s ≠ 0 := by
  refine Multiset.prod_ne_zero fun hm => ?_
  obtain ⟨x, hx, e⟩ := Multiset.mem_map.1 hm
  exact inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos (by have := h x hx; simp; linarith)) e

theorem st_ne {f : ℂ → ℂ} (h : ∀ s : ℂ, 0 < s.re → f s ≠ 0) (s : ℂ) (hs : s.re < 1) : st f s ≠ 0 := by
  simpa [st] using h (1 - conj s) (by simpa using hs)

theorem quo (H E K D : ℂ → ℂ) (hH : Differentiable ℂ H) (hE : Differentiable ℂ E) (hK : Differentiable ℂ K) (hD : Differentiable ℂ D) (E0 : ∀ s : ℂ, 0 < s.re → E s ≠ 0)
    (D0 : ∀ s : ℂ, s.re < 1 → D s ≠ 0) (h : ∀ s, H s * D s = K s * E s) : ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ s, G s * E s = H s := by
  refine ⟨fun s => if 0 < s.re then H s / E s else K s / D s, fun z => ?_, fun s => ?_⟩
  · by_cases hz : 0 < z.re
    · refine ((hH z).div (hE z) (E0 z hz)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz] with s hs
      exact if_pos hs
    · have hz1 : z.re < 1 := by linarith
      refine ((hK z).div (hD z) (D0 z hz1)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds hz1] with s hs
      split_ifs with h1
      · exact (div_eq_div_iff (E0 s h1) (D0 s hs)).2 (h s)
      · rfl
  · simp only
    split_ifs with h1
    · exact div_mul_cancel₀ _ (E0 s h1)
    · have := D0 s (by linarith)
      field_simp
      linear_combination -h s

theorem pure (H P Q EL ER E : ℂ → ℂ) (μ : Multiset ℂ) (c c₁ C : ℂ) (α b u : ℝ) (m : ℕ) (hH : Differentiable ℂ H) (hQ : Differentiable ℂ Q) (hL : Differentiable ℂ EL) (hE : Differentiable ℂ E)
    (H0 : H ≠ 0) (Q0 : Q ≠ 0) (L0 : EL ≠ 0) (E0 : ∀ s : ℂ, 0 < s.re → E s ≠ 0) (hμ : ∀ x ∈ μ, 0 ≤ x.re) (hc : c ≠ 0) (hC : C ≠ 0) (fe : FunctionalEquationLevel.StandardFunctionalEquationIdentity H u m P Q EL ER c₁ b)
    (hP : ∀ s, P s * E s = C * exp (-(α * s)) * Q s * st E s) (hg : ∀ s, ER s * ig μ s = c * EL s * conj (ig μ (1 - conj s))) (hm : m = 0 ∨ (u = 0 ∧ ∀ s, E s = 1)) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ (∀ s, G s * E s = H s) ∧ ClearedFunctionalEquation μ.card m G := by
  have dI := invGammaProd_differentiable μ
  have dI' := st_diff dI
  have dE' := st_diff hE
  have dH' := st_diff hH
  have e1 : ∀ s, H s * (C * c * exp (-(α * s)) * st E s * st (ig μ) s * (-s) ^ m) = c₁ * exp (b * (1 - s)) * st H s * ig μ s * (s - 1) ^ m * E s := by
    refine entire_mul_right_cancel (D := fun s => Q s * EL s) (by fun_prop) (by fun_prop) (hQ.mul hL) (mul_ne_zero_of_differentiable hQ hL Q0 L0) fun s => ?_
    have h1 := fe s
    have p1 : ((u : ℂ) * I - s) ^ m = (-s) ^ m := by rcases hm with rfl | ⟨rfl, -⟩ <;> simp
    have p2 : (s - 1 - (u : ℂ) * I) ^ m = (s - 1) ^ m := by rcases hm with rfl | ⟨rfl, -⟩ <;> simp
    rw [p1, p2, map_sub, map_one] at h1
    have h2 := hP s
    have h3 := hg s
    simp only [st] at h2 ⊢
    linear_combination (E s * ig μ s) * h1 - (H s * (-s) ^ m * ER s * ig μ s) * h2 - (H s * (-s) ^ m * C * exp (-(α * s)) * Q s * conj (E (1 - conj s))) * h3
  obtain ⟨G, hG, hGE⟩ : ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ s, G s * E s = H s := by
    rcases hm with rfl | ⟨-, h1⟩
    · refine quo H E _ _ hH hE (by fun_prop) (by fun_prop) E0 (fun s hs => ?_) e1
      have := st_ne E0 s hs
      have := st_ne (invGammaProd_ne_zero_of_re_pos μ hμ) s hs
      simp [*]
    · exact ⟨H, hH, fun s => by rw [h1, mul_one]⟩
  have dG' := st_diff hG
  have ne1 : E ≠ 0 := fun h => E0 1 (by simp) (congrFun h 1)
  have ne2 : st E ≠ 0 := fun h => st_ne E0 0 (by simp) (congrFun h 0)
  have e2 : ∀ s, G s * (C * c * exp (-(α * s)) * st (ig μ) s * (-s) ^ m) = c₁ * exp (b * (1 - s)) * st G s * ig μ s * (s - 1) ^ m := by
    refine entire_mul_right_cancel (D := fun s => E s * st E s) (by fun_prop) (by fun_prop) (hE.mul dE') (mul_ne_zero_of_differentiable hE dE' ne1 ne2) fun s => ?_
    have h1 := e1 s
    have h2 : st H s = st G s * st E s := by simp only [st]; rw [← hGE, map_mul]
    rw [h2, ← hGE s] at h1
    linear_combination h1
  have hc₁ : c₁ ≠ 0 := by
    rintro rfl
    refine mul_ne_zero_of_differentiable (g := fun s => C * c * exp (-(α * s)) * st (ig μ) s * (-s) ^ m) hG (by fun_prop) ?_ ?_ (funext fun s => by simpa using e2 s)
    · rintro rfl; exact H0 (funext fun s => by simpa using (hGE s).symm)
    · intro h
      have h1 := congrFun h (-1)
      have := st_ne (invGammaProd_ne_zero_of_re_pos μ hμ) (-1) (by simp)
      simp [*] at h1
  refine ⟨G, hG, hGE, Real.exp (b - α), μ, c₁ / (C * c) * exp ((b + α) / 2), Real.exp_pos _, rfl, hμ, by simp [*], fun s => ?_⟩
  have hN : ∀ w : ℂ, ((Real.exp (b - α) : ℝ) : ℂ) ^ w = exp ((b - α) * w) := fun w => by
    rw [Complex.cpow_def_of_ne_zero (by simp), ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]; push_cast; rfl
  have h1 := e2 s
  simp only [st] at h1
  rw [hN, hN]
  have x1 : exp (((b : ℂ) + α) / 2) * exp ((b - α) * ((1 - s) / 2)) * exp (-(α * s)) = exp (b * (1 - s)) * exp ((b - α) * (s / 2)) := by
    simp only [← Complex.exp_add]; congr 1; ring
  have x0 := Complex.exp_ne_zero (-((α : ℂ) * s))
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hC hc) x0) ?_
  have y : C * c * (c₁ / (C * c)) = c₁ := by field_simp
  generalize c₁ / (C * c) = e at y ⊢
  subst y
  linear_combination exp ((b - α) * (s / 2)) * h1 - C * c * e * conj (G (1 - conj s)) * (s - 1) ^ m * ig μ s * x1

end GeneralLinearForms.Proofs₂.SelbergMembership_one
