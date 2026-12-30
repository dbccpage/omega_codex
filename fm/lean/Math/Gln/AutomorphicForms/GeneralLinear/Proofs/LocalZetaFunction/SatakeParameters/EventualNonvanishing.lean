import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.HeckeEigenvalues
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.LocalIntegrals.Shift

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SatakePolynomialIdentity₂
open GeneralLinearForms.LocalZetaFunction GeneralLinearForms.Proofs₂.LocalIntegralShift

theorem differentiable_multiset_map_prod {α : Type} (M : Multiset α) (F : α → ℂ → ℂ) (h : ∀ a ∈ M, Differentiable ℂ (F a)) : Differentiable ℂ fun s => (M.map fun a => F a s).prod := by
  induction M using Multiset.induction with
  | empty => simpa using differentiable_const (1 : ℂ)
  | cons a M ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (h a (Multiset.mem_cons_self a M)).mul (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))

theorem prodInv (J : Multiset ℂ) (c : ℂ) : (J.map fun z => (c * z)⁻¹).prod = (c ^ J.card * J.prod)⁻¹ := by
  induction J using Multiset.induction with
  | empty => simp
  | cons a J ih => simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, ih, pow_succ]; rw [← mul_inv]; congr 1; ring

theorem far (P : ℂ[X]) (hP : P ≠ 0) : ∃ R : ℝ, ∀ x : ℂ, R < ‖x‖ → P.eval x ≠ 0 := by
  refine ⟨∑ z ∈ P.roots.toFinset, ‖z‖, fun x hx h0 => ?_⟩
  have hm : x ∈ P.roots.toFinset := by simpa using (Polynomial.mem_roots hP).2 h0
  have := Finset.single_le_sum (f := fun z : ℂ => ‖z‖) (fun _ _ => norm_nonneg _) hm
  linarith

theorem argument_eq_const_mul_exp (e a c₀ : ℂ) (L : ℝ) (i : ℕ) (ε : ℤ) (he : e ≠ 0) (ha : a ≠ 0) (s : ℂ) :
    c₀ * (((e * exp (-(s - 1 / 2) * L)) ^ i * a)⁻¹) ^ ε = (c₀ * ((e ^ i * a)⁻¹) ^ ε) * exp ((((i : ℤ) * ε : ℤ) : ℂ) * ((s - 1 / 2) * L)) := by
  have hy : exp (-(s - 1 / 2) * L) = (exp ((s - 1 / 2) * L))⁻¹ := by rw [← Complex.exp_neg]; congr 1; ring
  have hy0 : exp ((s - 1 / 2) * (L : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  rw [Complex.exp_int_mul, hy, _root_.zpow_mul, zpow_natCast]
  have key : ∀ y : ℂ, y ≠ 0 → ((e * y⁻¹) ^ i * a)⁻¹ = (e ^ i * a)⁻¹ * y ^ i := by
    intro y hy
    rw [mul_pow, inv_pow]; field_simp
  rw [key _ hy0, mul_zpow]; ring

theorem evNe (P : ℂ[X]) (hP : P ≠ 0) (D : ℂ) (hD : D ≠ 0) (lam : ℝ) (hl : lam ≠ 0) : ∀ᶠ s : ℝ in atTop, P.eval (D * exp ((lam : ℂ) * ((s : ℂ) - 1 / 2))) ≠ 0 := by
  have hn : ∀ s : ℝ, ‖D * exp ((lam : ℂ) * ((s : ℂ) - 1 / 2))‖ = ‖D‖ * Real.exp (lam * (s - 1 / 2)) := by
    intro s
    rw [norm_mul, Complex.norm_exp]; congr 2; simp
  have hD' : 0 < ‖D‖ := norm_pos_iff.2 hD
  rcases lt_or_gt_of_ne hl with h | h
  · obtain ⟨δ, hδ, hsm⟩ := small P hP
    have t1 : Tendsto (fun s : ℝ => ‖D‖ * Real.exp (lam * (s - 1 / 2))) atTop (𝓝 (‖D‖ * 0)) := by
      refine Tendsto.const_mul _ (Real.tendsto_exp_atBot.comp ?_)
      exact (tendsto_atTop_add_const_right _ (-(1 / 2 : ℝ)) tendsto_id).const_mul_atTop_of_neg h
    rw [mul_zero] at t1
    filter_upwards [t1.eventually (gt_mem_nhds hδ)] with s hs
    exact hsm _ (mul_ne_zero hD (Complex.exp_ne_zero _)) (by rw [hn]; exact hs)
  · obtain ⟨R, hR⟩ := far P hP
    have t1 : Tendsto (fun s : ℝ => ‖D‖ * Real.exp (lam * (s - 1 / 2))) atTop atTop := by
      refine Tendsto.const_mul_atTop hD' (Real.tendsto_exp_atTop.comp ?_)
      exact (tendsto_atTop_add_const_right _ (-(1 / 2 : ℝ)) tendsto_id).const_mul_atTop h
    filter_upwards [t1.eventually_gt_atTop R] with s hs
    exact hR _ (by rw [hn]; exact hs)

end GeneralLinearForms.Proofs₂.SatakePolynomialIdentity₂
