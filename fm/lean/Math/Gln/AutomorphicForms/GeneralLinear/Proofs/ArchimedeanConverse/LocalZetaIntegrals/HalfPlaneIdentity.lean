import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.CompactSupportIntegrals

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetSign
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanConverse

theorem idOn {Ω U : Set ℂ} (hΩ : IsOpen Ω) (hc : Convex ℝ Ω) {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω) (hg : DifferentiableOn ℂ g Ω) (hU : IsOpen U) {z : ℂ} (hz : z ∈ U)
    (hzΩ : z ∈ Ω) (h : ∀ s ∈ U, f s = g s) : ∀ s ∈ Ω, f s = g s :=
  (hf.analyticOnNhd hΩ).eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd hΩ) hc.isPreconnected hzΩ (eventually_of_mem (hU.mem_nhds hz) h)

theorem core {Ω : Set ℂ} (hΩ : IsOpen Ω) (hc : Convex ℝ Ω) (hi : Ω.Infinite) {q : ℂ[X]} (hq : q ≠ 0) {l l' Z Z' E : ℂ → ℂ} (hl : Differentiable ℂ l) (hl' : Differentiable ℂ l')
    (hZ : DifferentiableOn ℂ Z Ω) (hZ' : DifferentiableOn ℂ Z' Ω) (h1 : ∀ s ∈ Ω, q.eval s * l s * Z s = E s) (h2 : ∀ s ∈ Ω, q.eval s * l' s * Z' s = E s) :
    ∀ s ∈ Ω, l s * Z s = l' s * Z' s := by
  have hq' : DifferentiableOn ℂ (fun s => q.eval s) Ω := q.differentiable.differentiableOn
  have hh : DifferentiableOn ℂ (fun s => l s * Z s - l' s * Z' s) Ω := (hl.differentiableOn.mul hZ).sub (hl'.differentiableOn.mul hZ')
  rcases (hq'.analyticOnNhd hΩ).eq_zero_or_eq_zero_of_mul_eq_zero (hh.analyticOnNhd hΩ) (fun s hs => by
    have a := h1 s hs
    have b := h2 s hs
    show q.eval s * (l s * Z s - l' s * Z' s) = 0
    linear_combination a - b) hc.isPreconnected with h | h
  · exact absurd (Polynomial.eq_zero_of_infinite_isRoot q (hi.mono fun s hs => h s hs)) hq
  · exact fun s hs => sub_eq_zero.1 (h s hs)

theorem opR (a : ℝ) : IsOpen {s : ℂ | a < s.re} := isOpen_lt continuous_const Complex.continuous_re
theorem opL (a : ℝ) : IsOpen {s : ℂ | s.re < a} := isOpen_lt Complex.continuous_re continuous_const
theorem convex_rightHalfPlane (a : ℝ) : Convex ℝ {s : ℂ | a < s.re} := convex_halfSpace_re_gt a
theorem convex_leftHalfPlane (a : ℝ) : Convex ℝ {s : ℂ | s.re < a} := convex_halfSpace_re_lt a
theorem infinite_rightHalfPlane (a : ℝ) : {s : ℂ | a < s.re}.Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((a + 1 + n : ℝ) : ℂ)) (fun x y h => by
    have := Complex.ofReal_injective h
    have h2 : (x : ℝ) = y := by linarith
    exact_mod_cast h2) fun n => by
    show a < ((a + 1 + n : ℝ) : ℂ).re
    rw [Complex.ofReal_re]; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
theorem infinite_leftHalfPlane (a : ℝ) : {s : ℂ | s.re < a}.Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((a - 1 - n : ℝ) : ℂ)) (fun x y h => by
    have := Complex.ofReal_injective h
    have h2 : (x : ℝ) = y := by linarith
    exact_mod_cast h2) fun n => by
    show ((a - 1 - n : ℝ) : ℂ).re < a
    rw [Complex.ofReal_re]; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith

theorem right {a σ : ℝ} {q : ℂ[X]} (hq : q ≠ 0) {l l' Z Z' E : ℂ → ℂ} (hl : Differentiable ℂ l) (hl' : Differentiable ℂ l') (hE : Differentiable ℂ E)
    (hZ : DifferentiableOn ℂ Z {s | a < s.re}) (hZ' : Differentiable ℂ Z') (h1 : ∀ s : ℂ, σ < s.re → q.eval s * l s * Z s = E s) (h2 : ∀ s : ℂ, s.re < -σ → q.eval s * l' s * Z' s = E s) :
    ∀ s : ℂ, a < s.re → l s * Z s = l' s * Z' s := by
  have dq : Differentiable ℂ fun s => q.eval s := q.differentiable
  refine core (opR a) (convex_rightHalfPlane a) (infinite_rightHalfPlane a) hq hl hl' hZ hZ'.differentiableOn ?_ ?_ (E := E)
  · refine idOn (opR a) (convex_rightHalfPlane a) ((dq.mul hl).differentiableOn.mul hZ) hE.differentiableOn (opR σ) (z := ((max a σ + 1 : ℝ) : ℂ)) ?_ ?_ h1
    · show σ < ((max a σ + 1 : ℝ) : ℂ).re
      rw [Complex.ofReal_re]; have := le_max_right a σ; linarith
    · show a < ((max a σ + 1 : ℝ) : ℂ).re
      rw [Complex.ofReal_re]; have := le_max_left a σ; linarith
  · intro s _
    refine idOn isOpen_univ convex_univ ((dq.mul hl').mul hZ').differentiableOn hE.differentiableOn (opL (-σ)) (z := ((-σ - 1 : ℝ) : ℂ)) ?_ trivial h2 s trivial
    show ((-σ - 1 : ℝ) : ℂ).re < -σ
    rw [Complex.ofReal_re]; linarith

theorem left {a σ : ℝ} {q : ℂ[X]} (hq : q ≠ 0) {l l' Z Z' E : ℂ → ℂ} (hl : Differentiable ℂ l) (hl' : Differentiable ℂ l') (hE : Differentiable ℂ E)
    (hZ : Differentiable ℂ Z) (hZ' : DifferentiableOn ℂ Z' {s | s.re < a}) (h1 : ∀ s : ℂ, σ < s.re → q.eval s * l s * Z s = E s) (h2 : ∀ s : ℂ, s.re < -σ → q.eval s * l' s * Z' s = E s) :
    ∀ s : ℂ, s.re < a → l s * Z s = l' s * Z' s := by
  have dq : Differentiable ℂ fun s => q.eval s := q.differentiable
  refine core (opL a) (convex_leftHalfPlane a) (infinite_leftHalfPlane a) hq hl hl' hZ.differentiableOn hZ' ?_ ?_ (E := E)
  · intro s _
    refine idOn isOpen_univ convex_univ ((dq.mul hl).mul hZ).differentiableOn hE.differentiableOn (opR σ) (z := ((σ + 1 : ℝ) : ℂ)) ?_ trivial h1 s trivial
    show σ < ((σ + 1 : ℝ) : ℂ).re
    rw [Complex.ofReal_re]; linarith
  · refine idOn (opL a) (convex_leftHalfPlane a) ((dq.mul hl').differentiableOn.mul hZ') hE.differentiableOn (opL (-σ)) (z := ((min a (-σ) - 1 : ℝ) : ℂ)) ?_ ?_ h2
    · show ((min a (-σ) - 1 : ℝ) : ℂ).re < -σ
      rw [Complex.ofReal_re]; have := min_le_right a (-σ); linarith
    · show ((min a (-σ) - 1 : ℝ) : ℂ).re < a
      rw [Complex.ofReal_re]; have := min_le_left a (-σ); linarith

end GeneralLinearForms.Proofs₂.GodementJacquetSign
