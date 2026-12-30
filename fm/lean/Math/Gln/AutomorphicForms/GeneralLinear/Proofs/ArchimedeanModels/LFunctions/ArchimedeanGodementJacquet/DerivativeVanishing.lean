import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.HolomorphyHalfPlanes

open Complex MeasureTheory Set Polynomial Filter
open scoped Classical Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetLocalisation
open GeneralLinearForms.ArchimedeanModels

theorem loc (q : ℂ[X]) (E Z : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U) (hZ : DifferentiableOn ℂ Z U) (h : ∀ s ∈ U, E s = q.eval s * Z s)
    (s₀ : ℂ) (hs : s₀ ∈ U) (m : ℕ) (hv : Van (fun s => q.eval s) s₀ (m + 1)) : iteratedDeriv m E s₀ = 0 := by
  have e1 : E =ᶠ[𝓝 s₀] fun s => q.eval s * Z s := Filter.eventually_of_mem (hU.mem_nhds hs) h
  rw [e1.iteratedDeriv_eq, iteratedDeriv_fun_mul (q.differentiable.contDiff.contDiffAt) ((hZ.analyticAt (hU.mem_nhds hs)).contDiffAt)]
  exact Finset.sum_eq_zero fun i hi => by rw [hv i (Finset.mem_range.1 hi)]; simp

theorem idt (E Y : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U) (hc : Convex ℝ U) (hE : Differentiable ℂ E) (hY : DifferentiableOn ℂ Y U)
    (V : Set ℂ) (hV : IsOpen V) (z : ℂ) (hz : z ∈ U) (hzV : z ∈ V) (h : ∀ s ∈ V, Y s = E s) : ∀ s ∈ U, E s = Y s :=
  (hE.differentiableOn.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq (hY.analyticOnNhd hU) hc.isPreconnected hz
    (Filter.eventually_of_mem (hV.mem_nhds hzV) fun s hs => (h s hs).symm)

theorem pure (hquo : St_quo) (q : ℂ[X]) (hq : q ≠ 0) (E Z1 Z2 : ℂ → ℂ) (a b σ : ℝ) (hab : a < b) (hE : Differentiable ℂ E)
    (h1 : DifferentiableOn ℂ Z1 {s | a < s.re}) (h2 : DifferentiableOn ℂ Z2 {s | s.re < b})
    (e1 : ∀ s : ℂ, σ < s.re → q.eval s * Z1 s = E s) (e2 : ∀ s : ℂ, s.re < -σ → q.eval s * Z2 s = E s) :
    ∃ E' : ℂ → ℂ, Differentiable ℂ E' ∧ ∀ s, E s = q.eval s * E' s := by
  have o1 : ∀ c : ℝ, IsOpen {s : ℂ | c < s.re} := fun c => isOpen_lt continuous_const continuous_re
  have o2 : ∀ c : ℝ, IsOpen {s : ℂ | s.re < c} := fun c => isOpen_lt continuous_re continuous_const
  have qd : Differentiable ℂ fun s => q.eval s := q.differentiable
  have x1 : ∀ s ∈ {s : ℂ | a < s.re}, E s = q.eval s * Z1 s :=
    idt E _ _ (o1 a) (convex_halfSpace_re_gt a) hE (qd.differentiableOn.mul h1) {s | σ < s.re} (o1 σ) ((max a σ + 1 : ℝ) : ℂ)
      (by show a < ((max a σ + 1 : ℝ) : ℂ).re; rw [ofReal_re]; linarith [le_max_left a σ])
      (by show σ < ((max a σ + 1 : ℝ) : ℂ).re; rw [ofReal_re]; linarith [le_max_right a σ]) e1
  have x2 : ∀ s ∈ {s : ℂ | s.re < b}, E s = q.eval s * Z2 s :=
    idt E _ _ (o2 b) (convex_halfSpace_re_lt b) hE (qd.differentiableOn.mul h2) {s | s.re < -σ} (o2 _) ((min b (-σ) - 1 : ℝ) : ℂ)
      (by show ((min b (-σ) - 1 : ℝ) : ℂ).re < b; rw [ofReal_re]; linarith [min_le_left b (-σ)])
      (by show ((min b (-σ) - 1 : ℝ) : ℂ).re < -σ; rw [ofReal_re]; linarith [min_le_right b (-σ)]) e2
  obtain ⟨s1, hs1⟩ : ∃ s, q.eval s ≠ 0 := by
    by_contra hh
    push Not at hh
    exact hq (Polynomial.funext fun s => by rw [hh s, eval_zero])
  refine hquo E (fun s => q.eval s) hE qd ⟨s1, hs1⟩ fun s₀ m hv => ?_
  rcases lt_or_ge a s₀.re with h | h
  · exact loc q E Z1 _ (o1 a) h1 x1 s₀ h m hv
  · exact loc q E Z2 _ (o2 b) h2 x2 s₀ (lt_of_le_of_lt h hab) m hv

theorem right (q : ℂ[X]) (hq : q ≠ 0) : ∃ R : ℝ, ∀ s : ℂ, R < s.re → q.eval s ≠ 0 := by
  obtain ⟨R, hR⟩ := (q.roots.toFinset.image Complex.re).exists_le
  refine ⟨R, fun s hs h0 => ?_⟩
  have : s.re ≤ R := hR _ (Finset.mem_image_of_mem _ (Multiset.mem_toFinset.2 ((mem_roots hq).2 h0)))
  linarith

end GeneralLinearForms.Proofs₂.GodementJacquetLocalisation
