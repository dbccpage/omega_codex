import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.PrimitiveElementCovering.Basic

namespace AbsoluteGrothendieck.CurveFundamentalGroupGenerators.PrimitiveElementCovering
open Polynomial
noncomputable section

theorem E2_sum (u t : ℂ) (q : ℂ[X][X]) :
    E2 u t q = ∑ i ∈ Finset.range (q.natDegree + 1), (q.coeff i).eval u * t ^ i := by
  rw [E2_apply, eval₂_eq_sum_range' _ (Nat.lt_succ_self _)]
  simp

theorem contDiff_eval (p : ℂ[X]) (n : WithTop ℕ∞) : ContDiff ℂ n (fun w : ℂ => p.eval w) := by
  simpa using p.contDiff_aeval (𝕜 := ℂ) n

theorem contDiff_E2 (q : ℂ[X][X]) (n : WithTop ℕ∞) :
    ContDiff ℂ n (fun z : ℂ × ℂ => E2 z.1 z.2 q) := by
  simp_rw [E2_sum]
  apply ContDiff.sum
  intro i _
  exact ((contDiff_eval (q.coeff i) n).comp contDiff_fst).mul (contDiff_snd.pow i)

theorem fderiv_E2_snd (q : ℂ[X][X]) (a b : ℂ) :
    (fderiv ℂ (fun z : ℂ × ℂ => E2 z.1 z.2 q) (a, b) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ) 1 =
      (q.map (evalRingHom a)).derivative.eval b := by
  have hd : DifferentiableAt ℂ (fun z : ℂ × ℂ => E2 z.1 z.2 q) (a, b) :=
    (contDiff_E2 q 1).differentiable one_ne_zero _
  have h1 := hd.hasFDerivAt.comp b ((hasFDerivAt_const a b).prodMk (hasFDerivAt_id b))
  have h2 : HasDerivAt (fun t : ℂ => E2 a t q) ((q.map (evalRingHom a)).derivative.eval b) b := by
    simp_rw [E2_eq_eval_map]
    exact Polynomial.hasDerivAt _ _
  have h3 := h1.hasDerivAt.unique h2
  simpa using h3

theorem isInvertible_of (L : ℂ →L[ℂ] ℂ) (hL : L 1 ≠ 0) : L.IsInvertible :=
  ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hL), by
    apply ContinuousLinearMap.ext_ring
    simp [ContinuousLinearEquiv.unitsEquivAut_apply]⟩

theorem isInvertible_E2 (q : ℂ[X][X]) (a b : ℂ) (hsep : (q.map (evalRingHom a)).Separable)
    (hb : E2 a b q = 0) :
    (fderiv ℂ (fun z : ℂ × ℂ => E2 z.1 z.2 q) (a, b) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
  apply isInvertible_of
  rw [fderiv_E2_snd]
  have := hsep.aeval_derivative_ne_zero (x := b) (by rw [coe_aeval_eq_eval, ← E2_eq_eval_map]; exact hb)
  rwa [coe_aeval_eq_eval] at this

end
end AbsoluteGrothendieck.CurveFundamentalGroupGenerators.PrimitiveElementCovering
