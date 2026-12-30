import Gln.GaussianModel.Arakelov.Statement.Heights
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.RingTheory.Nullstellensatz

noncomputable section
namespace Arakelov.Current
open MvPolynomial hiding funext
open Filter Topology GaussianVarieties
open scoped ContDiff

theorem exists_retraction {σ κ : Type} [Fintype σ] [Fintype κ] {F : (σ → ℂ) → κ → ℂ} {x} {l : _ →L[ℂ] _} (an : AnalyticAt ℂ F x) (z : F x = 0) (d : HasFDerivAt F l x)
    (onto : Function.Surjective l) : ∃ ρ, AnalyticAt ℂ ρ x ∧ (∀ v, l v = 0 → fderiv ℂ ρ x v = v) ∧ ∀ᶠ p in 𝓝 x, F (ρ p) = 0 ∧ (F p = 0 → ρ p = p) := by
  obtain ⟨J, e⟩ := l.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 onto)
  have e y : l (J y) = y := congr($e y)
  let G v := v + J (F v - l v)
  have c : ContDiffAt ℂ ω G x := contDiffAt_id.add (J.contDiff.comp_contDiffAt _ (an.contDiffAt.sub l.contDiff.contDiffAt))
  have d' := J.hasFDerivAt.comp x d
  have d : HasFDerivAt G (ContinuousLinearEquiv.refl ℂ _).toContinuousLinearMap x := ((hasFDerivAt_id x).add (J.hasFDerivAt.comp x (d.sub l.hasFDerivAt))).congr_fderiv (by simp)
  have s := c.hasStrictFDerivAt' d (by simp)
  have a : AnalyticAt ℂ (fun v => G v - J (F v)) x := c.analyticAt.sub ((J.analyticAt _).comp an)
  refine ⟨fun v => s.localInverse _ _ _ (G v - J (F v)), (c.to_localInverse d (by simp)).analyticAt.comp_of_eq a (by simp [z]), fun v k => ?_, ?_⟩
  · have i := s.to_localInverse.hasFDerivAt
    rw [show G x = G x - J (F x) by simp [z]] at i
    exact congr($((i.comp x (d.sub d')).fderiv) v).trans (by simp [k])
  filter_upwards [s.eventually_left_inverse, (show Tendsto (fun v => G v - J (F v)) (𝓝 x) (𝓝 (G x)) by simpa [z] using a.continuousAt.tendsto).eventually s.eventually_right_inverse] with v a b
  exact ⟨by simpa [G, e] using congr(l $b), by simp +contextual [a]⟩

theorem hasFDerivAt_aeval {σ : Type} [Fintype σ] (f : MvPolynomial σ ℚ) (x : σ → ℂ) : HasFDerivAt (𝕜 := ℂ) (aeval · f) (∑ j, aeval x (f.pderiv j) • .proj j) x := by
  classical
  induction f using MvPolynomial.induction_on with
  | C c => simp only [aeval_C]; exact (hasFDerivAt_const _ x).congr_fderiv (by ext; simp)
  | add _ _ a b => simp only [map_add]; exact (a.fun_add b).congr_fderiv (by ext; simp [add_mul, Finset.sum_add_distrib])
  | mul_X f j h =>
    simp only [map_mul, aeval_X]
    exact (h.fun_mul (hasFDerivAt_apply j x)).congr_fderiv (by ext; simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, Pi.single_apply, apply_ite (aeval x)])

theorem analyticAt_aeval {σ κ K : Type} [Fintype σ] [Fintype κ] [CommRing K] [Algebra K ℂ] (f : κ → MvPolynomial σ K) (x : σ → ℂ) : AnalyticAt ℂ (fun x k => aeval x (f k)) x :=
  .pi fun k => .aeval_mvPolynomial (analyticAt_pi_iff.1 analyticAt_id) (f k)

theorem exists_retract (X : Factor) {x : X.Var → ℂ} (n : x ≠ 0) (h : ∀ f ∈ X.eqs, aeval x f = 0) :
    ∃ ρ, AnalyticAt ℂ ρ x ∧ (∀ v, (∀ f ∈ X.eqs, ∑ j, aeval x (f.pderiv j) * v j = 0) → fderiv ℂ ρ x v = v) ∧
      ∀ᶠ p in 𝓝 x, (∀ f ∈ X.eqs, aeval (ρ p) f = 0) ∧ ((∀ f ∈ X.eqs, aeval p f = 0) → ρ p = p) := by
  set S := MvPolynomial.map (Int.castRingHom ℚ) '' X.eqs with hS
  have zeros (p : X.Var → ℂ) : (∀ f ∈ X.eqs, aeval p f = 0) ↔ ∀ f ∈ S, aeval p f = 0 := by simp only [hS, Set.forall_mem_image, ← algebraMap_int_eq, aeval_map_algebraMap]
  simp only [zeros] at h ⊢
  have : Fintype S := (X.finite.image _).fintype
  obtain ⟨_⟩ : Nonempty (Algebra (AlgebraicClosure ℚ) ℂ) := ⟨(@IsAlgClosed.lift ℂ _ _ ℚ _ _ (AlgebraicClosure ℚ) _ _ _ _ _ _ (AlgebraicClosure.isAlgebraic ℚ)).toAlgebra⟩
  obtain ⟨f, B, u, mem, det, hu⟩ : ∃ (f : Fin X.c → MvPolynomial X.Var ℚ) (B : Matrix X.Var (Fin X.c) ℂ) (u : S → _), (∀ i, f i ∈ S) ∧ (Matrix.of (fun i j => aeval x (pderiv j (f i))) * B).det ≠ 0 ∧
      ∀ g, aeval x (u g) ≠ 0 ∧ u g * g.1 ∈ Ideal.span (.range f) := by
    by_contra! bad
    refine n (funext fun j => ?_)
    suffices .X j ∈ RingHom.ker (aeval (R := AlgebraicClosure ℚ) x) by simpa using this
    rw [← (RingHom.ker_isPrime _).radical, ← vanishingIdeal_zeroLocus_eq_radical (K := AlgebraicClosure ℚ)]
    intro y z
    have down (f : MvPolynomial X.Var ℚ) (e : aeval x f = 0) : aeval y f = 0 :=
      (aeval_map_algebraMap ..).symm.trans (z _ ((aeval_map_algebraMap (AlgebraicClosure ℚ) ..).trans e))
    by_contra n
    obtain ⟨f, mem, ind, k⟩ := X.smooth.jacobian y (by rintro rfl; simp at n) fun f m => down f (h f m)
    choose u a b using fun g : S => k g g.2
    obtain ⟨l, e⟩ := (Matrix.of fun i j => aeval y (pderiv j (f i))).toLinearMapRight'.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (Matrix.vecMul_injective_iff.2 ind))
    have e := congr(($e).toMatrixRight'.det)
    rw [LinearMap.toMatrixRight'_comp, LinearMap.toMatrixRight'_id, Matrix.det_one, LinearEquiv.apply_symm_apply] at e
    generalize l.toMatrixRight' = B at e
    obtain ⟨g, k⟩ := bad f (B.map (algebraMap _ ℂ)) u mem fun d => one_ne_zero <| e.symm.trans <| by
      rw [← z (Matrix.of (fun i j => MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)) (pderiv j (f i))) * B.map (C (σ := X.Var))).det ?_, AlgHom.map_det]
      · congr 1; ext; simp [Matrix.mul_apply, ← aeval_def]
      · rw [RingHom.mem_ker, ← d, AlgHom.map_det]; congr 1; ext; simp [Matrix.mul_apply, aeval_map_algebraMap]
    exact k (mt (down _) (a g)) (b g)
  obtain ⟨ρ, an, d, k⟩ := exists_retraction (F := fun p i => aeval p (f i)) (x := x) (analyticAt_aeval f x)
    (funext fun i => h _ (mem i)) (hasFDerivAt_pi.2 fun _ => hasFDerivAt_aeval ..) fun y =>
      (Matrix.mulVec_surjective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 det.isUnit) y).imp' B.mulVec fun v e => by
        rw [← e, ← Matrix.mulVec_mulVec]; generalize B.mulVec v = w; ext; simp [Matrix.mulVec, dotProduct]
  refine ⟨ρ, an, fun v t => d v (funext fun i => ?_), ?_⟩
  · obtain ⟨g, m, e⟩ := mem i
    simpa [← e, pderiv_map, show ∀ g, aeval x (MvPolynomial.map (Int.castRingHom ℚ) g) = _ from aeval_map_algebraMap ℚ x] using t g m
  filter_upwards [k, eventually_all.2 fun g => ((hasFDerivAt_aeval (u g) _).continuousAt.comp an.continuousAt).eventually_ne (y := 0)
    (by simpa [k.self_of_nhds.2 (funext fun i => h _ (mem i))] using (hu g).1)] with p k n
  refine ⟨fun g m => (mul_eq_zero.1 ((map_mul ..).symm.trans ?_)).resolve_left (n ⟨g, m⟩), fun h => k.2 (funext fun i => h _ (mem i))⟩
  exact (Ideal.span_le (I := RingHom.ker (aeval (ρ p)))).2 (Set.range_subset_iff.2 (congrFun k.1)) (hu ⟨g, m⟩).2

end Arakelov.Current
