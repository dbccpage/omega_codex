import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.Defs

namespace AbsoluteGrothendieck.CurveFundamentalGroupGenerators.PolynomialGrowth
open Polynomial

theorem exists_norm_eval_le_mul_pow_natDegree (p : ℂ[X]) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖p.eval z‖ ≤ C * (1 + ‖z‖) ^ p.natDegree := by
  refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), ‖p.coeff i‖,
    Finset.sum_nonneg fun _ _ => norm_nonneg _, fun z => ?_⟩
  rw [eval_eq_sum_range, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_mul, norm_pow]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc ‖z‖ ^ i ≤ (1 + ‖z‖) ^ i := pow_le_pow_left₀ (norm_nonneg _) (by linarith) i
    _ ≤ (1 + ‖z‖) ^ p.natDegree :=
      pow_le_pow_right₀ (by linarith [norm_nonneg z]) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))

theorem norm_root_le_one_add_sum_norm_coeff (p : ℂ[X]) (hp : p.Monic) (a : ℂ) (ha : p.eval a = 0) :
    ‖a‖ ≤ 1 + ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖ := by
  have h := Polynomial.IsRoot.norm_lt_cauchyBound hp.ne_zero ha
  have h' : (‖a‖₊ : ℝ) < (cauchyBound p : ℝ) := NNReal.coe_lt_coe.2 h
  rw [coe_nnnorm] at h'
  have hs : (Finset.range p.natDegree).sup (fun i => ‖p.coeff i‖₊) ≤
      ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖₊ :=
    Finset.sup_le fun i hi =>
      Finset.single_le_sum (f := fun i => ‖p.coeff i‖₊) (fun _ _ => zero_le) hi
  have hc : (cauchyBound p : ℝ) ≤ 1 + ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖ := by
    rw [cauchyBound, hp.leadingCoeff, nnnorm_one, div_one, NNReal.coe_add, NNReal.coe_one, add_comm]
    have hs' : (((Finset.range p.natDegree).sup (fun i => ‖p.coeff i‖₊) : NNReal) : ℝ) ≤
        ((∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖₊ : NNReal) : ℝ) := NNReal.coe_le_coe.2 hs
    rw [NNReal.coe_sum] at hs'
    simp only [coe_nnnorm] at hs'
    linarith
  linarith

theorem exists_polynomial_bound_of_integral {R : Type} [CommRing R] [Algebra ℂ R] (x f : R) (q : ℂ[X][X]) (hq : q.Monic)
    (hf : ev x f q = 0) : ∃ C : ℝ, ∃ c : ℕ, ∀ P : R →ₐ[ℂ] ℂ, ‖P f‖ ≤ C * (1 + ‖P x‖) ^ c := by
  choose Cf hCf0 hCf using exists_norm_eval_le_mul_pow_natDegree
  refine ⟨1 + ∑ i ∈ Finset.range q.natDegree, Cf (q.coeff i),
    ∑ i ∈ Finset.range q.natDegree, (q.coeff i).natDegree, fun P => ?_⟩
  have t1 : 1 ≤ 1 + ‖P x‖ := by linarith [norm_nonneg (P x)]
  have hroot : (q.map (evalRingHom (P x))).eval (P f) = 0 := by
    have h1 : P (ev x f q) = 0 := by rw [hf, map_zero]
    have h2 : (P : R →+* ℂ) (q.eval₂ (aeval x : ℂ[X] →ₐ[ℂ] R).toRingHom f) =
        q.eval₂ ((P : R →+* ℂ).comp (aeval x : ℂ[X] →ₐ[ℂ] R).toRingHom) (P f) :=
      Polynomial.hom_eval₂ _ _ _ _
    have h3 : (P : R →+* ℂ).comp (aeval x : ℂ[X] →ₐ[ℂ] R).toRingHom = evalRingHom (P x) :=
      Polynomial.ringHom_ext (fun a => by simp) (by simp)
    rw [eval_map, ← h3, ← h2]
    exact h1
  have hb := norm_root_le_one_add_sum_norm_coeff _ (hq.map _) _ hroot
  rw [hq.natDegree_map] at hb
  simp only [coeff_map, coe_evalRingHom] at hb
  refine hb.trans ?_
  rw [add_mul, one_mul, Finset.sum_mul]
  refine add_le_add (one_le_pow₀ t1) (Finset.sum_le_sum fun i hi => ?_)
  refine (hCf _ _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ t1 ?_) (hCf0 _))
  exact Finset.single_le_sum (f := fun i => (q.coeff i).natDegree) (fun _ _ => Nat.zero_le _) hi

end AbsoluteGrothendieck.CurveFundamentalGroupGenerators.PolynomialGrowth
