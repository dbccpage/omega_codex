import Gln.AnabelianGeometry.PadicSection.Covers.SmoothModels.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Covers.Model.Degree
open IsLocalRing Polynomial

variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra ℚ_[p] F] {v : ValuationSubring F}
  {t : v} (h : IsGauss p t.1 v)
include h

theorem charP_residueField : CharP (ResidueField v) p := by
  rw [CharP.charP_iff_prime_eq_zero hp.out, ← map_natCast (residue v), residue_eq_zero_iff,
    ← ValuationSubring.coe_mem_nonunits_iff, v.mem_nonunits_iff_or]
  refine .inr fun hm => hp.out.one_lt.not_ge ?_
  simpa using (h.padic (p : ℚ_[p])⁻¹).1 (by simpa using hm)

theorem not_isIntegral_residue : ¬ IsIntegral ℤ (residue v t) := by
  rintro ⟨P, hP, e⟩
  refine (residue_ne_zero_iff_isUnit (P.eval₂ (Int.castRingHom v) t)).2
    ((v.valuation_eq_one_iff _).2 (.trans ?_ (h.transcendental P hP))) (.trans ?_ e)
  · exact congrArg _ ((hom_eval₂ P _ v.subtype t).trans (by congr 1))
  · rw [hom_eval₂]
    congr 1

theorem residue_algebraMap (a : ℤ_[p]) :
    residue v ⟨algebraMap ℚ_[p] F a, (h.padic a).2 a.2⟩ = (a.zmodRepr : ℕ) := by
  have := charP_residueField h
  let ι : ℤ_[p] →+* v :=
    ((algebraMap ℚ_[p] F).comp PadicInt.Coe.ringHom).codRestrict v fun a => (h.padic a).2 a.2
  have ha := a.sub_zmodRepr_mem
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at ha
  have := map_dvd ((residue v).comp ι) ha
  rwa [map_sub, map_natCast, map_natCast, CharP.cast_eq_zero, zero_dvd_iff, sub_eq_zero] at this

theorem exists_aeval_eq_mul (q : ℚ_[p][X]) : ∃ (c : ℚ_[p]) (u : v),
    aeval t.1 q = algebraMap ℚ_[p] F c * u ∧ residue v u ≠ 0 ∧
      residue v u ∈ Subring.closure {residue v t} := by
  rcases eq_or_ne q 0 with rfl | hq
  · exact ⟨0, 1, by simp, by simp, by simp⟩
  have := charP_residueField h
  obtain ⟨j, hj, hmax⟩ := q.support.exists_max_image (‖q.coeff ·‖) (nonempty_support_iff.2 hq)
  have hj0 := mem_support_iff.1 hj
  let a (i : ℕ) : ℤ_[p] := ⟨q.coeff i / q.coeff j, by
    rcases eq_or_ne (q.coeff i) 0 with e | e
    · simp [e]
    · rw [norm_div]; exact div_le_one_of_le₀ (hmax i (mem_support_iff.2 e)) (norm_nonneg _)⟩
  let u : v := ∑ i ∈ q.support, ⟨algebraMap ℚ_[p] F (a i), (h.padic _).2 (a i).2⟩ * t ^ i
  have hu : residue v u = ∑ i ∈ q.support, ((a i).zmodRepr : ℕ) * residue v t ^ i := by
    simp only [u, map_sum, map_mul, map_pow, residue_algebraMap h]
  refine ⟨q.coeff j, u, ?_, fun e => not_isIntegral_residue h ?_, ?_⟩
  · rw [aeval_def, eval₂_eq_sum, sum_def, AddSubmonoidClass.coe_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MulMemClass.coe_mul, ← mul_assoc, ← map_mul]
    exact congrArg (algebraMap ℚ_[p] F · * _) (mul_div_cancel₀ _ hj0).symm
  · have key {R : Type} [Field R] [CharP R p] {x : R}
        (e : ∑ i ∈ q.support, ((a i).zmodRepr : ℕ) * x ^ i = 0) : IsIntegral ℤ x := by
      let := ZMod.algebra R p
      refine isIntegral_trans (A := ZMod p) x (IsAlgebraic.isIntegral
        ⟨∑ i ∈ q.support, monomial i ((a i).zmodRepr : ZMod p), fun h0 => ?_, by simpa using e⟩)
      have h1 : ((a j).zmodRepr : ZMod p) = 1 := by
        rw [show a j = 1 from Subtype.ext (div_self hj0)]
        exact map_one PadicInt.toZMod
      simpa [coeff_monomial, hj0, h1] using congrArg (coeff · j) h0
    exact key (hu ▸ e)
  · rw [hu]
    exact Subring.sum_mem _ fun i _ => Subring.mul_mem _ (natCast_mem _ _)
      (Subring.pow_mem _ (Subring.subset_closure (Set.mem_singleton _)) i)

end MainClauses.AnabelianReciprocity.PadicSection.Covers.Model.Degree
