import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.ProductFormula

namespace Grand.Limit

open NumberField IsDedekindDomain

variable {F X : Type*} [Field F] [NumberField F] [AddCommGroup X] [Module ℝ X]

open NumberField.Units dirichletUnitTheorem in
theorem eq_of_units {y : InfinitePlace F → X} (h : ∀ u : (𝓞 F)ˣ, ∑ w : InfinitePlace F, (w.mult * Real.log (w u)) • y w = 0) (v w) : y v = y w := by
  classical
  suffices ∀ v, y v = y w₀ by rw [this v, this w]
  intro v
  by_cases e : v = w₀
  · rw [e]
  have k : Fintype.linearCombination ℝ (fun w : {w : InfinitePlace F // w ≠ w₀} => y w - y w₀) = 0 := by
    refine LinearMap.ext_on (unitLattice_span_eq_top F) ?_
    rintro _ ⟨u, -, rfl⟩
    have : ∑ w : InfinitePlace F, (w.mult * Real.log (w u.toMul)) • (y w - y w₀) = 0 := by
      simp only [smul_sub, Finset.sum_sub_distrib, h, ← Finset.sum_smul, sum_mult_mul_log, zero_smul, sub_self]
    rwa [Fintype.sum_eq_add_sum_subtype_ne _ w₀, sub_self, smul_zero, zero_add] at this
  simpa [sub_eq_zero] using LinearMap.congr_fun k (Pi.single ⟨v, e⟩ 1)

theorem exists_mem_iff_eq (v : HeightOneSpectrum (𝓞 F)) : ∃ a : 𝓞 F, a ≠ 0 ∧ ∀ w : HeightOneSpectrum (𝓞 F), a ∈ w.asIdeal ↔ w = v := by
  let I : nonZeroDivisors (Ideal (𝓞 F)) := ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩
  obtain ⟨a, e⟩ := (ClassGroup.mk0_eq_one_iff (I ^ Fintype.card (ClassGroup (𝓞 F))).2).1 ((map_pow ClassGroup.mk0 I _).trans pow_card_eq_one)
  change v.asIdeal ^ _ = Ideal.span {a} at e
  refine ⟨a, fun z => pow_ne_zero _ v.ne_bot (e.trans (by simp [z])), fun w => ?_⟩
  rw [← Ideal.span_singleton_le_iff_mem, ← e, w.isPrime.pow_le_iff Fintype.card_ne_zero]
  exact ⟨fun h => HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top h).symm, fun h => h ▸ le_rfl⟩

theorem finitePlace_eq_one {v : HeightOneSpectrum (𝓞 F)} {a : 𝓞 F} : FinitePlace.mk v (a : F) = 1 ↔ a ∉ v.asIdeal := FinitePlace.norm_eq_one_iff_notMem ..

theorem eq_of_numbers (v : HeightOneSpectrum (𝓞 F)) {x : X} {y : InfinitePlace F → X} (h : ∀ a : F, a ≠ 0 → (∀ v' ≠ v, FinitePlace.mk v' a = 1) →
    Real.log (FinitePlace.mk v a) • x + ∑ w : InfinitePlace F, (w.mult * Real.log (w a)) • y w = 0) (w) : x = y w := by
  have one (u : (𝓞 F)ˣ) (v : HeightOneSpectrum (𝓞 F)) := finitePlace_eq_one.2 (v.asIdeal.notMem_of_isUnit u.isUnit)
  have same (w') : y w' = y w := eq_of_units (fun u => by
    simpa only [one, Real.log_one, zero_smul, zero_add] using h (u.1 : F) (by simp) fun _ _ => one ..) ..
  obtain ⟨a, z, m⟩ := exists_mem_iff_eq v
  replace z : (a : F) ≠ 0 := by simpa
  have o (v') (e : v' ≠ v) := finitePlace_eq_one.2 (mt (m v').1 e)
  have pos := (FinitePlace.pos_iff (w := .mk v)).2 z
  have ne (w : InfinitePlace F) (_ : w ∈ Finset.univ) := pow_ne_zero w.mult ((InfinitePlace.pos_iff (w := w)).2 z).ne'
  have product := congrArg Real.log (prod_abs_eq_one z)
  rw [finprod_eq_single _ (FinitePlace.mk v) fun w e => w.mk_maximalIdeal ▸ o _ fun k => e (k ▸ w.mk_maximalIdeal.symm),
    Real.log_mul (Finset.prod_ne_zero_iff.2 ne) pos.ne', Real.log_prod ne, Real.log_one] at product
  simp only [Real.log_pow] at product
  have := h _ z o
  simp only [same, ← Finset.sum_smul, eq_neg_of_add_eq_zero_left product, neg_smul, add_neg_eq_zero] at this
  exact smul_right_injective X (Real.log_ne_zero_of_pos_of_ne_one pos fun e => finitePlace_eq_one.1 e ((m v).2 rfl)) this

end Grand.Limit
