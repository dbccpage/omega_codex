import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.FundamentalCone
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.RingTheory.DedekindDomain.Factorization
import Gln.ForMathlib.NumberTheory.HeckeCharacters.InfinityChar
import Gln.ForMathlib.NumberTheory.HeckeCharacters.TotallyPositive.Residues

open scoped NumberField nonZeroDivisors
open NumberField Filter

namespace Science.HeckeCharacters

variable {K : Type*} [Field K]

theorem IsTotallyPositive.of_mul_left {x y : K} (hxy : IsTotallyPositive (x * y))
    (hx : IsTotallyPositive x) : IsTotallyPositive y :=
  fun σ => (pos_iff_pos_of_mul_pos (by simpa using hxy σ)).1 (hx σ)

theorem IsTotallyPositive.trans {x y z : K} (hxy : IsTotallyPositive (x * y))
    (hyz : IsTotallyPositive (y * z)) : IsTotallyPositive (x * z) := fun σ => by
  have h1 := hxy σ
  have h2 := hyz σ
  simp only [map_mul] at *
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h1 with ⟨a, b⟩ | ⟨a, b⟩
  · exact mul_pos a ((pos_iff_pos_of_mul_pos h2).1 b)
  · exact mul_pos_of_neg_of_neg a ((neg_iff_neg_of_mul_pos h2).1 b)

variable [NumberField K]

theorem exists_mul_eq_span {q a : Ideal (𝓞 K)} (hq : q ≠ ⊥) (ha : a ≠ ⊥) :
    ∃ (c : Ideal (𝓞 K)) (α : 𝓞 K), α ≠ 0 ∧ IsCoprime c q ∧ IsTotallyPositive (α : K) ∧
      a * c = Ideal.span {α} := by
  have h2 : (Ideal.span {(2 : 𝓞 K)}) ≠ ⊥ := by simp
  obtain ⟨x, hx⟩ := IsDedekindDomain.exists_sup_span_eq (I := a * (q * Ideal.span {2})) (J := a)
    Ideal.mul_le_left (mul_ne_zero ha (mul_ne_zero hq h2))
  obtain ⟨c, hc⟩ : a ∣ Ideal.span {x} := Ideal.dvd_iff_le.2 (le_sup_right.trans hx.le)
  have hcq : q * Ideal.span {2} ⊔ c = ⊤ := by
    apply mul_left_cancel₀ ha
    rw [Ideal.mul_sup, ← hc, hx, Ideal.mul_top]
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [Set.singleton_zero, Ideal.span_zero, eq_comm, Ideal.mul_eq_bot] at hc
    rw [hc.resolve_left ha, sup_bot_eq] at hcq
    have : Ideal.span {(2 : 𝓞 K)} = ⊤ := top_le_iff.1 (hcq.ge.trans Ideal.mul_le_right)
    have h := congrArg Ideal.absNorm this
    rw [show (2 : 𝓞 K) = ((2 : ℕ) : 𝓞 K) by simp, Ideal.absNorm_span_natCast, Ideal.absNorm_top,
      RingOfIntegers.rank] at h
    exact (Nat.one_lt_pow Module.finrank_pos.ne' one_lt_two).ne' h
  obtain ⟨y, hy0, hy, hyx⟩ := exists_isTotallyPositive_mul hq 1 hx0
  refine ⟨Ideal.span {y} * c, y * x, mul_ne_zero hy0 hx0, IsCoprime.mul_left ?_ ?_,
    by simpa using hyx, by rw [mul_left_comm, ← hc, Ideal.span_singleton_mul_span_singleton]⟩
  · exact Ideal.isCoprime_iff_exists.2 ⟨y, Ideal.mem_span_singleton_self y, -(y - 1),
      q.neg_mem hy, by ring⟩
  · rw [Ideal.isCoprime_iff_sup_eq, ← top_le_iff, ← hcq, sup_comm]
    exact sup_le_sup_left Ideal.mul_le_left _

theorem exists_mul_eq_span_of_mul_eq_span {a b r d : Ideal (𝓞 K)} {α ρ γ : 𝓞 K} (hα : α ≠ 0)
    (hρ : ρ ≠ 0) (hγ : γ ≠ 0) (pγ : IsTotallyPositive (γ : K))
    (p : IsTotallyPositive ((α : K) * ρ)) (e : a * b = Ideal.span {α})
    (f : r * b = Ideal.span {ρ}) (g : r * d = Ideal.span {γ}) :
    ∃ δ : 𝓞 K, δ ≠ 0 ∧ δ * ρ = γ * α ∧ IsTotallyPositive (δ : K) ∧ a * d = Ideal.span {δ} := by
  have h3 : Ideal.span {γ * α} = Ideal.span {ρ} * (a * d) := by
    rw [← Ideal.span_singleton_mul_span_singleton, ← g, ← f, ← e]
    ring
  obtain ⟨δ, hδ⟩ := Ideal.mem_span_singleton'.1
    (Ideal.mul_le_left (h3.le (Ideal.mem_span_singleton_self _)))
  refine ⟨δ, ?_, hδ, IsTotallyPositive.of_mul_left (x := (ρ : K) * ρ) ?_
    (isTotallyPositive_mul_self (by simpa using hρ)), ?_⟩
  · rintro rfl
    exact mul_ne_zero hγ hα (by simpa using hδ.symm)
  · have := congrArg (fun x : 𝓞 K => (x : K)) hδ
    simp only [map_mul] at this
    convert pγ.mul p using 1
    simp only [RingOfIntegers.coe_eq_algebraMap]
    linear_combination (algebraMap (𝓞 K) K ρ) * this
  · apply mul_left_cancel₀ (a := Ideal.span {ρ}) (by simpa using hρ)
    rw [← h3, Ideal.span_singleton_mul_span_singleton, mul_comm ρ, hδ]

open mixedEmbedding in
variable (K) in
theorem exists_balanced : ∃ B : ℝ, ∀ x : 𝓞 K, x ≠ 0 → ∃ u : (𝓞 K)ˣ, ∀ w : InfinitePlace K,
    |Real.log (w ((u * x : 𝓞 K) : K)) -
      Real.log (Ideal.absNorm (Ideal.span {x})) / Module.finrank ℚ K| ≤ B := by
  classical
  obtain ⟨R, hR⟩ := (ZSpan.fundamentalDomain_isBounded
    ((Units.basisUnitLattice K).ofZLatticeBasis ℝ _)).exists_norm_le
  refine ⟨Fintype.card (InfinitePlace K) * |R|, fun x hx => ?_⟩
  have hN : mixedEmbedding.norm (mixedEmbedding K x) = Ideal.absNorm (Ideal.span {x}) := by
    rw [norm_eq_norm, Ideal.absNorm_span_singleton, Nat.cast_natAbs, ← Algebra.coe_norm_int]
    simp
  have hN0 : (Ideal.absNorm (Ideal.span {x}) : ℝ) ≠ 0 := by simpa using hx
  obtain ⟨u, hu⟩ := fundamentalCone.exists_unit_smul_mem (x := mixedEmbedding K x) (hN ▸ hN0)
  refine ⟨u, ?_⟩
  set d : InfinitePlace K → ℝ := fun w => w.mult * (Real.log (w ((u * x : 𝓞 K) : K)) -
      Real.log (Ideal.absNorm (Ideal.span {x})) / Module.finrank ℚ K) with hd
  have h1 (w : InfinitePlace K) (hw : w ≠ Units.dirichletUnitTheorem.w₀) : |d w| ≤ |R| := by
    have := (norm_le_pi_norm _ ⟨w, hw⟩).trans (hR _ hu.1)
    rw [logMap_apply, norm_unit_smul, hN, unitSMul_smul, ← map_mul, normAtPlace_apply] at this
    refine le_trans (le_of_eq ?_) (this.trans (le_abs_self R))
    simp [hd, div_eq_mul_inv]
  have hux : ((u * x : 𝓞 K) : K) ≠ 0 := by simpa using hx
  have h2 : ∑ w, d w = 0 := by
    have h3 := congrArg Real.log (InfinitePlace.prod_eq_abs_norm ((u * x : 𝓞 K) : K))
    rw [Real.log_prod fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.2 hux).ne', ← norm_eq_norm,
      RingOfIntegers.coe_eq_algebraMap, map_mul, map_mul, map_mul, norm_unit, one_mul,
      ← RingOfIntegers.coe_eq_algebraMap, hN] at h3
    simp only [Real.log_pow] at h3
    have h4 : (∑ w : InfinitePlace K, (w.mult : ℝ)) = Module.finrank ℚ K := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    have h5 : (Module.finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
    simp only [hd, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h4]
    rw [mul_div_cancel₀ _ h5, ← h3, sub_eq_zero]
    simp
  have h3 (w : InfinitePlace K) : |d w| ≤ Fintype.card (InfinitePlace K) * |R| := by
    by_cases hw : w = Units.dirichletUnitTheorem.w₀
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w), add_eq_zero_iff_eq_neg] at h2
      rw [h2, abs_neg]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ |R|
        fun v hv => h1 v (hw ▸ Finset.ne_of_mem_erase hv)).trans ?_)
      rw [nsmul_eq_mul]
      gcongr
      exact Finset.card_le_univ _
    · refine (h1 w hw).trans (le_mul_of_one_le_left (abs_nonneg _) ?_)
      exact_mod_cast Fintype.card_pos
  intro w
  refine le_trans ?_ (h3 w)
  rw [hd, abs_mul]
  refine le_mul_of_one_le_left (abs_nonneg _) ?_
  rw [Nat.abs_cast]
  exact_mod_cast InfinitePlace.mult_pos

variable (K) in
theorem exists_generators : ∃ (k : ℕ) (cls : Ideal (𝓞 K) → Fin k) (b : Fin k → Ideal (𝓞 K))
    (g : Ideal (𝓞 K) → 𝓞 K) (B : ℝ), (∀ i, b i ≠ ⊥) ∧ ∀ a, a ≠ ⊥ →
      a * b (cls a) = Ideal.span {g a} ∧
      (∀ w : InfinitePlace K, |Real.log (w (g a : K)) -
        Real.log (Ideal.absNorm a) / Module.finrank ℚ K| ≤ B) ∧
      ∀ a', a' ≠ ⊥ → cls a = cls a' → IsTotallyPositive ((g a : K) * g a') := by
  classical
  obtain ⟨B, hB⟩ := exists_balanced K
  choose b hb using fun C : ClassGroup (𝓞 K) => ClassGroup.mk0_surjective C⁻¹
  let C : Ideal (𝓞 K) → ClassGroup (𝓞 K) := fun a =>
    if h : a = ⊥ then 1 else ClassGroup.mk0 ⟨a, mem_nonZeroDivisors_of_ne_zero h⟩
  obtain ⟨B', hB'⟩ := (Set.finite_range fun C =>
    |Real.log (Ideal.absNorm (b C : Ideal (𝓞 K))) / Module.finrank ℚ K|).bddAbove
  have key (a : Ideal (𝓞 K)) : ∃ g : 𝓞 K, a ≠ ⊥ → g ≠ 0 ∧ a * b (C a) = Ideal.span {g} ∧
      ∀ w : InfinitePlace K, |Real.log (w (g : K)) -
        Real.log (Ideal.absNorm a) / Module.finrank ℚ K| ≤ B + B' := by
    by_cases ha : a = ⊥
    · exact ⟨0, fun h => absurd ha h⟩
    obtain ⟨x, hx0, hx⟩ := (ClassGroup.mk0_eq_mk0_inv_iff
      (I := ⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩) (J := b (C a))).1 (by simp [hb, C, ha])
    obtain ⟨u, hu⟩ := hB x hx0
    refine ⟨u * x, fun _ => ⟨by simpa using hx0, ?_, fun w => ?_⟩⟩
    · rw [Ideal.span_singleton_mul_left_unit u.isUnit]
      exact hx
    · have h1 := hu w
      have h2 := hB' ⟨C a, rfl⟩
      have h3 : Ideal.absNorm (b (C a) : Ideal (𝓞 K)) ≠ 0 :=
        mt Ideal.absNorm_eq_zero_iff.1 (nonZeroDivisors.ne_zero (b (C a)).2)
      rw [← hx, map_mul, Nat.cast_mul, Real.log_mul
        (by exact_mod_cast mt Ideal.absNorm_eq_zero_iff.1 ha) (by exact_mod_cast h3),
        add_div, ← sub_sub] at h1
      exact le_trans (by rw [← sub_le_iff_le_add]; exact abs_sub_abs_le_abs_sub _ _)
        (add_le_add h1 h2)
  choose g hg using key
  let e := Fintype.equivFin (ClassGroup (𝓞 K) × ((K →+* ℝ) → Prop))
  refine ⟨_, fun a => e (C a, fun σ => 0 < σ (g a)), fun i => b (e.symm i).1, g, B + B',
    fun i => nonZeroDivisors.ne_zero (b _).2, fun a ha => ⟨by simpa using (hg a ha).2.1,
    (hg a ha).2.2, fun a' ha' h σ => ?_⟩⟩
  have h1 : 0 < σ (g a) ↔ 0 < σ (g a') :=
    iff_of_eq (congrFun (Prod.ext_iff.1 (e.injective h)).2 σ)
  have h2 : σ (g a) ≠ 0 := by simpa using (hg a ha).1
  have h3 : σ (g a') ≠ 0 := by simpa using (hg a' ha').1
  rw [map_mul]
  rcases h2.lt_or_gt with h | h
  · exact mul_pos_of_neg_of_neg h (h3.lt_or_gt.resolve_right fun h' => h.not_gt (h1.2 h'))
  · exact mul_pos h (h1.1 h)

end Science.HeckeCharacters
