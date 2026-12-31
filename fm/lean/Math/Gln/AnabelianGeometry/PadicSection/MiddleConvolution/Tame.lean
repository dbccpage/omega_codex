import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Convolution

open scoped Pointwise

variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] {w w' : ValuationSubring Ω} {σ : Ω ≃ₐ[F] Ω}

namespace Tame

theorem smul_eq_iff : σ • w = w' ↔ ∀ x, σ x ∈ w' ↔ x ∈ w := by
  rw [eq_comm, SetLike.ext_iff, σ.surjective.forall]
  exact forall_congr' fun x =>
    iff_congr .rfl (ValuationSubring.smul_mem_pointwise_smul_iff (g := σ) (x := x))

theorem valuation_eq_one {K : Type} [Field K] (i : K →+* Ω) (h : ∀ a, i a ∈ w) {a : K} (ha : a ≠ 0) :
    w.valuation (i a) = 1 :=
  (w.valuation_eq_one_iff _).1 (ha.isUnit.map (i.codRestrict w h))

variable [Algebra.IsAlgebraic F Ω]

theorem exists_period (σ : Ω ≃ₐ[F] Ω) (x : Ω) : ∃ n, 0 < n ∧ (σ ^ n) x = x := by
  obtain ⟨i, j, hij, h⟩ := ((minpoly F x).rootSet_finite Ω).exists_lt_map_eq_of_forall_mem
    (f := fun n : ℕ => (σ ^ n) x) fun n => Polynomial.mem_rootSet.2
      ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral x), minpoly.aeval_algHom F (σ ^ n).toAlgHom x⟩
  refine ⟨j - i, by omega, (σ ^ i).injective ?_⟩
  rw [← AlgEquiv.mul_apply, ← pow_add, Nat.add_sub_cancel' hij.le, h]

end Tame

variable [Algebra.IsAlgebraic F Ω]

theorem isClosed_decomposition (w : ValuationSubring Ω) :
    IsClosed (MulAction.stabilizer (Ω ≃ₐ[F] Ω) w : Set (Ω ≃ₐ[F] Ω)) := by
  have hc (x : Ω) : IsLocallyConstant fun σ : Ω ≃ₐ[F] Ω => σ x := by
    refine IsLocallyConstant.iff_isOpen_fiber_apply.2 fun τ => ?_
    convert (stabilizer_isOpen_of_isIntegral (K := F) x).preimage (continuous_const_mul τ⁻¹) using 1
    exact Set.ext fun σ => τ.symm_apply_eq.symm
  have : (MulAction.stabilizer (Ω ≃ₐ[F] Ω) w : Set (Ω ≃ₐ[F] Ω)) = ⋂ x, {σ | σ x ∈ w ↔ x ∈ w} := by
    ext σ
    simp [Tame.smul_eq_iff]
  exact this ▸ isClosed_iInter fun x => ⟨hc x {y | y ∈ w ↔ x ∈ w}ᶜ⟩

theorem valuation_apply (h : σ • w = w) (x : Ω) : w.valuation (σ x) = w.valuation x := by
  have he (n : ℕ) : w.valuation.IsEquiv (w.valuation.comap ((σ ^ n : Ω ≃ₐ[F] Ω) : Ω →+* Ω)) :=
    Valuation.isEquiv_iff_val_le_one.2 fun {y} => by
      simp only [Valuation.comap_apply, ValuationSubring.valuation_le_one_iff]
      exact (Tame.smul_eq_iff.1 ((MulAction.stabilizer _ w).pow_mem h n) y).symm
  obtain ⟨n, hn, e⟩ := Tame.exists_period σ x
  rcases le_total (w.valuation (σ x)) (w.valuation x) with hx | hx
  · have : Antitone fun n : ℕ => w.valuation ((σ ^ n) x) :=
      antitone_nat_of_succ_le fun n => (he n _ _).1 hx
    exact hx.antisymm (by simpa only [e, pow_one] using this (show 1 ≤ n from hn))
  · have : Monotone fun n : ℕ => w.valuation ((σ ^ n) x) :=
      monotone_nat_of_le_succ fun n => (he n _ _).1 hx
    exact hx.antisymm' (by simpa only [e, pow_one] using this (show 1 ≤ n from hn))

theorem eq_one_of_wild [CharZero Ω] (hw : ∀ q : ℚ, (q : Ω) ∈ w)
    (h : ∀ x ≠ 0, σ x / x - 1 ∈ w.nonunits) : σ = 1 := by
  have step {y : Ω} (hy : y ≠ 0) : w.valuation (σ y - y) < w.valuation y := by
    rw [← div_lt_one₀ (w.valuation.pos_iff.2 hy), ← map_div₀, sub_div, div_self hy]
    exact h y hy
  have near {y : Ω} (hy : y ≠ 0) (i : ℕ) : w.valuation ((σ ^ i) y - y) < w.valuation y := by
    induction i with
    | zero => simpa using w.valuation.pos_iff.2 hy
    | succ i ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ← sub_add_sub_cancel _ ((σ ^ i) y)]
      exact w.valuation.map_add_lt
        ((step ((map_ne_zero _).2 hy)).trans_eq (w.valuation.map_eq_of_sub_lt ih)) ih
  refine AlgEquiv.ext fun x => sub_eq_zero.1 (by_contra fun hx : σ x - x ≠ 0 => ?_)
  obtain ⟨n, hn, e⟩ := Tame.exists_period σ x
  have trace : ∑ i ∈ Finset.range n, (σ ^ i) (σ x - x) = 0 := by
    simp only [map_sub, ← AlgEquiv.mul_apply, ← pow_succ]
    rw [Finset.sum_range_sub fun i => (σ ^ i) x, e]
    exact sub_self x
  have unit : w.valuation (n : Ω) = 1 := by
    simpa using Tame.valuation_eq_one (Rat.castHom Ω) hw (a := n) (by positivity)
  have := w.valuation.map_sum_lt (s := .range n) ((map_ne_zero _).2 hx) fun i _ => near hx i
  rw [Finset.sum_sub_distrib, trace, zero_sub, Valuation.map_neg, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, map_mul, unit, one_mul] at this
  exact this.false

end MainClauses.AnabelianReciprocity.PadicSection.Convolution
