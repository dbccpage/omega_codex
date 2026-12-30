import Gln.AnabelianGeometry.Foundations.Valuations.WildInertia.CommutatorLemmas
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.ProRPartOfInertia
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaConjugacy.DetectionStatements

namespace PadicSections
namespace G

variable {E A : Type} [Field E] [Field A] [Algebra E A]

theorem valuation_mul_sub_mul_lt_one₄ {W : ValuationSubring A} {x y x' y' : A} (hx : x ∈ W) (hy' : y' ∈ W)
    (h1 : W.valuation (x - x') < 1) (h2 : W.valuation (y - y') < 1) :
    W.valuation (x * y - x' * y') < 1 := by
  have e : x * y - x' * y' = x * (y - y') + (x - x') * y' := by ring
  rw [e]
  refine Valuation.map_add_lt _ ?_ ?_
  · rw [map_mul]
    calc _ ≤ 1 * W.valuation (y - y') := by
          gcongr; exact (ValuationSubring.valuation_le_one_iff _ _).mpr hx
      _ < 1 := by rw [one_mul]; exact h2
  · rw [map_mul]
    calc _ ≤ W.valuation (x - x') * 1 := by
          gcongr; exact (ValuationSubring.valuation_le_one_iff _ _).mpr hy'
      _ < 1 := by rw [mul_one]; exact h1

theorem proP_inertia_is_wild (p : ℕ) (ka : Type) [Field ka] [Algebra ka E] :
    ProPInertiaIsWild p ka E A := by
  intro hS W _ u hu hP
  have : Algebra.IsAlgebraic E A := hS.2.2.2.2.isAlgebraic
  have : Fact p.Prime := ⟨hS.1⟩
  have : CharP ka p := hS.2.2.1
  have : CharP A p := charP_of_injective_ringHom
    (f := (algebraMap E A).comp (algebraMap ka E))
    ((algebraMap E A).injective.comp (algebraMap ka E).injective) p
  refine ⟨hu, fun a ha => ?_⟩
  set c := u a * a⁻¹ with hcd
  have hc1 : W.valuation c = 1 := valuation_map_mul_inv_eq_one hu.1 ha
  have hcW : c ∈ W := (ValuationSubring.valuation_le_one_iff _ _).mp hc1.le
  have hua : u a = c * a := by rw [hcd]; field_simp
  have hgi : ∀ (i : ℕ) (x : A), u ((u ^ i) x) = (u ^ (i + 1)) x := fun i x => by
    rw [pow_succ', AlgEquiv.mul_apply]
  have hprod : ∀ k : ℕ, (u ^ k) a = (∏ i ∈ Finset.range k, (u ^ i) c) * a := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_prod, Finset.prod_range_succ']
      simp only [hgi, pow_zero, AlgEquiv.one_apply]
      rw [hua]; ring
  have hmemi : ∀ i : ℕ, (u ^ i) c ∈ W := fun i =>
    (fixesValuationSubring_iff.mp (fixesValuationSubring_pow hu.1 i) c).mpr hcW
  have hcong : ∀ k : ℕ, W.valuation ((∏ i ∈ Finset.range k, (u ^ i) c) - c ^ k) < 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, pow_succ]
      exact valuation_mul_sub_mul_lt_one₄ (W.prod_mem fun i _ => hmemi i) hcW ih
        ((isInertiaElement_pow hu k).2 c hcW)
  obtain ⟨n, hn⟩ := hP a
  have h1 : ∏ i ∈ Finset.range (p ^ n), (u ^ i) c = 1 := by
    have := hprod (p ^ n)
    rw [hn] at this
    exact (mul_eq_right₀ ha).mp this.symm
  have h2 : W.valuation ((c - 1) ^ (p ^ n)) < 1 := by
    rw [sub_pow_char_pow, one_pow]
    have := hcong (p ^ n)
    rw [h1] at this
    rwa [← Valuation.map_neg, neg_sub]
  show W.valuation (c - 1) < 1
  by_contra hge
  push Not at hge
  rw [map_pow] at h2
  exact absurd h2 (not_lt.mpr (one_le_pow₀ hge))

end G
end PadicSections
