import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Differentials.UniformizerCriterion

namespace PadicSections
namespace V

open B Polynomial

section

variable {k F : Type} [Field k] [Field F] [Algebra k F] {V : HPlace k F}

theorem isVal_algebraMap₂ (c : k) : IsValueAtPlace V (algebraMap k F c) c := by
  unfold IsValueAtPlace; rw [sub_self, map_zero]; exact zero_lt_one

theorem valuation_le_one_of_isVal₂ {f : F} {c : k} (h : IsValueAtPlace V f c) : V.1.valuation f ≤ 1 := by
  have e : f = (f - algebraMap k F c) + algebraMap k F c := by ring
  rw [e]
  refine (Valuation.map_add _ _ _).trans (max_le h.le ?_)
  exact (V.1.valuation_le_one_iff _).2 (V.2.1 c)

theorem isVal_add {f g : F} {c d : k} (hf : IsValueAtPlace V f c) (hg : IsValueAtPlace V g d) :
    IsValueAtPlace V (f + g) (c + d) := by
  unfold IsValueAtPlace at *
  have e : f + g - algebraMap k F (c + d) = (f - algebraMap k F c) + (g - algebraMap k F d) := by
    rw [map_add]; ring
  rw [e]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hf hg)

theorem isVal_mul {f g : F} {c d : k} (hf : IsValueAtPlace V f c) (hg : IsValueAtPlace V g d) :
    IsValueAtPlace V (f * g) (c * d) := by
  have hgl := valuation_le_one_of_isVal₂ hg
  unfold IsValueAtPlace at *
  have e : f * g - algebraMap k F (c * d) =
      (f - algebraMap k F c) * g + algebraMap k F c * (g - algebraMap k F d) := by
    rw [map_mul]; ring
  rw [e]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hgl) hf
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2 (V.2.1 c))) hg

theorem isVal_pow {f : F} {c : k} (hf : IsValueAtPlace V f c) (n : ℕ) :
    IsValueAtPlace V (f ^ n) (c ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ← map_one (algebraMap k F)]; exact isVal_algebraMap₂ 1
  | succ n ih => rw [pow_succ, pow_succ]; exact isVal_mul ih hf

theorem isVal_sum {ι : Type} (s : Finset ι) (f : ι → F) (c : ι → k)
    (h : ∀ i ∈ s, IsValueAtPlace V (f i) (c i)) :
    IsValueAtPlace V (∑ i ∈ s, f i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, ← map_zero (algebraMap k F)]; exact isVal_algebraMap₂ 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact isVal_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem isVal_unique {f : F} {c d : k} (hc : IsValueAtPlace V f c) (hd : IsValueAtPlace V f d) :
    c = d := by
  by_contra hne
  have h1 := CPDeg1_vconst V (sub_ne_zero.2 hne)
  have e : algebraMap k F (c - d) = (f - algebraMap k F d) - (f - algebraMap k F c) := by
    rw [map_sub]; ring
  rw [e] at h1
  have := lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hd hc)
  rw [h1] at this
  exact lt_irrefl _ this

theorem valuation_eq_one_of_isVal_of_ne_zero {f : F} {c : k} (hf : IsValueAtPlace V f c) (hc : c ≠ 0) :
    V.1.valuation f = 1 := by
  have e : f = algebraMap k F c + (f - algebraMap k F c) := by ring
  have h1 := CPDeg1_vconst V hc
  rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [h1]; exact hf), h1]

theorem ne_zero_of_isVal_of_valuation_eq_one {f : F} {c : k} (hf : IsValueAtPlace V f c) (h1 : V.1.valuation f = 1) : c ≠ 0 := by
  rintro rfl
  unfold IsValueAtPlace at hf
  rw [map_zero, sub_zero, h1] at hf
  exact lt_irrefl _ hf

theorem isVal_aeval {x : F} {a : k} (hx : IsValueAtPlace V x a) (p : k[X]) :
    IsValueAtPlace V (aeval x p) (p.eval a) := by
  rw [aeval_eq_sum_range, eval_eq_sum_range]
  refine isVal_sum _ _ _ fun i _ => ?_
  rw [Algebra.smul_def]
  exact isVal_mul (isVal_algebraMap₂ _) (isVal_pow hx i)

end

end V
end PadicSections

namespace PadicSections
namespace V

open B Polynomial

section

variable {k F : Type} [Field k] [Field F] [Algebra k F] {V : HPlace k F}

theorem memLocalizedPrincipalIdeal_of_rational_function {A : Subalgebra k F} {x c : F} {a γ : k} (hxA : x ∈ A)
    (hx : IsValueAtPlace V x a) {p q : k[X]} (hcq : c * aeval x q = aeval x p)
    (hq : V.1.valuation (aeval x q) = 1) (hc : IsValueAtPlace V c γ) :
    MemLocalizedPrincipalIdeal V A (x - algebraMap k F a) (c - algebraMap k F γ) := by
  have hadj : Algebra.adjoin k {x} ≤ A := Algebra.adjoin_le (Set.singleton_subset_iff.2 hxA)
  have hmem : ∀ r : k[X], aeval x r ∈ A := fun r => hadj (aeval_mem_adjoin_singleton k x)
  set r : k[X] := p - C γ * q with hr
  have hrx : aeval x r = (c - algebraMap k F γ) * aeval x q := by
    rw [hr, map_sub, map_mul, aeval_C, ← hcq]; ring
  have hv0 : IsValueAtPlace V (aeval x r) 0 := by
    unfold IsValueAtPlace at hc ⊢
    rw [map_zero, sub_zero, hrx, map_mul, hq, mul_one]; exact hc
  have hroot : r.eval a = 0 := isVal_unique (isVal_aeval hx r) hv0
  have hfac := (mul_divByMonic_eq_iff_isRoot (p := r) (a := a)).2 hroot
  refine ⟨aeval x q, hmem q, hq, aeval x (r /ₘ (X - C a)), hmem _, ?_⟩
  rw [← hrx]
  conv_lhs => rw [← hfac]
  rw [map_mul, map_sub, aeval_X, aeval_C]

theorem pow_sub_pow_eq_mul_geom_sum (y b : F) (i : ℕ) :
    y ^ i - b ^ i = (y - b) * ∑ j ∈ Finset.range i, y ^ j * b ^ (i - 1 - j) := by
  rw [mul_comm, geom_sum₂_mul]

theorem sum_mul_geom_sum_diag_eq_sum_derivative (b : k) (γ : ℕ → k) (N : ℕ) :
    ∑ i ∈ Finset.range (N + 1), γ i * ∑ j ∈ Finset.range i, b ^ j * b ^ (i - 1 - j) =
      ∑ i ∈ Finset.range N, γ (i + 1) * ((i + 1 : ℕ) : k) * b ^ i := by
  rw [Finset.sum_range_succ']
  simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : ∀ j ∈ Finset.range (i + 1), b ^ j * b ^ (i + 1 - 1 - j) = b ^ i := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [← pow_add]; congr 1; omega
  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

end

end V
end PadicSections

namespace PadicSections
namespace V

open B Polynomial

section

variable {k F : Type} [Field k] [Field F] [Algebra k F] {V : HPlace k F}

theorem memLocalizedPrincipalIdeal_of_simple_root {A : Subalgebra k F} {u y : F} {b : k} (hyA : y ∈ A)
    (hy : IsValueAtPlace V y b) (N : ℕ) (c : ℕ → F) (γ : ℕ → k)
    (hcA : ∀ i ∈ Finset.range (N + 1), c i ∈ A)
    (hcv : ∀ i ∈ Finset.range (N + 1), IsValueAtPlace V (c i) (γ i))
    (hcI : ∀ i ∈ Finset.range (N + 1), MemLocalizedPrincipalIdeal V A u (c i - algebraMap k F (γ i)))
    (hm : ∑ i ∈ Finset.range (N + 1), c i * y ^ i = 0)
    (hg : V.1.valuation (∑ i ∈ Finset.range N, c (i + 1) * ((i + 1 : ℕ) : F) * y ^ i) = 1) :
    MemLocalizedPrincipalIdeal V A u (y - algebraMap k F b) := by
  set bF := algebraMap k F b with hbF
  set S := ∑ i ∈ Finset.range (N + 1), c i * ∑ j ∈ Finset.range i, y ^ j * bF ^ (i - 1 - j)
    with hS
  have hbA : bF ∈ A := Subalgebra.algebraMap_mem _ b
  have hSA : S ∈ A := Subalgebra.sum_mem _ fun i hi => Subalgebra.mul_mem _ (hcA i hi)
    (Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hyA _)
      (Subalgebra.pow_mem _ hbA _))
  have hsum : ∑ i ∈ Finset.range (N + 1), γ i * b ^ i = 0 := by
    have h1 : IsValueAtPlace V (∑ i ∈ Finset.range (N + 1), c i * y ^ i)
        (∑ i ∈ Finset.range (N + 1), γ i * b ^ i) :=
      isVal_sum _ _ _ fun i hi => isVal_mul (hcv i hi) (isVal_pow hy i)
    rw [hm] at h1
    have h0 : IsValueAtPlace V (0 : F) 0 := by rw [← map_zero (algebraMap k F)]; exact isVal_algebraMap₂ 0
    exact isVal_unique h1 h0
  have hid : (y - bF) * S + ∑ i ∈ Finset.range (N + 1), (c i - algebraMap k F (γ i)) * bF ^ i =
      ∑ i ∈ Finset.range (N + 1), c i * y ^ i -
        algebraMap k F (∑ i ∈ Finset.range (N + 1), γ i * b ^ i) := by
    rw [hS, Finset.mul_sum, ← Finset.sum_add_distrib, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := pow_sub_pow_eq_mul_geom_sum y bF i
    rw [map_mul, map_pow, ← hbF]
    linear_combination (-(c i)) * this
  rw [hm, hsum, map_zero, sub_zero] at hid
  have hyS : (y - bF) * S = -∑ i ∈ Finset.range (N + 1), (c i - algebraMap k F (γ i)) * bF ^ i := by
    linear_combination hid
  have hI1 : MemLocalizedPrincipalIdeal V A u ((y - bF) * S) := by
    rw [hyS]
    exact memLocalizedPrincipalIdeal_neg (memLocalizedPrincipalIdeal_sum _ _ fun i hi => memLocalizedPrincipalIdeal_mul (hcI i hi) (Subalgebra.pow_mem _ hbA _))
  have hvg : IsValueAtPlace V (∑ i ∈ Finset.range N, c (i + 1) * ((i + 1 : ℕ) : F) * y ^ i)
      (∑ i ∈ Finset.range N, γ (i + 1) * ((i + 1 : ℕ) : k) * b ^ i) := by
    refine isVal_sum _ _ _ fun i hi => isVal_mul (isVal_mul (hcv (i + 1) ?_) ?_) (isVal_pow hy i)
    · rw [Finset.mem_range] at hi ⊢; omega
    · rw [← map_natCast (algebraMap k F)]; exact isVal_algebraMap₂ _
  have hvS : IsValueAtPlace V S
      (∑ i ∈ Finset.range (N + 1), γ i * ∑ j ∈ Finset.range i, b ^ j * b ^ (i - 1 - j)) :=
    isVal_sum _ _ _ fun i hi => isVal_mul (hcv i hi)
      (isVal_sum _ _ _ fun j _ => isVal_mul (isVal_pow hy j) (isVal_pow (isVal_algebraMap₂ b) _))
  rw [sum_mul_geom_sum_diag_eq_sum_derivative] at hvS
  have hS1 : V.1.valuation S = 1 := valuation_eq_one_of_isVal_of_ne_zero hvS (ne_zero_of_isVal_of_valuation_eq_one hvg hg)
  exact memLocalizedPrincipalIdeal_cancel hI1 hSA hS1

end

end V
end PadicSections
