import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.ResidueSurjective

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

variable {k κ : Type} [Field k] [Field κ] [Algebra k κ]

theorem poly_ge [IsAlgClosed k] (w : ValuationSubring κ) (hk : ∀ c : k, algebraMap k κ c ∈ w)
    (y : κ) (hy : w.valuation y < 1) (P : Polynomial k) (hP : P ≠ 0) :
    w.valuation y ^ P.natDegree ≤ w.valuation (Polynomial.aeval y P) := by
  have hs := (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := P))).symm
  rw [← IsAlgClosed.card_roots_eq_natDegree (p := P)]
  conv_rhs => rw [hs]
  rw [map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map, map_mul,
    valuation_algebraMap_eq_one_of_const_mem₂ w hk _ (Polynomial.leadingCoeff_ne_zero.2 hP), one_mul, map_multiset_prod,
    Multiset.map_map]
  have hb : ∀ z ∈ Multiset.map (⇑w.valuation ∘ ⇑(Polynomial.aeval y) ∘
      fun a => Polynomial.X - Polynomial.C a) P.roots, w.valuation y ≤ z := by
    intro z hz
    obtain ⟨r, _, rfl⟩ := Multiset.mem_map.1 hz
    simp only [Function.comp_apply, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    by_cases hr : r = 0
    · rw [hr, map_zero, sub_zero]
    · have h1 := valuation_algebraMap_eq_one_of_const_mem₂ w hk r hr
      rw [Valuation.map_sub_eq_of_lt_right _ (by rw [h1]; exact hy), h1]
      exact hy.le
  have := Multiset.pow_card_le_prod hb
  rwa [Multiset.card_map] at this

theorem exists_valuation_pow_le_of_trdeg_one [IsAlgClosed k] (w : ValuationSubring κ) (hk : ∀ c : k, algebraMap k κ c ∈ w)
    (htr : Algebra.trdeg k κ = 1) (x y : κ) (hx0 : x ≠ 0) (hx : x ∈ w) (hy : w.valuation y < 1) :
    ∃ n : ℕ, w.valuation y ^ n ≤ w.valuation x := by
  by_contra h
  push Not at h
  have hγ : w.valuation y ≠ 0 := by
    intro h0
    have := h 1
    rw [pow_one, h0] at this
    exact not_lt_zero this
  have hδ0 : w.valuation x ≠ 0 := by simpa using hx0
  have hδ1 : w.valuation x ≤ 1 := (w.valuation_le_one_iff _).2 hx
  have htra : Transcendental k y := by
    rintro ⟨P, hP, hPy⟩
    have := poly_ge w hk y hy P hP
    rw [hPy, map_zero] at this
    exact pow_ne_zero _ hγ (le_antisymm this zero_le)
  have hind : AlgebraicIndependent k (fun _ : Unit => y) :=
    (algebraicIndependent_unique_type_iff).2 htra
  have hb : IsTranscendenceBasis k (fun _ : Unit => y) :=
    hind.isTranscendenceBasis_of_trdeg_le_of_finite (by rw [htr]; simp)
  have halg := hb.isAlgebraic
  set S := Algebra.adjoin k (Set.range (fun _ : Unit => y)) with hSdef
  have hSr : ∀ s : S, ∃ P : Polynomial k, (s : κ) = Polynomial.aeval y P := by
    intro s
    have hrange : (Set.range fun _ : Unit => y) = {y} := Set.range_const
    have hs : (s : κ) ∈ Algebra.adjoin k {y} :=
      hrange ▸ (s.2 : (s : κ) ∈ Algebra.adjoin k (Set.range fun _ : Unit => y))
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hs
    obtain ⟨P, hP⟩ := hs
    exact ⟨P, hP.symm⟩
  have hyw : y ∈ w := (w.valuation_le_one_iff _).1 hy.le
  have hS : ∀ s : S, (s : κ) ∈ w := by
    intro s
    obtain ⟨P, hP⟩ := hSr s
    rw [hP, Polynomial.aeval_eq_sum_range]
    refine w.toSubring.sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact w.mul_mem _ _ (hk _) (w.pow_mem hyw _)
  obtain ⟨p, hp0, hpx⟩ := halg.isAlgebraic x
  set j0 := p.natTrailingDegree with hj0
  have hc0 : p.coeff j0 ≠ 0 := Polynomial.trailingCoeff_nonzero_iff_nonzero.2 hp0
  obtain ⟨P0, hP0⟩ := hSr (p.coeff j0)
  have hP00 : P0 ≠ 0 := by
    rintro rfl
    apply hc0
    ext
    simpa using hP0
  have hlow : w.valuation y ^ P0.natDegree ≤ w.valuation ((p.coeff j0 : S) : κ) := by
    rw [hP0]; exact poly_ge w hk y hy P0 hP00
  set T : ℕ → κ := fun i => ((p.coeff i : S) : κ) * x ^ i with hT
  have hsum : Polynomial.aeval x p = ∑ i ∈ Finset.range (p.natDegree + 1), T i := by
    rw [Polynomial.aeval_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def]
    rfl
  set g := w.valuation y ^ P0.natDegree * w.valuation x ^ j0 with hg
  have hg0 : g ≠ 0 := mul_ne_zero (pow_ne_zero _ hγ) (pow_ne_zero _ hδ0)
  have hTj0 : g ≤ w.valuation (T j0) := by
    rw [hT]
    simp only [map_mul, map_pow]
    rw [hg]
    gcongr
  have hmem : j0 ∈ Finset.range (p.natDegree + 1) :=
    Finset.mem_range.2 (Nat.lt_succ_of_le (Polynomial.natTrailingDegree_le_natDegree p))
  have hrest : ∀ i ∈ (Finset.range (p.natDegree + 1)).erase j0, w.valuation (T i) < g := by
    intro i hi
    have hij := Finset.ne_of_mem_erase hi
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : p.coeff i = 0 := Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hlt
      rw [hT]
      simp only [this, ZeroMemClass.coe_zero, zero_mul, map_zero]
      exact zero_lt_iff.2 hg0
    · have hci : w.valuation ((p.coeff i : S) : κ) ≤ 1 := (w.valuation_le_one_iff _).2 (hS _)
      calc w.valuation (T i) = w.valuation ((p.coeff i : S) : κ) * w.valuation x ^ i := by
              rw [hT]; simp only [map_mul, map_pow]
        _ ≤ w.valuation x ^ i := mul_le_of_le_one_left' hci
        _ ≤ w.valuation x ^ (j0 + 1) := pow_le_pow_right_of_le_one' hδ1 hgt
        _ = w.valuation x * w.valuation x ^ j0 := by rw [pow_succ, mul_comm]
        _ < w.valuation y ^ P0.natDegree * w.valuation x ^ j0 :=
              mul_lt_mul_of_pos_right (h _) (zero_lt_iff.2 (pow_ne_zero _ hδ0))
  have hlt := Valuation.map_sum_lt w.valuation hg0 hrest
  rw [hsum, ← Finset.add_sum_erase _ _ hmem] at hpx
  have hv := congrArg w.valuation hpx
  rw [Valuation.map_add_eq_of_lt_left _ (lt_of_lt_of_le hlt hTj0), map_zero] at hv
  exact hg0 (le_antisymm (hv ▸ hTj0) zero_le)

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
