import Mathlib

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

variable {k κ : Type} [Field k] [Field κ] [Algebra k κ]

theorem valuation_algebraMap_eq_one_of_const_mem₂ (w : ValuationSubring κ) (hk : ∀ c : k, algebraMap k κ c ∈ w)
    (c : k) (hc : c ≠ 0) : w.valuation (algebraMap k κ c) = 1 := by
  have h1 : algebraMap k κ c ∈ w := hk c
  have h2 : (algebraMap k κ c)⁻¹ ∈ w := by rw [← map_inv₀]; exact hk _
  have hne : algebraMap k κ c ≠ 0 := by simpa using hc
  have a1 := (w.valuation_le_one_iff _).2 h1
  have a2 := (w.valuation_le_one_iff _).2 h2
  rw [map_inv₀] at a2
  have hv : w.valuation (algebraMap k κ c) ≠ 0 := by simpa using hne
  exact le_antisymm a1 (by
    by_contra hlt
    push Not at hlt
    have := one_lt_inv_iff₀.2 ⟨zero_lt_iff.2 hv, hlt⟩
    exact absurd a2 (not_le.2 this))

theorem valuation_aeval_eq_one_of_sub_const₂ [IsAlgClosed k] (w : ValuationSubring κ) (hk : ∀ c : k, algebraMap k κ c ∈ w)
    (a : κ) (ha : ∀ c : k, w.valuation (a - algebraMap k κ c) = 1) (P : Polynomial k) (hP : P ≠ 0) :
    w.valuation (Polynomial.aeval a P) = 1 := by
  have hs := (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := P))).symm
  rw [hs, map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map, map_mul,
    valuation_algebraMap_eq_one_of_const_mem₂ w hk _ (Polynomial.leadingCoeff_ne_zero.2 hP), one_mul, map_multiset_prod,
    Multiset.map_map]
  apply Multiset.prod_eq_one
  intro x hx
  obtain ⟨r, _, rfl⟩ := Multiset.mem_map.1 hx
  simp [ha r]

theorem aeval_mem_valuationSubring_of_coeff_mem₂ (w : ValuationSubring κ) {S : Subalgebra k κ} (hS : ∀ s : S, (s : κ) ∈ w)
    (t : κ) (ht : t ∈ w) (q : Polynomial S) : Polynomial.aeval t q ∈ w := by
  rw [Polynomial.aeval_eq_sum_range]
  refine w.toSubring.sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact w.mul_mem _ _ (hS _) (w.pow_mem ht _)

theorem exists_valuation_sub_const_lt_one_of_trdeg_one [IsAlgClosed k] (w : ValuationSubring κ) (hw : w ≠ ⊤)
    (hk : ∀ c : k, algebraMap k κ c ∈ w) (htr : Algebra.trdeg k κ = 1) (a : κ) (ha : a ∈ w) :
    ∃ c : k, w.valuation (a - algebraMap k κ c) < 1 := by
  by_contra hne
  push Not at hne
  have h1 : ∀ c : k, w.valuation (a - algebraMap k κ c) = 1 := fun c =>
    le_antisymm ((w.valuation_le_one_iff _).2 (w.sub_mem ha (hk c))) (hne c)
  have htra : Transcendental k a := by
    rintro ⟨P, hP, hPa⟩
    have := valuation_aeval_eq_one_of_sub_const₂ w hk a h1 P hP
    rw [hPa, map_zero] at this
    exact zero_ne_one this
  obtain ⟨z, hz⟩ : ∃ z : κ, z ∉ w := by
    by_contra h
    push Not at h
    exact hw (eq_top_iff.2 fun x _ => h x)
  have hz0 : z ≠ 0 := fun h => hz (h ▸ w.zero_mem)
  have htlt : w.valuation z⁻¹ < 1 := by
    have : 1 < w.valuation z := by
      by_contra h
      push Not at h
      exact hz ((w.valuation_le_one_iff _).1 h)
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ this
  have htw : z⁻¹ ∈ w := (w.valuation_le_one_iff _).1 htlt.le
  have hind : AlgebraicIndependent k (fun _ : Unit => a) :=
    (algebraicIndependent_unique_type_iff).2 htra
  have hb : IsTranscendenceBasis k (fun _ : Unit => a) :=
    hind.isTranscendenceBasis_of_trdeg_le_of_finite (by rw [htr]; simp)
  have halg := hb.isAlgebraic
  set S := Algebra.adjoin k (Set.range (fun _ : Unit => a)) with hSdef
  have hSr : ∀ s : S, ∃ P : Polynomial k, (s : κ) = Polynomial.aeval a P := by
    intro s
    have hrange : (Set.range fun _ : Unit => a) = {a} := Set.range_const
    have hs : (s : κ) ∈ Algebra.adjoin k {a} :=
      hrange ▸ (s.2 : (s : κ) ∈ Algebra.adjoin k (Set.range fun _ : Unit => a))
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hs
    obtain ⟨P, hP⟩ := hs
    exact ⟨P, hP.symm⟩
  have hS : ∀ s : S, (s : κ) ∈ w := by
    intro s
    obtain ⟨P, hP⟩ := hSr s
    rw [hP, Polynomial.aeval_eq_sum_range]
    refine w.toSubring.sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact w.mul_mem _ _ (hk _) (w.pow_mem ha _)
  have hSval : ∀ s : S, s ≠ 0 → w.valuation (s : κ) = 1 := by
    intro s hs
    obtain ⟨P, hP⟩ := hSr s
    have hP0 : P ≠ 0 := by
      rintro rfl
      apply hs
      ext
      simpa using hP
    rw [hP]
    exact valuation_aeval_eq_one_of_sub_const₂ w hk a h1 P hP0
  have hex : ∃ n : ℕ, ∃ p : Polynomial S, p ≠ 0 ∧ Polynomial.aeval z⁻¹ p = 0 ∧ p.natDegree = n := by
    obtain ⟨p, hp0, hpt⟩ := halg.isAlgebraic z⁻¹
    exact ⟨_, p, hp0, hpt, rfl⟩
  obtain ⟨p, hp0, hpt, hpn⟩ := Nat.find_spec hex
  have hc0 : p.coeff 0 ≠ 0 := by
    intro hc
    have hdec := Polynomial.X_mul_divX_add p
    rw [hc, map_zero, add_zero] at hdec
    have hq0 : p.divX ≠ 0 := by
      intro h
      rw [h, mul_zero] at hdec
      exact hp0 hdec.symm
    have hqt : Polynomial.aeval z⁻¹ p.divX = 0 := by
      rw [← hdec, map_mul, Polynomial.aeval_X] at hpt
      exact (mul_eq_zero.1 hpt).resolve_left (inv_ne_zero hz0)
    have hlt : p.divX.natDegree < Nat.find hex := by
      rw [← hpn, Polynomial.natDegree_divX_eq_natDegree_tsub_one]
      have : p.natDegree ≠ 0 := by
        intro h0
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero] at hp0
        exact hp0 rfl
      omega
    exact Nat.find_min hex hlt ⟨p.divX, hq0, hqt, rfl⟩
  have hdec := Polynomial.X_mul_divX_add p
  rw [← hdec, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at hpt
  have hq := aeval_mem_valuationSubring_of_coeff_mem₂ w hS z⁻¹ htw p.divX
  have heq : ((p.coeff 0 : S) : κ) = -(z⁻¹ * Polynomial.aeval z⁻¹ p.divX) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact hpt
  have hv1 := hSval _ hc0
  rw [heq, Valuation.map_neg, map_mul] at hv1
  have hq1 := (w.valuation_le_one_iff _).2 hq
  have : w.valuation z⁻¹ * w.valuation (Polynomial.aeval z⁻¹ p.divX) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right' hq1) htlt
  rw [hv1] at this
  exact lt_irrefl _ this

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
