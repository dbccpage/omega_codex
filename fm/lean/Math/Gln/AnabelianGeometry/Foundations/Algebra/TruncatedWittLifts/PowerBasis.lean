import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace RedFiltC

open Polynomial

variable {S : Type} [CommRing S]

theorem deg_eq (F : S[X]) (d : ℕ) (h1 : F.coeff d = 1) (h0 : ∀ n, d < n → F.coeff n = 0)
    [Nontrivial S] : F.Monic ∧ F.natDegree = d := by
  have hnd : F.natDegree = d := by
    apply le_antisymm
    · exact natDegree_le_iff_coeff_eq_zero.mpr (fun n hn => h0 n hn)
    · exact le_natDegree_of_ne_zero (by rw [h1]; exact one_ne_zero)
  exact ⟨by rw [Monic, leadingCoeff, hnd, h1], hnd⟩

theorem mk_sum (F : S[X]) (d : ℕ) (c : ℕ → S) :
    AdjoinRoot.mk F (∑ l ∈ Finset.range d, C (c l) * X ^ l) =
      ∑ l ∈ Finset.range d, AdjoinRoot.of F (c l) * AdjoinRoot.root F ^ l := by
  rw [map_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]

theorem coeff_sum (c : ℕ → S) (d n : ℕ) :
    (∑ l ∈ Finset.range d, C (c l) * X ^ l).coeff n = if n < d then c n else 0 := by
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range]

theorem expand (F : S[X]) (d : ℕ) (h1 : F.coeff d = 1) (h0 : ∀ n, d < n → F.coeff n = 0)
    (a : AdjoinRoot F) :
    ∃ c : ℕ → S, a = ∑ l ∈ Finset.range d, AdjoinRoot.of F (c l) * AdjoinRoot.root F ^ l := by
  rcases subsingleton_or_nontrivial S with hS | hS
  · refine ⟨0, ?_⟩
    have : Subsingleton (AdjoinRoot F) := subsingleton_of_zero_eq_one (by
      rw [← map_zero (AdjoinRoot.of F), ← map_one (AdjoinRoot.of F), Subsingleton.elim (0 : S) 1])
    exact Subsingleton.elim _ _
  · obtain ⟨hm, hd⟩ := deg_eq F d h1 h0
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective a
    have hmk : AdjoinRoot.mk F g = AdjoinRoot.mk F (g %ₘ F) := by
      rw [AdjoinRoot.mk_eq_mk]
      have := modByMonic_add_div g F
      exact ⟨g /ₘ F, by linear_combination -this⟩
    refine ⟨fun l => (g %ₘ F).coeff l, ?_⟩
    have hdeg : (g %ₘ F).degree < d := by
      have := degree_modByMonic_lt g hm
      rwa [degree_eq_natDegree hm.ne_zero, hd] at this
    have hh : g %ₘ F = ∑ l ∈ Finset.range d, C ((g %ₘ F).coeff l) * X ^ l := by
      ext n
      rw [coeff_sum]
      split_ifs with hn
      · rfl
      · exact coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hdeg (by exact_mod_cast not_lt.mp hn))
    rw [hmk, ← mk_sum]
    exact congrArg _ hh

theorem unique (F : S[X]) (d : ℕ) (h1 : F.coeff d = 1) (h0 : ∀ n, d < n → F.coeff n = 0)
    (c : ℕ → S) (hc : ∑ l ∈ Finset.range d, AdjoinRoot.of F (c l) * AdjoinRoot.root F ^ l = 0) :
    ∀ l < d, c l = 0 := by
  intro l hl
  rcases subsingleton_or_nontrivial S with hS | hS
  · exact Subsingleton.elim _ _
  obtain ⟨hm, hd⟩ := deg_eq F d h1 h0
  have hmk : AdjoinRoot.mk F (∑ l ∈ Finset.range d, C (c l) * X ^ l) = 0 := by rw [mk_sum, hc]
  have hdeg : (∑ l ∈ Finset.range d, C (c l) * X ^ l).degree < F.degree := by
    rw [degree_eq_natDegree hm.ne_zero, hd, degree_lt_iff_coeff_zero]
    intro n hn
    rw [coeff_sum, if_neg (not_lt.mpr hn)]
  set g := ∑ l ∈ Finset.range d, C (c l) * X ^ l with hgdef
  obtain ⟨q, hq⟩ := AdjoinRoot.mk_eq_zero.mp hmk
  have hg0 : g = 0 := by
    by_contra hne
    have hq0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hne hq
    have h2 : (F * q).degree = q.degree + F.degree := by rw [mul_comm]; exact hm.degree_mul
    rw [← hq] at h2
    have h3 : F.degree ≤ g.degree := by
      rw [h2]; exact le_add_of_nonneg_left (zero_le_degree_iff.mpr hq0)
    exact absurd hdeg (not_lt.mpr h3)
  have := congrArg (fun p => p.coeff l) hg0
  simp only [hgdef, coeff_sum, if_pos hl, coeff_zero] at this
  exact this

end RedFiltC
end G
end PadicSections
