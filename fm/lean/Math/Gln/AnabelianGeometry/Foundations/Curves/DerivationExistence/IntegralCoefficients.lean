import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationExistence.UniformizerPowers

noncomputable section

open Classical

namespace PadicSections.G
namespace PBasisCoeffIntegral

open DerivationTermValuation

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {p : ℕ}

theorem exp_eq (hp : p.Prime) {i j : Fin p} {n m : ℤ}
    (h : (p : ℤ) * n + ((i : ℕ) : ℤ) = (p : ℤ) * m + ((j : ℕ) : ℤ)) : i = j := by
  have hi : ((i : ℕ) : ℤ) < p := by exact_mod_cast i.2
  have hj : ((j : ℕ) : ℤ) < p := by exact_mod_cast j.2
  have hi0 : (0 : ℤ) ≤ ((i : ℕ) : ℤ) := by positivity
  have hj0 : (0 : ℤ) ≤ ((j : ℕ) : ℤ) := by positivity
  have hp0 : (0 : ℤ) ≤ p := by positivity
  have hnm : n = m := by
    rcases lt_trichotomy n m with hlt | heq | hgt
    · exfalso
      have : n + 1 ≤ m := hlt
      nlinarith
    · exact heq
    · exfalso
      have : m + 1 ≤ n := hgt
      nlinarith
  subst hnm
  exact Fin.ext (by exact_mod_cast (add_left_cancel h))

theorem uniformizer_valuation_zpow_inj (V : B.HPlace Ω F) {τ : F} (hτ : B.IsUnif V τ) {m n : ℤ}
    (h : V.1.valuation τ ^ m = V.1.valuation τ ^ n) : m = n := by
  have h0 : 0 < V.1.valuation τ := zero_lt_iff.2 (B.Voc_unif_ne_zero V hτ)
  exact le_antisymm ((zpow_le_zpow_iff_right_of_lt_one₀ h0 hτ.1).1 h.ge)
    ((zpow_le_zpow_iff_right_of_lt_one₀ h0 hτ.1).1 h.le)

theorem coef_int (hp : p.Prime) (V : B.HPlace Ω F) {τ : F} (hτ : B.IsUnif V τ)
    (hD : ∀ f : F, f ≠ 0 → ∃ n : ℤ, V.1.valuation f = V.1.valuation τ ^ n) (b : Fin p → F)
    (hf : V.1.valuation (∑ i, b i ^ p * τ ^ (i : ℕ)) ≤ 1) (i : Fin p) :
    V.1.valuation (b i ^ p * τ ^ (i : ℕ)) ≤ 1 := by
  haveI : Nonempty (Fin p) := ⟨⟨0, hp.pos⟩⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ
    (fun i => V.1.valuation (b i ^ p * τ ^ (i : ℕ))) Finset.univ_nonempty
  by_contra hi
  push_neg at hi
  have hj1 : 1 < V.1.valuation (b j ^ p * τ ^ (j : ℕ)) := lt_of_lt_of_le hi (hj i (Finset.mem_univ _))
  have hbj : b j ≠ 0 := by
    intro h; rw [h, zero_pow hp.ne_zero, zero_mul, map_zero] at hj1; exact absurd hj1 (not_lt.2 zero_le')
  obtain ⟨nj, hnj⟩ := hD _ hbj
  have hlt : ∀ l ∈ Finset.univ.erase j,
      V.1.valuation (b l ^ p * τ ^ (l : ℕ)) < V.1.valuation (b j ^ p * τ ^ (j : ℕ)) := by
    intro l hl
    have hne : l ≠ j := Finset.ne_of_mem_erase hl
    refine lt_of_le_of_ne (hj l (Finset.mem_univ _)) ?_
    intro heq
    by_cases hbl : b l = 0
    · rw [hbl, zero_pow hp.ne_zero, zero_mul, map_zero] at heq
      rw [← heq] at hj1; exact absurd hj1 (not_lt.2 zero_le')
    · obtain ⟨nl, hnl⟩ := hD _ hbl
      rw [val_term (p := p) V hτ hnl, val_term (p := p) V hτ hnj] at heq
      exact hne (exp_eq hp (uniformizer_valuation_zpow_inj V hτ heq))
  have hsum := Finset.add_sum_erase Finset.univ (fun i => b i ^ p * τ ^ (i : ℕ)) (Finset.mem_univ j)
  have hrest : V.1.valuation (∑ l ∈ Finset.univ.erase j, b l ^ p * τ ^ (l : ℕ)) <
      V.1.valuation (b j ^ p * τ ^ (j : ℕ)) :=
    V.1.valuation.map_sum_lt (ne_of_gt (lt_trans zero_lt_one hj1)) hlt
  have h2 : V.1.valuation (∑ i, b i ^ p * τ ^ (i : ℕ)) = V.1.valuation (b j ^ p * τ ^ (j : ℕ)) := by
    rw [← hsum]; exact V.1.valuation.map_add_eq_of_lt_left hrest
  rw [h2] at hf
  exact absurd hf (not_le.2 hj1)

end PBasisCoeffIntegral
end PadicSections.G
