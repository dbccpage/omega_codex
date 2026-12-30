import Gln.AnabelianGeometry.Foundations.MagnusRankThree.AdaptedNormalWords.WeightVanishing

namespace PadicSections
namespace MagnusRankThree

open MagnusFiltration

section
variable {X : Type}

theorem filt_zero_element (L : ℕ) : WordCoefficientFiltration.Filt L (0 : FreeAlgebra ℤ X) := fun e _ =>
  WordCoefficientFiltration.wordCoeff_zero₄ e

theorem filt_neg {L : ℕ} {c : FreeAlgebra ℤ X} (h : WordCoefficientFiltration.Filt L c) : WordCoefficientFiltration.Filt L (-c) := by
  rw [neg_eq_zero_sub]; exact WordCoefficientFiltration.Filt_sub (filt_zero_element L) h

theorem filt_pow {x : FreeAlgebra ℤ X} (hx : WordCoefficientFiltration.Filt 1 x) :
    ∀ k : ℕ, WordCoefficientFiltration.Filt k (x ^ k)
  | 0 => WordCoefficientFiltration.Filt_zero_level _
  | k + 1 => by rw [pow_succ]; exact WordCoefficientFiltration.Filt_mul (filt_pow hx k) hx

theorem filt_one_truncatedInvOneAdd_sub_one (n : ℕ) {x : FreeAlgebra ℤ X} (hx : WordCoefficientFiltration.Filt 1 x) (hn : 1 ≤ n) :
    WordCoefficientFiltration.Filt 1 (truncatedInvOneAdd n x - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [truncatedInvOneAdd, Finset.sum_range_succ', pow_zero, add_sub_cancel_right]
  refine filt_finset_sum _ _ fun k _ => ?_
  exact WordCoefficientFiltration.Filt_mono (filt_pow (filt_neg hx) (k + 1)) (by omega)

theorem filt_three_relatorFactor_sub_commutator (n : ℕ) (hn : 3 ≤ n) {x y : FreeAlgebra ℤ X} (hx : WordCoefficientFiltration.Filt 1 x)
    (hy : WordCoefficientFiltration.Filt 1 y) :
    WordCoefficientFiltration.Filt 3 ((1 + x) * (1 + y) * truncatedInvOneAdd n x * truncatedInvOneAdd n y - 1 - (x * y - y * x)) := by
  have h1 : (1 + x) * truncatedInvOneAdd n x = 1 - (-x) ^ n := by
    have := mul_neg_geom_sum (-x) n
    rwa [sub_neg_eq_add] at this
  have h2 : (1 + y) * truncatedInvOneAdd n y = 1 - (-y) ^ n := by
    have := mul_neg_geom_sum (-y) n
    rwa [sub_neg_eq_add] at this
  have e1 : (1 + x) * (1 + y) * truncatedInvOneAdd n x * truncatedInvOneAdd n y =
      (1 + y) * ((1 + x) * truncatedInvOneAdd n x) * truncatedInvOneAdd n y + (x * y - y * x) * (truncatedInvOneAdd n x * truncatedInvOneAdd n y) := by
    noncomm_ring
  have e2 : (1 + x) * (1 + y) * truncatedInvOneAdd n x * truncatedInvOneAdd n y - 1 - (x * y - y * x) =
      -(-y) ^ n - (1 + y) * (-x) ^ n * truncatedInvOneAdd n y +
        (x * y - y * x) * ((truncatedInvOneAdd n x - 1) + (truncatedInvOneAdd n y - 1) + (truncatedInvOneAdd n x - 1) * (truncatedInvOneAdd n y - 1)) := by
    rw [e1, h1]
    calc _ = ((1 + y) * truncatedInvOneAdd n y - 1) - (1 + y) * (-x) ^ n * truncatedInvOneAdd n y +
        (x * y - y * x) * ((truncatedInvOneAdd n x - 1) + (truncatedInvOneAdd n y - 1) + (truncatedInvOneAdd n x - 1) * (truncatedInvOneAdd n y - 1)) := by
          noncomm_ring
      _ = _ := by rw [h2]; noncomm_ring
  rw [e2]
  have hsx := filt_one_truncatedInvOneAdd_sub_one n hx (by omega)
  have hsy := filt_one_truncatedInvOneAdd_sub_one n hy (by omega)
  have hc : WordCoefficientFiltration.Filt 2 (x * y - y * x) :=
    WordCoefficientFiltration.Filt_sub (WordCoefficientFiltration.Filt_mul hx hy) (WordCoefficientFiltration.Filt_mul hy hx)
  refine WordCoefficientFiltration.Filt_add (WordCoefficientFiltration.Filt_sub ?_ ?_) ?_
  · exact filt_neg (WordCoefficientFiltration.Filt_mono (filt_pow (filt_neg hy) n) hn)
  · have := WordCoefficientFiltration.Filt_mul (WordCoefficientFiltration.Filt_mul (WordCoefficientFiltration.Filt_zero_level (1 + y))
      (WordCoefficientFiltration.Filt_mono (filt_pow (filt_neg hx) n) hn)) (WordCoefficientFiltration.Filt_zero_level (truncatedInvOneAdd n y))
    simpa using this
  · have := WordCoefficientFiltration.Filt_mul hc (WordCoefficientFiltration.Filt_add (WordCoefficientFiltration.Filt_add hsx hsy)
      (WordCoefficientFiltration.Filt_mono (WordCoefficientFiltration.Filt_mul hsx hsy) (by omega)))
    exact WordCoefficientFiltration.Filt_mono this (by omega)

theorem filt_list_sum {L : ℕ} : ∀ l : List (FreeAlgebra ℤ X), (∀ z ∈ l, WordCoefficientFiltration.Filt L z) →
    WordCoefficientFiltration.Filt L l.sum
  | [], _ => by simpa using filt_zero_element L
  | z :: l, h => by
    rw [List.sum_cons]
    exact WordCoefficientFiltration.Filt_add (h z (List.mem_cons_self ..)) (filt_list_sum l fun y hy =>
      h y (List.mem_cons_of_mem _ hy))

theorem filt_three_prod_sub_one_sub_sum {ι : Type} (F a : ι → FreeAlgebra ℤ X) (ha : ∀ i, WordCoefficientFiltration.Filt 2 (a i))
    (hF : ∀ i, WordCoefficientFiltration.Filt 3 (F i - 1 - a i)) :
    ∀ l : List ι, WordCoefficientFiltration.Filt 3 ((l.map F).prod - 1 - (l.map a).sum)
  | [] => by simpa using filt_zero_element 3
  | i :: l => by
    have ih := filt_three_prod_sub_one_sub_sum F a ha hF l
    have hS : WordCoefficientFiltration.Filt 2 ((l.map a).sum) := filt_list_sum _ (by
      intro z hz; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hz; exact ha j)
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    have e : F i * (l.map F).prod - 1 - (a i + (l.map a).sum) =
        ((l.map F).prod - 1 - (l.map a).sum) + a i * ((l.map F).prod - 1) +
          (F i - 1 - a i) * (l.map F).prod := by noncomm_ring
    rw [e]
    have hP : WordCoefficientFiltration.Filt 2 ((l.map F).prod - 1) := by
      have := WordCoefficientFiltration.Filt_add (WordCoefficientFiltration.Filt_mono ih (by omega)) hS
      rwa [sub_add_cancel] at this
    refine WordCoefficientFiltration.Filt_add (WordCoefficientFiltration.Filt_add ih ?_) ?_
    · exact WordCoefficientFiltration.Filt_mono (WordCoefficientFiltration.Filt_mul (ha i) hP) (by omega)
    · simpa using WordCoefficientFiltration.Filt_mul (hF i) (WordCoefficientFiltration.Filt_zero_level ((l.map F).prod))

theorem filt_three_relator_sub_symplecticElement (g n : ℕ) (hn : 3 ≤ n) :
    WordCoefficientFiltration.Filt 3 (truncatedSurfaceRelator g n - 1 - standardSymplecticElement ℤ g) := by
  have := filt_three_prod_sub_one_sub_sum (X := SL g)
    (fun i : Fin g => (1 + FreeAlgebra.ι ℤ (i, true)) * (1 + FreeAlgebra.ι ℤ (i, false)) *
      truncatedInvOneAdd n (FreeAlgebra.ι ℤ (i, true)) * truncatedInvOneAdd n (FreeAlgebra.ι ℤ (i, false)))
    (fun i => FreeAlgebra.ι ℤ (i, true) * FreeAlgebra.ι ℤ (i, false) -
      FreeAlgebra.ι ℤ (i, false) * FreeAlgebra.ι ℤ (i, true))
    (fun i => WordCoefficientFiltration.Filt_sub (WordCoefficientFiltration.Filt_mul (WordCoefficientFiltration.Filt_iota _) (WordCoefficientFiltration.Filt_iota _))
      (WordCoefficientFiltration.Filt_mul (WordCoefficientFiltration.Filt_iota _) (WordCoefficientFiltration.Filt_iota _)))
    (fun i => filt_three_relatorFactor_sub_commutator n hn (WordCoefficientFiltration.Filt_iota _) (WordCoefficientFiltration.Filt_iota _)) (List.finRange g)
  rw [truncatedSurfaceRelator, standardSymplecticElement, List.ofFn_eq_map, ← List.sum_ofFn, List.ofFn_eq_map]
  exact this

end

end MagnusRankThree
end PadicSections
