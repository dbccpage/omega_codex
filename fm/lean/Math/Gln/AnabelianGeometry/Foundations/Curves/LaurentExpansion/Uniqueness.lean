import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import Gln.AnabelianGeometry.Foundations.Curves.LaurentExpansion.Existence

namespace PadicSections.G.LaurentExpansionUniqueness

open PadicSections.G.UniformizerValuationBounds PadicSections.G.LaurentExpansionExistence

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (V : PadicSections.B.HPlace Ω F)

def IsLaurentExpansionWithBound (t f : F) (a : ℤ → Ω) (M : ℤ) : Prop :=
  (∀ i, M < i → a i = 0) ∧ ∀ N : ℕ,
    V.1.valuation (f - ∑ i ∈ Finset.Icc (-(N : ℤ)) M, algebraMap Ω F (a i) * t ^ (-i)) ≤
      V.1.valuation t ^ ((N : ℤ) + 1)

theorem sum_eq (t : F) {a : ℤ → Ω} {M M' : ℤ} (h : ∀ i, M < i → a i = 0) (hM : M ≤ M') (N : ℕ) :
    ∑ i ∈ Finset.Icc (-(N : ℤ)) M, algebraMap Ω F (a i) * t ^ (-i) =
      ∑ i ∈ Finset.Icc (-(N : ℤ)) M', algebraMap Ω F (a i) * t ^ (-i) := by
  refine Finset.sum_subset (Finset.Icc_subset_Icc le_rfl hM) fun i hi hni => ?_
  simp only [Finset.mem_Icc] at hi hni
  rw [h i (by omega), map_zero, zero_mul]

theorem at_any {t f : F} {a : ℤ → Ω} {M N : ℤ} (h : IsLaurentExpansionWithBound V t f a M) (hN : ∀ i, N < i → a i = 0) :
    IsLaurentExpansionWithBound V t f a N := by
  refine ⟨hN, fun K => ?_⟩
  have e : ∑ i ∈ Finset.Icc (-(K : ℤ)) N, algebraMap Ω F (a i) * t ^ (-i) =
      ∑ i ∈ Finset.Icc (-(K : ℤ)) M, algebraMap Ω F (a i) * t ^ (-i) := by
    rw [sum_eq t hN (le_max_right M N), sum_eq t h.1 (le_max_left M N)]
  rw [e]; exact h.2 K

theorem at_lin {t f f' : F} {a a' : ℤ → Ω} {M : ℤ} (b : Ω) (h : IsLaurentExpansionWithBound V t f a M) (h' : IsLaurentExpansionWithBound V t f' a' M) :
    IsLaurentExpansionWithBound V t (b • f + f') (fun i => b * a i + a' i) M := by
  refine ⟨fun i hi => by show b * a i + a' i = 0; rw [h.1 i hi, h'.1 i hi, mul_zero, add_zero], fun N => ?_⟩
  have e : b • f + f' - ∑ i ∈ Finset.Icc (-(N : ℤ)) M, algebraMap Ω F (b * a i + a' i) * t ^ (-i) =
      algebraMap Ω F b * (f - ∑ i ∈ Finset.Icc (-(N : ℤ)) M, algebraMap Ω F (a i) * t ^ (-i)) +
      (f' - ∑ i ∈ Finset.Icc (-(N : ℤ)) M, algebraMap Ω F (a' i) * t ^ (-i)) := by
    rw [Algebra.smul_def]
    simp only [map_add, map_mul, add_mul, Finset.sum_add_distrib, mul_sub, Finset.mul_sum, mul_assoc]
    ring
  rw [e]
  refine Valuation.map_add_le _ ?_ (h'.2 N)
  rw [map_mul]
  calc _ ≤ 1 * V.1.valuation t ^ ((N : ℤ) + 1) := mul_le_mul' (vc_le V b) (h.2 N)
    _ = _ := one_mul _

theorem at_zero {t : F} (ht : PadicSections.B.IsUnif V t) {b : ℤ → Ω} {M : ℤ} (h : IsLaurentExpansionWithBound V t 0 b M) :
    ∀ i, b i = 0 := by
  classical
  by_contra hne
  simp only [not_forall] at hne
  obtain ⟨i, hi⟩ := hne
  have hiM : i ≤ M := by
    by_contra hh; exact hi (h.1 i (not_le.1 hh))
  have hS : ((Finset.Icc i M).filter (fun j => b j ≠ 0)).Nonempty :=
    ⟨i, by simp [hiM, hi]⟩
  have hi0S := ((Finset.Icc i M).filter (fun j => b j ≠ 0)).max'_mem hS
  have habove : ∀ j, ((Finset.Icc i M).filter (fun j => b j ≠ 0)).max' hS < j → b j = 0 := by
    intro j hj
    by_contra hb
    by_cases hjM : j ≤ M
    · have hjS : j ∈ (Finset.Icc i M).filter (fun j => b j ≠ 0) := by
        simp only [Finset.mem_filter, Finset.mem_Icc] at hi0S ⊢
        exact ⟨⟨by omega, hjM⟩, hb⟩
      exact absurd (Finset.le_max' _ j hjS) (not_le.2 hj)
    · exact hb (h.1 j (not_le.1 hjM))
  set i0 := ((Finset.Icc i M).filter (fun j => b j ≠ 0)).max' hS
  simp only [Finset.mem_filter, Finset.mem_Icc] at hi0S
  have hvt0 : V.1.valuation t ≠ 0 := PadicSections.B.Voc_unif_ne_zero V ht
  have hA := (at_any V h habove).2 i0.natAbs
  rw [zero_sub, Valuation.map_neg] at hA
  have hmem : i0 ∈ Finset.Icc (-(i0.natAbs : ℤ)) i0 := by simp only [Finset.mem_Icc]; omega
  rw [← Finset.add_sum_erase _ _ hmem] at hA
  have hrest : V.1.valuation (∑ j ∈ (Finset.Icc (-(i0.natAbs : ℤ)) i0).erase i0,
      algebraMap Ω F (b j) * t ^ (-j)) ≤ V.1.valuation t ^ (-i0 + 1) := by
    refine Valuation.map_sum_le _ fun j hj => ?_
    have hj' : j < i0 := by
      simp only [Finset.mem_erase, Finset.mem_Icc] at hj; omega
    rw [map_mul, map_zpow₀]
    calc _ ≤ 1 * V.1.valuation t ^ (-i0 + 1) :=
          mul_le_mul' (vc_le V _) (zpow_le_zpow_of_le_one hvt0 ht.1.le (by omega))
      _ = _ := one_mul _
  have hlead : V.1.valuation (algebraMap Ω F (b i0) * t ^ (-i0)) = V.1.valuation t ^ (-i0) := by
    rw [map_mul, vc V hi0S.2, one_mul, map_zpow₀]
  have hlt : V.1.valuation t ^ (-i0 + 1) < V.1.valuation t ^ (-i0) := by
    rw [zpow_add_one₀ hvt0]
    exact mul_lt_of_lt_one_right (zero_lt_iff.2 (zpow_ne_zero _ hvt0)) ht.1
  have hv := (V.1.valuation).map_add_eq_of_lt_left (hlead ▸ lt_of_le_of_lt hrest hlt)
  have hA' : V.1.valuation t ^ (-i0) ≤ V.1.valuation t ^ ((i0.natAbs : ℤ) + 1) := by
    rw [← hlead, ← hv]; exact hA
  have h5 := zpow_le_zpow_of_le_one hvt0 ht.1.le (show -i0 + 1 ≤ (i0.natAbs : ℤ) + 1 by omega)
  exact absurd (hA'.trans h5) (not_le.2 hlt)

theorem at_uniq {t f : F} (ht : PadicSections.B.IsUnif V t) {a a' : ℤ → Ω} {M M' : ℤ} (h : IsLaurentExpansionWithBound V t f a M)
    (h' : IsLaurentExpansionWithBound V t f a' M') : a = a' := by
  have h1 := at_any V h (N := max M M') (fun i hi => h.1 i (by omega))
  have h2 := at_any V h' (N := max M M') (fun i hi => h'.1 i (by omega))
  have h3 := at_lin V (-1) h1 h2
  have e : (-1 : Ω) • f + f = 0 := by rw [neg_one_smul, neg_add_cancel]
  rw [e] at h3
  funext i
  have := at_zero V ht h3 i
  linear_combination -this

theorem at_ord {t f : F} (ht : PadicSections.B.IsUnif V t) {a : ℤ → Ω} {M : ℤ} (h : IsLaurentExpansionWithBound V t f a M) (N : ℤ)
    (hN : ∀ j, N < j → a j = 0) : V.1.valuation f ≤ V.1.valuation t ^ (-N) := by
  have hA := at_any V h hN
  have hvt0 : V.1.valuation t ≠ 0 := PadicSections.B.Voc_unif_ne_zero V ht
  calc V.1.valuation f = V.1.valuation
        ((f - ∑ i ∈ Finset.Icc (-(N.natAbs : ℤ)) N, algebraMap Ω F (a i) * t ^ (-i)) +
          ∑ i ∈ Finset.Icc (-(N.natAbs : ℤ)) N, algebraMap Ω F (a i) * t ^ (-i)) := by
        rw [sub_add_cancel]
    _ ≤ _ := by
      refine Valuation.map_add_le _ ((hA.2 N.natAbs).trans (zpow_le_zpow_of_le_one hvt0 ht.1.le (by omega)))
        (Valuation.map_sum_le _ fun i hi => ?_)
      simp only [Finset.mem_Icc] at hi
      rw [map_mul, map_zpow₀]
      calc _ ≤ 1 * V.1.valuation t ^ (-N) := mul_le_mul' (vc_le V _) (zpow_le_zpow_of_le_one hvt0 ht.1.le (by omega))
        _ = _ := one_mul _

theorem const_eq {c c' : Ω} (h : V.1.valuation (algebraMap Ω F c - algebraMap Ω F c') < 1) :
    c = c' := by
  by_contra hne
  rw [← map_sub, vc V (sub_ne_zero.2 hne)] at h
  exact lt_irrefl _ h

end PadicSections.G.LaurentExpansionUniqueness
