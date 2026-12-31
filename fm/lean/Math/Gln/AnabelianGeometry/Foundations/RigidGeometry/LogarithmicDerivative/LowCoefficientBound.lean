import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LogarithmicDerivative.Part11
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
section
variable {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] {D : PolarGapData r O}

theorem exists_inv_one_sub_mem_subring_series (C : PolarGapLaurentChart D S K) (T : Subring S) (hT : IsClosed (T : Set S)) (t : K) (ht : ‖t‖ < 1)
    (htT : t ∈ CoeffSubringSeries C T hT) : ∃ y ∈ CoeffSubringSeries C T hT, (1 - t) * y = 1 := by
  have : CompleteSpace K := C.um.2.1
  refine ⟨∑' i : ℕ, t ^ i, ?_, mul_neg_geom_series t ht⟩
  have hs := (summable_geometric_of_norm_lt_one ht).hasSum
  exact (isClosed_coeffSubringSeries C T hT).mem_of_tendsto hs
    (Eventually.of_forall fun s => Subring.sum_mem _ fun i _ => Subring.pow_mem _ htT i)
end
section
variable {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K]
def ScaledDiscMonomial (L : Lr r S K) (s : Fin (r + 1) → ℤ) (m : Fin (r + 1) → S) : K := L.of fun j n => if n = -s j then m j else 0

theorem coeff_scaledDiscMonomial (L : Lr r S K) (s : Fin (r + 1) → ℤ) (m : Fin (r + 1) → S) (hm : ∀ j, ‖m j‖ ≤ 1) :
    L.co (ScaledDiscMonomial L s m) = fun j n => if n = -s j then m j else 0 := by
  refine boundedLaurentRing_coeff_of L _ ⟨1, fun j i => ?_⟩ fun j => ?_
  · split_ifs
    · exact hm j
    · simp
  · refine tendsto_const_nhds.congr' (Filter.eventually_atBot.mpr ⟨-s j - 1, fun n hn => ?_⟩)
    show 0 = if n = -s j then m j else 0
    rw [if_neg (by omega)]

theorem coeff_scaledDiscMonomial_mul (L : Lr r S K) (s : Fin (r + 1) → ℤ) (m : Fin (r + 1) → S) (hm : ∀ j, ‖m j‖ ≤ 1) (y : K) (j : Fin (r + 1)) (n : ℤ) :
    L.co (ScaledDiscMonomial L s m * y) j n = m j * L.co y j (n + s j) := by
  have hs := L.mu (ScaledDiscMonomial L s m) y j n
  rw [coeff_scaledDiscMonomial L s m hm] at hs
  refine hs.unique ?_
  have := hasSum_single (f := fun i => (if i = -s j then m j else 0) * L.co y j (n - i)) (-s j) (fun i hi => by rw [if_neg hi, zero_mul])
  simp only at this
  rw [show n - -s j = n + s j by ring] at this
  exact this

theorem scaledDiscMonomial_mul_inv (L : Lr r S K) (s : Fin (r + 1) → ℤ) (m m' : Fin (r + 1) → S) (hm : ∀ j, ‖m j‖ ≤ 1) (hm' : ∀ j, ‖m' j‖ ≤ 1)
    (h : ∀ j, m j * m' j = 1) : ScaledDiscMonomial L s m * ScaledDiscMonomial L (fun j => -s j) m' = 1 := by
  apply boundedLaurentRing_ext L
  funext j n
  rw [coeff_scaledDiscMonomial_mul L s m hm, coeff_scaledDiscMonomial L _ m' hm', boundedLaurentRing_coeff_one]
  simp only [neg_neg]
  by_cases hn : n = 0
  · subst hn; simp [h j]
  · rw [if_neg (by omega), if_neg hn, mul_zero]
end

section
variable {l : ℕ} [Fact l.Prime] {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] {D : PolarGapData r O}
theorem exists_uniform_bound_low_coeff (a : LaurentCoefficientFamily r ℂ_[l]) (hat : ∀ j, Tendsto (a j) atBot (nhds 0)) (s : Fin (r + 1) → ℤ) (hs : ∀ j, 0 ≤ s j)
    (hlow : ∀ j n, n < -s j → ‖a j n‖ < 1) : ∃ θ < (1 : ℝ), 0 ≤ θ ∧ ∀ j n, n < -s j → ‖a j n‖ ≤ θ := by
  have hev : ∀ᶠ k in atBot, ∀ j, ‖a j k‖ ≤ 1 / 2 := by
    rw [Filter.eventually_all]
    intro j
    have := (hat j).norm
    rw [norm_zero] at this
    exact this.eventually (ge_mem_nhds (by norm_num))
  obtain ⟨M0, hM0⟩ := Filter.eventually_atBot.mp hev
  set M := min M0 0
  have hF : (Finset.univ ×ˢ Finset.Icc M 0 : Finset (Fin (r + 1) × ℤ)).Nonempty :=
    ⟨(0, 0), by simp [M]⟩
  set θ' := (Finset.univ ×ˢ Finset.Icc M 0).sup' hF (fun p => if p.2 < -s p.1 then ‖a p.1 p.2‖ else 0)
  have hθ' : θ' < 1 := by
    rw [Finset.sup'_lt_iff]
    intro p _
    split_ifs with h
    · exact hlow _ _ h
    · norm_num
  refine ⟨max (1 / 2) θ', max_lt (by norm_num) hθ', le_max_of_le_left (by norm_num), fun j n hn => ?_⟩
  by_cases hk : n ≤ M
  · exact le_max_of_le_left (hM0 n (hk.trans (min_le_left _ _)) j)
  · refine le_max_of_le_right ?_
    have hmem : (j, n) ∈ (Finset.univ ×ˢ Finset.Icc M 0 : Finset (Fin (r + 1) × ℤ)) := by
      simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and]
      constructor <;> [omega; linarith [hs j]]
    have := Finset.le_sup' (fun p : Fin (r + 1) × ℤ => if p.2 < -s p.1 then ‖a p.1 p.2‖ else 0) hmem
    simp only [if_pos hn] at this
    exact this
end
end PadicSections.G.LocalCurveModels
