import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.MagnusExpansion.Differences
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.MagnusExpansion.DenseSubmonoid
namespace AbsoluteGrothendieck.SenOperatorTraceBound.MagnusExpansion₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
noncomputable section

variable (p : ℕ) [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] {R : ℕ}
  {b : Fin R → (⊤ : Subgroup F)} {μ : F → List (Fin R) → ℤ_[p]}

theorem dif_bw_generator_mul {K : Type} [CommRing K] (f : F → K) (i : Fin R) (w : List (Fin R)) :
    dif (bw b w) (fun z => f ((b i : F) * z)) = dif (bw b (i :: w)) f + dif (bw b w) f := by
  rw [show bw b (i :: w) = (b i : F) :: bw b w from rfl, dif_cons]; abel

theorem sum_wordsLengthLe_magnus_generator_mul_sub (hμ : IsMagnusSeries₂ p b μ) {K : Type} [CommRing K] (ι : ℤ_[p] →+* K) (D : List (Fin R) → K)
    (i : Fin R) (y : F) (m : ℕ) :
    ∑ w ∈ wordsLengthLe R (m + 1), ι (μ ((b i : F) * y) w - μ y w) * D w =
      ∑ u ∈ wordsLengthLe R m, ι (μ y u) * D (i :: u) := by
  have hinj : Set.InjOn (List.cons i) (wordsLengthLe R m : Set (List (Fin R))) :=
    fun a _ c _ h => List.cons_injective h
  rw [← Finset.sum_subset (s₁ := (wordsLengthLe R m).image (List.cons i))]
  · rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [magnus_generator_mul_sub p hμ, if_pos rfl]
  · intro w hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hw
    rw [mem_wordsLengthLe] at hu ⊢; simp; omega
  · intro w _ hw
    cases w with
    | nil => simp [hμ.2.1]
    | cons j u =>
      rw [magnus_generator_mul_sub p hμ]
      by_cases hj : j = i
      · subst hj
        exfalso; apply hw
        refine Finset.mem_image.2 ⟨u, ?_, rfl⟩
        rename_i hw'
        rw [mem_wordsLengthLe] at hw' ⊢; simp at hw'; omega
      · simp [hj]

theorem eq_sum_wordsLengthLe_magnus_mul_dif (hμ : IsMagnusSeries₂ p b μ) {K : Type} [CommRing K] (ι : ℤ_[p] →+* K) (n : ℕ) (y : F)
    (hy : y ∈ Submonoid.closure (Set.range fun i => (b i : F))) :
    ∀ f : F → K, (∀ w : List (Fin R), n < w.length → dif (bw b w) f = 0) → ∀ m, n ≤ m →
      f y = ∑ w ∈ wordsLengthLe R m, ι (μ y w) * dif (bw b w) f := by
  induction hy using Submonoid.closure_induction_left with
  | one =>
    intro f _ m _
    rw [AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedDerivation.der_mu_one p hμ, Finset.sum_eq_single_of_mem []
      (by rw [mem_wordsLengthLe]; simp)]
    · simp [wordSeriesOne]; rfl
    · intro w _ hw; simp [wordSeriesOne, hw]
  | mul_left x hx y hy ih =>
    obtain ⟨i, rfl⟩ := hx
    intro f hf m hm
    have hf' : ∀ w : List (Fin R), n < w.length → dif (bw b w) (fun z => f ((b i : F) * z)) = 0 := by
      intro w hw
      rw [dif_bw_generator_mul, hf w hw, hf (i :: w) (by simp; omega), add_zero]
    have e1 := ih (fun z => f ((b i : F) * z)) hf' m hm
    simp only [dif_bw_generator_mul] at e1
    have key : ∀ w, ι (μ ((b i : F) * y) w) * dif (bw b w) f =
        ι (μ y w) * dif (bw b w) f + ι (μ ((b i : F) * y) w - μ y w) * dif (bw b w) f := by
      intro w; rw [map_sub]; ring
    have ext : ∑ w ∈ wordsLengthLe R m, ι (μ ((b i : F) * y) w - μ y w) * dif (bw b w) f =
        ∑ w ∈ wordsLengthLe R (m + 1), ι (μ ((b i : F) * y) w - μ y w) * dif (bw b w) f := by
      refine Finset.sum_subset (fun w hw => ?_) fun w hw hw' => ?_
      · rw [mem_wordsLengthLe] at hw ⊢; omega
      · rw [mem_wordsLengthLe] at hw hw'
        rw [hf w (by omega), mul_zero]
    show f ((b i : F) * y) = _
    rw [e1, Finset.sum_congr rfl fun w _ => key w, Finset.sum_add_distrib, ext,
      sum_wordsLengthLe_magnus_generator_mul_sub p hμ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    ring

end
end AbsoluteGrothendieck.SenOperatorTraceBound.MagnusExpansion₂
