import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.LinearAlgebra.DeterminantOrder
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.Minors.MinorIdentity

namespace AbsoluteGrothendieck.InnerNilpotentPart.AlternatingLinearAlgebra
open Matrix Module PowerSeries AbsoluteGrothendieck.SenOperatorDepthTwo.D
noncomputable section

theorem sortedMinor_laplace_expansion {S : Type} [CommRing S] {R m : ℕ} (B : Matrix (Fin R) (Fin R) S) (r : Fin R → S)
    (I J2 : Finset (Fin R)) (hI : I.card = m + 1) (hJ : J2.card = m) :
    ∑ j ∈ J2ᶜ, insertionSign J2 j * r j * sortedMinor (m + 1) B I (insert j J2) =
      ∑ i : Fin (m + 1), (-1) ^ (i : ℕ) * ((B *ᵥ r) (I.orderEmbOfFin hI i) *
        (B.submatrix (fun a => I.orderEmbOfFin hI (i.succAbove a)) (J2.orderEmbOfFin hJ)).det) := by
  set c := J2.orderEmbOfFin hJ with hc
  set rI := I.orderEmbOfFin hI with hrI
  let Dc : Fin R → S := fun j =>
    (Matrix.of fun a b : Fin (m + 1) => B (rI a) ((Fin.cons j (c : Fin m → Fin R) : Fin (m + 1) → Fin R) b)).det
  let X : Fin (m + 1) → S := fun i => (B.submatrix (fun a => rI (i.succAbove a)) c).det
  have step1 : ∀ j ∈ J2ᶜ,
      insertionSign J2 j * r j * sortedMinor (m + 1) B I (insert j J2) = r j * Dc j := by
    intro j hj
    rw [Finset.mem_compl] at hj
    rw [mul_comm (insertionSign J2 j) (r j), mul_assoc, sortedMinor_insert B I J2 hI hJ j hj]
  rw [Finset.sum_congr rfl step1]
  have step2 : ∑ j ∈ J2ᶜ, r j * Dc j = ∑ j, r j * Dc j := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have hj2 : j ∈ J2 := by simpa using hj
    obtain ⟨i, hi⟩ : ∃ i, c i = j := by
      have : j ∈ Set.range c := by rw [hc, Finset.range_orderEmbOfFin]; exact hj2
      exact this
    have h0 : Dc j = 0 := by
      apply Matrix.det_zero_of_column_eq (Fin.succ_ne_zero i).symm
      intro k
      simp [hi]
    rw [h0, mul_zero]
  rw [step2]
  have step3 : ∀ j, Dc j = ∑ i : Fin (m + 1), (-1) ^ (i : ℕ) * B (rI i) j * X i := by
    intro j
    simp only [Dc, X]
    rw [Matrix.det_succ_column_zero]
    rfl
  simp_rw [step3, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, X]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem sub_rank {K : Type} [Field K] {R m : ℕ} (M : Matrix (Fin R) (Fin R) (PowerSeries K))
    (a b : Fin m → Fin R) : (cf 0 (M.submatrix a b)).rank ≤ (cf 0 M).rank :=
  Matrix.rank_submatrix_le (cf 0 M) a b

theorem seriesMatrixMinors_holds₂ : MinimalOrMinorStatement := by
  intro K _ R g M hM
  have ha : ∀ (I J : Finset (Fin R)) (m : ℕ), m < 3 → coeff m (sortedMinor (g + 3) M I J) = 0 := by
    intro I J m hm
    unfold sortedMinor
    split_ifs with h
    · exact coeff_det_eq_zero_of_rank_le (M.submatrix _ _) g m ((sub_rank M _ _).trans hM) (by omega)
    · exact map_zero _
  refine ⟨ha, fun I J => ?_, fun r hr I J2 hI hJ => ?_⟩
  · unfold sortedMinor
    split_ifs with h
    · refine coeff_det_eq_of_coeff_zero_one_eq (M.submatrix _ _) _ g 3 ((sub_rank M _ _).trans hM) (by omega) (fun i j => ?_) fun i j => ?_
      · simp [lin, cf]
      · simp [lin, cf]
    · rfl
  · have h1 := congrArg (coeff 3) (sortedMinor_laplace_expansion (m := g + 2) M r I J2 hI hJ)
    rw [map_sum, map_sum] at h1
    have hs : ∀ (k : ℕ) (f : PowerSeries K), coeff 3 ((-1) ^ k * f) = (-1) ^ k * coeff 3 f := by
      intro k f
      rw [← coeff_C_mul]; simp
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (h1.trans (Finset.sum_eq_zero fun i _ => ?_))
    · unfold insertionSign
      rw [mul_assoc, mul_assoc, hs, coeff_mul]
      congr 1
      symm
      refine Finset.sum_eq_single (0, 3) (fun x hx hne => ?_) (by simp)
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rw [show g + 2 + 1 = g + 3 from rfl, ha I _ x.2 (by
        by_contra h
        exact hne (Prod.ext (by simp only; omega) (by simp only; omega))), mul_zero]
    · rw [hs, coeff_mul, Finset.sum_eq_zero, mul_zero]
      intro x hx
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      by_cases h : x.1 < 2
      · rw [hr _ _ h, zero_mul]
      · rw [coeff_det_eq_zero_of_rank_le _ g x.2 ((sub_rank M _ _).trans hM) (by omega), mul_zero]
end
end AbsoluteGrothendieck.InnerNilpotentPart.AlternatingLinearAlgebra
