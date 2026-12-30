import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.Minors.Statement

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.D

open Matrix Finset

noncomputable section

theorem sorted_insert {R m : ℕ} (J' : Finset (Fin R)) (j : Fin R)
    (hJ : J'.card = m) (hJ1 : (insert j J').card = m + 1) :
    ∃ p : Fin (m + 1), (p : ℕ) = (J'.filter (· < j)).card ∧
      ((insert j J').orderEmbOfFin hJ1 : Fin (m + 1) → Fin R) =
        Fin.insertNth p j (J'.orderEmbOfFin hJ) := by
  set s := (insert j J').orderEmbOfFin hJ1 with hsdef
  obtain ⟨p, hp⟩ : ∃ p, s p = j := by
    have : j ∈ Set.range s := by rw [hsdef, Finset.range_orderEmbOfFin]; simp
    exact this
  refine ⟨p, ?_, ?_⟩
  · have h1 : (J'.filter (· < j)) = ((insert j J').filter (· < j)) := by
      rw [Finset.filter_insert]; simp
    rw [h1, ← Finset.image_orderEmbOfFin_univ (insert j J') hJ1, Finset.filter_image,
      Finset.card_image_of_injective _ s.injective]
    have h2 : (Finset.univ.filter fun b => (s b) < j) = Finset.Iio p := by
      ext b; simp [← hp]
    rw [← hsdef, h2, Fin.card_Iio]
  · rw [Fin.eq_insertNth_iff]
    refine ⟨hp, ?_⟩
    have hu := Finset.orderEmbOfFin_unique hJ (f := fun x => s (p.succAbove x)) ?_ ?_
    · exact hu
    · intro x
      have hm := Finset.orderEmbOfFin_mem (insert j J') hJ1 (p.succAbove x)
      rcases Finset.mem_insert.1 hm with h | h
      · exact absurd (s.injective (h.trans hp.symm)) (Fin.succAbove_ne p x)
      · exact h
    · exact s.strictMono.comp (Fin.strictMono_succAbove p)

theorem sortedMinor_insert {S : Type*} [CommRing S] {R m : ℕ} (B : Matrix (Fin R) (Fin R) S)
    (I J' : Finset (Fin R)) (hI : I.card = m + 1) (hJ : J'.card = m) (j : Fin R) (hj : j ∉ J') :
    insertionSign J' j * sortedMinor (m + 1) B I (insert j J') =
      (Matrix.of fun a b : Fin (m + 1) =>
        B (I.orderEmbOfFin hI a) ((Fin.cons j (J'.orderEmbOfFin hJ : Fin m → Fin R) : Fin (m + 1) → Fin R) b)).det := by
  have hJ1 : (insert j J').card = m + 1 := by rw [Finset.card_insert_of_notMem hj, hJ]
  obtain ⟨p, hp, he⟩ := sorted_insert J' j hJ hJ1
  unfold sortedMinor insertionSign
  rw [dif_pos ⟨hI, hJ1⟩]
  have hM : (Matrix.of fun a b : Fin (m + 1) =>
        B (I.orderEmbOfFin hI a) ((insert j J').orderEmbOfFin hJ1 b)) =
      (Matrix.of fun a b : Fin (m + 1) =>
        B (I.orderEmbOfFin hI a) ((Fin.cons j (J'.orderEmbOfFin hJ : Fin m → Fin R) : Fin (m + 1) → Fin R) b)).submatrix id p.cycleRange := by
    ext a b
    simp only [Matrix.of_apply, Matrix.submatrix_apply, id]
    rw [he, ← Fin.cons_comp_cycleRange]
    rfl
  rw [hM, Matrix.det_permute', Fin.sign_cycleRange, ← hp]
  push_cast
  rw [← mul_assoc, ← mul_pow]
  simp

theorem minor_kernel_alternating_sum_eq_zero : minorKernelIdentity := by
  intro S _ R m B r hr I J' hI hJ
  set c := J'.orderEmbOfFin hJ with hc
  set rI := I.orderEmbOfFin hI with hrI
  let Dc : Fin R → S := fun j =>
    (Matrix.of fun a b : Fin (m + 1) => B (rI a) ((Fin.cons j (c : Fin m → Fin R) : Fin (m + 1) → Fin R) b)).det
  let X : Fin (m + 1) → S := fun i =>
    (Matrix.of fun a b : Fin m => B (rI (i.succAbove a)) (c b)).det
  have step1 : ∀ j ∈ J'ᶜ,
      insertionSign J' j * r j * sortedMinor (m + 1) B I (insert j J') = r j * Dc j := by
    intro j hj
    rw [Finset.mem_compl] at hj
    rw [mul_comm (insertionSign J' j) (r j), mul_assoc, sortedMinor_insert B I J' hI hJ j hj]
  rw [Finset.sum_congr rfl step1]
  have step2 : ∑ j ∈ J'ᶜ, r j * Dc j = ∑ j, r j * Dc j := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have hj' : j ∈ J' := by simpa using hj
    obtain ⟨i, hi⟩ : ∃ i, c i = j := by
      have : j ∈ Set.range c := by rw [hc, Finset.range_orderEmbOfFin]; exact hj'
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
  apply Finset.sum_eq_zero
  intro i _
  have hri : ∑ j, B (rI i) j * r j = 0 := by
    have := congrFun hr (rI i)
    simpa [Matrix.mulVec, dotProduct] using this
  have hre : ∀ j, r j * ((-1) ^ (i : ℕ) * B (rI i) j * X i) =
      ((-1) ^ (i : ℕ) * X i) * (B (rI i) j * r j) := fun j => by ring
  simp_rw [hre, ← Finset.mul_sum, hri, mul_zero]

theorem minor_eq_zero_of_ker_rank : minorsVanishOfKerRank := by
  intro K _ R g B0 hk I J
  unfold sortedMinor
  split_ifs with h
  · by_contra hne
    set A := (Matrix.of fun a b : Fin (g + 1) =>
      B0 (I.orderEmbOfFin h.1 a) (J.orderEmbOfFin h.2 b)) with hAdef
    have hA : A = B0.submatrix (I.orderEmbOfFin h.1) (J.orderEmbOfFin h.2) := rfl
    have hu : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).2 (isUnit_iff_ne_zero.2 hne)
    have hr : A.rank = g + 1 := by rw [Matrix.rank_of_isUnit A hu]; simp
    have hle : A.rank ≤ B0.rank := by rw [hA]; exact Matrix.rank_submatrix_le _ _ _
    have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' B0)
    have hrk : B0.rank = Module.finrank K (LinearMap.range (Matrix.toLin' B0)) := rfl
    simp only [Module.finrank_fin_fun] at hrn
    omega
  · rfl

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.D
