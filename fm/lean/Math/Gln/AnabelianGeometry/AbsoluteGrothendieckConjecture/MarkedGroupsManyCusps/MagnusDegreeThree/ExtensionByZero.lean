import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.MagnusDegreeThree.Defs

namespace AbsoluteGrothendieck.MagnusFoxCusps.ReducedMagnusExpansion

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.SenOperatorDepthTwo
  AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem handle_word_wordOfLetter {g : ℕ} (m : ℕ) (i : Fin (g * 2)) : includeGenusWord m (wordOfLetter i) = wordOfLetter (ab m i) := rfl

theorem handle_word_wordOfPair {g : ℕ} (m : ℕ) (i l : Fin (g * 2)) :
    includeGenusWord m (wordOfPair i l) = wordOfPair (ab m i) (ab m l) := rfl

theorem tr_ne {g m : ℕ} (c : Fin m) (j' : nonemptyWordLe (g * 2) 2) : wordOfLetter (cu g c) ≠ includeGenusWord m j' := by
  intro h
  have h1 : [cu g c] = j'.1.map (ab m) := congrArg Subtype.val h
  have h2 : cu g c ∈ j'.1.map (ab m) := by rw [← h1]; simp
  obtain ⟨a, -, ha⟩ := List.mem_map.1 h2
  have := congrArg Fin.val ha
  simp [ab, cu] at this
  omega

theorem tr_sum {M : Type*} [AddCommMonoid M] {g m : ℕ} (f : Fin (g * 2 + m) → M) :
    ∑ i, f i = ∑ i, f (ab m i) + ∑ c, f (cu g c) :=
  Fin.sum_univ_add f

section Alg
variable {g m : ℕ} {Θ : nonemptyWordLe (g * 2 + m) 2 → nonemptyWordLe (g * 2 + m) 2 → ℂ_[p]}
  {Θb : nonemptyWordLe (g * 2) 2 → nonemptyWordLe (g * 2) 2 → ℂ_[p]}

theorem lengthOneBlock_handle_handle (hB : Blk p Θ Θb) (i j : Fin (g * 2)) :
    lengthOneBlock p Θ (ab m i) (ab m j) = lengthOneBlock p Θb i j :=
  hB.1 (wordOfLetter i) (wordOfLetter j)

theorem tr_T_ac (hB : Blk p Θ Θb) (i : Fin (g * 2)) (c : Fin m) :
    lengthOneBlock p Θ (ab m i) (cu g c) = 0 :=
  hB.2 (wordOfLetter i) _ (tr_ne c)

theorem block_wordOfPair_handle_wordOfLetter_handle (hB : Blk p Θ Θb) (i l j : Fin (g * 2)) :
    Θ (wordOfPair (ab m i) (ab m l)) (wordOfLetter (ab m j)) = Θb (wordOfPair i l) (wordOfLetter j) :=
  hB.1 (wordOfPair i l) (wordOfLetter j)

theorem tr_2_ac (hB : Blk p Θ Θb) (i l : Fin (g * 2)) (c : Fin m) :
    Θ (wordOfPair (ab m i) (ab m l)) (wordOfLetter (cu g c)) = 0 :=
  hB.2 (wordOfPair i l) _ (tr_ne c)

def trExt {g m : ℕ} (y : Fin (g * 2) → ℂ_[p]) : Fin (g * 2 + m) → ℂ_[p] :=
  Fin.addCases y fun _ => 0

theorem trExt_ab (y : Fin (g * 2) → ℂ_[p]) (i : Fin (g * 2)) :
    trExt (m := m) y (ab m i) = y i := by
  simp [trExt, ab]

theorem extendByZero_cusp (y : Fin (g * 2) → ℂ_[p]) (c : Fin m) : trExt (m := m) y (cu g c) = 0 := by
  simp [trExt, cu]

theorem tr_vecMul_ab (hB : Blk p Θ Θb) (y : Fin (g * 2 + m) → ℂ_[p]) (hy : ∀ c, y (cu g c) = 0)
    (j : Fin (g * 2)) :
    Matrix.vecMul y (lengthOneBlock p Θ) (ab m j) =
      Matrix.vecMul (fun i => y (ab m i)) (lengthOneBlock p Θb) j := by
  simp only [Matrix.vecMul, dotProduct]
  rw [tr_sum]
  simp [hy, lengthOneBlock_handle_handle hB]

theorem vecMul_lengthOneBlock_cusp_eq_zero (hB : Blk p Θ Θb) (y : Fin (g * 2 + m) → ℂ_[p]) (hy : ∀ c, y (cu g c) = 0)
    (c : Fin m) : Matrix.vecMul y (lengthOneBlock p Θ) (cu g c) = 0 := by
  simp only [Matrix.vecMul, dotProduct]
  rw [tr_sum]
  simp [hy, tr_T_ac hB]

theorem tr_mulVec_ab (hB : Blk p Θ Θb) (u : Fin (g * 2 + m) → ℂ_[p]) (i : Fin (g * 2)) :
    (lengthOneBlock p Θ).mulVec u (ab m i) = (lengthOneBlock p Θb).mulVec (fun j => u (ab m j)) i := by
  simp only [Matrix.mulVec, dotProduct]
  rw [tr_sum]
  simp [lengthOneBlock_handle_handle hB, tr_T_ac hB]

theorem degreeRaisingContraction_handle_handle (hB : Blk p Θ Θb) (y : Fin (g * 2 + m) → ℂ_[p]) (hy : ∀ c, y (cu g c) = 0)
    (i j : Fin (g * 2)) :
    degreeRaisingContraction p Θ y (ab m i) (ab m j) = degreeRaisingContraction p Θb (fun i => y (ab m i)) i j := by
  simp only [degreeRaisingContraction]
  rw [tr_sum]
  simp [hy, block_wordOfPair_handle_wordOfLetter_handle hB]

theorem degreeRaisingContraction_handle_cusp (hB : Blk p Θ Θb) (y : Fin (g * 2 + m) → ℂ_[p]) (hy : ∀ c, y (cu g c) = 0)
    (i : Fin (g * 2)) (c : Fin m) : degreeRaisingContraction p Θ y (ab m i) (cu g c) = 0 := by
  simp only [degreeRaisingContraction]
  rw [tr_sum]
  simp [hy, tr_2_ac hB]

theorem lengthOneBlock_mul_contraction_mul_handle (hB : Blk p Θ Θb) (y : Fin (g * 2 + m) → ℂ_[p]) (hy : ∀ c, y (cu g c) = 0)
    (a b : Fin (g * 2)) :
    (lengthOneBlock p Θ * degreeRaisingContraction p Θ y * lengthOneBlock p Θ) (ab m a) (ab m b) =
      (lengthOneBlock p Θb * degreeRaisingContraction p Θb (fun i => y (ab m i)) * lengthOneBlock p Θb) a b := by
  simp only [Matrix.mul_apply]
  rw [tr_sum]
  have h1 : ∀ j : Fin (g * 2 + m), ∑ i, lengthOneBlock p Θ (ab m a) i * degreeRaisingContraction p Θ y i j =
      ∑ i, lengthOneBlock p Θb a i * degreeRaisingContraction p Θ y (ab m i) j := by
    intro j
    rw [tr_sum]
    simp [lengthOneBlock_handle_handle hB, tr_T_ac hB]
  simp only [h1, degreeRaisingContraction_handle_handle hB y hy, degreeRaisingContraction_handle_cusp hB y hy, lengthOneBlock_handle_handle hB]
  simp

theorem g4b (hB : Blk p Θ Θb)
    (hG4 : ∀ y, Matrix.vecMul y (lengthOneBlock p Θ) = 0 → (∀ c, y (cu g c) = 0) ∧
      lengthOneBlock p Θ * degreeRaisingContraction p Θ y * lengthOneBlock p Θ = 0) :
    ∀ y : Fin (g * 2) → ℂ_[p], Matrix.vecMul y (lengthOneBlock p Θb) = 0 →
      lengthOneBlock p Θb * degreeRaisingContraction p Θb y * lengthOneBlock p Θb = 0 := by
  intro y hy
  have hc : ∀ c, trExt (m := m) y (cu g c) = 0 := extendByZero_cusp y
  have he : (fun i => trExt (m := m) y (ab m i)) = y := funext (trExt_ab y)
  have h0 : Matrix.vecMul (trExt (m := m) y) (lengthOneBlock p Θ) = 0 := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun c => ?_) j
    · have := tr_vecMul_ab hB _ hc i
      rw [he, hy] at this
      exact this
    · exact vecMul_lengthOneBlock_cusp_eq_zero hB _ hc c
  have h := (hG4 _ h0).2
  ext a b
  have h2 := lengthOneBlock_mul_contraction_mul_handle hB _ hc a b
  rw [he, h] at h2
  exact h2.symm

theorem transfer (hB : Blk p Θ Θb)
    (hG4 : ∀ y, Matrix.vecMul y (lengthOneBlock p Θ) = 0 → (∀ c, y (cu g c) = 0) ∧
      lengthOneBlock p Θ * degreeRaisingContraction p Θ y * lengthOneBlock p Θ = 0)
    (h6 : ∀ y y' u : Fin (g * 2) → ℂ_[p], Matrix.vecMul y (lengthOneBlock p Θb) = 0 →
      Matrix.vecMul y' (lengthOneBlock p Θb) = 0 → (lengthOneBlock p Θb).mulVec u = 0 →
        ∑ i, ∑ l, ∑ j, y i * y' l * Θb (wordOfPair i l) (wordOfLetter j) * u j = 0) :
    ∀ y y' u, Matrix.vecMul y (lengthOneBlock p Θ) = 0 → Matrix.vecMul y' (lengthOneBlock p Θ) = 0 →
      (lengthOneBlock p Θ).mulVec u = 0 →
        ∑ i, ∑ l, ∑ j, y i * y' l * Θ (wordOfPair i l) (wordOfLetter j) * u j = 0 := by
  intro y y' u hy hy' hu
  have hc := (hG4 y hy).1
  have hc' := (hG4 y' hy').1
  have k := h6 (fun i => y (ab m i)) (fun i => y' (ab m i)) (fun j => u (ab m j))
    (funext fun j => by rw [← tr_vecMul_ab hB y hc j, hy]; rfl)
    (funext fun j => by rw [← tr_vecMul_ab hB y' hc' j, hy']; rfl)
    (funext fun i => by rw [← tr_mulVec_ab hB u i, hu]; rfl)
  rw [tr_sum]
  simp only [hc, zero_mul, Finset.sum_const_zero, add_zero]
  rw [← k]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tr_sum]
  simp only [hc', mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [tr_sum]
  simp only [block_wordOfPair_handle_wordOfLetter_handle hB, tr_2_ac hB, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]

end Alg

end

end AbsoluteGrothendieck.MagnusFoxCusps.ReducedMagnusExpansion
