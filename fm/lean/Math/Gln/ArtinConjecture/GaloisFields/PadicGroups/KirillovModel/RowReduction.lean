import Gln.ArtinConjecture.GaloisFields.PadicGroups.KirillovModel.BallAnnihilator
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open Matrix Topology
noncomputable section
namespace ArtinGaloisProofs.CompactMirabolicTopology
open ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup

variable {x : LocalCorrespondence.LF} {d : ℕ}

def UpperRowMatrix₂ (m : Matrix (Fin (d+1)) (Fin (d+1)) x.K) (i : Fin (d+1)) : Matrix (Fin (d+1)) (Fin (d+1)) x.K :=
  Matrix.of fun a b => if a = i ∧ i < b then m i b else 0

theorem Xw_mul_self_eq_zero (m : Matrix (Fin (d+1)) (Fin (d+1)) x.K) (i : Fin (d+1)) : UpperRowMatrix₂ m i * UpperRowMatrix₂ m i = 0 := by
  refine Matrix.ext fun a b => ?_
  show ∑ c, UpperRowMatrix₂ m i a c * UpperRowMatrix₂ m i c b = 0
  refine Finset.sum_eq_zero fun c _ => ?_
  simp only [UpperRowMatrix₂, Matrix.of_apply]
  by_cases h1 : a = i ∧ i < c
  · have : ¬ (c = i ∧ i < b) := fun h => by rw [h.1] at h1; exact lt_irrefl _ h1.2
    simp [this]
  · simp [h1]

def LowerRowMatrix (m : Matrix (Fin (d+1)) (Fin (d+1)) x.K) (i : Fin (d+1)) : Matrix (Fin (d+1)) (Fin (d+1)) x.K :=
  Matrix.of fun a b => if a = i then (if b ≤ i then m i b else 0) else (1 : Matrix (Fin (d+1)) (Fin (d+1)) x.K) a b

theorem one_sub_upperRowMatrix_mul_apply (m : Matrix (Fin (d+1)) (Fin (d+1)) x.K) (i : Fin (d+1))
    (hrow : ∀ r c : Fin (d+1), i < r → m r c = (1 : Matrix (Fin (d+1)) (Fin (d+1)) x.K) r c)
    (r : Fin (d+1)) (hr : i ≤ r) (c : Fin (d+1)) : ((1 - UpperRowMatrix₂ m i) * m) r c = LowerRowMatrix m i r c := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply]
  rcases eq_or_lt_of_le hr with h | h
  · subst h
    have e : (UpperRowMatrix₂ m i * m) i c = if i < c then m i c else 0 := by
      simp only [UpperRowMatrix₂, Matrix.mul_apply, Matrix.of_apply, true_and]
      have : ∀ b : Fin (d+1), (if i < b then m i b else 0) * m b c =
          if b = c then (if i < c then m i c else 0) else 0 := by
        intro b
        by_cases hb : i < b
        · rw [if_pos hb, hrow b c hb, Matrix.one_apply]
          by_cases hbc : b = c
          · subst hbc; simp [hb]
          · simp [hbc]
        · rw [if_neg hb, zero_mul]
          by_cases hbc : b = c
          · subst hbc; simp [hb]
          · simp [hbc]
      simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [e]
    simp only [LowerRowMatrix, Matrix.of_apply, if_true]
    by_cases hc : i < c
    · rw [if_pos hc, if_neg (not_le.2 hc), sub_self]
    · rw [if_neg hc, if_pos (not_lt.1 hc), sub_zero]
  · have hne : r ≠ i := (ne_of_lt h).symm
    have e : (UpperRowMatrix₂ m i * m) r c = 0 := by
      simp only [UpperRowMatrix₂, Matrix.mul_apply, Matrix.of_apply, hne, false_and, if_false, zero_mul, Finset.sum_const_zero]
    rw [e, sub_zero, hrow r c h]
    simp [LowerRowMatrix, hne]

theorem rowStep {N K : ℤ} (hN : 1 ≤ N) (hK : 0 ≤ K) (m : x.G (d+1)) (i : Fin (d+1)) (hid : i.val < d)
    (hrow : ∀ r c : Fin (d+1), i < r → m.val r c = (1 : Matrix (Fin (d+1)) (Fin (d+1)) x.K) r c)
    (hlow : ∀ c, c ≤ i → ‖(m.val - 1) i c‖ ≤ mirabolicEntryRadius x N K i c) :
    ∃ w Q m'' : x.G (d+1), m = w * m'' * Q ∧ (w.val.BlockTriangular id ∧ ∀ a, w.val a a = 1) ∧
      Q ∈ BoundedMirabolicSubgroup x d hN K ∧ Q.val ∈ V0 x d N K ∧
      (∀ r c : Fin (d+1), i ≤ r → m''.val r c = (1 : Matrix (Fin (d+1)) (Fin (d+1)) x.K) r c) ∧
      ((∀ c, i < c → ‖m.val i c‖ ≤ mirabolicEntryRadius x N K i c) → w ∈ BoundedMirabolicSubgroup x d hN K) := by
  set w : x.G (d+1) := unitSq (UpperRowMatrix₂ m.val i) (Xw_mul_self_eq_zero m.val i) with hw
  have hii : m.val i i ≠ 0 := by
    intro h0
    have := hlow i le_rfl
    rw [Matrix.sub_apply, h0, Matrix.one_apply_eq, zero_sub, norm_neg, norm_one] at this
    have h2 : mirabolicEntryRadius x N K i i = qq x ^ (-N) := by simp [mirabolicEntryRadius, shp_diag_eq_one]
    rw [h2] at this
    exact absurd this (not_le.2 (eps_lt hN))
  have hlt : (LowerRowMatrix m.val i).IsLowerTriangular := by
    intro a b hab
    simp only [LowerRowMatrix, Matrix.of_apply]
    split_ifs with h1 h2
    · subst h1; exact absurd hab (not_lt.2 h2)
    · rfl
    · exact Matrix.one_apply_ne (ne_of_lt hab)
  have hdet : (LowerRowMatrix m.val i).det = m.val i i := by
    rw [Matrix.det_of_lowerTriangular _ hlt, Finset.prod_eq_single i]
    · simp [LowerRowMatrix]
    · intro a _ ha; simp [LowerRowMatrix, ha]
    · simp
  set Q : x.G (d+1) := Matrix.nonsingInvUnit (LowerRowMatrix m.val i) (by rw [hdet]; exact isUnit_iff_ne_zero.2 hii) with hQ
  have hQv : Q.val = LowerRowMatrix m.val i := rfl
  have hbdQ : Bd (mirabolicEntryRadius x N K) Q.val := by
    intro a b
    rw [hQv]
    simp only [LowerRowMatrix, Matrix.sub_apply, Matrix.of_apply]
    split_ifs with h1 h2
    · subst h1; exact hlow b h2
    · subst h1; rw [Matrix.one_apply_ne (ne_of_lt (not_le.1 h2)), sub_zero, norm_zero]; exact (zero_lt_rP N K _ _).le
    · rw [sub_self, norm_zero]; exact (zero_lt_rP N K _ _).le
  have hdi : (⟨d, by omega⟩ : Fin (d+1)) ≠ i := by intro h; rw [← h] at hid; exact lt_irrefl _ hid
  have hQP : Q ∈ BoundedMirabolicSubgroup x d hN K := by
    refine mem_compactMirabolic_of_entryBound hN K Q (fun a b ha => ?_) hbdQ
    have : a = ⟨d, by omega⟩ := Fin.ext (by show a.val = d; omega)
    rw [this]
    rw [hQv]; simp [LowerRowMatrix, hdi, Matrix.one_apply]
  refine ⟨w, Q, w⁻¹ * m * Q⁻¹, by group, ⟨?_, ?_⟩, hQP, ⟨hbdQ, ?_⟩, ?_, ?_⟩
  · intro a b hba0
    have hba : b < a := hba0
    rw [hw, unitSq_val, Matrix.add_apply, Matrix.one_apply_ne (ne_of_lt hba).symm, zero_add]
    simp only [UpperRowMatrix₂, Matrix.of_apply]
    split_ifs with h
    · exfalso; rw [h.1] at hba; exact lt_asymm hba h.2
    · rfl
  · intro a
    rw [hw, unitSq_val, Matrix.add_apply, Matrix.one_apply_eq]
    simp only [UpperRowMatrix₂, Matrix.of_apply]
    split_ifs with h
    · exfalso; rw [h.1] at h; exact lt_irrefl _ h.2
    · simp
  · intro a b
    rw [hQv]
    have e1 := (eps_pos (x := x) N).le
    simp only [LowerRowMatrix, Matrix.sub_apply, Matrix.of_apply]
    split_ifs with h1 h2
    · subst h1
      refine (hlow b h2).trans ?_
      have := shp_le_one_of_le (x := x) hK h2
      have := zero_lt_shp (x := x) K a b
      unfold mirabolicEntryRadius; nlinarith
    · subst h1; rw [Matrix.one_apply_ne (ne_of_lt (not_le.1 h2)), sub_zero, norm_zero]; exact e1
    · rw [sub_self, norm_zero]; exact e1
  · intro r c hr
    rw [Units.val_mul, Units.val_mul, hw, unitSq_inv]
    exact mul_inv_apply_of_row_eq (A := (1 - UpperRowMatrix₂ m.val i) * m.val) (Q := Q.val) (Units.mul_inv Q) (one_sub_upperRowMatrix_mul_apply m.val i hrow r hr) c
  · intro hup
    refine mem_compactMirabolic_of_entryBound hN K w (fun a b ha => ?_) (fun a b => ?_)
    · have : a = ⟨d, by omega⟩ := Fin.ext (by show a.val = d; omega)
      rw [this]
      rw [hw, unitSq_val]; simp [UpperRowMatrix₂, hdi, Matrix.one_apply]
    · rw [hw, unitSq_val, add_sub_cancel_left]
      simp only [UpperRowMatrix₂, Matrix.of_apply]
      split_ifs with h
      · rw [h.1]; exact hup b h.2
      · rw [norm_zero]; exact (zero_lt_rP N K _ _).le

end ArtinGaloisProofs.CompactMirabolicTopology
