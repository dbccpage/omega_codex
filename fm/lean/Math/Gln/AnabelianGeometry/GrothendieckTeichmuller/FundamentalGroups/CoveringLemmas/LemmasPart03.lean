import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part03

namespace PadicSections.GrothendieckTeichmullerTheory.T

section
variable {G : Type} [Group G]

private theorem g1 {s t y : G} (b : s * t * s = t * s * t) (c : s * y = y * s) :
    Commute (s * (t * y * t) * s) t := by
  have b' : ∀ x, s * (t * (s * x)) = t * (s * (t * x)) := fun x => by
    simp only [← mul_assoc, b]
  have c' : ∀ x, s * (y * x) = y * (s * x) := fun x => by simp only [← mul_assoc, c]
  have b1 := b' 1
  simp only [mul_one] at b1
  show _ = _
  simp only [mul_assoc]
  rw [← b1, ← c', b']

private theorem g2 {s t y : G} (b : s * t * s = t * s * t) (c : s * y = y * s)
    (h : t * y * t * y = y * t * y * t) :
    s * (t * y * t) * s * (t * y * t) = (t * y * t) * s * (t * y * t) * s := by
  have b' : ∀ x, s * (t * (s * x)) = t * (s * (t * x)) := fun x => by
    simp only [← mul_assoc, b]
  have c' : ∀ x, s * (y * x) = y * (s * x) := fun x => by simp only [← mul_assoc, c]
  have h' : ∀ x, t * (y * (t * (y * x))) = y * (t * (y * (t * x))) := fun x => by
    simp only [← mul_assoc, h]
  have b1 := b' 1
  simp only [mul_one] at b1
  simp only [mul_assoc]
  rw [← b' (y * t), ← c' (t * _), c' t, b', h', c', ← b1, ← c' (t * s), b']
end

private theorem far (n i j : ℕ) (h : i + 1 < j) : Commute (sn n i) (sn n j) := by
  unfold sn
  by_cases hj : j < n
  · have hi : i < n := by omega
    rw [dif_pos hi, dif_pos hj]
    have := PresentedGroup.one_of_mem (rels := artinBraidRelations n) ⟨⟨i, hi⟩, ⟨j, hj⟩, Or.inr ⟨h, rfl⟩⟩
    simp only [map_mul, map_inv, mul_inv_eq_one] at this
    exact this
  · rw [dif_neg hj]; exact Commute.one_right _

private theorem braidGenerator_braid_relation (n i : ℕ) (h : i + 1 < n) :
    sn n (i + 1) * sn n i * sn n (i + 1) = sn n i * sn n (i + 1) * sn n i := by
  unfold sn
  have hi : i < n := by omega
  rw [dif_pos hi, dif_pos h]
  have := PresentedGroup.one_of_mem (rels := artinBraidRelations n) ⟨⟨i, hi⟩, ⟨i + 1, h⟩, Or.inl ⟨rfl, rfl⟩⟩
  simp only [map_mul, map_inv, mul_inv_eq_one] at this
  exact this.symm

private theorem far' (n i j : ℕ) (h : i + 1 < j ∨ j + 1 < i) : Commute (sn n i) (sn n j) :=
  h.elim (far n i j) fun h => (far n j i h).symm

private def yy (n k d : ℕ) : Br n := dn n k d * up n k d

private theorem yy0 (n k : ℕ) : yy n k 0 = 1 := by simp [yy, dn, up]

private theorem yyS (n k d : ℕ) : yy n k (d + 1) = sn n (k + d) * yy n k d * sn n (k + d) := by
  simp only [yy, dn, up, mul_assoc]

private theorem omS (n k d : ℕ) : om n k (d + 1) = yy n k (d + 1) * om n k d := rfl

private theorem commute_yy_sn_of_far (n k d i : ℕ) (h : i + 1 < k ∨ k + d < i) : Commute (yy n k d) (sn n i) := by
  induction d with
  | zero => rw [yy0]; exact Commute.one_left _
  | succ d ih =>
    have := far' n (k + d) i (by omega)
    rw [yyS]
    exact (this.mul_left (ih (by omega))).mul_left this

private theorem commute_om_sn_of_far (n k d i : ℕ) (h : i + 1 < k ∨ k + d < i) : Commute (om n k d) (sn n i) := by
  induction d with
  | zero => exact Commute.one_left _
  | succ d ih => rw [omS]; exact (commute_yy_sn_of_far n k _ i h).mul_left (ih (by omega))

private theorem generator_mul_word_four_term_relation (n k d : ℕ) (h : k + d < n) :
    sn n (k + d) * yy n k d * sn n (k + d) * yy n k d =
      yy n k d * sn n (k + d) * yy n k d * sn n (k + d) := by
  induction d with
  | zero => simp [yy0]
  | succ d ih =>
    rw [yyS]
    exact g2 (braidGenerator_braid_relation n (k + d) h) (commute_yy_sn_of_far n k d _ (by omega)).symm.eq (ih (by omega))

private theorem commute_word_succ_braidGenerator (n k d i : ℕ) (h : k + d < n) (h1 : k ≤ i) (h2 : i < k + d) :
    Commute (yy n k (d + 1)) (sn n i) := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [yyS]
    by_cases e : i = k + d
    · subst e
      rw [yyS]
      exact g1 (braidGenerator_braid_relation n (k + d) h) (commute_yy_sn_of_far n k d _ (by omega)).symm.eq
    · have := far' n (k + (d + 1)) i (by omega)
      exact (this.mul_left (ih (by omega) (by omega))).mul_left this

private theorem commute_blockWord_braidGenerator (n k d i : ℕ) (h : k + d ≤ n) (h1 : k ≤ i) (h2 : i < k + d) :
    Commute (om n k d) (sn n i) := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [omS]
    by_cases e : i = k + d
    · subst e
      have c : Commute (yy n k (d + 1) * yy n k d) (sn n (k + d)) := by
        show _ = _
        rw [yyS]
        conv_rhs => rw [generator_mul_word_four_term_relation n k d (by omega)]
        simp only [mul_assoc]
      cases d with
      | zero => rw [yy0] at c; exact c
      | succ d =>
        rw [omS, ← mul_assoc]
        exact c.mul_left (commute_om_sn_of_far n k d _ (by omega))
    · exact (commute_word_succ_braidGenerator n k d i (by omega) h1 (by omega)).mul_left (ih (by omega) (by omega))

theorem full_twist_commute_holds  :
    OmC := by
  intro n k d i h h1 h2
  by_cases e : i + 1 < k ∨ k + d < i
  · exact commute_om_sn_of_far n k d i e
  · exact commute_blockWord_braidGenerator n k d i h (by omega) (by omega)

end PadicSections.GrothendieckTeichmullerTheory.T
