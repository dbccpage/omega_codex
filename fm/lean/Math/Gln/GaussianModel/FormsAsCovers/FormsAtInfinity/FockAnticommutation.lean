import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Defs

noncomputable section

namespace FormsAsCovers.Infinity.ExteriorFockSpace

open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] (a b : ι) (w : ExteriorFockSpace ι) (s : Finset ι)

lemma wedge_apply : wedge a w s = if a ∈ s then sortSign a s * w (s.erase a) else 0 := by
  by_cases h : a ∈ s <;> simp [wedge, h]

lemma contract_apply : contract a w s = if a ∈ s then 0 else sortSign a s * w (insert a s) := by
  by_cases h : a ∈ s <;> simp [contract, h]

def sgn : ℂ := if Fintype.equivFin ι b < Fintype.equivFin ι a then -1 else 1

omit [DecidableEq ι] in
lemma sgn_sq : sgn a b * sgn a b = 1 := by unfold sgn; split_ifs <;> simp

omit [DecidableEq ι] in
@[simp] lemma sgn_self : sgn a a = 1 := by simp [sgn]

variable {a b s}

omit [DecidableEq ι] in
lemma sgn_swap (h : a ≠ b) : sgn b a = -sgn a b := by
  rcases lt_or_gt_of_ne ((Fintype.equivFin ι).injective.ne h) with l | l <;> simp [sgn, l, l.not_gt]

lemma sortSign_insert (h : b ∉ s) : sortSign a (insert b s) = sgn a b * sortSign a s := prod_insert h

lemma sortSign_erase (h : b ∈ s) : sortSign a (s.erase b) = sgn a b * sortSign a s := by
  conv_rhs => rw [← insert_erase h, sortSign_insert (notMem_erase b s), ← mul_assoc, sgn_sq, one_mul]

variable (a b s)

omit [DecidableEq ι] in
lemma sortSign_sq : sortSign a s * sortSign a s = 1 := by
  rw [sortSign, ← prod_mul_distrib]; exact prod_eq_one fun b _ => sgn_sq a b

theorem wedge_wedge : wedge a (wedge b w) = -wedge b (wedge a w) := by
  ext s
  by_cases h : a = b
  · simp [wedge_apply, h]
  by_cases p : a ∈ s <;> by_cases q : b ∈ s <;>
    simp [wedge_apply, p, q, h, Ne.symm h, sortSign_erase]
  rw [sgn_swap h, erase_right_comm]; ring

theorem contract_contract : contract a (contract b w) = -contract b (contract a w) := by
  ext s
  by_cases h : a = b
  · simp [contract_apply, h]
  by_cases p : a ∈ s <;> by_cases q : b ∈ s <;>
    simp [contract_apply, p, q, h, Ne.symm h, sortSign_insert]
  rw [sgn_swap h, insert_comm]; ring

theorem contract_wedge : contract a (wedge b w) + wedge b (contract a w) = if a = b then w else 0 := by
  ext s
  by_cases h : a = b
  · subst h
    by_cases p : a ∈ s <;>
      simp [wedge_apply, contract_apply, p, sortSign_insert, sortSign_erase, ← mul_assoc, sortSign_sq]
  by_cases p : a ∈ s <;> by_cases q : b ∈ s <;>
    simp [wedge_apply, contract_apply, p, q, h, Ne.symm h, sortSign_insert, sortSign_erase]
  rw [sgn_swap h, erase_insert_of_ne h]; ring

@[simp] theorem contract_exteriorUnit : contract a (exteriorUnit : ExteriorFockSpace ι) = 0 := by
  ext s; simp [contract_apply, exteriorUnit]

theorem induction {P : ExteriorFockSpace ι → Prop} (one : P exteriorUnit) (add : ∀ v w, P v → P w → P (v + w))
    (smul : ∀ (c : ℂ) w, P w → P (c • w)) (step : ∀ a w, P w → P (wedge a w)) : P w := by
  have k (s : Finset ι) : P (Pi.single s 1) := by
    induction s using Finset.induction with
    | empty => convert one; ext s; simp [exteriorUnit, Pi.single_apply]
    | insert a s h i =>
      convert smul (sortSign a (insert a s)) _ (step a _ i)
      ext t
      by_cases e : t = insert a s
      · simp [e, wedge_apply, h, sortSign_sq]
      by_cases p : a ∈ t
      · have : t.erase a ≠ s := fun k => e (by rw [← k, insert_erase p])
        simp [wedge_apply, e, this]
      · simp [wedge_apply, e, p]
  rw [pi_eq_sum_univ' w]
  exact sum_induction _ P add (by simpa using smul 0 _ one) fun s _ => smul _ _ (k s)

end FormsAsCovers.Infinity.ExteriorFockSpace
