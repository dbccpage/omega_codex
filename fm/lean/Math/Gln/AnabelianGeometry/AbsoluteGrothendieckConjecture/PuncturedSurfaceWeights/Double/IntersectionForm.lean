import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Double.RelatorSplitting

namespace AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section

theorem dbl_rel_last {Q : Type} [Group Q] {g m : ℕ} (a b : Fin g → Q) (ξ : Fin (m + 1) → Q) :
    rel a b ξ = (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod *
      ((List.ofFn fun c : Fin m => ξ c.castSucc).prod * ξ (Fin.last m)) := by
  unfold rel
  rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]

theorem dbl_a_eq {Q : Type} [Group Q] (a : ℕ → Q) (j : ℕ) :
    a j = dbl_P a j * conjByPartialProd₂ a j * (dbl_P a j)⁻¹ := by
  unfold conjByPartialProd₂; group

theorem dbl_b_eq {Q : Type} [Group Q] (a b : ℕ → Q) (j : ℕ) :
    b j = (dbl_P a j * dbl_t a b j * (dbl_P a j)⁻¹)⁻¹ := by
  unfold dbl_t; group

section Sum
variable {g m : ℕ}
theorem dbl_sum_split {M : Type} [AddCommMonoid M] (f : Fin (g + m + g) → M) :
    ∑ i, f i = ∑ k, f (leftBlockIndex k) + ∑ j, f (dbl_posM j) + ∑ k, f (dbl_posR k) := by
  have hmid : ∑ q : Fin m, f (Fin.castAdd g (Fin.natAdd g q)) = ∑ j, f (dbl_posM j) := by
    rw [← Equiv.sum_comp Fin.revPerm (fun j => f (dbl_posM j))]
    simp [dbl_posM]
  have hright : ∑ q : Fin g, f (Fin.natAdd (g + m) q) = ∑ k, f (dbl_posR k) := by
    rw [← Equiv.sum_comp Fin.revPerm (fun k => f (dbl_posR k))]
    simp [dbl_posR]
  rw [Fin.sum_univ_add, Fin.sum_univ_add, hmid, hright]
  rfl
end Sum

section Hom
variable {D : Type} [Group D] {R : Type} [CommRing R] (l : D → R)
theorem dbl_l_one (hl : ∀ a b, l (a * b) = l a + l b) : l 1 = 0 := by
  simpa using hl 1 1
theorem dbl_l_inv (hl : ∀ a b, l (a * b) = l a + l b) (a : D) : l a⁻¹ = - l a := by
  have h := hl a a⁻¹
  rw [mul_inv_cancel, dbl_l_one l hl] at h
  linear_combination -h
theorem dbl_l_conj (hl : ∀ a b, l (a * b) = l a + l b) (a b : D) : l (a * b * a⁻¹) = l b := by
  rw [hl, hl, dbl_l_inv l hl]; ring
end Hom

section Dbl
variable {D : Type} [Group D] {g m : ℕ} (vA vB : Fin (g + m + g) → D)

def middleSequence (v : Fin (g + m + g) → D) : ℕ → D := dbl_ext m fun j => v (dbl_posM j)

def dbl_R : D := (List.ofFn fun k : Fin g => vA (leftBlockIndex k) * vB (leftBlockIndex k) *
  (vA (leftBlockIndex k))⁻¹ * (vB (leftBlockIndex k))⁻¹).prod

def dbl_R' : D := (List.ofFn fun k : Fin g => vB (dbl_posR k) * vA (dbl_posR k) *
  (vB (dbl_posR k))⁻¹ * (vA (dbl_posR k))⁻¹).prod

def dbl_xi (c : Fin (m + 1)) : D :=
  if (c : ℕ) < m then conjByPartialProd₂ (middleSequence vA) c else (dbl_R vA vB * dbl_P (middleSequence vA) m)⁻¹

def dbl_tt (c : Fin (m + 1)) : D := if (c : ℕ) < m then dbl_t (middleSequence vA) (middleSequence vB) c else 1

def dbl_xi' (c : Fin (m + 1)) : D := (dbl_tt vA vB c)⁻¹ * dbl_xi vA vB c * dbl_tt vA vB c

theorem middleSequence_apply_fin (v : Fin (g + m + g) → D) (j : Fin m) : middleSequence v j = v (dbl_posM j) :=
  dbl_ext_lt _ j

theorem dbl_xi_cs (j : Fin m) : dbl_xi vA vB j.castSucc = conjByPartialProd₂ (middleSequence vA) j := by
  simp [dbl_xi]
theorem dbl_xi_last : dbl_xi vA vB (Fin.last m) = (dbl_R vA vB * dbl_P (middleSequence vA) m)⁻¹ := by
  simp [dbl_xi]
theorem dbl_tt_cs (j : Fin m) : dbl_tt vA vB j.castSucc = dbl_t (middleSequence vA) (middleSequence vB) j := by
  simp [dbl_tt]
theorem dbl_tt_last : dbl_tt vA vB (Fin.last m) = 1 := by
  simp [dbl_tt]
theorem dbl_xi'_cs (j : Fin m) :
    dbl_xi' vA vB j.castSucc = dbl_ix' (middleSequence vA) (middleSequence vB) j := by
  simp only [dbl_xi', dbl_xi_cs, dbl_tt_cs, dbl_ix']
theorem dbl_xi'_last : dbl_xi' vA vB (Fin.last m) = dbl_xi vA vB (Fin.last m) := by
  simp [dbl_xi', dbl_tt_last]

theorem dbl_rel_i : rel (fun k => vA (leftBlockIndex k)) (fun k => vB (leftBlockIndex k)) (dbl_xi vA vB) = 1 := by
  rw [dbl_rel_last]
  simp only [dbl_xi_cs, dbl_xi_last]
  rw [prod_conjByPartialProd]
  show dbl_R vA vB * (dbl_P (middleSequence vA) m * (dbl_R vA vB * dbl_P (middleSequence vA) m)⁻¹) = 1
  group

theorem dbl_rel_i' (hrel : (List.ofFn fun i => vA i * vB i * (vA i)⁻¹ * (vB i)⁻¹).prod = 1) :
    rel (fun k => vB (dbl_posR k)) (fun k => vA (dbl_posR k)) (dbl_xi' vA vB) = 1 := by
  have h := hrel
  rw [dbl_split] at h
  have hR : dbl_R vA vB * dbl_C (middleSequence vA) (middleSequence vB) m = dbl_R' vA vB := mul_inv_eq_one.mp h
  rw [dbl_rel_last]
  simp only [dbl_xi'_cs, dbl_xi'_last, dbl_xi_last]
  rw [dbl_prod_ix']
  show dbl_R' vA vB * ((dbl_C (middleSequence vA) (middleSequence vB) m)⁻¹ * dbl_P (middleSequence vA) m *
    (dbl_R vA vB * dbl_P (middleSequence vA) m)⁻¹) = 1
  rw [← hR]
  group

theorem dbl_form {R : Type} [CommRing R] (l l' : D → R) (hl : ∀ a b, l (a * b) = l a + l b)
    (hl' : ∀ a b, l' (a * b) = l' a + l' b)
    (hL : ∀ k, l' (vA (leftBlockIndex k)) = 0 ∧ l' (vB (leftBlockIndex k)) = 0)
    (hR : ∀ k, l' (vA (dbl_posR k)) = 0 ∧ l' (vB (dbl_posR k)) = 0)
    (hX : ∀ j : Fin m, l' (conjByPartialProd₂ (middleSequence vA) j) = 0) :
    ∑ i, (l (vA i) * l' (vB i) - l (vB i) * l' (vA i)) =
      - ∑ c, l (dbl_xi vA vB c) * l' (dbl_tt vA vB c) := by
  rw [dbl_sum_split, Fin.sum_univ_castSucc]
  simp only [dbl_xi_cs, dbl_tt_cs, dbl_tt_last, dbl_l_one l' hl', mul_zero, add_zero]
  have h1 : ∑ k, (l (vA (leftBlockIndex k)) * l' (vB (leftBlockIndex k)) - l (vB (leftBlockIndex k)) * l' (vA (leftBlockIndex k))) = 0 :=
    Finset.sum_eq_zero fun k _ => by rw [(hL k).1, (hL k).2]; ring
  have h3 : ∑ k, (l (vA (dbl_posR k)) * l' (vB (dbl_posR k)) - l (vB (dbl_posR k)) * l' (vA (dbl_posR k))) = 0 :=
    Finset.sum_eq_zero fun k _ => by rw [(hR k).1, (hR k).2]; ring
  rw [h1, h3, zero_add, add_zero, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← middleSequence_apply_fin vA j, ← middleSequence_apply_fin vB j, dbl_b_eq (middleSequence vA) (middleSequence vB) j,
    dbl_a_eq (middleSequence vA) j, dbl_l_conj l hl, dbl_l_conj l' hl', dbl_l_inv l' hl',
    dbl_l_conj l' hl', hX j]
  ring

theorem intersection_form_eq_sum_left {R : Type} [CommRing R] (hm : m = 0) (l l' : D → R)
    (hR : ∀ k, l (vA (dbl_posR k)) = 0 ∧ l (vB (dbl_posR k)) = 0) :
    ∑ i, (l (vA i) * l' (vB i) - l (vB i) * l' (vA i)) =
      ∑ k, (l (vA (leftBlockIndex k)) * l' (vB (leftBlockIndex k)) - l (vB (leftBlockIndex k)) * l' (vA (leftBlockIndex k))) := by
  subst hm
  rw [dbl_sum_split]
  have h3 : ∑ k, (l (vA (dbl_posR k)) * l' (vB (dbl_posR k)) - l (vB (dbl_posR k)) * l' (vA (dbl_posR k))) = 0 :=
    Finset.sum_eq_zero fun k _ => by rw [(hR k).1, (hR k).2]; ring
  rw [h3]
  simp
end Dbl

end
end AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble
