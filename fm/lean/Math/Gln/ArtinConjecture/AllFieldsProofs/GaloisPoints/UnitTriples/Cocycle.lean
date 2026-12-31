import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.UnitTriples.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.YUnit
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module ArtinAllFields ArtinAllFields.Gal
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S T : F.Lev} {z : Point (Y n b S)} {v : F.Prime}

section
variable {k : Type} [Field k] (P : GPt F n k) (j : Fin n)
def cE (g : F.G) : k := (P.x g).e j / minor 0 j (P.x g).y
def cC (g : F.G) : k := (P.x g).y j.succ j.castSucc / P.χ j.succ g
def cB (g : F.G) : k := (P.x g).y j.castSucc j.succ / P.χ j.succ g
def cR (g : F.G) : k := P.χ j.castSucc g / P.χ j.succ g
def theta (g : F.G) : k := cE P j g - cC P j g * cB P j g / (cR P j g - 1)
end

theorem omul_zero_adjacent_entries {R : Type} [CommRing R] (x y : Mat n R) (j : Fin n) :
    triangularAlgebraMul 0 x y j.succ j.castSucc = x j.succ j.succ * y j.succ j.castSucc + x j.succ j.castSucc * y j.castSucc j.castSucc ∧
    triangularAlgebraMul 0 x y j.castSucc j.succ = x j.castSucc j.castSucc * y j.castSucc j.succ + x j.castSucc j.succ * y j.succ j.succ := by
  have h1 : j.castSucc.1 = j.1 := rfl
  have h2 : j.succ.1 = j.1 + 1 := rfl
  constructor <;> rw [orderMul_apply, Finset.sum_eq_add j.succ j.castSucc j.castSucc_lt_succ.ne'
    (fun m _ hm => by
      have a1 : m.1 ≠ j.1 + 1 := fun e => hm.1 (Fin.ext (e.trans h2.symm))
      have a2 : m.1 ≠ j.1 := fun e => hm.2 (Fin.ext (e.trans h1.symm))
      rw [cst_zero, if_neg (by omega), zero_mul, zero_mul]) (by simp) (by simp)] <;> simp [add_comm]

variable (h0 : I0 n b S ≤ z.ker) {j : Fin n}
include h0

theorem χ_ne (i : Fin (n + 1)) (g : F.G) : z.pt.χ i g ≠ 0 := left_ne_zero_of_mul_eq_one (χ_mul_inv h0 i g)

theorem χ_inv (i : Fin (n + 1)) (g : F.G) : z.pt.χ i g⁻¹ = (z.pt.χ i g)⁻¹ := (inv_eq_of_mul_eq_one_right (χ_mul_inv h0 i g)).symm

theorem χ_mul (i : Fin (n + 1)) (g h : F.G) : z.pt.χ i (g * h) = z.pt.χ i g * z.pt.χ i h := by
  simp only [GPt.χ, (Point.isPt z).mul, groupMul_y_eq_algebraMul, pt_t h0, triangularAlgebraMul_zero_diag]

theorem minor_ne (g : F.G) : minor 0 j (z.pt.x g).y ≠ 0 := by
  rw [minor_zero]; exact Finset.prod_ne_zero_iff.2 fun i _ => χ_ne h0 i g

theorem cR_ne_zero (g : F.G) : cR z.pt j g ≠ 0 := div_ne_zero (χ_ne h0 _ g) (χ_ne h0 _ g)

theorem cR_map_mul (g h : F.G) : cR z.pt j (g * h) = cR z.pt j g * cR z.pt j h := by
  simp only [cR, χ_mul h0]; ring

theorem offDiagonalCocycle_mul (g h : F.G) : cB z.pt j (g * h) = cB z.pt j g + cR z.pt j g * cB z.pt j h := by
  have := χ_ne h0 j.succ g; have := χ_ne h0 j.succ h
  simp only [cB, cR, χ_mul h0]
  simp only [GPt.χ, (Point.isPt z).mul, groupMul_y_eq_algebraMul, pt_t h0, (omul_zero_adjacent_entries _ _ j).2] at *
  field_simp; ring

theorem cC_mul (g h : F.G) : cC z.pt j (g * h) = cC z.pt j g * cR z.pt j h + cC z.pt j h := by
  have := χ_ne h0 j.succ g; have := χ_ne h0 j.succ h
  simp only [cC, cR, χ_mul h0]
  simp only [GPt.χ, (Point.isPt z).mul, groupMul_y_eq_algebraMul, pt_t h0, (omul_zero_adjacent_entries _ _ j).1] at *
  field_simp; ring

theorem cE_mul_eq_add (g h : F.G) : cE z.pt j (g * h) = cE z.pt j g + cE z.pt j h + cC z.pt j g * cB z.pt j h := by
  have := χ_ne h0 j.succ g; have := χ_ne h0 j.succ h
  have := minor_ne (j := j) h0 g; have := minor_ne (j := j) h0 h
  have key : ∀ y : Mat n z.k, minor 0 j y = y j.succ j.succ * ∏ i : Fin (n + 1) with j.1 + 1 < i.1, y i i := fun y => by
    rw [minor_zero, ← Finset.prod_insert (f := fun i => y i i) (by simp)]
    refine Finset.prod_congr (Finset.ext fun i => ?_) fun _ _ => rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, Fin.val_succ]
    omega
  simp only [cE, cC, cB, GPt.χ, (Point.isPt z).mul, groupLaw₂, pt_t h0, minor_algebraMul_eq_mul_add_defect, defect_zero, Pi.zero_apply, zero_mul, add_zero, sub_zero,
    Finset.prod_mul_distrib] at *
  simp only [key, mul_ne_zero_iff] at *
  obtain ⟨_, _⟩ := ‹(z.pt.x g).y j.succ j.succ ≠ 0 ∧ _›
  obtain ⟨_, _⟩ := ‹(z.pt.x h).y j.succ j.succ ≠ 0 ∧ _›
  field_simp; ring

omit h0 in
theorem cR_map_one : cR z.pt j 1 = 1 := by simp [cR, GPt.χ, (Point.isPt z).one]
omit h0 in
theorem offDiagonalCocycle_one : cB z.pt j 1 = 0 := by simp [cB, (Point.isPt z).one, j.castSucc_lt_succ.ne]

theorem cR_map_inv (g : F.G) : cR z.pt j g⁻¹ = (cR z.pt j g)⁻¹ := by simp [cR, χ_inv h0]; ring

theorem cB_inv_eq_neg_div (g : F.G) : cB z.pt j g⁻¹ = -cB z.pt j g / cR z.pt j g := by
  have := offDiagonalCocycle_mul (j := j) h0 g g⁻¹
  rw [mul_inv_cancel, offDiagonalCocycle_one] at this
  rw [eq_div_iff (cR_ne_zero h0 g)]; linear_combination -this

theorem cC_inv (g : F.G) : cC z.pt j g⁻¹ = -cC z.pt j g / cR z.pt j g := by
  have := cC_mul (j := j) h0 g g⁻¹
  rw [mul_inv_cancel, cR_map_inv h0, show cC z.pt j 1 = 0 by simp [cC, (Point.isPt z).one, j.castSucc_lt_succ.ne']] at this
  rw [neg_div, div_eq_mul_inv]; linear_combination -this

theorem cE_inv_eq_neg_add (g : F.G) : cE z.pt j g⁻¹ = -cE z.pt j g + cC z.pt j g * cB z.pt j g / cR z.pt j g := by
  have := cE_mul_eq_add (j := j) h0 g g⁻¹
  rw [mul_inv_cancel, cB_inv_eq_neg_div h0, show cE z.pt j 1 = 0 by simp [cE, (Point.isPt z).one]] at this
  linear_combination -this

theorem theta_conj (g h : F.G) (hg : cR z.pt j g ≠ 1) : theta z.pt j (h * g * h⁻¹) = theta z.pt j g := by
  have := cR_ne_zero (j := j) h0 h; have := sub_ne_zero.2 hg
  simp only [theta, cE_mul_eq_add h0, cC_mul h0, offDiagonalCocycle_mul h0, cR_map_mul h0, cE_inv_eq_neg_add h0, cC_inv h0, cB_inv_eq_neg_div h0, cR_map_inv h0]
  field_simp; ring

theorem entry_eq (g : F.G) : z.pt.entry j.castSucc j.succ g = cB z.pt j g := by
  simp [GPt.entry, cB, χ_inv h0, div_eq_mul_inv]

theorem ratio_eq (g : F.G) : z.pt.ratio j.castSucc j.succ g = cR z.pt j g := by
  simp [GPt.ratio, cR, χ_inv h0, div_eq_mul_inv]

omit h0 in
theorem loc_tame (hw : ¬ Wild v) (g : F.G) : z.pt.loc v g = z.pt.x g := by
  rw [GPt.loc, (Point.isPt z).k_tame v hw, one_unipotentConj]

theorem localTerm_of_not_wild (hw : ¬ Wild v) (g : F.G) :
    trm z.pt j v g = cE z.pt j g - cC z.pt j g * (cB z.pt j (frob v) / (cR z.pt j (frob v) - 1)) := by
  simp only [trm, if_neg hw, loc_tame hw, entry_eq h0, ratio_eq h0, cE, cC, GPt.χ]
  ring

theorem localTerm_frob_eq_theta (hw : ¬ Wild v) : trm z.pt j v (frob v) = theta z.pt j (frob v) := by
  rw [localTerm_of_not_wild h0 hw, theta, mul_div_assoc]

theorem localTerm_mul_of_mem_decomposition (hd : Deep v) (hR : cR z.pt j (frob v) - 1 ≠ 0) {g h : F.G} (hh : h ∈ Dec v) :
    trm z.pt j v (g * h) = trm z.pt j v g + trm z.pt j v h := by
  simp only [localTerm_of_not_wild h0 hd.not_wild, cE_mul_eq_add h0, cC_mul h0]
  have com : h * frob v = frob v * h :=
    Subtype.ext (Place.IsDeep.commute hd ⟨hh, h.2⟩ ⟨frob_mem v, (frob v).2⟩).eq
  have := congrArg (cB z.pt j) com
  simp only [offDiagonalCocycle_mul h0] at this
  field_simp
  linear_combination -(cC z.pt j g) * this

end ArtinAllFieldsProofs.YUnit
