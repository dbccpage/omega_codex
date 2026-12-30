import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.KirillovNorm
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.UnramifiedWhittakerComponent

def dd (n : ℕ) (l : Fin n → ℂ) (a : Fin (2 * n + 1)) : ℂ :=
  if h0 : a.val = 0 then 1 else
    if hb : a.val ≤ n then l ⟨a.val - 1, by omega⟩ else
      (l ⟨2 * n - a.val, by have := a.isLt; omega⟩)⁻¹

theorem norm_inertDiagonalEntry {n : ℕ} {l : Fin n → ℂ} (hl : ∀ j, ‖l j‖ = 1) (a : Fin (2 * n + 1)) : ‖dd n l a‖ = 1 := by
  unfold dd
  split_ifs <;> simp [hl]

theorem inertDiagonalEntry_zero {n : ℕ} (l : Fin n → ℂ) : dd n l 0 = 1 := by
  simp [dd]

theorem diagonal_inertDiagonalEntry_mem_unitaryGroup {n : ℕ} {l : Fin n → ℂ} (hl : ∀ j, ‖l j‖ = 1) :
    diagonal (dd n l) ∈ Matrix.unitaryGroup (Fin (2 * n + 1)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext a
  rw [Pi.star_apply, Complex.star_def, Complex.mul_conj', norm_inertDiagonalEntry hl a]
  simp

theorem inertDiagonalEntry_pair_mul_eq_one {n : ℕ} {l : Fin n → ℂ} (hl : ∀ j, ‖l j‖ = 1) (a b : Fin (2 * n + 1))
    (h : a.val + b.val = 2 * n + 1) : dd n l a * dd n l b = 1 := by
  have hne : ∀ j, l j ≠ 0 := fun j e => by simpa [e] using hl j
  have ha := a.isLt
  have hb := b.isLt
  unfold dd
  by_cases hA : a.val ≤ n
  · have e : (⟨2 * n - b.val, by omega⟩ : Fin n) = ⟨a.val - 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [dif_neg (by omega), dif_pos hA, dif_neg (by omega), dif_neg (by omega), e, mul_inv_cancel₀ (hne _)]
  · have e : (⟨2 * n - a.val, by omega⟩ : Fin n) = ⟨b.val - 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [dif_neg (by omega), dif_neg hA, dif_neg (by omega), dif_pos (by omega), e, inv_mul_cancel₀ (hne _)]

theorem diagonal_inertDiagonalEntry_preserves_form {n : ℕ} {l : Fin n → ℂ} (hl : ∀ j, ‖l j‖ = 1) :
    (diagonal (dd n l))ᵀ * ArtinGalois.AW.DegenerateAlternatingMatrix n * diagonal (dd n l) = ArtinGalois.AW.DegenerateAlternatingMatrix n ∧
      diagonal (dd n l) *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
  refine ⟨?_, ?_⟩
  · ext a b
    rw [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
    unfold ArtinGalois.AW.DegenerateAlternatingMatrix
    simp only [Matrix.of_apply]
    by_cases h : a.val + b.val = 2 * n + 1
    · rw [if_pos h, mul_comm (dd n l a), mul_assoc, inertDiagonalEntry_pair_mul_eq_one hl a b h, mul_one]
    · rw [if_neg h]; simp
  · ext x
    rw [Matrix.mulVec_diagonal]
    by_cases hx : x = 0
    · subst hx; simp [inertDiagonalEntry_zero]
    · simp [hx]

end ArtinGaloisProofs.UnramifiedWhittakerComponent

namespace ArtinGaloisProofs.UnramifiedWhittakerComponent

theorem map_dd_eq_singleton_one_add_sum (n : ℕ) (l : Fin n → ℂ) :
    Multiset.map (dd n l) Finset.univ.val = {1} + ∑ j, ({l j, (l j)⁻¹} : Multiset ℂ) := by
  have e0 : Multiset.map (dd n l) Finset.univ.val = ∑ a, ({dd n l a} : Multiset ℂ) := by
    rw [← Multiset.sum_map_singleton (Multiset.map _ _), Multiset.map_map]; rfl
  let f : ℕ → Multiset ℂ := fun m => if h : m < n then {l ⟨m, h⟩} else 0
  let g : ℕ → Multiset ℂ := fun m => if h : m < n then {(l ⟨n - 1 - m, by omega⟩)⁻¹} else 0
  have e1 : ∀ a : Fin (2 * n), ({dd n l a.succ} : Multiset ℂ) =
      if a.val < n then f a.val else g (a.val - n) := by
    intro a
    have ha := a.isLt
    unfold dd
    simp only [Fin.val_succ, f, g]
    rw [dif_neg (by omega)]
    by_cases h : a.val < n
    · rw [dif_pos (by omega), if_pos h, dif_pos h]
      congr 2
    · rw [dif_neg (by omega), if_neg h, dif_pos (by omega)]
      congr 3
      ext; simp; omega
  have e2 : ∑ a : Fin (2 * n), ({dd n l a.succ} : Multiset ℂ) =
      ∑ m ∈ Finset.range (n + n), if m < n then f m else g (m - n) := by
    rw [← two_mul, ← Fin.sum_univ_eq_sum_range (fun m => if m < n then f m else g (m - n))]
    exact Finset.sum_congr rfl fun a _ => e1 a
  have e3 : ∑ m ∈ Finset.range (n + n), (if m < n then f m else g (m - n)) =
      ∑ m ∈ Finset.range n, f m + ∑ m ∈ Finset.range n, g m := by
    rw [Finset.sum_range_add]
    congr 1
    · exact Finset.sum_congr rfl fun m hm => if_pos (Finset.mem_range.1 hm)
    · exact Finset.sum_congr rfl fun m hm => by rw [if_neg (by omega), Nat.add_sub_cancel_left]
  have e4 : ∑ m ∈ Finset.range n, f m = ∑ j : Fin n, ({l j} : Multiset ℂ) := by
    rw [← Fin.sum_univ_eq_sum_range f]
    exact Finset.sum_congr rfl fun j _ => by simp only [f, dif_pos j.isLt]
  have e5 : ∑ m ∈ Finset.range n, g m = ∑ j : Fin n, ({(l j)⁻¹} : Multiset ℂ) := by
    let h : ℕ → Multiset ℂ := fun m => if hm : m < n then {(l ⟨m, hm⟩)⁻¹} else 0
    have : ∀ m ∈ Finset.range n, g m = h (n - 1 - m) := fun m hm => by
      have := Finset.mem_range.1 hm
      simp only [g, h, dif_pos this, dif_pos (show n - 1 - m < n by omega)]
    rw [Finset.sum_congr rfl this, Finset.sum_range_reflect h n, ← Fin.sum_univ_eq_sum_range h]
    exact Finset.sum_congr rfl fun j _ => by simp only [h, dif_pos j.isLt]
  rw [e0, Fin.sum_univ_succ, e2, e3, e4, e5, inertDiagonalEntry_zero, ← Finset.sum_add_distrib]
  congr 1

theorem roots_diag {N : ℕ} (d : Fin N → ℂ) :
    (Matrix.charpoly (diagonal d)).roots = Multiset.map d Finset.univ.val := by
  rw [Matrix.charpoly_diagonal, Finset.prod_eq_multiset_prod]
  have := Polynomial.roots_multiset_prod_X_sub_C (Multiset.map d Finset.univ.val)
  rw [Multiset.map_map] at this
  exact this

end ArtinGaloisProofs.UnramifiedWhittakerComponent

namespace ArtinGaloisProofs.UnramifiedWhittakerComponent
open scoped Classical

theorem point_inert {k : DworkFamily.St.Fld} [NumberField k] [NumberField.IsCMField k] (Tw : ArtinGalois.FieldTowers.Tower2 k) (n : ℕ) (i : ArtinGalois.PW.Fam Tw)
    (t : Tw.Dat) (v : (ArtinGalois.PW.places k).V) (hv : ¬ (ArtinGalois.PW.places k).split v)
    (hu : ∀ z ∈ ArtinGalois.PW.satAt Tw t v.1, ‖z‖ = 1)
    (hsh : ∃ l : Fin n → ℂ, ArtinGalois.PW.satAt Tw t v.1 = {1} + ∑ j, ({l j, (l j)⁻¹} : Multiset ℂ)) :
    ∃ α : Fin (2 * n + 1) → ℂ,
      Multiset.map α Finset.univ.val = (Matrix.charpoly ((ArtinGalois.PW.pointAt Tw n i t v).val.val :
        Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ)).roots ∧
      Multiset.map α Finset.univ.val = ArtinGalois.PW.satAt Tw t v.1 := by
  have hl : ∀ j, ‖hsh.choose j‖ = 1 := fun j => by
    have hmem : hsh.choose j ∈ ({1} + ∑ j, ({hsh.choose j, (hsh.choose j)⁻¹} : Multiset ℂ)) :=
      Multiset.mem_add.2 (Or.inr (Multiset.mem_sum.2 ⟨j, Finset.mem_univ _, by simp⟩))
    exact hu _ (Eq.mp (congrArg (fun s => hsh.choose j ∈ s) hsh.choose_spec.symm) hmem)
  have hg : ∃ hU : diagonal (dd n hsh.choose) ∈ ArtinGalois.AW.OddUnitaryGroup n,
      (⟨diagonal (dd n hsh.choose), hU⟩ : ArtinGalois.AW.OddUnitaryGroup n) ∈ ArtinGalois.AW.grp n ((ArtinGalois.PW.places k).split v) := by
    refine ⟨diagonal_inertDiagonalEntry_mem_unitaryGroup hl, ?_⟩
    change (if (ArtinGalois.PW.places k).split v then _ else _)
    rw [if_neg hv]
    exact diagonal_inertDiagonalEntry_preserves_form hl
  have hM : ((ArtinGalois.PW.pointAt Tw n i t v).val.val : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) =
      diagonal (dd n hsh.choose) := by
    unfold ArtinGalois.PW.pointAt
    rw [if_neg hv, dif_pos hsh]
    unfold ArtinGalois.PW.mkG
    split_ifs with hh
    · rfl
    · exact (hh hg).elim
  exact ⟨dd n hsh.choose, by rw [hM, roots_diag], by rw [map_dd_eq_singleton_one_add_sum, ← hsh.choose_spec]⟩

end ArtinGaloisProofs.UnramifiedWhittakerComponent
