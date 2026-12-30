import Gln.ArtinConjecture.AllFields.GaloisPoints.FreePoints
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.Continuity

noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.YArrows2
open ArtinAllFields ArtinAllFields.Gal ArtinSoluble Finset

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S : F.Lev}
  {R A : Type} [CommRing R] [CommRing A] [Algebra A R] {P : GPt F n R}

theorem twistedMul_zero_apply_adjacent (x y : Mat n R) {i l : Fin (n + 1)} (h : i.1 + 1 = l.1 ∨ l.1 + 1 = i.1) :
    triangularAlgebraMul (0 : Fin n → R) x y i l = x i i * y i l + x i l * y l l := by
  have hne : i ≠ l := by rintro rfl; omega
  rw [orderMul_apply, ← Finset.sum_subset (Finset.subset_univ {i, l}) fun m _ hm => ?_]
  · rw [Finset.sum_pair hne, cst_left, cst_right, one_mul, one_mul]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    rw [cst_zero, if_neg, zero_mul, zero_mul]
    have := Fin.val_ne_of_ne hm.1; have := Fin.val_ne_of_ne hm.2
    simp only [Fin.le_iff_val_le_val]
    omega

theorem twistedMul_zero_diag (x y : Mat n R) (i : Fin (n + 1)) :
    triangularAlgebraMul (0 : Fin n → R) x y i i = x i i * y i i := by
  rw [orderMul_apply, Fintype.sum_eq_single i fun m hm => ?_]
  · rw [cst_left, one_mul]
  · rw [cst_zero, if_neg, zero_mul, zero_mul]
    have := Fin.val_ne_of_ne hm
    simp only [Fin.le_iff_val_le_val]
    omega

theorem opow_zero_diag (y : Mat n R) (i : Fin (n + 1)) (a : ℕ) :
    opow (0 : Fin n → R) y a i i = y i i ^ a := by
  induction a with
  | zero => simp
  | succ a ih => rw [opow_succ, twistedMul_zero_diag, ih, pow_succ]

theorem opow_zero_adj (y : Mat n R) {i l : Fin (n + 1)} (h : i.1 + 1 = l.1 ∨ l.1 + 1 = i.1) (a : ℕ) :
    opow (0 : Fin n → R) y a i l = y i l * ∑ c ∈ range a, y i i ^ c * y l l ^ (a - 1 - c) := by
  induction a with
  | zero => simp [Matrix.one_apply, show i ≠ l by rintro rfl; omega]
  | succ a ih =>
    rw [opow_succ, twistedMul_zero_apply_adjacent _ _ h, opow_zero_diag, ih]
    rw [sum_range_succ, show a + 1 - 1 - a = 0 by omega, pow_zero, mul_one, mul_add, mul_assoc,
      sum_mul]
    rw [add_comm, mul_comm (y i i ^ a)]
    congr 2
    refine sum_congr rfl fun c hc => ?_
    rw [mem_range] at hc
    rw [show a + 1 - 1 - c = (a - 1 - c) + 1 by omega, pow_succ, mul_assoc]

variable (hP : IsPt b S A P) (ht : P.t = 0)
include hP

theorem χ_one (i : Fin (n + 1)) : P.χ i 1 = 1 := by
  simp [GPt.χ, hP.one]

theorem unr_χ (i : Fin (n + 1)) {g : F.G} (hg : g ∈ inertiaOff F.G S.set) : P.χ i g = 1 := by
  simp [GPt.χ, hP.unr g hg]

theorem inertiaOff_inv {g : F.G} (hg : g ∈ inertiaOff F.G S.set) : g⁻¹ ∈ inertiaOff F.G S.set :=
  let ⟨w, hw, h⟩ := hg; ⟨w, hw, by simpa using inv_mem h⟩

theorem ratio_unr (i l : Fin (n + 1)) {g : F.G} (hg : g ∈ inertiaOff F.G S.set) : P.ratio i l g = 1 := by
  rw [GPt.ratio, unr_χ hP i hg, unr_χ hP l (inertiaOff_inv hP hg), one_mul]

theorem cont_χ (i : Fin (n + 1)) : IsCont A fun g => P.χ i g := hP.cont_y i i

theorem cont_χ_inv (i : Fin (n + 1)) : IsCont A fun g => P.χ i g⁻¹ := (cont_χ hP i).comp continuous_inv

theorem cont_ratio (i l : Fin (n + 1)) : IsCont A (P.ratio i l) :=
  ((cont_χ hP i).mul (cont_χ_inv hP l)).congr fun _ => rfl

theorem cont_entry (i l : Fin (n + 1)) : IsCont A (P.entry i l) :=
  ((hP.cont_y i l).mul (cont_χ_inv hP l)).congr fun _ => rfl

include ht

theorem χ_mul (i : Fin (n + 1)) (g h : F.G) : P.χ i (g * h) = P.χ i g * P.χ i h := by
  simp only [GPt.χ, hP.mul, groupMul_y_eq_algebraMul, ht, twistedMul_zero_diag]

theorem χ_mul_inv (i : Fin (n + 1)) (g : F.G) : P.χ i g * P.χ i g⁻¹ = 1 := by
  rw [← χ_mul hP ht, mul_inv_cancel, χ_one hP]

theorem ratio_mul (i l : Fin (n + 1)) (g h : F.G) : P.ratio i l (g * h) = P.ratio i l g * P.ratio i l h := by
  simp only [GPt.ratio, mul_inv_rev, χ_mul hP ht]; ring

theorem ratio_one (i l : Fin (n + 1)) : P.ratio i l 1 = 1 := by
  simp [GPt.ratio, χ_one hP]

theorem ratio_pow (i l : Fin (n + 1)) (g : F.G) (a : ℕ) : P.ratio i l (g ^ a) = P.ratio i l g ^ a := by
  induction a with
  | zero => simp [ratio_one hP ht]
  | succ a ih => rw [pow_succ, ratio_mul hP ht, ih, pow_succ]

theorem ratio_eq_one_iff (i l : Fin (n + 1)) (g : F.G) : P.ratio i l g = 1 ↔ P.χ i g = P.χ l g := by
  have e := χ_mul_inv hP ht l g
  refine ⟨fun h => ?_, fun h => by rw [GPt.ratio, h, e]⟩
  rw [GPt.ratio] at h
  linear_combination P.χ l g * h - P.χ i g * e

theorem entry_mul {i l : Fin (n + 1)} (hil : i.1 + 1 = l.1 ∨ l.1 + 1 = i.1) (g h : F.G) :
    P.entry i l (g * h) = P.entry i l g + P.ratio i l g * P.entry i l h := by
  simp only [GPt.entry, GPt.ratio, mul_inv_rev, χ_mul hP ht, hP.mul, groupMul_y_eq_algebraMul, ht, twistedMul_zero_apply_adjacent _ _ hil]
  change (P.χ i g * (P.x h).y i l + (P.x g).y i l * P.χ l h) * _ = _
  have e := χ_mul_inv hP ht l h
  linear_combination (P.x g).y i l * P.χ l g⁻¹ * e

theorem entry_pow {i l : Fin (n + 1)} (hil : i.1 + 1 = l.1 ∨ l.1 + 1 = i.1) (g : F.G) (a : ℕ) :
    P.entry i l (g ^ a) = (∑ c ∈ range a, P.ratio i l g ^ c) * P.entry i l g := by
  induction a with
  | zero =>
    have hne : i ≠ l := by rintro rfl; omega
    simp [GPt.entry, hP.one, Matrix.one_apply, hne]
  | succ a ih =>
    rw [pow_succ', entry_mul hP ht hil, ih, Finset.sum_range_succ', pow_zero, add_mul, one_mul,
      ← mul_assoc, Finset.mul_sum, add_comm]
    simp only [pow_succ']

theorem χ_tau (i : Fin (n + 1)) {w : F.Prime} (hw : Deep w) :
    P.χ i (tau w) = 1 + ∑ a, P.η w a * (P.χ i (frob w ^ b.deg w) - 1) ^ a.1 := by
  simp only [GPt.χ, hP.chart w hw, ht, orderPolyShift, Matrix.add_apply, Matrix.one_apply_eq, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, opow_zero_diag, Matrix.sub_apply]

theorem slope_ratio (i l : Fin (n + 1)) {w : F.Prime} (hw : Deep w) :
    P.ratio i l (tau w) - 1 = P.slope b i l w * (P.ratio i l (frob w) - 1) := by
  set φ := frob w ^ b.deg w with hφ
  have e1 := χ_mul_inv hP ht l (tau w)
  have e2 := χ_mul_inv hP ht l φ
  have e3 : (∑ c ∈ range (b.deg w), P.ratio i l (frob w) ^ c) * (P.ratio i l (frob w) - 1) = P.ratio i l φ - 1 := by
    rw [geom_sum_mul, hφ, ratio_pow hP ht]
  have e4 : (∑ a, P.η w a * ∑ c ∈ range a.1, (P.χ i φ - 1) ^ c * (P.χ l φ - 1) ^ (a.1 - 1 - c)) * (P.χ i φ - P.χ l φ)
      = P.χ i (tau w) - P.χ l (tau w) := by
    rw [χ_tau hP ht i hw, χ_tau hP ht l hw, ← hφ, Finset.sum_mul, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_assoc, show P.χ i φ - P.χ l φ = (P.χ i φ - 1) - (P.χ l φ - 1) by ring, geom_sum₂_mul, mul_sub]
  simp only [GPt.slope, GPt.ratio] at e3 ⊢
  rw [← hφ]
  set Q := ∑ a, P.η w a * ∑ c ∈ range a.1, (P.χ i φ - 1) ^ c * (P.χ l φ - 1) ^ (a.1 - 1 - c)
  linear_combination -(P.χ l (tau w)⁻¹) * e4 + e1 - Q * P.χ l φ * P.χ l (tau w)⁻¹ * e3
    - Q * P.χ i φ * P.χ l (tau w)⁻¹ * e2

theorem entry_tau {i l : Fin (n + 1)} (hil : i.1 + 1 = l.1 ∨ l.1 + 1 = i.1) {w : F.Prime} (hw : Deep w) :
    P.entry i l (tau w) = P.slope b i l w * P.entry i l (frob w) := by
  have hne : i ≠ l := by rintro rfl; omega
  have e := entry_pow hP ht hil (frob w) (b.deg w)
  have e2 := χ_mul_inv hP ht l (frob w ^ b.deg w)
  have e4 : (P.x (tau w)).y i l = (P.x (frob w ^ b.deg w)).y i l *
      ∑ a, P.η w a * ∑ c ∈ range a.1, (P.χ i (frob w ^ b.deg w) - 1) ^ c * (P.χ l (frob w ^ b.deg w) - 1) ^ (a.1 - 1 - c) := by
    simp only [GPt.χ, hP.chart w hw, ht, orderPolyShift, Matrix.add_apply, Matrix.one_apply_ne hne, zero_add, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, opow_zero_adj _ hil, Matrix.sub_apply, Matrix.one_apply_eq, sub_zero, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
  simp only [GPt.slope, GPt.entry] at e ⊢
  set φ := frob w ^ b.deg w
  set Q := ∑ a, P.η w a * ∑ c ∈ range a.1, (P.χ i φ - 1) ^ c * (P.χ l φ - 1) ^ (a.1 - 1 - c)
  linear_combination P.χ l (tau w)⁻¹ * e4 + Q * P.χ l φ * P.χ l (tau w)⁻¹ * e
    - Q * P.χ l (tau w)⁻¹ * (P.x φ).y i l * e2

theorem loc_adj {i l : Fin (n + 1)} (hil : i.1 + 1 = l.1 ∨ l.1 + 1 = i.1) (v : F.Prime) (g : F.G) :
    (P.loc v g).y i l = P.χ i g * P.k v i l + (P.x g).y i l - P.k v i l * P.χ l g := by
  have hd : ∀ j, P.k v j j = 1 := (hP.uni v).2
  have hu : ∀ j, uinv (0 : Fin n → R) (P.k v) j j = 1 := fun j => by
    simp only [uinv, orderPolyShift, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, opow_zero_diag, Matrix.sub_apply,
      Matrix.one_apply_eq, hd, sub_self]
    rw [Fintype.sum_eq_single (0 : Fin (n + 1)) fun a ha => by simp [Fin.val_ne_zero_iff.2 ha]]
    simp
  have hne : i ≠ l := by rintro rfl; omega
  have hu' : uinv (0 : Fin n → R) (P.k v) i l = -P.k v i l := by
    have hn : 1 < n + 1 := by omega
    simp only [uinv, orderPolyShift, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, opow_zero_adj _ hil, Matrix.sub_apply,
      Matrix.one_apply_eq, Matrix.one_apply_ne hne, hd, sub_self, sub_zero]
    rw [Fintype.sum_eq_single (⟨1, hn⟩ : Fin (n + 1)) fun a ha => ?_]
    · simp
    · have : a.1 ≠ 1 := fun e => ha (Fin.ext e)
      rw [Finset.sum_eq_zero fun c hc => ?_, mul_zero, mul_zero]
      rw [mem_range] at hc
      rcases Nat.eq_zero_or_pos c with rfl | h0
      · rw [zero_pow (show a.1 - 1 - 0 ≠ 0 by omega), mul_zero]
      · rw [zero_pow h0.ne', zero_mul]
  simp only [GPt.loc, unipotentConj, groupMul_y_eq_algebraMul, ht, twistedMul_zero_apply_adjacent _ _ hil, twistedMul_zero_diag, hu, hu', hd, GPt.χ]
  ring

end ArtinAllFieldsProofs.YArrows2
