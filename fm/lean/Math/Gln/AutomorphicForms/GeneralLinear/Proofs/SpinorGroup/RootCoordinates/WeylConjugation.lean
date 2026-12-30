import Gln.AutomorphicForms.GeneralLinear.Proofs.SpinorGroup.RootCoordinates.UpperRightBlock

open Matrix RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SpinorRootCoordinates
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup

variable {R : Type} [CommRing R] {n : ℕ} {d : Bool}

theorem sgn_sq (J : Finset (Fin n)) : ((-1 : R) ^ J.card) * (-1) ^ J.card = 1 := by
  rw [← mul_pow]; simp

theorem fW (hw : WeylElementProperties R n) (J : Finset (Fin n)) (k : Fin n) : fM R k * (wI R J).val =
    (wI R J).val * ((-1 : R) ^ J.card • (if k ∈ J then -eM R k else fM R k)) := by
  by_cases hk : k ∈ J
  · have h1 := (hw.cj J k).1
    rw [if_pos hk] at h1; rw [if_pos hk]
    simp only [mul_smul_comm, mul_neg, h1, neg_mul, smul_neg, neg_neg, smul_smul, sgn_sq, one_smul]
  · have h2 := (hw.cj J k).2.1
    rw [if_neg hk] at h2; rw [if_neg hk, mul_smul_comm, h2, smul_smul, sgn_sq, one_smul]

theorem fLW (hw : WeylElementProperties R n) (J : Finset (Fin n)) (r : Fin n → R) : lc (fM R) r * (wI R J).val =
    (wI R J).val * ((-1 : R) ^ J.card • (lc (eM R) (fun j => if j ∈ J then -r j else 0) +
      lc (fM R) (fun j => if j ∈ J then 0 else r j))) := by
  simp only [lc, Finset.sum_mul, smul_mul_assoc, fW hw, ← Finset.sum_add_distrib, Finset.smul_sum,
    Finset.mul_sum, mul_smul_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp [smul_smul, mul_comm]

def gm {i : ℕ} (x : Blk n i → R) (k : Fin n) : SpinorMatrix R n :=
  (-1 : R) ^ (IndicesFrom n i).card • (lc (eM R) (fun j => if j ∈ IndicesFrom n i then -(uni x).val k j else 0) +
    lc (fM R) (fun j => if j ∈ IndicesFrom n i then 0 else (uni x).val k j))

theorem negated_unipotent_row_of_le {i : ℕ} (x : Blk n i → R) (k : Fin n) (hk : i ≤ k.val) :
    (fun j => if j ∈ IndicesFrom n i then -(uni x).val k j else 0) = -Pi.single k 1 := by
  funext j; rw [Pi.neg_apply, Pi.single_apply]
  by_cases hj : i ≤ j.val
  · rw [if_pos ((mem_indicesFrom j).2 hj), uni_apply, dif_neg (fun h => absurd h.1 (by omega))]
    by_cases hkj : j = k
    · subst hkj; simp
    · simp [hkj, Ne.symm hkj]
  · have hkj : j ≠ k := fun h => by subst h; exact hj hk
    rw [if_neg (fun h => hj ((mem_indicesFrom j).1 h)), if_neg hkj, neg_zero]

theorem unipotent_row_complement_eq_zero_of_le {i : ℕ} (x : Blk n i → R) (k : Fin n) (hk : i ≤ k.val) :
    (fun j => if j ∈ IndicesFrom n i then 0 else (uni x).val k j) = 0 := by
  funext j
  by_cases hj : i ≤ j.val
  · rw [if_pos ((mem_indicesFrom j).2 hj)]; rfl
  · have hkj : k ≠ j := fun h => by subst h; exact hj hk
    rw [if_neg (fun h => hj ((mem_indicesFrom j).1 h)), uni_apply, if_neg hkj,
      dif_neg (fun h => absurd h.1 (by omega)), add_zero]; rfl

theorem negated_unipotent_row_of_not_le {i : ℕ} (x : Blk n i → R) (k : Fin n) (hk : ¬ i ≤ k.val) :
    (fun j => if j ∈ IndicesFrom n i then -(uni x).val k j else 0) = sk (bx (d := d) x) k := by
  funext j; rw [skewPart_blockCoordinates x k j (by omega)]
  by_cases hj : i ≤ j.val
  · have hkj : k ≠ j := fun h => by subst h; exact hk hj
    rw [if_pos ((mem_indicesFrom j).2 hj), dif_pos hj, uni_apply, if_neg hkj, dif_pos ⟨by omega, hj⟩, zero_add]
  · rw [if_neg (fun h => hj ((mem_indicesFrom j).1 h)), dif_neg hj]

theorem unipotent_row_complement_eq_single_of_not_le {i : ℕ} (x : Blk n i → R) (k : Fin n) (hk : ¬ i ≤ k.val) :
    (fun j => if j ∈ IndicesFrom n i then 0 else (uni x).val k j) = Pi.single k 1 := by
  funext j
  by_cases hj : i ≤ j.val
  · have hkj : j ≠ k := fun h => by subst h; exact hk hj
    rw [if_pos ((mem_indicesFrom j).2 hj), Pi.single_apply, if_neg hkj]
  · rw [if_neg (fun h => hj ((mem_indicesFrom j).1 h)), uni_apply, dif_neg (fun h => hj h.2), add_zero,
      Pi.single_apply]
    by_cases hkj : j = k
    · subst hkj; simp
    · rw [if_neg hkj, if_neg (Ne.symm hkj)]

theorem hB (hw : WeylElementProperties R n) (hm : LeviEmbeddingProperties R n) {i : ℕ} (x : Blk n i → R) (k : Fin n) :
    fM R k * ((lv (uni x)).val * (wI R (IndicesFrom n i)).val) = ((lv (uni x)).val * (wI R (IndicesFrom n i)).val) * gm x k := by
  have key : fM R k * (lv (uni x)).val = (lv (uni x)).val * lc (fM R) ((uni x).val k) := by
    have := (hm.cj (uni x) (Pi.single k 1)).2.1
    rw [lc_single, vs] at this; exact this
  rw [← mul_assoc, key, mul_assoc, fLW hw, ← mul_assoc]; rfl

theorem hA (hw : WeylElementProperties R n) (hn : UnipotentElementProperties R n d) {i : ℕ} (x : Blk n i → R) (k : Fin n) :
    fM R k * ((wI R (IndicesFrom n i)).val * nM (bx (d := d) x)) = ((wI R (IndicesFrom n i)).val * nM (bx (d := d) x)) * gm x k := by
  rw [← mul_assoc, fW hw]
  by_cases hk : k ∈ IndicesFrom n i
  · have hk' := (mem_indicesFrom k).1 hk
    have hgm : gm x k = (-1 : R) ^ (IndicesFrom n i).card • -eM R k := by
      unfold gm; rw [negated_unipotent_row_of_le x k hk', unipotent_row_complement_eq_zero_of_le x k hk', lc_neg, lc_single, lc_zero, add_zero]
    have hc := (hn.cj (bx (d := d) x) (Pi.single k 1)).1
    rw [lc_single] at hc
    rw [if_pos hk, hgm]
    simp only [mul_assoc, smul_mul_assoc, mul_smul_comm, neg_mul, mul_neg, hc]
  · have hk' : ¬ i ≤ k.val := fun h => hk ((mem_indicesFrom k).2 h)
    have hgm : gm x k = (-1 : R) ^ (IndicesFrom n i).card • (lc (eM R) (sk (bx (d := d) x) k) + fM R k) := by
      unfold gm; rw [negated_unipotent_row_of_not_le (d := d) x k hk', unipotent_row_complement_eq_single_of_not_le x k hk', lc_single]
    have hc := (hn.cj (bx (d := d) x) (Pi.single k 1)).2
    simp only [lc_single, shortPart_blockCoordinates, dotProduct_zero, zero_smul, add_zero, sub_zero, smul_zero, vs] at hc
    rw [if_neg hk, hgm, add_comm (lc (eM R) _) (fM R k)]
    simp only [mul_assoc, smul_mul_assoc, mul_smul_comm, hc]

theorem blk_eq (hrow : St_row) (hmt : AllLeviEmbeddingProperties) (hwi : AllWeylElementProperties) (hnn : St_nn) (i : ℕ) (x : Blk n i → R) :
    wr R n i * nn (bx (d := d) x) = lv (uni x) * wr R n i := by
  have hw := hwi R n
  have hm := hmt R n
  have hn := hnn R n d
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, (hn.val _).1]
  show (wI R (IndicesFrom n i)).val * nM (bx (d := d) x) = (lv (uni x)).val * (wI R (IndicesFrom n i)).val
  refine (hrow R n (gm x)).1 _ _ ?_ (fun k => hA hw hn x k) (fun k => hB hw hm x k)
  have h1 : ((wI R (IndicesFrom n i)).val * nM (bx (d := d) x)) (oo n) = (wI R (IndicesFrom n i)).val (oo n) ᵥ* nM (bx (d := d) x) := by
    funext j; rfl
  have h2 : ((lv (uni x)).val * (wI R (IndicesFrom n i)).val) (oo n) = (lv (uni x)).val (oo n) ᵥ* (wI R (IndicesFrom n i)).val := by
    funext j; rfl
  rw [h1, h2, hw.weylVacuumVector, hm.leviVacuumVector, vs, vs, rowN, hw.weylVacuumVector]

end GeneralLinearForms.Proofs₂.SpinorRootCoordinates
