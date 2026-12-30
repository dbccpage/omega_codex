import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.InverseLimit.Defs
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.InducedModules.Defs

namespace PadicSections
namespace G
namespace InducedModuleDelta

open Classical

noncomputable def del {D : Type} [Group D] (N : Subgroup D) {B : Type} [AddCommGroup B]
    (z : D ⧸ N) (v : B) : InducedCosetFunctions D N B := fun q => if q = z then v else 0

theorem del_apply {D : Type} [Group D] (N : Subgroup D) {B : Type} [AddCommGroup B]
    (z : D ⧸ N) (v : B) (q : D ⧸ N) : del N z v q = if q = z then v else 0 := by
  unfold del; congr

theorem del_add {D : Type} [Group D] (N : Subgroup D) {B : Type} [AddCommGroup B]
    (z : D ⧸ N) (v v' : B) : del N z (v + v') = del N z v + del N z v' := by
  funext q
  show del N z (v + v') q = del N z v q + del N z v' q
  simp only [del_apply]; split_ifs <;> simp

theorem del_zero {D : Type} [Group D] (N : Subgroup D) {B : Type} [AddCommGroup B]
    (z : D ⧸ N) : del N z (0 : B) = 0 := by
  funext q
  show del N z (0 : B) q = 0
  simp only [del_apply]; split_ifs <;> rfl

theorem del_smul {D : Type} [Group D] {N : Subgroup D} {B : Type} [AddCommGroup B]
    (g : D) (z : D ⧸ N) (v : B) : g • del N z v = del N (g • z) v := by
  funext q
  rw [InducedCosetFunctions.smul_apply, del_apply, del_apply]
  have : (g⁻¹ • q = z) ↔ (q = g • z) := by
    constructor
    · intro h; rw [← h, smul_inv_smul]
    · intro h; rw [h, inv_smul_smul]
  by_cases hq : q = g • z
  · rw [if_pos (this.mpr hq), if_pos hq]
  · rw [if_neg (fun h => hq (this.mp h)), if_neg hq]

theorem inducedFiberSum_del {D : Type} [Group D] {N'' N : Subgroup D} (hN : N'' ≤ N) {B : Type}
    [AddCommGroup B] (z : D ⧸ N'') (v : B) (q : D ⧸ N) :
    inducedFiberSum hN (del N'' z v) q =
      del N (QuotientGroup.mk (Quotient.out z) : D ⧸ N) v q := by
  unfold inducedFiberSum
  rw [finsum_eq_single _ z]
  · rw [del_apply, del_apply, if_pos rfl]
    by_cases h : (QuotientGroup.mk (Quotient.out z) : D ⧸ N) = q
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (fun h' => h h'.symm)]
  · intro z' hz'
    rw [del_apply, if_neg hz']
    split_ifs <;> rfl

theorem inducedFiberSum_add {D : Type} [Group D] {N'' N : Subgroup D} (hN : N'' ≤ N) {B : Type}
    [AddCommGroup B] [Finite (D ⧸ N'')] (φ ψ : InducedCosetFunctions D N'' B) :
    inducedFiberSum hN (φ + ψ) = inducedFiberSum hN φ + inducedFiberSum hN ψ := by
  classical
  have : Fintype (D ⧸ N'') := Fintype.ofFinite _
  funext q
  show inducedFiberSum hN (φ + ψ) q = inducedFiberSum hN φ q + inducedFiberSum hN ψ q
  unfold inducedFiberSum
  simp only [finsum_eq_sum_of_fintype]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  split_ifs
  · rfl
  · simp

theorem inducedFiberSum_zero {D : Type} [Group D] {N'' N : Subgroup D} (hN : N'' ≤ N) {B : Type}
    [AddCommGroup B] : inducedFiberSum hN (0 : InducedCosetFunctions D N'' B) = 0 := by
  funext q
  show inducedFiberSum hN (0 : InducedCosetFunctions D N'' B) q = 0
  unfold inducedFiberSum
  have h : ∀ z : D ⧸ N'', (if (QuotientGroup.mk (Quotient.out z) : D ⧸ N) = q then
      (0 : InducedCosetFunctions D N'' B) z else 0) = 0 := fun z => by split_ifs <;> rfl
  simp only [h]
  exact finsum_zero

end InducedModuleDelta
end G
end PadicSections
