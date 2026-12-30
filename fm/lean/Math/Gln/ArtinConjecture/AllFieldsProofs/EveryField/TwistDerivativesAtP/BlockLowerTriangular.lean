import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.BlockUpperTriangular
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.KuranishiAtP
open Matrix

variable {G B : Type} [Group G] [CommRing B] {n c : ℕ}

def c3TriL (ρ : G →* Matrix (Fin (n + 1)) (Fin (n + 1)) B) : Prop := ∀ g (i k : Fin (n + 1)), i.1 ≤ c → c < k.1 → ρ g i k = 0

variable {ρ : G →* Matrix (Fin (n + 1)) (Fin (n + 1)) B} (h : c3TriL (c := c) ρ)
include h

def c3SubL : G →* Matrix (upperBlockIndex n c) (upperBlockIndex n c) B where
  toFun g := (ρ g).submatrix Subtype.val Subtype.val
  map_one' := by ext i k; simp [Matrix.one_apply, Subtype.ext_iff]
  map_mul' g g' := by
    ext i k
    simp only [map_mul, submatrix_apply, mul_apply]
    rw [c3_sum_split (c := c)]
    have : ∑ m : blockIndexLe n c, ρ g i.1 m.1 * ρ g' m.1 k.1 = 0 :=
      Finset.sum_eq_zero fun m _ => by rw [h g' m.1 k.1 m.2 k.2, mul_zero]
    rw [this, zero_add]

def c3QuotL : G →* Matrix (blockIndexLe n c) (blockIndexLe n c) B where
  toFun g := (ρ g).submatrix Subtype.val Subtype.val
  map_one' := by ext i k; simp [Matrix.one_apply, Subtype.ext_iff]
  map_mul' g g' := by
    ext i k
    simp only [map_mul, submatrix_apply, mul_apply]
    rw [c3_sum_split (c := c)]
    have : ∑ m : upperBlockIndex n c, ρ g i.1 m.1 * ρ g' m.1 k.1 = 0 :=
      Finset.sum_eq_zero fun m _ => by rw [h g i.1 m.1 i.2 m.2, zero_mul]
    rw [this, add_zero]

theorem lowerTriangular_subBlock_apply (g : G) (i k : upperBlockIndex n c) : c3SubL h g i k = ρ g i.1 k.1 := rfl
theorem lowerTriangular_quotBlock_apply (g : G) (i k : blockIndexLe n c) : c3QuotL h g i k = ρ g i.1 k.1 := rfl

omit h in
theorem c3_blockL_split : ArtinAllFields.EF.MC.Det.Split ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) B).submatrix id (Subtype.val : upperBlockIndex n c → _))
    ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) B).submatrix (Subtype.val : blockIndexLe n c → _) id)
    ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) B).submatrix (Subtype.val : upperBlockIndex n c → _) id)
    ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) B).submatrix id (Subtype.val : blockIndexLe n c → _)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext a b; simp [Matrix.mul_apply, Matrix.one_apply, Subtype.ext_iff]
  · ext a b
    simp only [Matrix.mul_apply, submatrix_apply, id, Matrix.one_apply, Matrix.zero_apply, mul_ite, mul_one, mul_zero]
    refine Finset.sum_eq_zero fun m _ => ?_
    split_ifs with h1 h2
    · exfalso
      have e : (a : Fin (n + 1)) = b := h2.trans h1
      have ha := a.2
      rw [e] at ha
      exact absurd b.2 (not_le.2 ha)
    · rfl
    · rfl
  · ext a b
    simp only [Matrix.mul_apply, submatrix_apply, id, Matrix.one_apply, Matrix.zero_apply, mul_ite, mul_one, mul_zero]
    refine Finset.sum_eq_zero fun m _ => ?_
    split_ifs with h1 h2
    · exfalso
      have e : (a : Fin (n + 1)) = b := h2.trans h1
      have ha := a.2
      rw [e] at ha
      exact absurd ha (not_le.2 b.2)
    · rfl
    · rfl
  · ext a b; simp [Matrix.mul_apply, Matrix.one_apply, Subtype.ext_iff]
  · ext a b
    simp only [Matrix.add_apply, Matrix.mul_apply, submatrix_apply, id]
    have e := c3_sum_split (c := c) (fun m => (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) B) a m * (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) B) m b)
    beta_reduce at e
    rw [← Matrix.mul_apply, Matrix.one_mul] at e
    rw [add_comm]
    exact e.symm

theorem c3_blockL_M (g : G) : ρ g * (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) B).submatrix id (Subtype.val : upperBlockIndex n c → _) =
    (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) B).submatrix id (Subtype.val : upperBlockIndex n c → _) * c3SubL h g := by
  ext a b
  have l : (ρ g * (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) B).submatrix id (Subtype.val : upperBlockIndex n c → _)) a b = ρ g a b.1 := by
    simp [Matrix.mul_apply, Matrix.one_apply]
  rw [l, Matrix.mul_apply]
  by_cases ha : c < a.1
  · rw [Fintype.sum_eq_single ⟨a, ha⟩ fun m hm => by
      rw [submatrix_apply, id, Matrix.one_apply_ne (fun e => hm (Subtype.ext e.symm)), zero_mul]]
    change ρ g a b.1 = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) B) a a * ρ g a b.1
    rw [Matrix.one_apply_eq, one_mul]
  · rw [Finset.sum_eq_zero fun m _ => by
      rw [submatrix_apply, id, Matrix.one_apply_ne (fun e => ha (by rw [e]; exact m.2)), zero_mul]]
    exact h g a b.1 (not_lt.1 ha) b.2

theorem c3_blockL_N (g : G) : c3QuotL h g * (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) B).submatrix (Subtype.val : blockIndexLe n c → _) id =
    (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) B).submatrix (Subtype.val : blockIndexLe n c → _) id * ρ g := by
  ext a b
  have r : ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) B).submatrix (Subtype.val : blockIndexLe n c → _) id * ρ g) a b = ρ g a.1 b := by
    simp [Matrix.mul_apply, Matrix.one_apply]
  rw [r, Matrix.mul_apply]
  by_cases hb : b.1 ≤ c
  · rw [Fintype.sum_eq_single ⟨b, hb⟩ fun m hm => by
      rw [submatrix_apply, id, Matrix.one_apply_ne (fun e => hm (Subtype.ext e)), mul_zero]]
    change ρ g a.1 b * (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) B) b b = ρ g a.1 b
    rw [Matrix.one_apply_eq, mul_one]
  · rw [Finset.sum_eq_zero fun m _ => by
      rw [submatrix_apply, id, Matrix.one_apply_ne (fun e => hb (by rw [← e]; exact m.2)), mul_zero]]
    exact (h g a.1 b a.2 (not_le.1 hb)).symm
end ArtinAllFieldsProofs.KuranishiAtP

namespace ArtinAllFieldsProofs.KuranishiAtP
open ArtinAllFields ArtinAllFields.EF ArtinSoluble ArtinSoluble.CA IsLocalRing Gal

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {K : Fld E} {R : Type} [CommRing R] [IsCNL R] [PComplete p R] {n c : ℕ}
  {S : K.Lev} {ρ : MatRep K.G (Fin (n + 1)) R}

theorem small_lowerTriangular_subBlock (h : c3TriL (c := c) ρ) (hs : MC.Small S ρ) : MC.Small S (c3SubL h) := by
  refine ⟨⟨hs.1.p_mem, fun i j => hs.1.cont i.1 j.1, fun g hg => ?_⟩, fun g i k => ?_, hs.3⟩
  · ext i k
    rw [lowerTriangular_subBlock_apply, hs.1.unr g hg, Matrix.one_apply, Matrix.one_apply]
    simp [Subtype.ext_iff]
  · have e : (c3SubL h g - 1) i k = (ρ g - 1) i.1 k.1 := by
      rw [Matrix.sub_apply, Matrix.sub_apply, lowerTriangular_subBlock_apply, Matrix.one_apply, Matrix.one_apply]
      simp [Subtype.ext_iff]
    rw [e]
    exact hs.2 g i.1 k.1

theorem small_lowerTriangular_quotBlock (h : c3TriL (c := c) ρ) (hs : MC.Small S ρ) : MC.Small S (c3QuotL h) := by
  refine ⟨⟨hs.1.p_mem, fun i j => hs.1.cont i.1 j.1, fun g hg => ?_⟩, fun g i k => ?_, hs.3⟩
  · ext i k
    rw [lowerTriangular_quotBlock_apply, hs.1.unr g hg, Matrix.one_apply, Matrix.one_apply]
    simp [Subtype.ext_iff]
  · have e : (c3QuotL h g - 1) i k = (ρ g - 1) i.1 k.1 := by
      rw [Matrix.sub_apply, Matrix.sub_apply, lowerTriangular_quotBlock_apply, Matrix.one_apply, Matrix.one_apply]
      simp [Subtype.ext_iff]
    rw [e]
    exact hs.2 g i.1 k.1

theorem c3_Xi_blockL (B : L.Base p) (t : Bool) [B.Over K.G] (j : L.Blk.Unr p →+* R) (h : c3TriL (c := c) ρ)
    (hs : MC.Small S ρ) : Associated (MC.Xi B t j ρ S) (MC.Xi B t j (c3SubL h) S * MC.Xi B t j (c3QuotL h) S) :=
  c3_Xi_split B t j hs (small_lowerTriangular_subBlock h hs) (small_lowerTriangular_quotBlock h hs) (c3_blockL_M h) (c3_blockL_N h)
    (c3_split_inj (c3_blockL_split (B := R))) (c3_split_exact (c3_blockL_split (B := R))) (c3_split_surj (c3_blockL_split (B := R)))
end ArtinAllFieldsProofs.KuranishiAtP
