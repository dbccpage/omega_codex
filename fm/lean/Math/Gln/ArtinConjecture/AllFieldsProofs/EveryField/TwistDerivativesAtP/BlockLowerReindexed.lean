import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.BlockLowerTriangular
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.BlockUpperReindexed
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.KuranishiAtP
open Matrix

variable {G B : Type} [Group G] [CommRing B] {n k : ℕ} {e : Fin (k + 1) → Fin (n + 1)} (he : ∀ a, (e a).1 = a.1)
include he

theorem c3_blockL2_split : ArtinAllFields.EF.MC.Det.Split ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) B).submatrix id (Subtype.val : upperBlockIndex n k → _))
    ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) B).submatrix e id)
    ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) B).submatrix (Subtype.val : upperBlockIndex n k → _) id)
    ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) B).submatrix id e) := by
  have inj := c3_e_inj he
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext a b; simp [Matrix.mul_apply, Matrix.one_apply, Subtype.ext_iff]
  · ext a b
    simp only [Matrix.mul_apply, submatrix_apply, id, Matrix.one_apply, Matrix.zero_apply, mul_ite, mul_one, mul_zero]
    refine Finset.sum_eq_zero fun m _ => ?_
    split_ifs with h1 h2
    · exfalso
      have ha := a.2
      rw [h2, h1, he] at ha
      exact absurd b.2 (by omega)
    · rfl
    · rfl
  · ext a b
    simp only [Matrix.mul_apply, submatrix_apply, id, Matrix.one_apply, Matrix.zero_apply, mul_ite, mul_one, mul_zero]
    refine Finset.sum_eq_zero fun m _ => ?_
    split_ifs with h1 h2
    · exfalso
      have hb := b.2
      rw [← h1, ← h2, he] at hb
      exact absurd a.2 (by omega)
    · rfl
    · rfl
  · ext a b
    simp only [Matrix.mul_apply, submatrix_apply, id, Matrix.one_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true]
    by_cases hab : a = b
    · simp [hab]
    · simp [hab, inj.ne hab]
  · ext a b
    simp only [Matrix.add_apply, Matrix.mul_apply, submatrix_apply, id]
    have e1 := c3_sum_e he (fun m => (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) B) a m * (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) B) m b)
    have e2 := c3_sum_split (c := k) (fun m => (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) B) a m * (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) B) m b)
    beta_reduce at e1 e2
    rw [e1, ← Matrix.mul_apply, Matrix.one_mul] at e2
    rw [add_comm]
    exact e2.symm

variable {ρ : G →* Matrix (Fin (n + 1)) (Fin (n + 1)) B} (h : c3TriL (c := k) ρ) {ρ₁ : G →* Matrix (Fin (k + 1)) (Fin (k + 1)) B}
  (e₁ : ∀ g a b, ρ₁ g a b = ρ g (e a) (e b))
include h e₁

theorem c3_blockL2_N (g : G) : ρ₁ g * (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) B).submatrix e id =
    (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) B).submatrix e id * ρ g := by
  have inj := c3_e_inj he
  ext a b
  have r : ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) B).submatrix e id * ρ g) a b = ρ g (e a) b := by
    simp [Matrix.mul_apply, Matrix.one_apply]
  rw [r, Matrix.mul_apply]
  by_cases hb : b.1 ≤ k
  · obtain ⟨b', rfl⟩ := c3_e_surj he b hb
    rw [Fintype.sum_eq_single b' fun m hm => by
      rw [submatrix_apply, id, Matrix.one_apply_ne (inj.ne hm), mul_zero]]
    rw [submatrix_apply, id, Matrix.one_apply_eq, mul_one, e₁]
  · rw [Finset.sum_eq_zero fun m _ => by
      rw [submatrix_apply, id, Matrix.one_apply_ne (fun h => hb (by rw [← h, he]; omega)), mul_zero]]
    exact (h g (e a) b (by rw [he]; omega) (not_le.1 hb)).symm
end ArtinAllFieldsProofs.KuranishiAtP

namespace ArtinAllFieldsProofs.KuranishiAtP
open ArtinAllFields ArtinAllFields.EF ArtinSoluble ArtinSoluble.CA IsLocalRing Gal

theorem c3_Xi_blockL2 {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {K : Fld E} {R : Type} [CommRing R] [IsCNL R] [PComplete p R]
    {n k : ℕ} {S : K.Lev} (B : L.Base p) (t : Bool) [B.Over K.G] (j : L.Blk.Unr p →+* R)
    {e : Fin (k + 1) → Fin (n + 1)} (he : ∀ a, (e a).1 = a.1) {ρ : MatRep K.G (Fin (n + 1)) R} (h : c3TriL (c := k) ρ)
    {ρ₁ : MatRep K.G (Fin (k + 1)) R} (e₁ : ∀ g a b, ρ₁ g a b = ρ g (e a) (e b)) (hs : MC.Small S ρ) (hs₁ : MC.Small S ρ₁) :
    Associated (MC.Xi B t j ρ S) (MC.Xi B t j ρ₁ S * MC.Xi B t j (c3SubL h) S) := by
  rw [mul_comm]
  exact c3_Xi_split B t j hs (small_lowerTriangular_subBlock h hs) hs₁ (c3_blockL_M h) (c3_blockL2_N he h e₁)
    (c3_split_inj (c3_blockL2_split (B := R) he)) (c3_split_exact (c3_blockL2_split (B := R) he))
    (c3_split_surj (c3_blockL2_split (B := R) he))
end ArtinAllFieldsProofs.KuranishiAtP
