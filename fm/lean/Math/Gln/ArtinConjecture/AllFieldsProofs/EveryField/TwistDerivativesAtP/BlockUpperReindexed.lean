import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.BlockUpperTriangular
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.KuranishiAtP
open Matrix

variable {G B : Type} [Group G] [CommRing B] {n k : ℕ} {e : Fin (k + 1) → Fin (n + 1)} (he : ∀ a, (e a).1 = a.1)
include he

theorem c3_e_inj : Function.Injective e := fun a b h => Fin.ext (by rw [← he a, ← he b, h])

theorem c3_e_surj (m : Fin (n + 1)) (hm : m.1 ≤ k) : ∃ a, e a = m := ⟨⟨m.1, by omega⟩, Fin.ext (by rw [he])⟩

theorem c3_sum_e (f : Fin (n + 1) → B) : ∑ m : blockIndexLe n k, f m = ∑ a : Fin (k + 1), f (e a) :=
  (Fintype.sum_bijective (fun a => (⟨e a, by rw [he]; omega⟩ : blockIndexLe n k))
    ⟨fun a b h => c3_e_inj he (congrArg Subtype.val h),
     fun m => let ⟨a, ha⟩ := c3_e_surj he m.1 m.2; ⟨a, Subtype.ext ha⟩⟩ (fun a => f (e a)) (fun m => f m) (fun _ => rfl)).symm

theorem c3_block2_split : ArtinAllFields.EF.MC.Det.Split ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) B).submatrix id e)
    ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) B).submatrix (Subtype.val : upperBlockIndex n k → _) id)
    ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) B).submatrix e id)
    ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) B).submatrix id (Subtype.val : upperBlockIndex n k → _)) := by
  have inj := c3_e_inj he
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext a b
    simp only [Matrix.mul_apply, submatrix_apply, id, Matrix.one_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true]
    by_cases hab : a = b
    · simp [hab]
    · simp [hab, inj.ne hab]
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
    simp only [Matrix.mul_apply, submatrix_apply, id, Matrix.one_apply, Matrix.zero_apply, mul_ite, mul_one, mul_zero]
    refine Finset.sum_eq_zero fun m _ => ?_
    split_ifs with h1 h2
    · exfalso
      have ha := a.2
      rw [h2, h1, he] at ha
      exact absurd b.2 (by omega)
    · rfl
    · rfl
  · ext a b; simp [Matrix.mul_apply, Matrix.one_apply, Subtype.ext_iff]
  · ext a b
    simp only [Matrix.add_apply, Matrix.mul_apply, submatrix_apply, id]
    have e1 := c3_sum_e he (fun m => (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) B) a m * (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) B) m b)
    have e2 := c3_sum_split (c := k) (fun m => (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) B) a m * (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) B) m b)
    beta_reduce at e1 e2
    rw [e1, ← Matrix.mul_apply, Matrix.one_mul] at e2
    exact e2.symm

variable {ρ : G →* Matrix (Fin (n + 1)) (Fin (n + 1)) B} (h : IsBlockUpperTriangularRep (c := k) ρ) {ρ₁ : G →* Matrix (Fin (k + 1)) (Fin (k + 1)) B}
  (e₁ : ∀ g a b, ρ₁ g a b = ρ g (e a) (e b))
include h e₁

theorem c3_block2_M (g : G) : ρ g * (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) B).submatrix id e =
    (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) B).submatrix id e * ρ₁ g := by
  have inj := c3_e_inj he
  ext a b
  have l : (ρ g * (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) B).submatrix id e) a b = ρ g a (e b) := by
    simp [Matrix.mul_apply, Matrix.one_apply]
  rw [l, Matrix.mul_apply]
  by_cases ha : a.1 ≤ k
  · obtain ⟨a', rfl⟩ := c3_e_surj he a ha
    rw [Fintype.sum_eq_single a' fun m hm => by
      rw [submatrix_apply, id, Matrix.one_apply_ne (inj.ne (Ne.symm hm)), zero_mul]]
    rw [submatrix_apply, id, Matrix.one_apply_eq, one_mul, e₁]
  · rw [Finset.sum_eq_zero fun m _ => by
      rw [submatrix_apply, id, Matrix.one_apply_ne (fun h => ha (by rw [h, he]; omega)), zero_mul]]
    exact h g a (e b) (by rw [he]; omega) (not_le.1 ha)
end ArtinAllFieldsProofs.KuranishiAtP

namespace ArtinAllFieldsProofs.KuranishiAtP
open ArtinAllFields ArtinAllFields.EF ArtinSoluble ArtinSoluble.CA IsLocalRing Gal

theorem c3_Xi_block2 {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {K : Fld E} {R : Type} [CommRing R] [IsCNL R] [PComplete p R]
    {n k : ℕ} {S : K.Lev} (B : L.Base p) (t : Bool) [B.Over K.G] (j : L.Blk.Unr p →+* R)
    {e : Fin (k + 1) → Fin (n + 1)} (he : ∀ a, (e a).1 = a.1) {ρ : MatRep K.G (Fin (n + 1)) R} (h : IsBlockUpperTriangularRep (c := k) ρ)
    {ρ₁ : MatRep K.G (Fin (k + 1)) R} (e₁ : ∀ g a b, ρ₁ g a b = ρ g (e a) (e b)) (hs : MC.Small S ρ) (hs₁ : MC.Small S ρ₁) :
    Associated (MC.Xi B t j ρ S) (MC.Xi B t j ρ₁ S * MC.Xi B t j (c3Quot h) S) :=
  c3_Xi_split B t j hs hs₁ (c3_small_quot h hs) (c3_block2_M he h e₁) (c3_block_N h)
    (c3_split_inj (c3_block2_split (B := R) he)) (c3_split_exact (c3_block2_split (B := R) he))
    (c3_split_surj (c3_block2_split (B := R) he))
end ArtinAllFieldsProofs.KuranishiAtP
