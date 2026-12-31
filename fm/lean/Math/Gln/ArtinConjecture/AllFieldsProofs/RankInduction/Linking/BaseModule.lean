import Gln.ArtinConjecture.AllFields.GaloisPoints.DualCocycles.CyclicCocycles
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.InductionDefs
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoBlockCocycles.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TwoBlockLinking
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Det

variable {n : ℕ}

def InCutBlock (C : Cut n) (i : Fin (n + 1)) : Prop := C.c ≤ i.1 ∧ i.1 ≤ C.c + C.k

variable (C : Cut n) (R : Type) [CommRing R]

open Classical in
def hMod : Submodule R (MatrixVectorAlgebra n R × R) where
  carrier := {q | (∀ i l, InCutBlock C i → InCutBlock C l → q.1.y i l = 0) ∧
    (∀ i l, ¬ InCutBlock C i → ¬ InCutBlock C l → q.1.y i l = if i = l then q.2 else 0) ∧ ∀ j : Fin n, j.1 ≠ C.edge → q.1.u j = 0}
  zero_mem' := ⟨fun _ _ _ _ => rfl, fun i l _ _ => by simp, fun _ _ => rfl⟩
  add_mem' := fun {a b} ha hb => ⟨fun i l hi hl => by simp [ha.1 i l hi hl, hb.1 i l hi hl],
    fun i l hi hl => by simp only [Prod.fst_add, MatrixVectorAlgebra.add_y, Matrix.add_apply, ha.2.1 i l hi hl, hb.2.1 i l hi hl, Prod.snd_add]; split_ifs <;> simp,
    fun j hj => by simp [ha.2.2 j hj, hb.2.2 j hj]⟩
  smul_mem' := fun r {a} ha => ⟨fun i l hi hl => by simp [ha.1 i l hi hl],
    fun i l hi hl => by simp only [Prod.smul_fst, MatrixVectorAlgebra.smul_y, Matrix.smul_apply, ha.2.1 i l hi hl, Prod.smul_snd]; split_ifs <;> simp,
    fun j hj => by simp [ha.2.2 j hj]⟩

variable {C R}
def adH (x : MatrixVectorAlgebra n R) (q : MatrixVectorAlgebra n R × R) : MatrixVectorAlgebra n R × R := (Ring.inverse x * q.1 * x, q.2)

theorem lemma10 {k E Γ : Type} [Field k] [AddCommGroup E] [Module k E] [Group Γ] (X : Γ →* MatrixVectorAlgebra n k) (hX : ∀ g, IsUnit (X g))
    (hspan : ∀ Y : Mat n k, ∃ b ∈ Submodule.span k (Set.range X), b.y = Y)
    (γ : Γ) (hγ : ∀ i l, i ≠ l → (X γ).y i l = 0) (hγu : ∀ j, (X γ).u j = 0)
    (hind : ∀ a b : Fin (n + 1) → ℕ, a ≠ b → ∏ i, (X γ).y i i ^ a i ≠ ∏ i, (X γ).y i i ^ b i)
    (y : Γ → MatrixVectorAlgebra n k × k →ₗ[k] E) (hy : ∀ g h, ∀ a ∈ hMod C k, y (g * h) a = y g a + y h (adH (X g) a))
    (hinv : ∀ g, (toMat 0 (X g).y).charpoly.Separable → ∀ a ∈ hMod C k, adH (X g) a = a → y g a = 0) :
    ∃ φ : MatrixVectorAlgebra n k × k →ₗ[k] E, ∀ g, ∀ a ∈ hMod C k, y g a = φ (adH (X g) a) - φ a :=
  ArtinAllFieldsProofs.UpperLowerBlockAlgebra.main (C := C) X hX hspan γ hγ hγu hind y hy hinv

end ArtinAllFieldsProofs.TwoBlockLinking
