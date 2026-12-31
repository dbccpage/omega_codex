import Gln.AnabelianGeometry.Foundations.LieTheory.PadicLieAlgebra.MatrixEndomorphism
import Gln.AnabelianGeometry.Foundations.LieTheory.PadicLieAlgebra.Engel

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Module LinearMap Matrix

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [FiniteDimensional K F] {n : ℕ}

theorem exists_conj_eq_of_conj_stable (gg : LieSubalgebra K (Matrix (Fin n) (Fin n) F))
    (k : Matrix.GeneralLinearGroup (Fin n) F)
    (hk : ∀ X : gg, (k : Matrix (Fin n) (Fin n) F) * X * (↑k⁻¹ : Matrix (Fin n) (Fin n) F) ∈ gg) :
    ∀ X : gg, ∃ Y : gg,
      (k : Matrix (Fin n) (Fin n) F) * Y * (↑k⁻¹ : Matrix (Fin n) (Fin n) F) = X := by
  let T : gg →ₗ[K] gg :=
    { toFun := fun X => ⟨_, hk X⟩
      map_add' := fun X Y => Subtype.ext (by simp [mul_add, add_mul])
      map_smul' := fun c X => Subtype.ext (by simp) }
  have hinj : Function.Injective T := by
    intro X Y h
    have h' : (k : Matrix (Fin n) (Fin n) F) * X * (↑(k⁻¹) : Matrix (Fin n) (Fin n) F) = k * Y * (↑(k⁻¹) : Matrix (Fin n) (Fin n) F) := congrArg Subtype.val h
    apply Subtype.ext
    calc (X : Matrix (Fin n) (Fin n) F)
        = (↑(k⁻¹) : Matrix (Fin n) (Fin n) F) * ((k : Matrix (Fin n) (Fin n) F) * X * (↑(k⁻¹) : Matrix (Fin n) (Fin n) F)) * k := by simp [mul_assoc]
      _ = (↑(k⁻¹) : Matrix (Fin n) (Fin n) F) * ((k : Matrix (Fin n) (Fin n) F) * Y * (↑(k⁻¹) : Matrix (Fin n) (Fin n) F)) * k := by rw [h']
      _ = Y := by simp [mul_assoc]
  have : FiniteDimensional K gg := FiniteDimensional.finiteDimensional_submodule gg.toSubmodule
  have hsurj := LinearMap.injective_iff_surjective.mp hinj
  intro X
  obtain ⟨Y, hY⟩ := hsurj X
  exact ⟨Y, congrArg Subtype.val hY⟩

theorem eq_inv_mul_mul_of_conj_eq (k : Matrix.GeneralLinearGroup (Fin n) F) (X Y : Matrix (Fin n) (Fin n) F)
    (h : (k : Matrix (Fin n) (Fin n) F) * Y * (↑k⁻¹ : Matrix (Fin n) (Fin n) F) = X) :
    Y = (↑(k⁻¹) : Matrix (Fin n) (Fin n) F) * X * k := by
  rw [← h]; simp [mul_assoc]

theorem engel_conj_stable_ideal (gg : LieSubalgebra K (Matrix (Fin n) (Fin n) F))
    (K' : Set (Matrix.GeneralLinearGroup (Fin n) F))
    (S1 : ∀ Z : Submodule F (Fin n → F), (∀ k ∈ K', ∀ z ∈ Z, (k : Matrix (Fin n) (Fin n) F).mulVec z ∈ Z) →
      ∃ Z' : Submodule F (Fin n → F), IsCompl Z Z' ∧ ∀ X : gg, ∀ z ∈ Z',
        (X : Matrix (Fin n) (Fin n) F).mulVec z ∈ Z')
    (I : Submodule K (Module.End K (Fin n → F)))
    (hIg : ∀ x ∈ I, ∃ X ∈ gg, matrixEndRestrict X = x) (hIb : ∀ a ∈ I, ∀ b ∈ I, ⁅a, b⁆ ∈ I)
    (hIG : ∀ k ∈ K', ∀ x ∈ I, endConj (glEquivRestrict (K := K) k).symm x ∈ I)
    (hnil : ∀ x ∈ I, IsNilpotent x) : ∀ x ∈ I, x = 0 := by
  let Z : Submodule F (Fin n → F) :=
    { carrier := {v | ∀ x ∈ I, x v = 0}
      add_mem' := fun {v w} hv hw x hx => by rw [map_add, hv x hx, hw x hx, add_zero]
      zero_mem' := fun x _ => map_zero x
      smul_mem' := fun c v hv x hx => by
        obtain ⟨X, _, rfl⟩ := hIg x hx
        show matrixEndRestrict X (c • v) = 0
        rw [matrixEndRestrict_smul, hv _ hx, smul_zero] }
  have hZK : ∀ k ∈ K', ∀ z ∈ Z, (k : Matrix (Fin n) (Fin n) F).mulVec z ∈ Z := by
    intro k hk z hz x hx
    have hy := hIG k hk x hx
    have hxy : x = endConj (glEquivRestrict (K := K) k) (endConj (glEquivRestrict (K := K) k).symm x) :=
      (endConj_endConj_symm _ x).symm
    have hz' : (k : Matrix (Fin n) (Fin n) F).mulVec z = glEquivRestrict (K := K) k z := rfl
    rw [hz', hxy]
    show glEquivRestrict (K := K) k (endConj (glEquivRestrict (K := K) k).symm x
      ((glEquivRestrict (K := K) k).symm (glEquivRestrict (K := K) k z))) = 0
    rw [LinearEquiv.symm_apply_apply, hz _ hy, map_zero]
  obtain ⟨Z', hc, hZ'⟩ := S1 Z hZK
  have hZ'0 : Z' = ⊥ := by
    by_contra hne
    obtain ⟨v, hv, hv0, hvk⟩ := engel_exists_ne_zero_annihilated I hIb hnil (Z'.restrictScalars K)
      (fun x hx v hv => by
        obtain ⟨X, hX, rfl⟩ := hIg x hx
        exact hZ' ⟨X, hX⟩ v hv)
      (by rwa [Ne, Submodule.restrictScalars_eq_bot_iff])
    have hvZ : v ∈ Z := hvk
    have : v ∈ Z ⊓ Z' := ⟨hvZ, hv⟩
    rw [hc.inf_eq_bot] at this
    exact hv0 this
  have hZtop : Z = ⊤ := by
    have := hc.sup_eq_top
    rwa [hZ'0, sup_bot_eq] at this
  intro x hx
  apply LinearMap.ext
  intro v
  have : v ∈ Z := by rw [hZtop]; exact Submodule.mem_top
  exact congrArg (fun w => w) (this x hx)

end Hzk
end G
end PadicSections
