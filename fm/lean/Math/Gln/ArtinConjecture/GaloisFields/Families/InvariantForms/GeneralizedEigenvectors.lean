import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.HypothesisReductions
import Gln.ArtinConjecture.GaloisFields.Families.EisensteinPoints.OccurringValuesIntegral
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.GenEigenSign
open ArtinGalois.Fam
open DworkFamily.St (Ql AbsGaloisRat)

section ge
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} (C : Cx D c H) {n : ℕ} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p}
  {y : bT D c →+* Ql B.p} (hy : y = f.comp (prT D c n)) (i : ℕ)

include hy in
lemma opBy (t : bT D c) (a : Ql B.p) : ∀ v ∈ BoundariesAtPoint₂ y C.rk C.d i,
    ((matrixFamilyAtPoint y fun m => C.opT m (t.at m) i) - a • 1) *ᵥ v ∈ BoundariesAtPoint₂ y C.rk C.d i := by
  subst hy
  intro v hv
  cases i with
  | zero => rw [BoundariesAtPoint₂, Submodule.mem_bot] at hv ⊢; rw [hv, mulVec_zero]
  | succ j =>
    rw [BoundariesAtPoint₂, LinearMap.mem_range] at hv ⊢
    obtain ⟨u, rfl⟩ := hv
    refine ⟨((matrixFamilyAtPoint (f.comp (prT D c n)) fun m => C.opT m (t.at m) j) - a • 1) *ᵥ u, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
    congr 1
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
      ArtinGaloisProofs.F8E_7a.matrixAtPoint_comp_levelProj_padic, ArtinGaloisProofs.F8E_7a.matrixAtPoint_comp_levelProj_padic, ArtinGaloisProofs.F8E_7a.matrixAtPoint_comp_levelProj_padic, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv, ← Matrix.map_mul, ← Matrix.map_mul, C.opT_isChain n (t.at n) j]

include hy in
lemma powBy (t : bT D c) (a : Ql B.p) : ∀ (k : ℕ), ∀ v ∈ BoundariesAtPoint₂ y C.rk C.d i,
    ((matrixFamilyAtPoint y fun m => C.opT m (t.at m) i) - a • 1) ^ k *ᵥ v ∈ BoundariesAtPoint₂ y C.rk C.d i := by
  intro k
  induction k with
  | zero => intro v hv; rw [pow_zero, one_mulVec]; exact hv
  | succ k ih => intro v hv; rw [pow_succ, ← mulVec_mulVec]; exact ih _ (opBy C hy i t a v hv)

def geSub : Submodule (Ql B.p) (Fin (rankAtPoint y fun k => C.rk k i) → Ql B.p) where
  carrier := C.GeneralizedEigenvectorsAtPoint y i
  zero_mem' := ⟨Submodule.zero_mem _, fun t => ⟨0, by rw [pow_zero, one_mulVec]; exact Submodule.zero_mem _⟩⟩
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨Submodule.add_mem _ ha hb, fun t => ?_⟩
    obtain ⟨k, hk⟩ := ha' t
    obtain ⟨l, hl⟩ := hb' t
    refine ⟨k + l, ?_⟩
    rw [mulVec_add]
    refine Submodule.add_mem _ ?_ ?_
    · rw [add_comm k l, pow_add, ← mulVec_mulVec]; exact powBy C hy i t _ l _ hk
    · rw [pow_add, ← mulVec_mulVec]; exact powBy C hy i t _ k _ hl
  smul_mem' := by
    rintro r a ⟨ha, ha'⟩
    refine ⟨Submodule.smul_mem _ r ha, fun t => ?_⟩
    obtain ⟨k, hk⟩ := ha' t
    exact ⟨k, by rw [mulVec_smul]; exact Submodule.smul_mem _ r hk⟩
end ge

end ArtinGaloisProofs.GenEigenSign
