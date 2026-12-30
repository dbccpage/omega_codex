import Gln.ArtinConjecture.GaloisFields.Families.FibreComparison.HeckeAction
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.cmpin
open ArtinGalois.Fam
section good
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} (C : Cx D c H) {n : ℕ} {L : Type} [Field L]
  (f : AbstractLevelHeckeAlgebra D c n →+* L) (i : ℕ)

def JointGeneralisedEigenspace₂ : Submodule L (FibreCohomology C f i) :=
  ⨅ (w : PlaceOutsideLevel D n) (j : Fin D.N), (ThR C f i (T D c n w (j.val + 1))).maxGenEigenspace (f (T D c n w (j.val + 1)))

theorem ThR_mem_Eg (t : AbstractLevelHeckeAlgebra D c n) : ∀ v ∈ JointGeneralisedEigenspace₂ C f i, ThR C f i t v ∈ JointGeneralisedEigenspace₂ C f i := by
  intro v hv
  simp only [JointGeneralisedEigenspace₂, Submodule.mem_iInf] at hv ⊢
  intro w j
  have hc : Commute (ThR C f i (T D c n w (j.val + 1))) (ThR C f i t) := by
    show _ * _ = _ * _
    rw [← map_mul, mul_comm, map_mul]
  exact Module.End.mapsTo_maxGenEigenspace_of_comm hc _ (hv w j)

theorem mk_X_inl (w : PlaceOutsideLevel D n) (j : Fin D.N) :
    AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (w, j))) = T D c n w (j.val + 1) := by
  rw [T, dif_pos (⟨Nat.succ_pos _, j.isLt⟩ : 0 < j.val + 1 ∧ j.val + 1 ≤ D.N)]
  exact congrArg (fun k => AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (w, k)))) (Fin.ext (Nat.add_sub_cancel _ _).symm)


theorem mk_C (a : LevelWeightDiamondAlgebra D c n) : AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.C a) = algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) a := rfl

theorem mk_add (p q : MvPolynomial (Gen D n) (LevelWeightDiamondAlgebra D c n)) : AbstractLevelHeckeAlgebra.mk D c (p + q) = AbstractLevelHeckeAlgebra.mk D c p + AbstractLevelHeckeAlgebra.mk D c q :=
  map_add (Ideal.Quotient.mk (heckeRelationIdeal D c n)) p q

theorem mk_mul (p q : MvPolynomial (Gen D n) (LevelWeightDiamondAlgebra D c n)) : AbstractLevelHeckeAlgebra.mk D c (p * q) = AbstractLevelHeckeAlgebra.mk D c p * AbstractLevelHeckeAlgebra.mk D c q :=
  map_mul (Ideal.Quotient.mk (heckeRelationIdeal D c n)) p q

theorem mk_inv (w : PlaceOutsideLevel D n) :
    AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (w, lastIndex₂ D))) * AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inr w)) = 1 := by
  rw [← mk_mul]
  have h : (Ideal.Quotient.mk (heckeRelationIdeal D c n)) (MvPolynomial.X (Sum.inl (w, lastIndex₂ D)) * MvPolynomial.X (Sum.inr w)) = 1 := by
    rw [← map_one (Ideal.Quotient.mk (heckeRelationIdeal D c n)), Ideal.Quotient.eq]
    exact Ideal.subset_span ⟨w, rfl⟩
  exact h

theorem good_gen (w : PlaceOutsideLevel D n) (j : Fin D.N) :
    Good (ThR C f i) f (JointGeneralisedEigenspace₂ C f i) (ThR_mem_Eg C f i) (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (w, j)))) := by
  rw [mk_X_inl]
  exact good_of_le (fun v hv => (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hv w) j)

theorem all_good (t : AbstractLevelHeckeAlgebra D c n) : Good (ThR C f i) f (JointGeneralisedEigenspace₂ C f i) (ThR_mem_Eg C f i) t := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective (I := heckeRelationIdeal D c n) t
  show Good (ThR C f i) f (JointGeneralisedEigenspace₂ C f i) (ThR_mem_Eg C f i) (AbstractLevelHeckeAlgebra.mk D c P)
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [mk_C]
    exact good_of_eq (by rw [heckeAction_eq_heckeOnFibreCohomology, Th_alg])
  | add p q hp hq => rw [mk_add]; exact good_add hp hq
  | mul_X p x hp =>
    rw [mk_mul]
    refine good_mul hp ?_
    rcases x with ⟨w, j⟩ | w
    · exact good_gen C f i w j
    · exact good_inv (mk_inv w) (good_gen C f i w (lastIndex₂ D))

theorem Eg_le_maxGenEigenspace (t : AbstractLevelHeckeAlgebra D c n) : JointGeneralisedEigenspace₂ C f i ≤ (ThR C f i t).maxGenEigenspace (f t) :=
  fun _ hv => mem_of_good (all_good C f i t) hv
end good
end ArtinGaloisProofs.cmpin
