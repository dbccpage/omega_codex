import Gln.ArtinConjecture.GaloisFields.Families.FibreComparison.JointEigenspace
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.cmpin
open ArtinGalois.Fam
section plain
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} (C : Cx D c H) {n : ℕ} {L : Type} [Field L]
  (f : AbstractLevelHeckeAlgebra D c n →+* L) (i : ℕ)

abbrev ShiftedHeckePowMatrix (t : AbstractLevelHeckeAlgebra D c n) (k : ℕ) : Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) L :=
  ((C.opT n t i).map (chS f) - f t • (1 : Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) L)) ^ k

theorem pow_cls (t : AbstractLevelHeckeAlgebra D c n) (k : ℕ) (x : baseChangedCycles C n (chS f) i) :
    ∃ hm : ShiftedHeckePowMatrix C f i t k *ᵥ (x : Fin (C.rk n i) → L) ∈ baseChangedCycles C n (chS f) i,
      (Submodule.Quotient.mk ⟨_, hm⟩ : FibreCohomology C f i) = ((ThR C f i t - f t • 1) ^ k) (Submodule.Quotient.mk x) := by
  induction k with
  | zero => exact ⟨by simpa using x.2, by simp⟩
  | succ k ih =>
    obtain ⟨hm, he⟩ := ih
    have e1 : ShiftedHeckePowMatrix C f i t (k + 1) *ᵥ (x : Fin (C.rk n i) → L) =
        (C.opT n t i).map (chS f) *ᵥ (ShiftedHeckePowMatrix C f i t k *ᵥ (x : Fin (C.rk n i) → L)) - f t • (ShiftedHeckePowMatrix C f i t k *ᵥ (x : Fin (C.rk n i) → L)) := by
      rw [ShiftedHeckePowMatrix, pow_succ', ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hm2 : ShiftedHeckePowMatrix C f i t (k + 1) *ᵥ (x : Fin (C.rk n i) → L) ∈ baseChangedCycles C n (chS f) i := by
      rw [e1]; exact Submodule.sub_mem _ (cyc_inv C f t hm) (Submodule.smul_mem _ _ hm)
    refine ⟨hm2, ?_⟩
    rw [pow_succ', Module.End.mul_apply, ← he, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      heckeAction_eq_heckeOnFibreCohomology, Th_mk, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_sub]
    congr 1
    exact Subtype.ext e1

theorem ev_iff (t : AbstractLevelHeckeAlgebra D c n) (x : baseChangedCycles C n (chS f) i) :
    (∃ k, ShiftedHeckePowMatrix C f i t k *ᵥ (x : Fin (C.rk n i) → L) ∈ baseChangedBoundaries C n (chS f) i) ↔
      (Submodule.Quotient.mk x : FibreCohomology C f i) ∈ (ThR C f i t).maxGenEigenspace (f t) := by
  rw [Module.End.mem_maxGenEigenspace]
  refine exists_congr fun k => ?_
  obtain ⟨hm, he⟩ := pow_cls C f i t k x
  rw [← he, mk_eq_zero_iff]

def GeneralisedEigenCycles : Submodule L (Fin (C.rk n i) → L) :=
  ((JointGeneralisedEigenspace₂ C f i).comap (Bd C f i).mkQ).map (baseChangedCycles C n (chS f) i).subtype

theorem mem_generalisedCycles_iff_eigenspace {x : Fin (C.rk n i) → L} :
    x ∈ GeneralisedEigenCycles C f i ↔ ∃ hx : x ∈ baseChangedCycles C n (chS f) i, (Submodule.Quotient.mk ⟨x, hx⟩ : FibreCohomology C f i) ∈ JointGeneralisedEigenspace₂ C f i := by
  constructor
  · rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩
  · rintro ⟨hx, h⟩; exact ⟨⟨x, hx⟩, h, rfl⟩

theorem mem_generalisedCycles_iff_forall_hecke {x : Fin (C.rk n i) → L} :
    x ∈ GeneralisedEigenCycles C f i ↔ x ∈ baseChangedCycles C n (chS f) i ∧ ∀ t : AbstractLevelHeckeAlgebra D c n, ∃ k, ShiftedHeckePowMatrix C f i t k *ᵥ x ∈ baseChangedBoundaries C n (chS f) i := by
  rw [mem_generalisedCycles_iff_eigenspace]
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨hx, fun t => (ev_iff C f i t ⟨x, hx⟩).2 (Eg_le_maxGenEigenspace C f i t h)⟩
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    simp only [JointGeneralisedEigenspace₂, Submodule.mem_iInf]
    intro w j
    exact (ev_iff C f i _ ⟨x, hx⟩).1 (h _)

theorem mem_generalisedCycles_iff_generators {x : Fin (C.rk n i) → L} :
    x ∈ GeneralisedEigenCycles C f i ↔ x ∈ baseChangedCycles C n (chS f) i ∧ ∀ (w : PlaceOutsideLevel D n) (j : Fin D.N),
      ∃ k, ShiftedHeckePowMatrix C f i (T D c n w (j.val + 1)) k *ᵥ x ∈ baseChangedBoundaries C n (chS f) i := by
  rw [mem_generalisedCycles_iff_eigenspace]
  constructor
  · rintro ⟨hx, h⟩
    simp only [JointGeneralisedEigenspace₂, Submodule.mem_iInf] at h
    exact ⟨hx, fun w j => (ev_iff C f i _ ⟨x, hx⟩).2 (h w j)⟩
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    simp only [JointGeneralisedEigenspace₂, Submodule.mem_iInf]
    intro w j
    exact (ev_iff C f i _ ⟨x, hx⟩).1 (h w j)

theorem baseChangedBoundaries_le_Gp : baseChangedBoundaries C n (chS f) i ≤ GeneralisedEigenCycles C f i := by
  intro x hx
  rw [mem_generalisedCycles_iff_eigenspace]
  refine ⟨baseChangedBoundaries_le_cycles C f i hx, ?_⟩
  rw [(mk_eq_zero_iff C f i ⟨x, baseChangedBoundaries_le_cycles C f i hx⟩).2 hx]
  exact Submodule.zero_mem _
end plain
end ArtinGaloisProofs.cmpin
