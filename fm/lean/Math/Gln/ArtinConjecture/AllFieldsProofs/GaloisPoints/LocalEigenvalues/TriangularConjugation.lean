import Gln.ArtinConjecture.AllFields.GaloisPoints.Representability
import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.YRes1
open ArtinAllFields.Gal Polynomial
variable {n : ℕ} {R : Type} [CommRing R] {t : Fin n → R} {up : Bool}

theorem one_mem_tri : (1 : Mat n R) ∈ tri n R up := by
  intro i k h
  refine Matrix.one_apply_ne ?_
  rintro rfl
  cases up <;> simp [Out] at h

def triAlg (t : Fin n → R) (up : Bool) : Subalgebra R (Ot t) :=
  Submodule.toSubalgebra ((tri n R up).map (Ot.of t).toLinearMap) ⟨1, one_mem_tri, rfl⟩ (by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨triangularAlgebraMul t x y, (triangularAlgebraMul_mem_triangular t hx hy).1, Ot.of_algebraMul t x y⟩)

theorem inv_mem_tri {x z : Mat n R} (hx : x ∈ tri n R up) (h : triangularAlgebraMul t x z = 1) (hu : IsUnit (Ot.of t x)) :
    z ∈ tri n R up := by
  obtain ⟨α, hα⟩ : ∃ α, α = Ot.of t x := ⟨_, rfl⟩
  have hz : α * Ot.of t z = 1 := by rw [hα, ← Ot.of_algebraMul, h, Ot.of_one]
  obtain ⟨r, hr⟩ : IsUnit ((toMat t x).charpoly.coeff 0) := by
    have := (Ot.isUnit_iff t).1 hu
    rw [Matrix.det_eq_sign_charpoly_coeff] at this
    exact (IsUnit.mul_iff.1 this).2
  obtain ⟨q, hq⟩ : ∃ q : R[X], q = (toMat t x).charpoly.divX := ⟨_, rfl⟩
  have e0 : α * aeval α q + algebraMap R (Ot t) r = 0 := by
    have := congrArg (aeval α) (X_mul_divX_add (toMat t x).charpoly)
    rw [map_add, map_mul, aeval_X, aeval_C, ← hq, ← hr, hα, Ot.aeval_charpoly] at this
    rw [hα]
    exact this
  have key : Ot.of t z = -((↑r⁻¹ : R) • aeval α q) := by
    refine (hα ▸ hu).mul_left_cancel ?_
    rw [hz, mul_neg, mul_smul_comm, eq_neg_of_add_eq_zero_left e0, smul_neg, neg_neg, Algebra.algebraMap_eq_smul_one, smul_smul,
      Units.inv_mul, one_smul]
  have hmem : Ot.of t z ∈ triAlg t up := by
    rw [key]
    refine neg_mem ((triAlg t up).smul_mem ?_ _)
    refine SetLike.le_def.1 ?_ (Algebra.adjoin_singleton_eq_range_aeval R α ▸ ⟨q, rfl⟩ : aeval α q ∈ Algebra.adjoin R {α})
    exact Algebra.adjoin_le (Set.singleton_subset_iff.2 ⟨x, hx, hα.symm⟩)
  obtain ⟨z', hz', e⟩ := hmem
  rwa [(Ot.of t).injective e] at hz'

theorem gmul_mem_tri_and_diag {g h : El n R} (hg : g.y ∈ tri n R up) (hh : h.y ∈ tri n R up) :
    (groupLaw₂ t g h).y ∈ tri n R up ∧ ∀ i, (groupLaw₂ t g h).y i i = g.y i i * h.y i i := triangularAlgebraMul_mem_triangular t hg hh

theorem gmul_e_and_minor_gmul {g h : El n R} (hg : g.y ∈ tri n R up) (hh : h.y ∈ tri n R up) (j : Fin n) :
    (groupLaw₂ t g h).e j = minor t j g.y * h.e j + g.e j * minor t j h.y - t j * g.e j * h.e j ∧
      minor t j (groupLaw₂ t g h).y = minor t j g.y * minor t j h.y := by
  constructor
  · simp [groupLaw₂, defect_tri t hg hh j]
  · rw [groupMul_y_eq_algebraMul, minor_algebraMul_eq_mul_add_defect, defect_tri t hg hh j]; ring

theorem conj_tri {g h h' : El n R} (hg : g.y ∈ tri n R up) (hh : h.y ∈ tri n R up) (hh' : h'.y ∈ tri n R up)
    (e : groupLaw₂ t h h' = 1) :
    (groupLaw₂ t (groupLaw₂ t h g) h').y ∈ tri n R up ∧ (∀ i, (groupLaw₂ t (groupLaw₂ t h g) h').y i i = g.y i i) ∧
      (groupLaw₂ t (groupLaw₂ t h g) h').e = g.e := by
  have a := gmul_mem_tri_and_diag (t := t) hh hg
  have b := gmul_mem_tri_and_diag (t := t) hg hh
  refine ⟨(gmul_mem_tri_and_diag a.1 hh').1, fun i => ?_, funext fun j => ?_⟩
  · have u : h.y i i * h'.y i i = 1 := by
      rw [← (gmul_mem_tri_and_diag (t := t) hh hh').2 i, e, El.one_y, Matrix.one_apply_eq]
    rw [(gmul_mem_tri_and_diag a.1 hh').2 i, a.2 i]
    linear_combination g.y i i * u
  · calc (groupLaw₂ t (groupLaw₂ t h g) h').e j = (groupLaw₂ t (groupLaw₂ t g h) h').e j := by
          rw [(gmul_e_and_minor_gmul a.1 hh' j).1, (gmul_e_and_minor_gmul b.1 hh' j).1, (gmul_e_and_minor_gmul hh hg j).1, (gmul_e_and_minor_gmul hh hg j).2,
            (gmul_e_and_minor_gmul hg hh j).1, (gmul_e_and_minor_gmul hg hh j).2]
          ring
      _ = g.e j := by rw [groupMul_assoc, e, groupMul_one]

end ArtinAllFieldsProofs.YRes1
