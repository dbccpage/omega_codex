import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ArcExistence.MatrixProductMap
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.ArcExistence
open ArtinAllFields ArtinAllFields.EF

theorem j_clause {C : Type} [CommRing C] {J G : Type} [Group G] [Fintype J] {n : ℕ} (t : Fin n → C⟦X⟧) (l : J → C⟦X⟧)
    (Y c : G → Gal.Mat n C⟦X⟧) (j : Gal.Mat n C⟦X⟧) (b : Bool)
    (hf : ∀ g, LocalAtP.scaledMul 0 t l (Y g) j = LocalAtP.scaledMul 0 t l j (c g))
    (hc : ∀ g i k, Gal.Out b i k → c g i k = 0) (hconst : ∀ g, (c g).map (PowerSeries.C ·.constantCoeff) = c g)
    (hdet : cond b (IsUnit (Gal.toMat t j).det) (IsUnit (Matrix.of fun i k => Gal.wt t k i * j i k : Gal.Mat n C⟦X⟧).det)) :
    ∃ Jm : Gal.Mat n C⟦X⟧, Jm.map PowerSeries.constantCoeff = 1 ∧
      ∀ g, Jm * Gal.toMat t (cond (!b) (Y g⁻¹)ᵀ (Y g)) =
        (Gal.toMat t (cond (!b) (Y g⁻¹)ᵀ (Y g))).map (PowerSeries.C ·.constantCoeff) * Jm := by
  cases b with
  | true =>
    exact j_clause_up t l Y c j hf (fun g i k h => hc g i k (by simp [Gal.Out, h])) hconst hdet
  | false =>
    obtain ⟨Jm, h1, h2⟩ := j_clause_dual t l (fun g => Y g⁻¹) (fun g => c g⁻¹) j (fun g => hf g⁻¹)
      (fun g i k h => hc g⁻¹ i k (by simp [Gal.Out, h])) (fun g => hconst g⁻¹) hdet
    exact ⟨Jm, h1, h2⟩

theorem wt_zero_of_lt {n : ℕ} {R : Type} [CommRing R] {i k : Fin (n + 1)} (h : k < i) :
    Gal.wt (0 : Fin n → R) i k = 0 := by
  unfold Gal.wt
  have hk : (k : ℕ) < n := by have := i.isLt; have : (k : ℕ) < i := h; omega
  refine Finset.prod_eq_zero (Finset.mem_univ ⟨k, hk⟩) ?_
  rw [if_pos (by simp only; exact ⟨le_rfl, h⟩)]
  rfl

theorem isUnit_det_toMat {C : Type} [CommRing C] {n : ℕ} (t : Fin n → C⟦X⟧) (ht : ∀ i, PowerSeries.constantCoeff (t i) = 0)
    (j : Gal.Mat n C⟦X⟧) (hj : IsUnit (∏ i, PowerSeries.constantCoeff (j i i))) : IsUnit (Gal.toMat t j).det := by
  rw [PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det]
  have e : PowerSeries.constantCoeff.mapMatrix (Gal.toMat t j) = Gal.toMat (0 : Fin n → C) (j.map PowerSeries.constantCoeff) := by
    rw [RingHom.mapMatrix_apply, toMat_map_ringHom]
    congr 1
    funext i; exact ht i
  rw [e, Matrix.det_of_isUpperTriangular]
  · convert hj using 2 with i
    simp [Gal.toMat]
  · intro i k h
    simp only [Gal.toMat, Matrix.of_apply, Matrix.map_apply]
    rw [wt_zero_of_lt (R := C) (show k < i from h), zero_mul]

theorem isUnit_det_upMat {C : Type} [CommRing C] {n : ℕ} (t : Fin n → C⟦X⟧) (ht : ∀ i, PowerSeries.constantCoeff (t i) = 0)
    (j : Gal.Mat n C⟦X⟧) (hj : IsUnit (∏ i, PowerSeries.constantCoeff (j i i))) :
    IsUnit (Matrix.of fun i k => Gal.wt t k i * j i k : Gal.Mat n C⟦X⟧).det := by
  rw [← Matrix.det_transpose]
  have : (Matrix.of fun i k => Gal.wt t k i * j i k : Gal.Mat n C⟦X⟧)ᵀ = Gal.toMat t jᵀ := (toMat_transpose t j).symm
  rw [this]
  exact isUnit_det_toMat t ht jᵀ (by simpa using hj)

end ArtinAllFieldsProofs.ArcExistence
