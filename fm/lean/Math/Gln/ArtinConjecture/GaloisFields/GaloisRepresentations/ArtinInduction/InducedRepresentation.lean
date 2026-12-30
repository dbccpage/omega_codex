import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.ArtinInduction
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ArtinInduction.RealPlaces
set_option autoImplicit false
open DworkFamily.St NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ArtinInductionFamilies
section
variable {K F : Fld} {T : Finset AbsGaloisRat} {n N : ℕ} (ρ : AbsGaloisRat → GL (Fin n) ℂ)
def inducedBlockRep (hT : Tr (Gal K) (Gal F) T) (hρ : ArtinGalois.Aut.ArtinRep K ρ) (g : AbsGaloisRat) : GL (T × Fin n) ℂ :=
  if hg : g ∈ Gal F then
    ⟨ind (Gal K) T (fun g => (ρ g).val) g, ind (Gal K) T (fun g => (ρ g).val) g⁻¹,
      by rw [← ind_mul hT (fun a ha b hb => by rw [hρ.1 a ha b hb, Units.val_mul]) hg ((Gal F).inv_mem hg), mul_inv_cancel,
        ind_one hT (by rw [rho_one hρ, Units.val_one])],
      by rw [← ind_mul hT (fun a ha b hb => by rw [hρ.1 a ha b hb, Units.val_mul]) ((Gal F).inv_mem hg) hg, inv_mul_cancel,
        ind_one hT (by rw [rho_one hρ, Units.val_one])]⟩
  else 1
def inducedRepFin (hT : Tr (Gal K) (Gal F) T) (hρ : ArtinGalois.Aut.ArtinRep K ρ) (e : T × Fin n ≃ Fin N) (g : AbsGaloisRat) : GL (Fin N) ℂ :=
  Units.map (Matrix.reindexAlgEquiv ℂ ℂ e).toRingEquiv.toMonoidHom (inducedBlockRep ρ hT hρ g)
variable {ρ}
theorem inducedRepFin_val (hT : Tr (Gal K) (Gal F) T) (hρ : ArtinGalois.Aut.ArtinRep K ρ) (e : T × Fin n ≃ Fin N) {g : AbsGaloisRat} (hg : g ∈ Gal F) :
    (inducedRepFin ρ hT hρ e g).val = Matrix.reindex e e (ind (Gal K) T (fun g => (ρ g).val) g) := by
  simp [inducedRepFin, inducedBlockRep, hg, Matrix.reindexAlgEquiv_apply]
theorem artinRep_rho0 (hT : Tr (Gal K) (Gal F) T) (hρ : ArtinGalois.Aut.ArtinRep K ρ) (e : T × Fin n ≃ Fin N) [FiniteDimensional ℚ K] :
    ArtinGalois.Aut.ArtinRep F (inducedRepFin ρ hT hρ e) := by
  have hm : ∀ a ∈ Gal K, ∀ b ∈ Gal K, (fun g => (ρ g).val) (a * b) = (fun g => (ρ g).val) a * (fun g => (ρ g).val) b :=
    fun a ha b hb => by simp only; rw [hρ.1 a ha b hb, Units.val_mul]
  refine ⟨fun a ha b hb => Units.ext ?_, ?_⟩
  · rw [Units.val_mul, inducedRepFin_val hT hρ e ha, inducedRepFin_val hT hρ e hb, inducedRepFin_val hT hρ e ((Gal F).mul_mem ha hb),
      ind_mul hT hm ha hb, ← Matrix.reindexAlgEquiv_apply ℂ ℂ, ← Matrix.reindexAlgEquiv_apply ℂ ℂ,
      ← Matrix.reindexAlgEquiv_apply ℂ ℂ, map_mul]
  · have hc : Continuous (ind (Gal K) T (fun g => (ρ g).val)) :=
      ind_cont (IntermediateField.fixingSubgroup_isOpen K) hρ.2
    have hc' : Continuous fun g => Matrix.reindex e e (ind (Gal K) T (fun g => (ρ g).val) g) :=
      continuous_pi fun i => continuous_pi fun j => by
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
        exact (continuous_apply (e.symm j)).comp ((continuous_apply (e.symm i)).comp hc)
    exact hc'.continuousOn.congr fun g hg => inducedRepFin_val hT hρ e hg
theorem trace_inducedRepFin (hT : Tr (Gal K) (Gal F) T) (hρ : ArtinGalois.Aut.ArtinRep K ρ) (e : T × Fin n ≃ Fin N) {g : AbsGaloisRat} (hg : g ∈ Gal F) :
    (inducedRepFin ρ hT hρ e g).val.trace = ∑ t ∈ T, if t⁻¹ * g * t ∈ Gal K then (ρ (t⁻¹ * g * t)).val.trace else 0 := by
  rw [inducedRepFin_val hT hρ e hg]
  rw [show ∀ M : Matrix (T × Fin n) (T × Fin n) ℂ, (Matrix.reindex e e M).trace = M.trace from fun M => by
    simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp e.symm (fun p => M p p)]
  exact ind_trace
open Matrix in
theorem inducedRepFin_invariants_eq_zero (hT : Tr (Gal K) (Gal F) T) (hρ : ArtinGalois.Aut.ArtinRep K ρ) (e : T × Fin n ≃ Fin N) (hKF : Gal K ≤ Gal F)
    (h0 : ∀ y : Fin n → ℂ, (∀ g ∈ Gal K, (ρ g).val.mulVec y = y) → y = 0)
    (y : Fin N → ℂ) (hy : ∀ g ∈ Gal F, (inducedRepFin ρ hT hρ e g).val.mulVec y = y) : y = 0 := by
  have hm : ∀ a ∈ Gal K, ∀ b ∈ Gal K, (fun g => (ρ g).val) (a * b) = (fun g => (ρ g).val) a * (fun g => (ρ g).val) b :=
    fun a ha b hb => by simp only; rw [hρ.1 a ha b hb, Units.val_mul]
  have key : y ∘ e = 0 := by
    refine ind_inv hT hKF hm h0 _ fun g hg => ?_
    have := hy g hg
    rw [inducedRepFin_val hT hρ e hg, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv] at this
    funext p
    have := congrFun this (e p)
    simpa using this
  funext i
  simpa using congrFun key (e.symm i)
end
end ArtinGaloisProofs.ArtinInductionFamilies
