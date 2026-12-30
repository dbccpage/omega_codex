import Gln.ArtinConjecture.GaloisFields.Statements.GLnCohomology.TotallyComplex
set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.zctctc
open ArtinSoluble ArtinSoluble.Z NumberField

theorem exists_galois_comp_eq_complexEmbedding (φ : Qb →+* ℂ) : ∃ g : GQ, ∀ x, Qb.toC (g x) = φ x := by
  let _ : Algebra Qb ℂ := Qb.toC.toAlgebra
  have : IsScalarTower ℚ Qb ℂ := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  exact ⟨φ.toRatAlgHom.restrictNormal' Qb, fun x => φ.toRatAlgHom.restrictNormal_commutes Qb x⟩

theorem exists_fix (K : IntermediateField ℚ Qb) (s : K →+* ℂ) (hs : ComplexEmbedding.IsReal s) :
    ∃ g : GQ, g * Qb.conj * g⁻¹ ∈ K.fixingSubgroup := by
  let _ : Algebra K ℂ := s.toAlgebra
  let φ : Qb →ₐ[K] ℂ := IsAlgClosed.lift
  obtain ⟨g, hg⟩ := exists_galois_comp_eq_complexEmbedding φ.toRingHom
  refine ⟨g⁻¹, (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_⟩
  have h1 : φ x = s ⟨x, hx⟩ := φ.commutes ⟨x, hx⟩
  have h2 : Qb.conj (g x) = g x := Qb.toC.injective <| by
    rw [Qb.toComplex_conj, hg]
    show starRingEnd ℂ (φ x) = φ x
    rw [h1]
    exact RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 hs) ⟨x, hx⟩
  rw [inv_inv]
  show g.symm (Qb.conj (g x)) = x
  rw [h2]
  exact g.symm_apply_apply x

end ArtinGaloisProofs.zctctc

theorem ArtinGalois.GLnCohomologyOccurrence.totallyComplexOfForm_holds₂ : ArtinGalois.GLnCohomologyOccurrence.TotallyComplexOfForm := by
  unfold ArtinGalois.GLnCohomologyOccurrence.TotallyComplexOfForm
  intro π hπ
  refine ⟨fun w => NumberField.InfinitePlace.not_isReal_iff_isComplex.1 fun hr => ?_⟩
  obtain ⟨g, hg⟩ := ArtinGaloisProofs.zctctc.exists_fix π.K w.embedding (NumberField.InfinitePlace.isReal_iff.1 hr)
  exact hπ g hg
