import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.AdelicComparisonAllPrimes
set_option autoImplicit false
noncomputable section
open NumberField
namespace ArtinAllFieldsLemmas.FixedFieldTotallyComplex
open ArtinSoluble ArtinSoluble.Z

theorem le_of_fix {p : ℕ} [Fact p.Prime] (B : Base p) (K : IntermediateField ℚ Qb)
    (h : K.fixingSubgroup ≤ B.E) : ArtinAllFieldsProofs.Z.G.fieldE B ≤ K := by
  intro x hx
  rw [← InfiniteGalois.fixedField_fixingSubgroup K]
  rw [IntermediateField.mem_fixedField_iff] at hx ⊢
  exact fun g hg => hx g (h hg)

theorem totallyComplex {p : ℕ} [Fact p.Prime] (B : Base p) (K : IntermediateField ℚ Qb) [NumberField K]
    (h : K.fixingSubgroup ≤ B.E) : IsTotallyComplex K := by
  refine ⟨fun w => ?_⟩
  by_contra hw
  rw [InfinitePlace.not_isComplex_iff_isReal, InfinitePlace.isReal_iff] at hw
  obtain ⟨s, hs⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) Qb.toC
    (ComplexEmbedding.lift Qb w.embedding) (Subsingleton.elim _ _)
  let g : GQ := s.symm
  have hg : ∀ x, ComplexEmbedding.lift Qb w.embedding x = Qb.toC (g x) := fun x => (DFunLike.congr_fun hs x).symm
  have mem : g⁻¹ * Qb.conj * g ∈ K.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    apply g.injective
    apply Qb.toC.injective
    have e : starRingEnd ℂ (w.embedding ⟨x, hx⟩) = w.embedding ⟨x, hx⟩ :=
      DFunLike.congr_fun (ComplexEmbedding.isReal_iff.1 hw) (⟨x, hx⟩ : K)
    rw [← ComplexEmbedding.lift_algebraMap_apply Qb w.embedding] at e
    simp only [AlgEquiv.mul_apply]
    rw [show g (g⁻¹ (Qb.conj (g x))) = Qb.conj (g x) from g.apply_symm_apply _, Qb.toComplex_conj, ← hg]
    exact e
  have : B.E.toSubgroup.Normal := Subgroup.normal_of_index_eq_two B.index
  have := this.conj_mem _ (h mem) g
  exact B.imaginary (by simpa [mul_assoc] using this)

end ArtinAllFieldsLemmas.FixedFieldTotallyComplex

theorem ArtinAllFieldsProofs.Z.G.extensionOfBaseTotallyComplexAllPrimes_holds : ArtinAllFieldsProofs.Z.G.ExtensionOfBaseTotallyComplexAllPrimes := by
  unfold ArtinAllFieldsProofs.Z.G.ExtensionOfBaseTotallyComplexAllPrimes
  intro p _ B K _ h
  exact ⟨ArtinAllFieldsLemmas.FixedFieldTotallyComplex.le_of_fix B K h, ArtinAllFieldsLemmas.FixedFieldTotallyComplex.totallyComplex B K h⟩
