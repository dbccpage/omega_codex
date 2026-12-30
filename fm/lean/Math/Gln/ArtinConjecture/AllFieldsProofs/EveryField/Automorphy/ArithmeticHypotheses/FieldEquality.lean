import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.ArithmeticHypotheses.Statements
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.EfAuto
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
open ArtinSoluble ArtinSoluble.L

theorem ofField_inj (p : ℕ) [Fact p.Prime] {K L : DworkFamily.St.Fld} [NumberField K] [NumberField L]
    (h : LimitField.ofField p K = LimitField.ofField p L) : K = L := by
  have e : K.fixingSubgroup = L.fixingSubgroup := by
    ext σ
    obtain ⟨g, rfl⟩ := toAbsGaloisRat_surjective (p := p) σ
    exact (SetLike.ext_iff.1 h g)
  rw [← InfiniteGalois.fixedField_fixingSubgroup K, e, InfiniteGalois.fixedField_fixingSubgroup]

theorem fieldEq_holds : CohomologyComparison.FieldEq := fun p _ _ 𝔫 _ _ h =>
  ofField_inj p (𝔫.eq.symm.trans h)

end ArtinAllFieldsProofs.EfAuto
