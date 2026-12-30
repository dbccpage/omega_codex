import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.PrimeDegreeExtensions

namespace GeneralLinearForms.Proofs₂.GaloisSolubleExtensionPrimeDegree

theorem main : GeneralLinearForms.WhittakerExponentBound.DegreeOneExtensionIsGalois := by
  intro K L _ _ _ h
  have hb : (⊥ : Subalgebra K L) = ⊤ := Subalgebra.bot_eq_top_of_finrank_eq_one h
  have hs : Function.Surjective (algebraMap K L) := Algebra.surjective_algebraMap_iff.2 hb.symm
  exact IsGalois.of_algEquiv
    (AlgEquiv.ofBijective (Algebra.ofId K L) ⟨(algebraMap K L).injective, hs⟩)

end GeneralLinearForms.Proofs₂.GaloisSolubleExtensionPrimeDegree
