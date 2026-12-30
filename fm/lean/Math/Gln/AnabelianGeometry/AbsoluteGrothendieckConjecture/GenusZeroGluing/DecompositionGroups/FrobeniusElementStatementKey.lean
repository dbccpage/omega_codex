import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.DecompositionGroups.EmbeddingImage

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Imm)
open NumberField IsDedekindDomain
noncomputable section
set_option autoImplicit false

def dn_Key_Cut : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : HeightOneSpectrum (𝓞 k))
  (K : Type) [Field K] [Algebra k K] (w : Valuation K (WithZero (Multiplicative ℤ)))
  (Ω : Type) [Field Ω] [Algebra K Ω] (ι : Kb k →+* Ω), Imm v K w → IsEmbeddingOverBase K ι →
  ∀ (L : IntermediateField k (Kb k)) [FiniteDimensional k L] [IsGalois k L] [NumberField L],
    ∃ Q : Ideal (𝓞 L), Q.IsPrime ∧ Q.under (𝓞 k) = v.asIdeal ∧ ∃ δ ∈ EmbeddingDecompositionGroup K ι,
      (galRestrict (𝓞 k) k L (𝓞 L) (AlgEquiv.restrictNormalHom L δ)).toAlgHom.IsArithFrobAt Q

end
end AbsoluteGrothendieck.GenusZeroProLGluing
