import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.ResidueMap
import Gln.AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.Uniqueness
import Gln.AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.Existence
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueFieldFinite.Main
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.GenusPlacesStatements

noncomputable section

namespace PadicSections
namespace G

open B

variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]

def EmbeddingOnValuationRing (V : HPlace ka K)
    (ψ : letI := PlaceResidueAlgebra V; letI := ConstantsAlgebra₂ ka K;
      IsLocalRing.ResidueField V.1 →ₐ[ka] closureConstantSubfield ka K) : V.1 →+* closureConstantSubfield ka K :=
  letI := PlaceResidueAlgebra V
  letI := ConstantsAlgebra₂ ka K
  ψ.toRingHom.comp (IsLocalRing.residue V.1)

theorem residueEmbedding_h0 (V : HPlace ka K)
    (ψ : letI := PlaceResidueAlgebra V; letI := ConstantsAlgebra₂ ka K;
      IsLocalRing.ResidueField V.1 →ₐ[ka] closureConstantSubfield ka K) :
    ∀ a : V.1, V.1.valuation (a : K) < 1 → EmbeddingOnValuationRing V ψ a = 0 := by
  intro a ha
  have : IsLocalRing.residue V.1 a = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]; exact ha
  simp [EmbeddingOnValuationRing, this]

theorem residueEmbedding_hc (V : HPlace ka K)
    (ψ : letI := PlaceResidueAlgebra V; letI := ConstantsAlgebra₂ ka K;
      IsLocalRing.ResidueField V.1 →ₐ[ka] closureConstantSubfield ka K) :
    ∀ c : ka, ((EmbeddingOnValuationRing V ψ ⟨algebraMap ka K c, V.2.1 c⟩ : closureConstantSubfield ka K) : AlgebraicClosure K) =
      algebraMap ka (AlgebraicClosure K) c := by
  letI := PlaceResidueAlgebra V
  letI := ConstantsAlgebra₂ ka K
  intro c
  have : EmbeddingOnValuationRing V ψ ⟨algebraMap ka K c, V.2.1 c⟩ = ψ (algebraMap ka _ c) := rfl
  rw [this, ψ.commutes]
  rfl

def PlaceOfEmbedding₂ (hK : IsFunField ka K) (V : HPlace ka K)
    (ψ : letI := PlaceResidueAlgebra V; letI := ConstantsAlgebra₂ ka K;
      IsLocalRing.ResidueField V.1 →ₐ[ka] closureConstantSubfield ka K) : ValuationSubring (ConstantFieldCompositum₃ ka K) :=
  Classical.choose (constExtPlaceOfResidueMap_holds ka K hK V (EmbeddingOnValuationRing V ψ) (residueEmbedding_h0 V ψ) (residueEmbedding_hc V ψ))

theorem placeOfEmbedding₂_comap (hK : IsFunField ka K) (V : HPlace ka K)
    (ψ : letI := PlaceResidueAlgebra V; letI := ConstantsAlgebra₂ ka K;
      IsLocalRing.ResidueField V.1 →ₐ[ka] closureConstantSubfield ka K) :
    (PlaceOfEmbedding₂ hK V ψ).comap (algebraMap K (ConstantFieldCompositum₃ ka K)) = V.1 :=
  (Classical.choose_spec (constExtPlaceOfResidueMap_holds ka K hK V (EmbeddingOnValuationRing V ψ) (residueEmbedding_h0 V ψ)
    (residueEmbedding_hc V ψ))).1

theorem placeOfEmbedding₂_res (hK : IsFunField ka K) (V : HPlace ka K)
    (ψ : letI := PlaceResidueAlgebra V; letI := ConstantsAlgebra₂ ka K;
      IsLocalRing.ResidueField V.1 →ₐ[ka] closureConstantSubfield ka K) (a : V.1) :
    (PlaceOfEmbedding₂ hK V ψ).valuation (algebraMap K (ConstantFieldCompositum₃ ka K) a -
      ConstantInConstExt ka K (ψ (IsLocalRing.residue V.1 a))) < 1 :=
  (Classical.choose_spec (constExtPlaceOfResidueMap_holds ka K hK V (EmbeddingOnValuationRing V ψ) (residueEmbedding_h0 V ψ)
    (residueEmbedding_hc V ψ))).2 a

theorem placeOfEmbedding₂_iff (hK : IsFunField ka K) (V : HPlace ka K)
    (ψ : letI := PlaceResidueAlgebra V; letI := ConstantsAlgebra₂ ka K;
      IsLocalRing.ResidueField V.1 →ₐ[ka] closureConstantSubfield ka K) (a : V.1) (c : closureConstantSubfield ka K) :
    (PlaceOfEmbedding₂ hK V ψ).valuation (algebraMap K (ConstantFieldCompositum₃ ka K) a - ConstantInConstExt ka K c) < 1 ↔
      c = ψ (IsLocalRing.residue V.1 a) := by
  constructor
  · intro h; exact constant_eq_of_valuation_sub_lt_one _ _ _ _ h (placeOfEmbedding₂_res hK V ψ a)
  · rintro rfl; exact placeOfEmbedding₂_res hK V ψ a

end G
end PadicSections

end
