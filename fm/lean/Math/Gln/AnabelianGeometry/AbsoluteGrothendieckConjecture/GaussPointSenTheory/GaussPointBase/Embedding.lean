import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.GaussPointBase.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.GaussPointBase.Embedding.GaloisRestrictionSurjective

namespace AbsoluteGrothendieck.GaussPointSenTheory.G

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.GaussPointSenTheory.Stmt

noncomputable section

variable {p : ℕ} [Fact p.Prime] {H : Type} [NontriviallyNormedField H]

theorem nonempty_equivariantPadicComplexEmbedding [IsUltrametricDist H] [CompleteSpace H] [CharZero H]
    (Cl : CompletedAlgClosure p H) (iK : completedMaxUnramified p →+* H) (hiK : ∀ x, ‖iK x‖ = ‖x‖)
    (hreg : ∀ x : H, IsAlgebraic iK.fieldRange x → x ∈ iK.fieldRange) :
    Nonempty (EquivariantPadicComplexEmbedding Cl iK) :=
  ⟨{ io := padicComplexEmbedding Cl hiK
     io_norm := padicComplexEmbedding_norm Cl hiK
     embeddingCompletedMaxUnramified := padicComplexEmbedding_K Cl hiK
     res := galoisRestrictionHom Cl iK
     res_cont := galoisRestrictionHom_cont Cl iK
     res_onto := c_onto Cl hiK hreg
     padicComplexEmbeddingEquivariant := b_equiv Cl hiK }⟩

end

end AbsoluteGrothendieck.GaussPointSenTheory.G
