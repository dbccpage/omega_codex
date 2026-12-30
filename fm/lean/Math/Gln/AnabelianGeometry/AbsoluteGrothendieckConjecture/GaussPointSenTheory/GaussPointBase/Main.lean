import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.GaussPointBase.GaussField
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.GaussPointBase.CompletedAlgebraicClosure
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.GaussPointBase.Embedding
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.GaussPointBase.Base
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.GaussPointBase.Base.TotallyRamified
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.GaussPointBase.Base.FiniteGaloisGroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.GaussPointBase.Base.Bounds
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.GaussPointBase.Base.ResidueFieldClosed

namespace AbsoluteGrothendieck.GaussPointSenTheory.G

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.GaussPointSenTheory.Stmt

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem pkg_exists (d : ℕ) : Nonempty (gaussFieldModel p d) := by
  obtain ⟨Ga⟩ := gauss_exists (completedMaxUnramified p) d
  obtain ⟨Cl⟩ := nonempty_completedAlgClosure p Ga.H
  obtain ⟨Io⟩ := nonempty_equivariantPadicComplexEmbedding Cl Ga.iK Ga.baseEmbedding_norm (gaussField_mem_fieldRange_of_isAlgebraic p Ga)
  exact ⟨⟨Ga, Cl, Io, gaussField_mem_fieldRange_of_isAlgebraic p Ga⟩⟩

theorem existsGaussPointBase_holds : ExistsGaussPointBase := by
  intro p _ _ d e act c up hHT hNo
  obtain ⟨P⟩ := pkg_exists (p := p) d
  have hC : ∀ y : P.Cl.F.Cp, IsAlgebraic ((completedMaxUnramified p).map P.PadicComplexEmbeddingPart.io) y → y ∈ P.PadicComplexEmbeddingPart.io.fieldRange :=
    fun y hy => embeddedPadicComplex_alg P (isAlgebraic_subfield_mono (embeddedBaseField_le_C P) hy)
  have hT : finiteExtTotallyRamified P := fun E hE => finite_extension_totally_ramified_of_isometry P.PadicComplexEmbeddingPart.io P.PadicComplexEmbeddingPart.io_norm hC E hE
  have hG : finiteGaloisGroupsFromGroup P := fun L hL hGal e =>
    galois_exists_smul_eq_algEquiv_completedMaxUnramified P.PadicComplexEmbeddingPart.io P.PadicComplexEmbeddingPart.res P.PadicComplexEmbeddingPart.res_onto P.PadicComplexEmbeddingPart.padicComplexEmbeddingEquivariant hC L hL hGal e
  have hR : embeddedResidueFieldAlgClosed P := fun P0 hm hd hc => exists_norm_aeval_lt_one_of_monic P.PadicComplexEmbeddingPart.io P.PadicComplexEmbeddingPart.io_norm P0 hm hd hc
  have hB : coordinateNormBounds c up := exists_norm_bounds_of_jointly_injective c up hHT.2.2.1 hHT.2.2.2.1 hHT.2.2.2.2.1
  obtain ⟨N, hN⟩ := exists_gaussBase_dominated P hT hG hR hHT hB
  exact ⟨P.Cl.F, gaussBaseOfModel P hT hG hR hHT N, gaussBaseLiesOver P hT hG hR hHT N,
    norm_gaussBaseOfModel_ta P hT hG hR hHT N, gaussBaseOfModel_W4Norm P hT hG hR hHT hB hNo N hN, hN,
    gaussBaseOfModel_taAreMonomialVariables P hT hG hR hHT N⟩

end

end AbsoluteGrothendieck.GaussPointSenTheory.G
