import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeCase.Free
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GeometricOrbitsMembers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Levels.Conclusion

namespace ProPGrothendieck.SO
theorem cor_mem : GeometricOrbitPadicMembers ∧ GeometricOrbitMarkedMembers ∧ M0M ∧ GeometricOrbitComplexMembers := ⟨geometricOrbitPadicMembers_of lp_cor.1 IR.if_head.1 IR.if_head.2, geometricOrbitMarkedMembers_of lp_cor.2 IR.levelConclusion_full.1 IR.levelConclusion_full.2, m0m_of mv_free.1 IR.SingleIrreducibleLayer.full_b.1 IR.SingleIrreducibleLayer.full_b.2.1, geometricOrbitComplexMembers_of mv_free.2 IR.SingleIrreducibleLayer.full_head.1 IR.SingleIrreducibleLayer.full_b.2.2⟩
end ProPGrothendieck.SO
