import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.FontaineLaffailleStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.TameLiftingRings.SemisimpleRanks
import Gln.Functoriality.SmallRank.GaloisRepresentations.TameLiftingRings.PrimitiveElements

namespace TameTaylorWilesSystems.TameRingJordanTypes
theorem chiRk : ChiRk := fun K _ a s n c σ hc hχ hσ I => TameTaylorWilesSystems.Tc.chiRk K a s n c σ hc hχ hσ I
theorem galoisStableZariskiDensity₂ : GaloisStableZariskiDensity := fun _ _ E R Z _ hZ c hc => TameTaylorWilesSystems.Tc.vanishes_on_closure_of_galoisStable E R Z hZ c hc
end TameTaylorWilesSystems.TameRingJordanTypes
