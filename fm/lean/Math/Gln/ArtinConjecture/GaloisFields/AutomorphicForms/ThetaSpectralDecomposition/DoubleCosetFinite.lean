import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaSpectralDecomposition.Statement
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Gln.Functoriality.SmallRank.LFunctions.Asai.FlickerIntegral
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.ThetaSpectralExpansion

theorem hkFin : ArtinGaloisProofs.ThetaSpectralExpansion.HeckeDoubleCosetFinite := by
  intro k _ _ w N x
  have h := RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL (K := k) (v := w) (n := N)
  have hc : IsCompact ((RamanujanSelberg.KO w N : Subgroup (GL (Fin N) (w.adicCompletion k))) : Set (GL (Fin N) (w.adicCompletion k))) := by
    rw [h]; exact SymplecticTransfer.integralGLSubgroup_compact
  have ho : IsOpen ((RamanujanSelberg.KO w N : Subgroup (GL (Fin N) (w.adicCompletion k))) : Set (GL (Fin N) (w.adicCompletion k))) := by
    rw [h]; exact SymplecticTransfer.integralGLSubgroup_open
  exact CyclicBaseChange.A.DistinguishedPeriods.orbit_fin hc ho x

end ArtinGaloisProofs.ThetaSpectralExpansion
