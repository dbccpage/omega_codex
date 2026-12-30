import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerTransfer.PairingTransferStatementKey
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerTransfer.TransferOfCharacterKey
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerFrobenius.GaloisLayerFinite

noncomputable section

namespace PadicSections
namespace G

open B

theorem key_transfer_norm_of_isOpen : KummerTransferEqNormCharacterOpen := by
  intro k L A _ _ _ _ _ l S hT z hz H hHo H₁ h1 hH₁o hN hfi h hy χ hχ n hn g y' hy'
  have : IsGalois L (twT k L A l S) := tower_isGalois₂ S
  have hl : l.Prime := hT.2.2.2.2.2.1
  have hz1 : IsPrimitiveRoot (z 1) l := by simpa using (hz 1).1
  have hζ : IsPrimitiveRoot (algebraMap L (twT k L A l S) (algebraMap k L (z 1))) l :=
    (hz1.map_of_injective (algebraMap k L).injective).map_of_injective
      (algebraMap L (twT k L A l S)).injective
  exact GaloisKeyTransferCosetRestriction.core h1 (Subgroup.isClosed_of_isOpen _ hHo) (Subgroup.isClosed_of_isOpen _ hH₁o)
    hN hl.ne_zero _ hζ (fun s => s.commutes _) h hy χ hχ n hn g y' hy'

end G
end PadicSections

end
