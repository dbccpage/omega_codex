import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RestrictionSections.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RankOneDecomposition.Injectivity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RankOneDecomposition.Surjectivity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LogSubstitutionIsometryKey.SpectralNormBound

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RestrictionSections

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (P : discreteValuedGaloisData p Cp G)

theorem levelRestrictionInjective_thm (hp3 : 3 ≤ p) : levelRestrictionInjective P :=
  fun n x hx h0 => AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.ADec.eq_zero_of_levelRestriction_eq_zero P hp3 n x hx h0

theorem levelRestrictionSurjective_thm (hp3 : 3 ≤ p) : levelRestrictionSurjective P :=
  fun n g hg => AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.ADec.exists_levelRestriction_eq P hp3 n g hg

theorem levelRestrictionNormLower_thm (hp3 : 3 ≤ p) : levelRestrictionNormLower P :=
  fun n x hx => AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.snorm_le P hp3 (rankOneBase P).norm_p n x hx

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RestrictionSections
