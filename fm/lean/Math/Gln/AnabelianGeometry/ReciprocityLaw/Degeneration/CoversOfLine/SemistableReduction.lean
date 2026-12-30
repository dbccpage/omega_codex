import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.CoversOfLine.Skeleton
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.CoversOfLine.Residue
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.CoversOfLine.Disc
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.CoversOfLine.Annulus
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.CoversOfLine.MaximumPrinciple
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.CoversOfLine.ZariskiConnectedness

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration
open Line

theorem lineSkeleton : LineSkeleton :=
  lineSkeleton_of residueCovers (discCovers_of maximumPrinciple) (annulusCovers_of maximumPrinciple)
    connectedness

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration
