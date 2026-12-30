import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Statement
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.TwistFamilies.Family
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.TwistFamilies.IdentityTheorem
namespace ArtinSoluble.P
variable (p : ℕ) [Fact p.Prime]

theorem P9_2_holds : P9_2 p := X.CohomologyInFamilies.Conn.p92 p

theorem padicPeriodTheoremForCharacter_holds : PadicPeriodTheoremForCharacter p := X.CohomologyInFamilies.twistFamily_successive_extensions p

end ArtinSoluble.P
