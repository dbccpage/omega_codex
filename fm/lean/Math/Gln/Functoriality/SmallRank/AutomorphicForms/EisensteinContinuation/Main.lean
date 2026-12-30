import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.ConstantTerms
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.CuspidalAdmissibility
open NumberField
namespace EisensteinContinuation
open SymplecticTransfer AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {M : Mps ψ n} {C : SemilocalMetaplecticCovers ψ n}
theorem inEis (m : SymplecticMeasureData F S0 n) (l : LeviMeasureData F S0 n) {ε : AdelicMetaplecticGroup C M → ℂ} (hn : 1 ≤ n) (hε : IsEps C M ε)
    (hm : InMeas m) (e2 : E2Siegel F S0) (hs : InSpecL l) (hb : InBddL l) : InEis ψ M C l ε :=
  inEis_of m l hn hε hm e2 hs hb (N.inAdmL hn hs hb)
end EisensteinContinuation
