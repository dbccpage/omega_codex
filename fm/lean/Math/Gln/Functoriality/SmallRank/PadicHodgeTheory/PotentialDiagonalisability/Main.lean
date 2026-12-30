import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.MainConclusions
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.IndependenceOfChoices
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.RegularFunctions
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UnramifiedQuotient
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves

open CharactersWithLocalConditions AutomorphyLiftingStatement TensorProductLifting

namespace LocalLiftingRing
theorem liftingRingHypotheses_of_laws {D : PH} (L : Laws D) (K : CrystallineQuotientRingExists D) : LiftingRingHypotheses D :=
  ⟨A.alg, goodLoc, tm, L, K, largeEx, connUnr (curve (funFam A.alg))⟩
theorem univ_exists (l n : ℕ) [Fact l.Prime] (E : Cf l) (k : Fld) (P : Ideal Zb) (ρb : Rep n (kl l))
    (fE : FiniteDimensional ℚ_[l] E) (fk : FiniteDimensional ℚ k) (hP : P.IsMaximal)
    (o : Over E (loc k P) ρb) : ∃ (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep n R.R), IsUniv E (loc k P) ρb R ρ :=
  univEx l n E _ ρb fE (goodLoc l k P Fact.out fk hP) o
theorem crit' {D : PH} (L : Laws D) (K : CrystallineQuotientRingExists D) : T.Crit D :=
  crit (funFam A.alg) goodLoc (liftingRingHypotheses_of_laws L K).si
theorem latticesConnectOverExtension_of_laws {D : PH} (L : Laws D) (K : CrystallineQuotientRingExists D) : T.LatticesConnectOverExtension D := latticesConnectOverExtension_of_laws₂ A.alg goodLoc L (liftingRingHypotheses_of_laws L K).si
theorem thorne' {D : PH} (L : Laws D) (K : CrystallineQuotientRingExists D) : T.ThorneConnectsRelationAgrees D := (liftingRingHypotheses_of_laws L K).thorne

theorem prop72 (h : GaloisComparison.Kummer) : T.LiftsConnectAwayFromEll := p72 h (curve (funFam A.alg)) (regAlg A.alg)

open MaassForm in
theorem final {D : PH} (L : Laws D) (K : CrystallineQuotientRingExists D) (X : TensorProductLifting.Model)
    (I : ∀ m h h2, HasConcreteFields D (X.W9 m h h2) (X.X m h h2)) (P : LiteratureHypotheses X)
    (A : SelbergRamanujanHypotheses.Assembled X.toModel) (O : AuxiliaryHypotheses X) :
    (Selberg ∧ Ramanujan) ∧ SelbergMod ∧ RamanujanMod :=
  final_of (liftingRingHypotheses_of_laws L K) (latticesConnectOverExtension_of_laws L K) (prop72 P.nt.kummer) X I P A O
end LocalLiftingRing
