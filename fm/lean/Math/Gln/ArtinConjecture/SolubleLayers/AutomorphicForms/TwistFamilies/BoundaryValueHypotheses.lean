import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.TwistFamilies.AnnulusRing.Main
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.ModPIsomorphism.Main
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CyclotomicTilt.OrderRaising
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CyclotomicTilt.Injectivity
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CyclotomicTilt.Surjectivity
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.AxSenTateTilt.Main
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CircleDescent.Main
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CyclotomicCharacter.Main
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.SeriesDivisibility.Iteration
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CircleDevissage.Main
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.ContinuousAction.Main
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CompletionSplitting.DirectSum
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.IntegralArtinLemma.FinitenessVariant
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamPeriods.LevelMapsAndLimit
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CoefficientLifting.Limit
import Gln.ArtinConjecture.GaloisFields.Algebra.AdicCompletion.CoefficientRing
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CompletionSplitting.Main
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.AnnulusLevelMaps.Main
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CyclotomicDescent.Splitting
import Gln.ArtinConjecture.GaloisFields.Algebra.AdicCompletion.TensorTorsionFree
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CyclotomicDescent.Stability
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CyclotomicDescent.InductiveStep
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.Strictness.Main
import Gln.ArtinConjecture.GaloisFields.Algebra.TorsionInjectivity.Main
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.NeumannSeries.Gluing
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CoefficientLifting.Lift
import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.Acyclicity.Openness
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CyclotomicDescent.Theta
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CyclotomicDescent.ComparisonTheorem
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CyclotomicDescent.Trace
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.IwasawaTwist
namespace ArtinSoluble.X.CohomologyInFamilies
variable (p : ℕ) [Fact p.Prime]

theorem split178 : ArtinGalois.CyclotomicTiltDescent.Split178b := ArtinGalois.CyclotomicTiltDescent.split178b_holds

theorem splitC : ArtinGalois.PadicHodgeTateDualityStatements.SplitC := ArtinGalois.PadicHodgeTateDualityStatements.splitC_holds

theorem lvl178 : ArtinGalois.PadicHodgeTateDualityStatements.Lvl178C := ArtinGalois.PadicHodgeTateDualityStatements.lvl178C_holds

open ArtinGalois.PadicHodgeTateDualityStatements ArtinGalois.CyclotomicTiltDescent in
theorem circ (h7 : 7 ≤ p) : @ArtinGalois.FrobeniusAnnulusCircle.Circ178 p _ :=
  have ast : GammaSubOneOrderInverseAllPrimes := fun q _ z a b γ m c d e => ⟨gammaSubOneRaisesOrderAllPrimes_holds q z a b γ m c d e, gammaSubOneInjectiveAllPrimes_holds q z a b γ m c d e, gammaSubOneBoundedInverseAllPrimes_holds q z a b γ m c d e⟩
  have stab := @stab178C_holds
  have del := iter178b_holds fun q _ => ⟨split178 (fun q _ => ⟨axSenTateSplitDivisibilityAllPrimes_holds q, stab q⟩) q, step178_holds (fun q _ => ⟨ast q, axSenTateSplitDivisibilityAllPrimes_holds q, stab q⟩) q, theta178C_holds q⟩
  desc178_holds (fun q _ => ⟨circleCohomologyKilledByXAllPrimes_holds q, ast q, glue178_holds (fun q _ => ⟨eps178C_holds q, fin178bC_holds q, del q, lift178C_holds q⟩) q, open178C_holds q⟩) p h7

theorem open178 : @ArtinGalois.FrobeniusAnnulusCircle.Open178 p _ := ArtinGalois.PadicHodgeTateDualityStatements.open178C_holds p

theorem annulusQuotModPIsoCircle_holds : ArtinGalois.AinfAnnulus.AnnulusQuotModPIsoCircle p := ArtinGalois.PadicHodgeTateDualityStatements.annulusQuotModPIsoCircleAllPrimes_holds p

open ArtinGalois.PadicHodgeTateDualityStatements ArtinGalois.TorVanishingStrictness in
theorem thm4 : ArtinGalois.AinfAnnulus.AnnulusCohomologyBound p := ArtinGalois.CircleBaseChangeModule.thm4j2_holds (fun q _ =>
  ⟨strictJ_holds torQC_holds qFactsC_holds q, contMultC_holds q, circAsmC_holds annulusXTorsionFreeCompleteAllPrimes_holds splitC sumC_holds q, circ q, open178 q, annulusQuotModPIsoCircle_holds q⟩) p

open ArtinGalois.AinfAnnulus ArtinSoluble.P PadicHodge Filter Topology in
theorem annulusCohomology_null (h7 : 7 ≤ p) {f n : ℕ} (f0 : 0 < f) (n0 : 0 < n) {zr : Roots p} {O : Type} [CommRing O] [Algebra (Polynomial ℤ_[p]) O] {ιO : O →+* Qp p}
    (L : IsLayer p O f n zr ιO) (fin : ∃ E : IntermediateField ℚ_[p] (Qp p), FiniteDimensional ℚ_[p] E ∧ ∀ x, x ∈ ιO.range ↔ x ∈ E ∧ ‖x‖ ≤ 1)
    {H : Subgroup (Γ p)} {d : ℕ} {ρ : Γ p → Matrix (Fin d) (Fin d) O} (hH : IsExt f H) (one : ρ 1 = 1) (mul : ∀ g ∈ H, ∀ h ∈ H, ρ (g * h) = ρ g * ρ h)
    (cts : ∀ k, ∀ g₀ ∈ H, ∀ᶠ g in 𝓝[(H : Set (Γ p))] g₀, ∀ i j, ρ g i j - ρ g₀ i j ∈ Ideal.span {PolynomialVariableImage p O} ^ k)
    (τ : ZMod f) {c : Γ p → Fin d → O} (hc : ArtinGalois.AinfAnnulus.IsCoc (PolynomialVariableImage p O) H (twistedMatrixAction p O ρ (cyclotomicTwistAtLevel p O n)) c) :
    (AnnulusCohomology.Null p O f n ιO H ρ τ c → KerExpStar H (ρU p O n ιO ρ) (idem p f τ) fun g => ιO ∘ c g) ∧
      ∀ σ, σ ≠ τ → ImExp H (ρU p O n ιO ρ) (idem p f σ) (fun g => ιO ∘ c g) → AnnulusCohomology.Null p O f n ιO H ρ τ c :=
  ⟨AnnulusRing.expStar L f0 (ArtinGalois.PadicHodgeTateDualityStatements.annulusLayerToBdRPlusOfLevelsLimit_holds lvl178 ArtinGalois.PadicHodgeTateDualityStatements.lim178C_holds p h7 f n zr O ιO L n0 (fin.imp fun _ h => ⟨h.1, fun o => ((h.2 _).1 ⟨o, rfl⟩).1⟩)), AnnulusRing.exp L fin h7 f0 n0 hH⟩

end ArtinSoluble.X.CohomologyInFamilies
