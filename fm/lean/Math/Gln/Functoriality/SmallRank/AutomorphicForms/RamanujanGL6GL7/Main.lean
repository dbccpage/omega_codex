import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanGL6GL7.AbstractStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanGL6GL7.PowerSumInequality
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanGL6GL7.PureCaseMultisets
import Gln.Functoriality.SmallRank.LFunctions.LandauSiegelZeros.PhragmenLindelof
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanGL6GL7.TwoLevelExponent
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanGL6GL7.CuspFormStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanGL6GL7.RankinSelberg
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanGL6GL7.Ramanujan
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Main
import Gln.Functoriality.SmallRank.LFunctions.Asai.TensorProductMain
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanGL6GL7.TemperednessLemmas
import Gln.Functoriality.SmallRank.Statements.Ramanujan.SolubleAndSelfTwist
import Gln.Functoriality.SmallRank.LFunctions.Asai.DichotomyMeans
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanExtensions.ArchimedeanEmbedding
import Gln.Functoriality.SmallRank.Assembly.SolubleTransfers.ArtinAndTensorProducts
import Gln.Functoriality.SmallRank.Assembly.CuspForms.Main
import Gln.Functoriality.SmallRank.LFunctions.LandauSiegelZeros.Analysis
import Gln.Functoriality.SmallRank.AutomorphicForms.SatoTate.PrimeNumberTheorems
import Gln.Functoriality.SmallRank.LFunctions.LandauSiegelZeros.DualFunctionSupport
import Gln.Functoriality.SmallRank.LFunctions.LandauSiegelZeros.GammaFactorShape
import Gln.Functoriality.SmallRank.LFunctions.LandauSiegelZeros.CongruenceSubgroups
import Gln.Functoriality.SmallRank.LFunctions.LandauSiegelZeros.GlobalStatement
import Gln.Functoriality.SmallRank.LFunctions.LandauSiegelZeros.ArchimedeanShift
import Gln.Functoriality.SmallRank.LFunctions.Asai.DualsAndTwists
import Gln.Functoriality.SmallRank.LFunctions.LandauSiegelZeros.NineEulerProducts
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.SquareIntegrableCoefficients
section
namespace CyclicBaseChange
namespace RamanujanGL6
theorem mA : MeanA := meanA ordC (ordI ordC) jM
theorem mB : MeanB := meanB ordC (ordI ordC) jM
theorem tR : TopR := topR meanC mA p7
theorem c6 : AbstractTemperednessRankSix := abstractTemperednessRankSix_of (shape tR) (noPure meanC mA mB div3 (p4 z4) (p5 z4) (str6 ordC meanC mA tR))
theorem c7 : AbstractTemperednessRankSeven := abstractTemperednessRankSeven_of meanC mA mB p7 (shape tR) (str7 meanC mA p7 tR)
theorem bcw : TotallyRealFunctoriality.WeakBaseChangeRealOrCM := (LocalLanglandsCorrespondence.LocalLanglandsMain.op LocalLanglandsCorrespondence.Top.coh).bcW
theorem sys : SysEx := sysEx Top.inn TotallyRealFunctoriality.v4 (rankinSelbergRegularity_holds Top.inn) (asaiRegularity_of_weakBaseChange Top.inn AutomorphicTensorProduct.fl bcw (A.asF' Top.inn)) Top.tGx Top.sh0 Top.sh Top.exE
theorem k6' : K6 := k6 Top.inn sys c6 Top.bdDn Top.t4S
theorem k7' : K7 := k7 Top.inn bcw A.dual_cusp_form_properties sys c6 c7 Top.bdDn Top.t4S
end RamanujanGL6
theorem ramanujanRankLeSix₂ : RamanujanRankLeSix := RamanujanGL6.ramanujanRankLeSix_of_model model RamanujanGL6.k6'
theorem ramanujanEssentiallySelfDualGL7₂ : RamanujanEssentiallySelfDualGL7 := RamanujanGL6.ramanujanEssentiallySelfDualGL7_of_model model RamanujanGL6.k7'
end CyclicBaseChange
end
section
open NumberField Filter
namespace CyclicBaseChange
namespace SymSquareTwistedExteriorOrders
open A A.AsaiPoleEmbedding
theorem asF : TwistedAsaiOrdersAnyBase :=
  twistedAsaiOrdersAnyBase_of Top.inn (asaiPoleAnyBase_of_flicker_distinction embAll (globP dominatedFamilyContinuation_holds) (dist hkE)) (unramifiedHeckeExtensionAnyBase_of embAll (SolubleTowers.extC SolubleTowers.extA)) (splitStrongMultiplicityOneAnyBase_of (SolubleTowers.splitC Top.inn))
end SymSquareTwistedExteriorOrders
open SymSquareTwistedExteriorOrders in
theorem temperedAERankSixSeven : TemperedAERankLeSixOrSevenWithCharacter := fun K _ ad π H => t4A K ad π (tempered_almost_everywhere Top.inn A.dual_cusp_form_properties RamanujanGL6.c6 RamanujanGL6.c7
  (up Top.inn SolubleTowers.twF SolubleTowers.M.bct SolubleTowers.M.tpt (fun _ _ _ a t => unitaryPairLiesInSystem_of_symExtSquareOrders Top.inn (RamanujanGL6.rankinSelbergRegularity_holds Top.inn) Top.sh0 Top.sh t
    (quad Top.inn AutomorphicTensorProduct.fl asF SolubleTowers.M.qe SolubleTowers.cmp SolubleTowers.twF SolubleTowers.M.ac a)) ad) π H)
theorem ram67Sol : RamanujanLowRankSolubleSubfield := by
  intro F K L _ _ _ _ _ _ _ _ _ _ _ _ hs f hf
  obtain ⟨f₀, k, l, _, tr, _, ⟨σ⟩, a, b, st⟩ := RamanujanSelberg.mod.2 F K L hs
  obtain ⟨pl, -, hd, -⟩ := RamanujanSelberg.ClauseTransportFieldIso.setup RamanujanSelberg.tr σ
  have M : ∀ g : RamanujanSelberg.Form K, ∃ x : AutomorphicRepresentationsGL.UC k, x.1.1 = g.n ∧ (∀ v a, RamanujanSelberg.Sat v g.φ a → AutomorphicTensorProduct.satI {TotallyRealFunctoriality.ofUnitaryCusp x} (pl v) = a) ∧
      (TotallyRealAndCMFunctoriality.Tempered x → g.Tempered) := fun g => by
    obtain ⟨π, hn, hS, -, -, ht⟩ := RamanujanSelberg.dnF K g
    obtain ⟨x, r⟩ := hd π
    refine ⟨x, r.hn.trans hn, fun v a h => ?_, fun T => ht (RamanujanSelberg.ClauseTransportFieldIso.temperedCondition_of_rel r ((RamanujanSelberg.b3 RamanujanSelberg.parU RamanujanSelberg.jacB).1 k x T))⟩
    exact (RamanujanGL6.CuspFormSystem.satake_singleton₄ (TotallyRealFunctoriality.ofUnitaryCusp x) _).trans ((r.hsat v (hS v a h).1).trans (hS v a h).2)
  obtain ⟨x, hn, hS, ht⟩ := M f
  refine ht (temperedAERankSixSeven k ⟨f₀, l, inferInstance, tr, a, b, st⟩ x (hf.imp (hn ▸ ·) fun ⟨r, χ, r1, e⟩ => ⟨hn.trans r, ?_⟩))
  obtain ⟨y, yn, yS, -⟩ := M χ
  refine ⟨y, yn.trans r1, ?_⟩
  filter_upwards [pl.symm.injective.tendsto_cofinite.eventually e] with w h
  obtain ⟨t, c, h1, h2, h3⟩ := h
  have x1 := hS _ t h1
  have x2 := yS _ _ h2
  rw [Equiv.apply_symm_apply] at x1 x2
  exact ⟨c, x2, by rw [x1]; exact h3⟩
end CyclicBaseChange
end
section
namespace CyclicBaseChange
namespace L
theorem lc : CuspidalClassCharacterExponents := locC gamF ordB lvlN
theorem lp : CuspidalPairExponentBound := locP gamF ordB lvlA (lvlL ordB) lvlN lc
theorem ls : GenericFixedVectorLevelBound := locS gamF ordB lvlA (lvlL ordB) lvlN lc
theorem lx : CuspidalTripleLevelBound := locX gamF ordB lvlA (lvlL ordB) lvlN lc
theorem cb : ConductorControlBasic := conductorControlBasic_of Top.inn ls lc
theorem pb : LeftRightLineBound := pB (fE0 Top.inn) (arR Top.inn Top.o2.mb) (fiR Top.inn gamF lp)
theorem pk : Pick := pick Top.inn (A.tensorProductExists_of_hypotheses A.op) A.ip' A.dual_cusp_form_properties A.plK' A.meanB lx cb (rSF Top.inn)
theorem auxiliaryCondition_holds : NSk := nSk Top.inn (core jensen_statement_holds pL) eul zB pb (rSF Top.inn) cb pk disc
end L
theorem noSiegelThm : NoSiegel := L.noSiegel L.auxiliaryCondition_holds
theorem noSiegel6Thm : NoSiegelZeroRankLeSix := L.noSiegel6 noSiegelThm ramanujanRankLeSix₂
end CyclicBaseChange
end
