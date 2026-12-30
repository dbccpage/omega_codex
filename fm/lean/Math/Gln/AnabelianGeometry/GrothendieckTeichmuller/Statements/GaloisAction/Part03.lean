import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Algebra
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GrothendieckTeichmuller.Properties

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Polynomial

def galoisActionStatement1 : Prop := Cov → C1
def galoisActionStatement2 : Prop := ConfigurationFact → GaloisTopologyFact1
def fillingImplication : Prop := FillingPointsSurjective → TwistsAndCuspLoopsSingleClass → FillingStatement
def finiteFillingImplication : Prop := FillingPointsSurjective → FiniteFillingStatement
def galoisActionStatement3 : Prop := Fr → GaloisAlgebraFact1
def galoisActionAuxiliaryImplication : Prop := SimpleRootsCovering → SeparableRootCover
def turnsConjugateImplication : Prop := TwistsAndCuspLoopsSingleClass → TurnsConjugate
def galoisActionStatement4 : Prop := ContinuousNormalForm → RingMapStatement
def galoisActionStatement5 : Prop := ConfigurationFact → ContinuousNormalForm → V0 → V2

theorem all_of (hRE : NonPolarizableAndCovers.RiemannExistenceTheorem) (hB : Base)
    (hV0 : V0) (hC2 : C2) (hC3 : C3) (hR4 : R4) (hV4 : V4) (hPWE : GaloisTopologyFact2)
    (hARC : ArcOverCircle) (hLIM : GaloisActionLimitStatement) (hX1 : X1) (hTN1 : TurnIsCircleImage) (hDIS : GaloisTopologyFact3) (hEXT : FieldIsoExtension)
    (hAV : AV) (hRNG : FunctionRingStatement) (hDEN : AlgebraicPointsDense) (hBumpFunctionExistence : BumpFunctionExistence) (hEXD : ContinuousRootExtension) (hPER : GaloisAlgebraFact5)
    (hPWA : GaloisAlgebraFact6) (hTRN : GaloisAlgebraStatementA) (hVAL : ValuationStatement₂) (hCNJ : ConjugacyStatement) (hFreeFundamentalGroup : FreeFundamentalGroup) (hBY1 : BelyiStep1)
    (hBY2 : BelyiStep2) (hFIX : GaloisFixedStatement) (hGF : FixedElementIsPolynomialQuotient) (kC1 : galoisActionStatement1) (kNL : galoisActionStatement2) (obj544 : fillingImplication)
    (obj545 : finiteFillingImplication) (kFG : galoisActionStatement3) (obj557 : galoisActionAuxiliaryImplication) (kTN2 : turnsConjugateImplication) (kHM : galoisActionStatement4) (kV2 : galoisActionStatement5)
    (kR0 : galoisTopologyStatement1) (kR1 : galoisTopologyStatement2) (kR2 : lR2) (kR3 : galoisTopologyStatement3) (kG1 : galoisExistsUniqueImplication) (kG2 : galoisTopologyStatement4)
    (kG3 : galoisTopologyStatement5) (kG4 : galoisTopologyStatement6) (kG5 : galoisTopologyStatement7) (kV1 : galoisTopologyStatement8) (kV3 : galoisTopologyStatement9) (kL1 : lL1)
    (kL2 : lL2) (obj556 : rotationImplication) (kCU : galoisTopologyStatement10) (kTN3 : turnStatementImplication) (obj560 : systemImplication) (obj561 : galoisTopologyImplication)
    (kGAL : galoisActionConclusion) (obj549 : invarianceImplication) (obj555 : pullbackImplication) (obj553 : fibreMapExtendsOfInputs) (obj554 : normalityImplication) (obj558 : separationImplication)
    (obj547 : galoisIdentityImplication) (obj559 : specializationImplication) (obj543 : descentOfInputs) (kAC1 : actionFirstImplication) (kAC2 : actionSecondImplication) (kAC3 : actionThirdImplication)
    (kAC4 : actionFourthImplication) (kAC5 : actionFifthImplication) (kAC6 : actionSixthImplication) (kPI : galoisAlgebraStatement1) (obj542 : cofinalityImplication) (kIN : lIN)
    (kIN0 : invarianceBaseLemma) (obj551 : kernelOfInputs) (kKUM : kummerOfInputs) (obj548 : independenceImplication) (kTR1 : lTR1) (obj562 : galoisAuxiliaryImplication)
    (kJO1 : joinFirstImplication) (kJO2 : joinSecondImplication) (kJO3 : joinThirdImplication) (kJO4 : joinFourthImplication) (obj550 : joinImplication) (kBY : galoisAlgebraStatement2)
    (kBE0 : baseBelyiImplication) (belyiObj541 : belyiImplication) :
    GaloisActionStatement ∧ JoinStep ∧ BelyiStep := by
  have hC1 := kC1 hB.cv
  have hNL := kNL hB.cn
  have hFILL := obj544 hB.fi hB.on
  have hFiniteFillingStatement := obj545 hB.fi
  have hFG := kFG hB.fr
  have hRTC := obj557 hB.ro
  have hTN2 := kTN2 hB.on
  have hHM := kHM hB.nf
  have hV2 := kV2 hB.cn hB.nf hV0
  have hR0 := kR0 hRE
  have hR1 := kR1 hRE
  have hR2 := kR2 hRE
  have hR3 := kR3 hR1
  have hG1 := kG1 hC1 hC2 hC3 hR2 hR3 hR4
  have hG2 := kG2 hC1 hG1
  have hG3 := kG3 hC1 hC2 hR1 hR2 hR3 hG1
  have hG4 := kG4 hC1 hG1
  have hG5 := kG5 hR1
  have hV1 := kV1 hV0
  have hV3 := kV3 hR0
  have hL1 := kL1 hR0 hV1 hV4 hG2 hG3 hG4
  have hL2 := kL2 hV1 hV2 hV3 hV4 hG2 hG3 hG4 hL1
  have hROT := obj556 hFILL hPWE hARC
  have hCU := kCU hL1 hPWE hARC hROT hLIM hX1
  have hTN3 := kTN3 hV2 hL1 hX1 hCU hTN1 hTN2
  have hSYS := obj560 hV2 hTN3
  have hTRG := obj561 hL1 hR2 hRTC hDIS
  have hGAL := kGAL hL2 hX1 hSYS hEXT hTRG
  have hINV := obj549 hAV
  have hPUL := obj555 hAV
  have hFibreMapExtendsToCovers := obj553 hC1
  have hNRM := obj554 hNL hR0 hV1
  have hSEP := obj558 hR1 hV1 hRNG
  have hIDP := obj547 hC1 hC2 hFILL
  have hSPE := obj559 hDEN
  have hyp127 := obj543 hC1 hC2 hNL hFG hBumpFunctionExistence hFibreMapExtendsToCovers hRTC hNRM hSEP hEXD hSPE hPER
  have hAC1 := kAC1 hPUL hC1 hC2 hNL hNRM hRNG hAV
  have hAC2 := kAC2 hC1 hC3 hNL hyp127 hAV
  have hAC3 := kAC3 hC1
  have hAC4 := kAC4 hC1 hC2
  have hAC5 := kAC5 hC1 hC2 hIDP hRNG hAV
  have hAC6 := kAC6 hC1 hR2 hL1 hRNG
  have hPI := kPI hINV hC1 hC3 hNL hyp127 hAV hAC1 hAC2 hAC3 hAC4 hAC5
  have hCOF := obj542 hC1 hRTC hDIS hAV
  have hIN := kIN hINV hPWA hPWE hROT hLIM hX1 hAV hTRN hAC1 hAC2 hAC3 hAC4
  have hIN0 := kIN0 hINV hAV hAC1 hAC2 hAC3
  have hKER := obj551 hX1 hAV hPI hCOF hTRN hVAL hCNJ hFiniteFillingStatement hIN hIN0
  have hKUM := kKUM hC1 hRTC hAV
  have hyp186 := obj548 hINV hAV hAC1 hAC2 hAC3 hAC6
  have hTR1 := kTR1 hPUL hC1 hC2 hC3 hNL hFILL hHM hR2 hL1 hRTC hNRM hRNG hyp127 hAV
  have hTRU := obj562 hNL hHM hLIM hTR1
  have hJO1 := kJO1 hNL hFreeFundamentalGroup hAV hPI
  have hJO2 := kJO2 hFreeFundamentalGroup hAV hyp186
  have hJO3 := kJO3 hFreeFundamentalGroup hX1 hVAL hCNJ hIN hKUM
  have hJO4 := kJO4 hFreeFundamentalGroup hV1 hV4 hG5 hKER hJO2 hJO3
  have hJoinStep := obj550 hFreeFundamentalGroup hHM hEXT hL1 hTRU hJO1 hJO2 hJO4
  have hBY := kBY hBY1 hBY2
  have hBE0 := kBE0 hAV hBY hFIX hGF
  have hBEL := belyiObj541 hBE0
  exact ⟨hGAL, hJoinStep, hBEL⟩

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
