/- Case M. Coordinates and bounds are in seconds unless the name specifies
   another unit. The accompanying paper derives the optical bounds from the
   Schwarzschild metric. These checks consume outward-rounded endpoints. -/
set_option autoImplicit false

namespace Reunion.EncounterSchedule

structure Window where
  freshEarliest : Int
  latchLatest : Int

def crew : Window := ⟨1, 97⟩
def bob : Window := ⟨3, 103⟩

def radialGap : Int := 300
-- Across the two cabins the two optical-radius uncertainties total one second.
def flightLower : Int := radialGap - 1
def centreFlightUpper : Int := 313
def sourceLapseNum : Int := 49
def sourceLapseDen : Int := 50
def cameraLapseNum : Int := 24
def cameraLapseDen : Int := 25

/-- Upper rectangle for the centre-to-centre null integral:
    radialGap / (49/50)^2 < 313. The lower rectangle is radialGap. -/
theorem opticalBounds :
    0 < sourceLapseNum ∧ 0 < sourceLapseDen ∧
    radialGap * sourceLapseDen ^ 2 < centreFlightUpper * sourceLapseNum ^ 2 ∧
    flightLower = 299 := by decide

def arrivalMargin (fromWing toWing : Window) : Int :=
  fromWing.freshEarliest + flightLower - toWing.latchLatest

theorem bilateralMargins :
    arrivalMargin crew bob = 197 ∧ 0 < arrivalMargin crew bob ∧
    arrivalMargin bob crew = 205 ∧ 0 < arrivalMargin bob crew := by decide

/-- On the early-exposure control Bob can transmit by t = -259.
    His direct transmission arrives before even the crew measurement at t = 60. -/
theorem earlyExposureControl :
    -259 + centreFlightUpper < (60 : Int) ∧ (60 : Int) < crew.latchLatest := by decide

/-- A one-second forwarding allowance covers dispatch of each latched packet. -/
theorem commonFuture :
    bob.latchLatest + 1 + centreFlightUpper < 430 ∧ crew.latchLatest + 1 < 430 := by decide

/-- Source seconds and received seconds of the same 100-coordinate-second
    sequence. A total comparison error of 1/4 second preserves both gate signs. -/
theorem cameraGate :
    100 * sourceLapseNum = 98 * sourceLapseDen ∧
    100 * cameraLapseNum = 96 * cameraLapseDen ∧
    4 * (96 : Int) + 1 < 4 * 97 ∧ 4 * (97 : Int) < 4 * 98 - 1 := by decide

#print axioms opticalBounds
#print axioms bilateralMargins
#print axioms earlyExposureControl
#print axioms commonFuture
#print axioms cameraGate

end Reunion.EncounterSchedule
