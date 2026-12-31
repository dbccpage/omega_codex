import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MattuckTheorem.FromDivisibility
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MattuckTheorem.NumberFields.PadicClosure
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PicardTorsionPairing.TorsionPoints.CharZeroCountTheorem

namespace AbsoluteGrothendieck.CurvePlaceCharts
open AbsoluteGrothendieck.CurvePicardCorrespondences

theorem descentTheorem_holds₃ : DescentTheorem := descentTheorem_of_divisible_of_torsionCard PicTorsionPairing.picZeroDivisibleCharZero_holds PicTorsionPairing.picZeroTorsionCountCharZero_holds

theorem mattuck_theorem : Mat := mattuck_numberField_of_descentTheorem descentTheorem_holds₃

theorem mattuck_theorem_picZero : PicZeroTheorems.MattuckTheoremHenselisation := fun k _ _ q _ j l h1 h2 Γ X ρ hM => by
  obtain ⟨U, u1, u2, S, u3⟩ := mattuck_theorem k q j l h1 h2 Γ X ρ hM
  exact ⟨⊤, U, isOpen_univ, fun x hx γ _ => u1 x hx γ, u2, S, fun x hx => u3 x fun γ => hx γ trivial⟩

theorem mattuck_theorem_padicClosure : CurveSpreadingOut.MattuckTheoremPadic := mattuck_padicClosure_of_descentTheorem descentTheorem_holds₃

end AbsoluteGrothendieck.CurvePlaceCharts
