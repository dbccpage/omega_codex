import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.PerfectnessStatement
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties

namespace PadicSections
namespace V

open B

def WeilPairingPerfectPrimeLevel : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (l : ℕ), l.Prime → (l : k) ≠ 0 →
  (∀ (F : Type) [Field F] [Algebra k F], IsFunField k F → ∀ z : PicardZero k F, ∃ w : PicardZero k F, l • w = z) →
  ∀ (F : Type) [Field F] [Algebra k F], IsFunField k F → ∀ e : PicardZero k F → PicardZero k F → k,
    IsWeilPairingOfLevel l e → ∀ x : PicardZero k F, l • x = 0 → x ≠ 0 → ∃ y : PicardZero k F, l • y = 0 ∧ e x y ≠ 1

def WeilPairingPerfectOfPrimeLevels : Prop :=
  CurveBasicProperties.{0} → WeilPairingPerfectPrimeLevel → Pic0DivisiblePrimeToChar.{0} → DivisorMovingLemma₂.{0} → WeilPairingExists₂.{0} → WeilPairingLevelCompat.{0} →
    WeilPairingPerfect₂.{0}

theorem pairingPerfectConstExt_of_weilPairingPerfect (h : WeilPairingPerfect₂.{0}) : WeilPairingPerfectConstExt.{0} := by
  intro k F K F' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF' _ N hN hNk e he x hx hx0
  have hNK : (N : K) ≠ 0 := by
    intro h0
    apply hNk
    have : algebraMap k K (N : k) = 0 := by simpa using h0
    exact (algebraMap k K).injective (by simpa using this)
  exact h K F' hF' N hN hNK e he x hx hx0

end V
end PadicSections
