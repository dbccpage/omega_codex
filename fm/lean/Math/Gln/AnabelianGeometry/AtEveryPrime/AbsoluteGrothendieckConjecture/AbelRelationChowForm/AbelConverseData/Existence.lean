import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.AbelConverseData.Existence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AbelRelationChowForm.AbelConverseData.DataAtLevel

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.Lv
open AbsoluteGrothendieck.L0
variable {p : ℕ} [Fact p.Prime]

theorem abelConverseData_of_level_atEveryPrime (hC : InCAtEveryPrime p) (hG : GaussFieldCocycleHypothesesAtEveryPrime p) (hR1 : LevelEtaRankOneAtEveryPrime p) (hDU : DerivationAgreementNormBound p) (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X)
    (z : PtAtEveryPrime M) (hF : M.IsFull) (hL : z.Level) (hA : AbPAtEveryPrime z) (XX : Finset z.G.CC) (hXX : z.Reps XX) :
    abelConverseData₂AtEveryPrime z XX := abel_asm_atEveryPrime hC hG hR1 hDU z hF hL hA XX hXX

theorem levelsExist_of_visiblePointsOnCurve_atEveryPrime (hC : InCAtEveryPrime p) (hG : GaussFieldCocycleHypothesesAtEveryPrime p) (hR1 : LevelEtaRankOneAtEveryPrime p) (hDU : DerivationAgreementNormBound p)
    (hread : ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M), M.IsFull → z.Level → AbPAtEveryPrime z → ∀ XX : Finset z.G.CC,
      z.Reps XX → abelConverseData₂AtEveryPrime z XX → visiblePointsOnCurveAtEveryPrime M z) : LevelPropertiesAtEveryPrime p := by
  intro X M z hF hL hA
  obtain ⟨XX, hXX⟩ := (hC.cl1 X M z).2.2.2.1
  exact hread X M z hF hL hA XX hXX (abelConverseData_of_level_atEveryPrime hC hG hR1 hDU X M z hF hL hA XX hXX)

end AbsoluteGrothendieck.PointsSpecialisationsForms.Lv
