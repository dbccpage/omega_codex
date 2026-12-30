import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.AbelConverseData.DataAtLevel

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.Lv
open AbsoluteGrothendieck.L0
variable {p : ℕ} [Fact p.Prime]

theorem abelConverseData_of_level (hC : InC p) (hG : GaussFieldCocycleHypotheses p) (hR1 : LevelEtaRankOne p) (hDU : DerivationAgreementNormBound p) (X : Ctx p) (M : Mod X)
    (z : Pt M) (hF : M.IsFull) (hL : z.Level) (hA : AbP z) (XX : Finset z.G.CC) (hXX : z.Reps XX) :
    abelConverseData₂ z XX := abel_asm hC hG hR1 hDU z hF hL hA XX hXX

theorem levelsExist_of_visiblePointsOnCurve (hC : InC p) (hG : GaussFieldCocycleHypotheses p) (hR1 : LevelEtaRankOne p) (hDU : DerivationAgreementNormBound p)
    (hread : ∀ (X : Ctx p) (M : Mod X) (z : Pt M), M.IsFull → z.Level → AbP z → ∀ XX : Finset z.G.CC,
      z.Reps XX → abelConverseData₂ z XX → visiblePointsOnCurve M z) : LevelProperties p := by
  intro X M z hF hL hA
  obtain ⟨XX, hXX⟩ := (hC.cl1 X M z).2.2.2.1
  exact hread X M z hF hL hA XX hXX (abelConverseData_of_level hC hG hR1 hDU X M z hF hL hA XX hXX)

end AbsoluteGrothendieck.PointsSpecialisationsForms.Lv
