import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.KummerCharacters.LinearFactors
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.KummerCharacters.RootChainCharacters
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.KummerCharacters.WeightOne
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.KummerCharacters.CharacterForms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.Statement

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.CurveKummerCharacters
open AbsoluteGrothendieck.CrossedProductTowers (algClosureRootOfUnity LogFormPullbackAt)
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.SecondMomentDistributions

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem kummerLinearFactors_holds_atEveryPrime : Kum_Cut_atEveryPrime p := by
  intro X A C
  have hE : C.T.toPre0AtEveryPrime.E = ⊤ := C.full
  choose rr hr0 hr using C.kum
  have h0 : ∀ j, rr j 0 ≠ 0 := fun j => (hr0 j) ▸ tower_x_sub_algebraMap_ne_zero_atEveryPrime C.T.toPre0AtEveryPrime (C.a j)
  have hfix : ∀ v j, geometricRingHomAtEveryPrime C.T.toPre0AtEveryPrime hE v (rr j 0) = rr j 0 := fun v j => by
    rw [hr0 j, map_sub, geometricRingHom_x_atEveryPrime, geometricRingHom_alg_atEveryPrime]
  obtain ⟨κ, hκ, hhom⟩ := exists_kummer_character_toZModPow_eq_kummerExponent_atEveryPrime C.T.toPre0AtEveryPrime hE rr h0 hr hfix
  obtain ⟨H, hH, hwt⟩ := kummer_character_weight_one₂_atEveryPrime C.T.toPre0AtEveryPrime hE rr h0 hr hfix κ hκ
  exact ⟨κ, hhom, ⟨H, hH, hwt⟩, fun j =>
    form_of_kummerCharacter_atEveryPrime C.T.toPre0AtEveryPrime hE C.V C.V_open (C.a j) (rr j) (hr0 j) (hr j) (fun v => κ v j) (hhom j) fun v k => hκ v j k⟩

end

end AbsoluteGrothendieck.CurveHodgeTateWeights.CurveKummerCharacters
