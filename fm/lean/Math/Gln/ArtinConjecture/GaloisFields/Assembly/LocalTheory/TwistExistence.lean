import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.SystemExistence
import Gln.ArtinConjecture.GaloisFields.Assembly.InducedRepresentations.InducedFromBorel
import Gln.ArtinConjecture.GaloisFields.LFunctions.InducedDatumComparison.TwistExistence
import Gln.ArtinConjecture.GaloisFields.LFunctions.ArtinDedekind.TrivialCharacter
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Twists.Existence
set_option autoImplicit false
open NumberField
noncomputable section

namespace ArtinGaloisProofs.a12_small
open ArtinGalois.AsaiFamilyMasses

theorem p8_all (hz : P8zero) (hs : P8step) (A : Ana) : ∀ R r, r ≤ R → P8 R r := by
  intro R r
  induction r with
  | zero => intro _; exact hz A R
  | succ r ih => intro h; exact hs A R r (by omega) (ih (by omega))

theorem primeRankSupercuspidalTowerBound_of_Z (h : FamilyMassTheoremExplicit) : ArtinGalois.PW.PrimeRankSupercuspidalTowerBound := fun k k' L K _ _ _ _ hS T hb A hA => by
  obtain ⟨C₁, h1, C₀, h0, H⟩ := h k k' L K hS T hb A hA
  refine ⟨C₁, h1, C₀, h0, fun C hC => ?_⟩
  obtain ⟨N₀, H⟩ := H C hC
  refine ⟨N₀, fun n hn => ?_⟩
  obtain ⟨g₀, H⟩ := H n hn
  refine ⟨g₀, fun Tw gc a b => ?_⟩
  obtain ⟨D, x, y, -⟩ := H Tw gc a b
  exact ⟨D, x, y⟩

theorem a42_all (h : ∀ R r, r ≤ R → P8 R r) : ∀ r, AsaiGrowthBoundOfRank r := by
  intro r
  have hr := h r r le_rfl
  unfold P8 ForallTwistData at hr
  unfold AsaiGrowthBoundOfRank ForallTwistData
  intro k _ _ k' L K _ _ hS T gc hb
  exact (hr k k' L K hS T gc hb).1

end ArtinGaloisProofs.a12_small

theorem ArtinGalois.BaseChangeLemmaOfInputs.nP8zero_holds : ArtinGalois.BaseChangeLemmaOfInputs.TestPolynomialZeroCase := by
  unfold ArtinGalois.BaseChangeLemmaOfInputs.TestPolynomialZeroCase ArtinGalois.AsaiFamilyMasses.P8zero
  intro _ R
  unfold ArtinGalois.AsaiFamilyMasses.P8 ArtinGalois.AsaiFamilyMasses.ForallTwistData
  intro k _ _ k' L K _ _ hS T gc _
  refine ⟨⟨0, fun Tw n e _ => ⟨0, fun c π hπ => ?_⟩⟩,
    fun η _ C C₂ => ⟨0, 0, fun n _ O => ⟨0, fun M₀ _ => ⟨0, fun Tw _ _ _ G _ _ r' hr' => ?_⟩⟩⟩⟩
  · exfalso
    have h1 : 0 < π.out.1.n := π.out.1.2
    have h2 : π.out.1.n ≤ 0 := hπ
    omega
  · simp at hr'

theorem ArtinGalois.BaseChangeLemmaOfInputs.nTwEx_holds : ArtinGalois.BaseChangeLemmaOfInputs.TowerExistenceOfHeckeCharacter := by
  unfold ArtinGalois.BaseChangeLemmaOfInputs.TowerExistenceOfHeckeCharacter ArtinGalois.BaseChangeLemmaOfInputs.TwEx
  intro hHk k _ _
  refine ⟨ArtinGaloisProofs.CMBaseFieldCondition.base_of_base' k, ArtinGaloisProofs.TowerRankinSelbergBounds.setting_self k, ?_⟩
  obtain ⟨η, -, hs, -⟩ := ArtinGaloisProofs.HeckeCharacterPrescribedSatake.exists_one (F := k) hHk
  obtain ⟨T, -⟩ := ArtinGaloisProofs.twistEx.exists_twist k k k k (ArtinGaloisProofs.TowerRankinSelbergBounds.setting_self k) η hs
  exact ⟨T⟩

theorem ArtinGalois.BaseChangeLemmaOfInputs.joinK_holds : ArtinGalois.BaseChangeLemmaOfInputs.JoinK := by
  unfold ArtinGalois.BaseChangeLemmaOfInputs.JoinK
  intro hz a b c d f A
  have hall := ArtinGaloisProofs.a12_small.p8_all hz (ArtinGalois.AsaiFamilyMasses.p8step_of a b c d) A
  have hZ := f A hall
  exact ⟨hZ, ArtinGaloisProofs.a12_small.primeRankSupercuspidalTowerBound_of_Z hZ, ArtinGaloisProofs.a12_small.a42_all hall⟩
