import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.LevelInclusion
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.OpenCompact
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.RamifiedPlaces
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.DisjointSupport.Main
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory ArtinGalois.Fam
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.DistinctPlaceOperatorsCommute

theorem not_mem_both_place_sets {B : Base} (D : Datum B) (n : ℕ) (w : RamanujanSelberg.Pl D.K) (hP : D.LiesAbovePlaceSet₂ D.P w) (hR : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w) :
    False := by
  obtain ⟨v, hv, hw⟩ := hP
  obtain ⟨v', hv', hw'⟩ := hR
  obtain rfl := ArtinGaloisProofs.LocalLevelHeckeOperator.liesOver_unique₃ D hw hw'
  unfold Datum.AuxiliaryPlaceSet₂ at hv'
  split at hv'
  · exact hv'.elim
  · obtain ⟨i, rfl⟩ := hv'
    exact D.qS i n (ArtinGaloisProofs.LevelSubgroupCompactOpen.P_sub hv)

end ArtinGaloisProofs.DistinctPlaceOperatorsCommute

theorem ArtinGalois.Fam.uCommP_holds : ArtinGalois.Fam.UCommP := by
  unfold ArtinGalois.Fam.UCommP
  intro B D c W0 πU _ n 𝔞 cc hOp ψT ψU ψP ψM hok
  obtain ⟨-, hU, hP, hM⟩ := hok
  have h9 : OperatorsAtDistinctPlacesCommute (B := B) := ArtinGalois.Fam.distinctPlacesCommuteAllBases_holds B
  refine ⟨fun w w' => ?_, fun w w' i hi => ?_, fun w w' i hi => ?_⟩
  · by_cases h : w' = w
    · subst h; rfl
    · exact h9 D c W0 n 𝔞 cc _ _ w.1 hOp (Or.inr (Or.inl ⟨w.2, _, hU w⟩))
        (Or.inl ⟨w'.1, fun e => h (Subtype.ext e), Or.inr (Or.inl ⟨w'.2, _, hU w'⟩)⟩)
  · exact h9 D c W0 n 𝔞 cc _ _ w.1 hOp (Or.inr (Or.inl ⟨w.2, _, hU w⟩))
      (Or.inl ⟨w'.1, fun e => ArtinGaloisProofs.DistinctPlaceOperatorsCommute.not_mem_both_place_sets D n w.1 w.2 (e ▸ w'.2),
        Or.inr (Or.inr ⟨w'.2, Or.inl ⟨i, hP w' i hi⟩⟩)⟩)
  · exact h9 D c W0 n 𝔞 cc _ _ w.1 hOp (Or.inr (Or.inl ⟨w.2, _, hU w⟩))
      (Or.inl ⟨w'.1, fun e => ArtinGaloisProofs.DistinctPlaceOperatorsCommute.not_mem_both_place_sets D n w.1 w.2 (e ▸ w'.2),
        Or.inr (Or.inr ⟨w'.2, Or.inr (Or.inl ⟨i, hM w' i hi⟩)⟩)⟩)
