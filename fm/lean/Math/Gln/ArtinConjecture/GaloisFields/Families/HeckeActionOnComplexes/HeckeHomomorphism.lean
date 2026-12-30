import Gln.ArtinConjecture.GaloisFields.Statements.LevelComparison.FinitenessAndHeckeHomomorphism
import Gln.ArtinConjecture.GaloisFields.Families.RestrictionCorestriction.OpenIdealHigherLevel
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.OpenCompact
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.RamifiedPlaces
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory ArtinGalois.Fam NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeOperatorComposition

theorem not_mem_P_and_mem_Rn {B : Base} (D : Datum B) (n : ℕ) (w : RamanujanSelberg.Pl D.K) (hP : D.LiesAbovePlaceSet₂ D.P w) (hR : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w) :
    False := by
  obtain ⟨v, hv, hw⟩ := hP
  obtain ⟨v', hv', hw'⟩ := hR
  obtain rfl := ArtinGaloisProofs.LocalLevelHeckeOperator.liesOver_unique₃ D hw hw'
  unfold Datum.AuxiliaryPlaceSet₂ at hv'
  split at hv'
  · exact hv'.elim
  · obtain ⟨i, rfl⟩ := hv'
    exact D.qS i n (ArtinGaloisProofs.LevelSubgroupCompactOpen.P_sub hv)

variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)} {cc : ℕ}

theorem cohomologyOperator_comp₂ (ψ ψ' : LevelCoefficientEndomorphisms D c W0 n 𝔞 cc) (i : ℕ) : hop (ψ ≫ ψ') i = hop ψ' i * hop ψ i := by
  unfold hop
  rw [show cochainMapOfHom D (ψ ≫ ψ') = cochainMapOfHom D ψ ≫ cochainMapOfHom D ψ' from Functor.map_comp _ ψ ψ',
    HomologicalComplex.homologyMap_comp]
  rfl

theorem commute_hop_of_comp_comm (ψ ψ' : LevelCoefficientEndomorphisms D c W0 n 𝔞 cc) (h : ψ ≫ ψ' = ψ' ≫ ψ) (i : ℕ) :
    Commute (hop ψ i) (hop ψ' i) := by
  have e := congrArg (fun x => hop x i) h
  simp only [cohomologyOperator_comp₂] at e
  exact e.symm

end ArtinGaloisProofs.HeckeOperatorComposition

theorem ArtinGalois.Fam.heckeHomN_holds : ArtinGalois.Fam.HeckeHomN := by
  unfold ArtinGalois.Fam.HeckeHomN
  intro hops
  obtain ⟨-, -, h7, -, -, -, -, -, h9, -, h11, -, -⟩ := hops
  unfold HeckeHom ForAllLevelComparisonData
  intro B D c W0 n 𝔞 hp hk
  have hid : OpenId (bI D c n 𝔞) := ArtinGaloisProofs.ResCorCochainOperators.open_baseChange_ideal (ArtinGaloisProofs.ResCorCochainOperators.openId0 hp hk)
  obtain ⟨c7, hc7⟩ := h7 B D c W0 n (bI D c n 𝔞) hid
  refine ⟨c7 + 1, fun cc hcc πU _ ψU ψP ψM _ hU hP hM _ i => ?_⟩
  have hOp : OpHyp D c W0 n (bI D c n 𝔞) cc := ⟨hid, by omega, hc7 cc (by omega)⟩
  have key : ∀ a, ∃ ψ : LevelCoefficientEndomorphisms D c W0 n 𝔞 cc, bas ψU ψP ψM i a = hop ψ i ∧ ∃ w : RamanujanSelberg.Pl D.K,
      IsLocalOperatorOnDomain D c W0 n (bI D c n 𝔞) cc w ψ ∧ ((∃ hw : D.LiesAbovePlaceSet₂ D.P w, ψ = ψU ⟨w, hw⟩) ∨
        (D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w ∧ IsPositiveOperatorAt D c W0 n (bI D c n 𝔞) cc w ψ)) := by
    rintro (w | (⟨w, j⟩ | ⟨w, j⟩))
    · exact ⟨ψU w, rfl, w.1, Or.inr (Or.inl ⟨w.2, _, hU w⟩), Or.inl ⟨w.2, rfl⟩⟩
    · have hj : j.val ≤ B.b + 1 := by have := j.2; omega
      have hb : IsPositiveOperatorAt D c W0 n (bI D c n 𝔞) cc w.1 (ψP w j.val) := Or.inl ⟨j.val, hP w j.val hj⟩
      exact ⟨ψP w j.val, rfl, w.1, Or.inr (Or.inr ⟨w.2, hb⟩), Or.inr ⟨w.2, hb⟩⟩
    · have hj : j.val ≤ B.b := by have := j.2; omega
      have hb : IsPositiveOperatorAt D c W0 n (bI D c n 𝔞) cc w.1 (ψM w j.val) := Or.inr (Or.inl ⟨j.val, hM w j.val hj⟩)
      exact ⟨ψM w j.val, rfl, w.1, Or.inr (Or.inr ⟨w.2, hb⟩), Or.inr ⟨w.2, hb⟩⟩
  intro a b
  obtain ⟨ψ, ea, w, hw, hw2⟩ := key a
  obtain ⟨ψ', eb, w', hw', hw2'⟩ := key b
  rw [ea, eb]
  by_cases hne : w' = w
  · subst hne
    rcases hw2 with ⟨hP1, rfl⟩ | ⟨hR1, hb1⟩ <;> rcases hw2' with ⟨hP2, rfl⟩ | ⟨hR2, hb2⟩
    · exact Commute.refl _
    · exact (ArtinGaloisProofs.HeckeOperatorComposition.not_mem_P_and_mem_Rn D n w' hP1 hR2).elim
    · exact (ArtinGaloisProofs.HeckeOperatorComposition.not_mem_P_and_mem_Rn D n w' hP2 hR1).elim
    · exact ArtinGaloisProofs.HeckeOperatorComposition.commute_hop_of_comp_comm _ _ (h11 B D c W0 n _ cc ψ ψ' w' hOp hR1 hb1 hb2) i
  · exact ArtinGaloisProofs.HeckeOperatorComposition.commute_hop_of_comp_comm _ _ (h9 B D c W0 n _ cc ψ ψ' w hOp hw (Or.inl ⟨w', hne, hw'⟩)) i
