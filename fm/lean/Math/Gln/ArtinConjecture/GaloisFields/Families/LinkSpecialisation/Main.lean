import Mathlib
import Gln.ArtinConjecture.GaloisFields.Families.LinkSpecialisation.Unramified
import Gln.ArtinConjecture.GaloisFields.Families.LinkSpecialisation.BaseChangeChain
import Gln.ArtinConjecture.GaloisFields.Families.LinkSpecialisation.BaseChangeOfSums
import Gln.ArtinConjecture.GaloisFields.Families.LinkSpecialisation.CyclicChain
import Gln.ArtinConjecture.GaloisFields.Families.LinkSpecialisation.PointAndRoots
import Gln.ArtinConjecture.GaloisFields.Families.LinkSpecialisation.FrobeniusAtTamePrimes
import Gln.ArtinConjecture.GaloisFields.Statements.CyclotomicTower.RootsOfUnityInTower
import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.PointExistence

set_option autoImplicit false

open scoped Classical NumberField Polynomial
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes
open DworkFamily.St (Qb Ql)
open ArtinSoluble.Main (Cond ImpLarge)
noncomputable section
namespace ArtinGaloisProofs.TamePointReduction
open ArtinGaloisProofs.TameLinkPieces

set_option maxHeartbeats 800000 in
theorem linkUnderCondition_of_pieces (hT : TameEx) (hPt : PointX1) (hRt : RootsStep) (hMu : ArtinGalois.AutomorphyLiftingGlobalData.MuIn) :
    ArtinGalois.BNodes3.LinkUnderCondition := by
  unfold ArtinGalois.BNodes3.LinkUnderCondition
  intro C hLT hImp hL81 h82 h74 hFull hDE _ _ hCyc
  unfold ArtinGalois.BNodes3.PropB8_3L
  intro p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 hC hEmb
  obtain ⟨E1, fd1, hI⟩ := hImp p d1 d2 d3 d4 d5 d6 d7 d8 d9 hC hEmb
  obtain ⟨E2, fd2, hR⟩ := hL81 p d1 d2 d3 d4 d5 d6 d7 d8 d9 hC hEmb
  refine ⟨E1 ⊔ E2, IntermediateField.finiteDimensional_sup E1 E2, ?_⟩
  intro d10 S x₀ x₁ r₀ r₁ hle hAt K0 hQ' hSol _
  have : NumberField ↥(K0 ⊔ d2.k ⊔ d9.F) := nfLe (B := K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt) le_sup_left
  obtain ⟨gs₀, hgs₀, hF⟩ := hFull p d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 S x₀ x₁ r₀ r₁ hAt
  obtain ⟨d11, hd11⟩ := ((((((hDE.2.2 p d1 d2 d3 d4 d5).2 d6).2 d7).2 d8).2 d9).2 d10) gs₀ hgs₀
  have : NumberField d9.F := nfLe (B := K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt) (le_sup_right.trans le_sup_left)
  obtain ⟨Q, hQP, auxDataAdmissible⟩ := qEx hT p d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11
    (by rw [hd11]; exact fun g hg n =>
      IntermediateField.fixingSubgroup_antitone (hMu p d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 n) (hgs₀ g hg).1.2.1)
  have hfull := hF d11 (by rw [hd11]) Q hQP auxDataAdmissible
  obtain ⟨Gm, hGm, hF2⟩ := hI d10 S x₀ x₁ r₀ r₁ (le_sup_left.trans hle) hAt d11 Q hQP auxDataAdmissible
  have hF2' := hF2 K0 hQ' hSol
  have hev : ∀ᶠ n in Filter.atTop, (Q n).Ok p n S.F ∧ S.Full (Q n).φ := by
    rw [hAt.F]; exact hfull.mono fun n h => ⟨auxDataAdmissible n, h⟩
  obtain ⟨ρ, hρ⟩ := h74 p S x₀ x₁ r₀ r₁ d11.gs Q hAt.pts hev
  have hrig := hR d10 S x₀ x₁ r₀ r₁ (le_sup_right.trans hle) hAt d11 Q hQP auxDataAdmissible hfull
  obtain ⟨Sm, hSph, hUn, hSm⟩ := heart_of hPt hRt p d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 S x₀ x₁ r₀ r₁ hAt d11 Q hQP auxDataAdmissible hrig
    (h82 p d1 d2 d3 d4 d5 d6 d7 d8 d9 d10) (hLT p d1 d2 d3 d4) Gm hGm ρ hρ K0 hQ' hSol hF2'
  obtain ⟨Sm', hUn', hSm'⟩ := baseChangeChain_of_sum_of_chain (bcSum hCyc) chain p d1 d2 d3 d4 d5 d6 d7 d8 d9 K0 hQ' hSol Sm hSph hUn
  refine ⟨Sm', fun P w hPm hp hw => ?_⟩
  obtain ⟨a, haS, hch⟩ := hSm P hPm hp
  obtain ⟨f, hf, hS'⟩ := hSm' P hPm a haS
  have hUr : RegularReciprocity.St.UnrAt (K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt) P (LocalLiftingRing.push (toPadicAlgClosure S.E) r₁) :=
    specialisation_unramified p d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 S x₀ x₁ r₀ r₁ hAt d11 Q hQP auxDataAdmissible ρ hρ (K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt)
      (le_sup_right.trans le_sup_left) P hPm hp
  unfold ArtinGalois.Aut.Matches
  exact ⟨hUn', hPm, hw, hUr, a.map (· ^ f), hS' w hw, hch f hf⟩

end ArtinGaloisProofs.TamePointReduction

theorem ArtinGalois.BNodes34.linkOfTamePieces_holds : ArtinGalois.BNodes34.LinkOfTamePieces := by
  unfold ArtinGalois.BNodes34.LinkOfTamePieces
  exact ArtinGaloisProofs.TamePointReduction.linkUnderCondition_of_pieces
