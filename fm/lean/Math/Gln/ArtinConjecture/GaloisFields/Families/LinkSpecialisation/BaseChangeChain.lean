import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.PointExistence

set_option autoImplicit false

open scoped Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes
noncomputable section
namespace ArtinGaloisProofs.TamePointReduction
open ArtinGaloisProofs.TameLinkPieces

theorem baseChangeChain_of_sum_of_chain (hS : UnitarySumBaseChangeStep) (hC : Chain) : BCChain := by
  intro p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 K0 hQ' hSol _ _ Sm hSph hUn
  obtain ⟨M1, h1, h2, hT1, hTM, hs1, hs2⟩ := hC p d1 d2 d3 d4 d5 d6 d7 d8 d9 K0 hQ' hSol
  have : NumberField M1 := nfLe (B := K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt) h2
  obtain ⟨Sm1, hU1, hSph1, hT1'⟩ := hS _ _ h1 hT1 hs1 Sm hUn hSph
  obtain ⟨Sm2, hU2, -, hT2⟩ := hS _ _ h2 hTM hs2 Sm1 hU1 hSph1
  refine ⟨Sm2, hU2, fun P hP a ha => ?_⟩
  obtain ⟨f1, hq1, hs1'⟩ := hT1' P hP a ha
  obtain ⟨f2, hq2, hs2'⟩ := hT2 P hP _ hs1'
  refine ⟨f1 * f2, by rw [hq2, hq1, pow_mul], fun w hw => ?_⟩
  have h := hs2' w hw
  rw [Multiset.map_map] at h
  convert h using 2 with z
  simp [Function.comp, pow_mul]

end ArtinGaloisProofs.TamePointReduction
