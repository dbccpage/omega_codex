import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.InductionDefs
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.ProPGroup
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TameLevelExistence
open ArtinAllFields ArtinAllFields.EF.RankInduction₂ ArtinSoluble
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E}

theorem exists_lev (S : F.Lev) (X : Finset F.Prime) : ∃ T : F.Lev, S ≤ T ∧ ∀ v ∈ X, v.place ∈ T := by
  classical
  induction X using Finset.induction_on with
  | empty => exact ⟨S, le_rfl, by simp⟩
  | @insert a X _ ih =>
    obtain ⟨T, hT, hX⟩ := ih
    refine ⟨T.add a.place, fun u hu => Or.inl (hT hu), fun v hv => ?_⟩
    rcases Finset.mem_insert.1 hv with rfl | h
    · exact Or.inr ⟨1, one_mem _, one_smul _ _⟩
    · exact Or.inl (hX v h)

theorem exists_tame (S : F.Lev) (g : F.G) (X : Finset F.Prime) :
    ∃ v : TamePrime F, v.1 ∉ X ∧ (Mark.tame v 0 0).IsConjugateAtLevel S g := by
  obtain ⟨T, hT, hX⟩ := exists_lev S X
  obtain ⟨w, hw, H⟩ := EisensteinLadder.exists_frobIs T g.2
  have hm : F.mover w ∈ F.G := F.mover_mem w
  have H' := H.smul hm
  rw [F.mover_smul] at H'
  have hmv : (F.prime w).place.IsMoving := by
    rw [← F.mover_smul w]; exact Place.isMoving_smul.2 hw
  have K := H'.anti hT
  obtain ⟨φ, hφ, hk⟩ := K.2
  have hf : (F.prime w).place.IsFrob F.G (Gal.frob (F.prime w) : 𝔾 p) :=
    Classical.epsilon_spec (p := fun x : F.G => (F.prime w).place.IsFrob F.G x) ⟨⟨φ, hφ.1⟩, hφ⟩
  have hfI : EisensteinLadder.FrobIs S (F.prime w).place (Gal.frob (F.prime w) : 𝔾 p) :=
    ⟨K.1, _, hf, by rw [inv_mul_cancel]; exact one_mem _⟩
  have hk' := EisensteinLadder.conj_mem_pKer (F.G.inv_mem hm) (K.iff.1 hfI)
  refine ⟨⟨F.prime w, hmv.not_mem_pPlaces⟩, fun hv => H'.1 (hX _ hv), ⟨F.mover w, hm⟩⁻¹, ?_⟩
  convert hk' using 1
  simp only [Mark.el, zero_add, pow_one, pow_zero, mul_one, Subgroup.coe_mul, Subgroup.coe_inv]
  group

end ArtinAllFieldsProofs.TameLevelExistence
