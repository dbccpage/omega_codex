import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.PotentialDiagonalisabilityDefs
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.UnbrokenRestriction.Slope
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open ArtinSoluble ArtinSoluble.L ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

theorem unbroken_mono (C : Const p) (w : ℕ) (𝒦 𝒦' : PField p) (h : 𝒦 ≤ 𝒦') (hf : FiniteDimensional ℚ_[p] 𝒦')
    (V : PadicHodge.LRep p C.N) (hV : Unbroken C w 𝒦 V) : Unbroken C w 𝒦' V := by
  have hop : IsOpen ((𝒦'.fixingSubgroup : Subgroup (PadicHodge.Γ p)) : Set (PadicHodge.Γ p)) :=
    IntermediateField.fixingSubgroup_isOpen 𝒦'
  have hle : 𝒦'.fixingSubgroup ≤ 𝒦.fixingSubgroup := ArtinAllFieldsProofs.CrystallineRestrictionSlopes.fix_anti h
  obtain ⟨hroot, ⟨hc, hht⟩, f, A, hrd, hfm, hsl⟩ := hV
  obtain ⟨g, hg⟩ := SemistableCompatibility.LocalGlobalCompatOfFlag.exists_residueDegree_of_isOpen EichlerShimuraIwahori.rDw hop
  refine ⟨h hroot, ⟨ArtinAllFieldsProofs.CrystallineRestrictionSlopes.crys_restr hop hle V hc,
    fun γ => ArtinAllFieldsProofs.CrystallineRestrictionSlopes.ht_restr hop hle V hc γ _ (hht γ)⟩, f * g, A ^ g, ?_, ArtinAllFieldsProofs.CrystallineRestrictionSlopes.frobeniusMatrix_pow_of_le hle V f A hfm g, ?_⟩
  · rw [Nat.mul_comm]
    exact EichlerShimuraIwahori.RankOneSlopeNorm.residueFieldDegreeDivides_mul hg f hrd.1
  · exact ArtinAllFieldsProofs.CrystallineRestrictionSlopes.slope_pow A f g hg.1 (fun k => (w : ℤ) + 2 * ∑ i : Fin C.N with i.val < k, C.h i) hsl

end ArtinAllFieldsProofs.PotentialDiagonalisability
