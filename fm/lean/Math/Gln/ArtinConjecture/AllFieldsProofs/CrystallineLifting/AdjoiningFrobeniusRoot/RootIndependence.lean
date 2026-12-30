import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Families
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.Main
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.DegreesDigitsReciprocityWeil
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.IrreducibleScalarExtension
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem fixingSubgroup_residueDegreeDvd_resDeg (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] : EichlerShimuraIwahori.ResidueFieldDegreeDivides 𝒦.fixingSubgroup (resDeg 𝒦) := by
  have ne : {f | 0 < f ∧ ∃ s ∈ 𝒦.fixingSubgroup, HasDeg s f}.Nonempty := by
    obtain ⟨w, hw⟩ := ArtinSoluble.L.Blk.WeilDegreesDigits.exists_deg 𝒦
    refine ⟨_, Module.finrank_pos (R := ℚ_[p]) (M := 𝒦), _, (ArtinSoluble.L.Blk.weilToGalois w).2, (ArtinSoluble.L.Blk.WeilDegreesDigits.hasDeg_iff _ _).2 ((ArtinSoluble.L.Blk.WeilDegreesDigits.weil_iff _ _).1 ⟨w, rfl, hw⟩)⟩
  obtain ⟨pos, s, hs, d⟩ := Nat.sInf_mem ne
  refine ⟨pos, fun x fix le => ?_⟩
  have := d x le
  rwa [fix s hs] at this

theorem roots_unique {n : ℕ} (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] {V : 𝒦.fixingSubgroup → Mat n (PadicAlgCl p)}
    {α β : Fin (n + 1) → PadicAlgCl p} (hα : Roots 𝒦 V α) (hβ : Roots 𝒦 V β) (c : PadicAlgCl p) :
    ∏ i, (Polynomial.X - Polynomial.C (c * α i)) = ∏ i, (Polynomial.X - Polynomial.C (c * β i)) := by
  obtain ⟨A, hA, eA⟩ := hα
  obtain ⟨B, hB, eB⟩ := hβ
  obtain ⟨T, hT⟩ := (EichlerShimuraIwahori.laws_holds p).uniq _ _ _ _ A B (IntermediateField.fixingSubgroup_isOpen 𝒦) (fixingSubgroup_residueDegreeDvd_resDeg 𝒦) hA hB
  have e : B = T.val * A * T⁻¹.val := by rw [← hT, mul_assoc, Units.mul_inv, mul_one]
  have : B.charpoly = A.charpoly := by rw [e]; rw [Matrix.coe_units_inv]; exact Matrix.charpoly_units_conj T A
  rw [eA, eB] at this
  have key (f : Fin (n + 1) → PadicAlgCl p) :
      (∏ i, (Polynomial.X - Polynomial.C (f i))).roots = Finset.univ.val.map f := by
    rw [← Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map f), Multiset.map_map]; rfl
  have r := congrArg Polynomial.roots this
  rw [key, key] at r
  have out := congrArg (fun s : Multiset (PadicAlgCl p) => (s.map fun a => Polynomial.X - Polynomial.C (c * a)).prod) r.symm
  simp only [Multiset.map_map] at out
  exact out

end ArtinAllFieldsProofs.IrreducibleScalarExtension
