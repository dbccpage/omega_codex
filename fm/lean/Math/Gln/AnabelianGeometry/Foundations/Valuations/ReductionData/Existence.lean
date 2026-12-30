import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ReductionData.ResidueFunctionField

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem grdDataEx_of_fund (hF : GaussFundamentalInequality) : ExistsGaussReductionData := by
  intro k₁ L _ _ _ p O z hS
  classical
  have hfin := GrdVFin_holds k₁ L p O z hS
  letI : Fintype {W : ValuationSubring L // GrdGauss O z W} := hfin.fintype
  have hloc : ∀ i : {W : ValuationSubring L // GrdGauss O z W},
      IsLocalHom (grdDataExGlueA_hom O i.1 i.2.1) := fun i => grdDataExGlueA_local _ _ _
  letI alg : ∀ i : {W : ValuationSubring L // GrdGauss O z W},
      Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField i.1) := fun i =>
    (IsLocalRing.ResidueField.map (grdDataExGlueA_hom O i.1 i.2.1)).toAlgebra
  have hz : ∀ i : {W : ValuationSubring L // GrdGauss O z W}, z ∈ i.1 := by
    intro i
    have := grdDataExFund_polyMem O z i.1 i.2 X (fun n => by
      rw [coeff_X]; split_ifs <;> simp)
    rwa [aeval_X] at this
  have hker : ∀ (i : {W : ValuationSubring L // GrdGauss O z W}) (a : i.1),
      IsLocalRing.residue i.1 a = 0 ↔ i.1.valuation (a : L) < 1 := fun i a => by
    rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  have hc : ∀ (i : {W : ValuationSubring L // GrdGauss O z W}) (c : k₁) (hc : c ∈ O)
      (h' : algebraMap k₁ L c ∈ i.1), IsLocalRing.residue i.1 ⟨_, h'⟩ =
        algebraMap _ (IsLocalRing.ResidueField i.1) (IsLocalRing.residue O ⟨c, hc⟩) := by
    intro i c hc h'
    show _ = IsLocalRing.ResidueField.map (grdDataExGlueA_hom O i.1 i.2.1) _
    rw [IsLocalRing.ResidueField.map_residue]
    rfl
  have hsurj : ∀ i : {W : ValuationSubring L // GrdGauss O z W},
      Function.Surjective (IsLocalRing.residue i.1) := fun i => IsLocalRing.residue_surjective
  haveI hfd : ∀ i : {W : ValuationSubring L // GrdGauss O z W},
      FiniteDimensional (IntermediateField.adjoin (IsLocalRing.ResidueField O)
        {IsLocalRing.residue i.1 ⟨z, hz i⟩}) (IsLocalRing.ResidueField i.1) := fun i =>
    grdDataExGlueD_fd hF hS i.2 (hsurj i) (hker i) (hc i) (hz i)
  refine ⟨{W : ValuationSubring L // GrdGauss O z W}, inferInstance, Subtype.val,
    fun i => IsLocalRing.ResidueField i.1, fun i => inferInstance, alg,
    fun i => IsLocalRing.residue i.1,
    ⟨Subtype.val_injective, fun i => i.2, fun W hW => ⟨⟨W, hW⟩, rfl⟩, fun i =>
      ⟨hsurj i, hker i, hc i, grdDataExGlueD_fun hF hS i.2 (hsurj i) (hker i) (hc i) (hz i)⟩⟩,
    hz, ?_⟩
  exact grdDataExGlueC_count hF hS Subtype.val Subtype.val_injective (fun i => i.2) _
    (fun i => IsLocalRing.residue i.1) hsurj hker hc hz
    (fun i => Module.finrank (IntermediateField.adjoin (IsLocalRing.ResidueField O)
        {IsLocalRing.residue i.1 ⟨z, hz i⟩}) (IsLocalRing.ResidueField i.1))
    (fun i => ⇑(Module.finBasis (IntermediateField.adjoin (IsLocalRing.ResidueField O)
        {IsLocalRing.residue i.1 ⟨z, hz i⟩}) (IsLocalRing.ResidueField i.1)))
    (fun i => (Module.finBasis (IntermediateField.adjoin (IsLocalRing.ResidueField O)
        {IsLocalRing.residue i.1 ⟨z, hz i⟩}) (IsLocalRing.ResidueField i.1)).linearIndependent)

end G
end PadicSections
