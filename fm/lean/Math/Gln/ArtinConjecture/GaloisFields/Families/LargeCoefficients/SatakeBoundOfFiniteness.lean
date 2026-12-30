import Gln.ArtinConjecture.GaloisFields.Families.LargeCoefficients.RootsOfPowers
import Gln.ArtinConjecture.GaloisFields.Families.LargeCoefficients.HeckePolynomialSatakePowers
import Gln.ArtinConjecture.GaloisFields.Families.LargeCoefficients.Statements
import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.LocalExtensionsFinite
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SatakeValueField
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)

theorem mem_Oof' {B : Base} {Ep : IntermediateField ℚ_[B.p] (Ql B.p)} {x : Ql B.p} :
    x ∈ Oof B Ep ↔ x ∈ Ep ∧ ‖x‖ ≤ 1 := by
  simp [Oof, Subring.mem_inf, Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe]
  try rfl

theorem satakeCoefficientBound_of_finite_extensions (hL : ArtinGalois.ReciprocityTheoremAssembly.LocFin) : ArtinGaloisProofs.LargeCoefficientRing.ForallSatakeCoefficientBound := by
  unfold ArtinGaloisProofs.LargeCoefficientRing.ForallSatakeCoefficientBound ArtinGaloisProofs.LargeCoefficientRing.SatakeCoefficientBound
  intro _ hFIn _ _ _ _ B Δ _ D₀ 𝓦 hW _ i' i h n C τ _ F hF
  obtain ⟨E0, hE0f, hE0⟩ := hL B.p (Module.finrank ℚ_[B.p] F * (B.p * Module.finrank ℚ (hW.D i').K))
  refine ⟨F ⊔ E0, IntermediateField.finiteDimensional_sup F E0, le_sup_left, ?_⟩
  intro k Y _ _ Q _ χ' x' φ' hanc hHF φ _ hbc w a j hw ha
  have hS0 : (hW.D i').S0p := (hW.seed i' (hW.c k) (hW.big k)).2.1
  obtain ⟨w', f, hf, hfb, hp', hoff, hx⟩ := sat_link hFIn (hW.L h) hS0 (hW.𝓕 i' k) hanc.2.1 hbc hw ha
  have hcard : Multiset.card (a.map B.iC.symm) ≤ B.p := by
    rw [Multiset.card_map]; obtain ⟨ψ, -, -, hs⟩ := ha; exact hs.1.le
  have hFc : ∀ j, (ReciprocalRootPolynomial ((a.map B.iC.symm).map (· ^ f))).coeff j ∈ F := fun j => by
    rw [← hp_pow, ← hx j]; exact hHF w' hp' hoff j
  have hNc : ∀ j, ‖(ReciprocalRootPolynomial ((a.map B.iC.symm).map (· ^ f))).coeff j‖ ≤ 1 := fun j => by
    rw [← hp_pow, ← hx j]; exact (family_hecke_limit_clauses hFIn _).1 _ _ _ hanc.2.1.1
  have hm := alg_main F E0 _ B.p (Module.finrank ℚ (hW.D i').K) le_rfl hE0 _ hcard f hf hfb hFc hNc j
  rw [hp_eq]
  exact mem_Oof'.2 hm

end ArtinGaloisProofs.SatakeValueField
