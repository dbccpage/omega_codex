import Gln.ArtinConjecture.GaloisFields.Families.LargeCoefficients.ComponentClassicalPoint
set_option autoImplicit false
open scoped Classical
noncomputable section

namespace ArtinGaloisProofs.AnchorFiniteValues
open ArtinGalois.Fam ArtinGalois.ReciprocityTheoremAssembly ArtinGaloisProofs.LargeCoefficientRing
open DworkFamily.St (Ql)

end ArtinGaloisProofs.AnchorFiniteValues

theorem ArtinGaloisProofs.LargeCoefficientRing.anchorsFiniteValueFieldForall_holds : ArtinGaloisProofs.LargeCoefficientRing.AnchorsFiniteValueFieldForall := by
  unfold ArtinGaloisProofs.LargeCoefficientRing.AnchorsFiniteValueFieldForall
  intro _
  unfold ArtinGaloisProofs.LargeCoefficientRing.AnchorsFiniteValueField
  intro hF _ _ _ _ B Δ _ D₀ 𝓦 hW _ i' i h n _ _ _ k₀
  have := ArtinGaloisProofs.AnchorFiniteValues.tt_noeth hF (hW.𝓕 i' k₀)
  set I : Ideal (hW.𝓕 i' k₀).TT := (RingHom.ker ((hW.L h).sm (hW.c k₀))).map
    (algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra (hW.D i') (hW.c k₀)) (hW.𝓕 i' k₀).TT) with hI
  have hM : I.minimalPrimes.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing _ I
  choose Ef hEf hEv using ArtinGaloisProofs.AnchorFiniteValues.exists_isAnchorOn_values_mem hF hW h n k₀
  have := (hW.c k₀).fin
  set E' : IntermediateField ℚ_[B.p] (DworkFamily.St.Ql B.p) := (hW.c k₀).Ep ⊔ ⨆ Q ∈ hM.toFinset, Ef Q with hE'
  have : FiniteDimensional ℚ_[B.p] (⨆ Q ∈ hM.toFinset, Ef Q : IntermediateField ℚ_[B.p] (DworkFamily.St.Ql B.p)) :=
    IntermediateField.finiteDimensional_iSup_of_finset' fun Q _ => hEf Q
  have : FiniteDimensional ℚ_[B.p] E' := IntermediateField.finiteDimensional_sup _ _
  refine ⟨IntermediateField.normalClosure ℚ_[B.p] E' (DworkFamily.St.Ql B.p), inferInstance, inferInstance,
    le_trans le_sup_left (IntermediateField.le_normalClosure E'), ?_⟩
  intro Y hYL hYs Q₀ hQ₀
  have hmem : Q₀ ∈ I.minimalPrimes := by
    have h1 := hQ₀.2.1
    unfold ArtinGalois.Fam.Cyc.IsBaseChangedComponent ArtinGalois.Fam.Cyc.diag at h1
    rwa [hYL] at h1
  obtain ⟨χ, x, φ, hA, hv⟩ := hEv Q₀ Y hYL hYs hQ₀
  refine ⟨χ, x, φ, hA, fun u => IntermediateField.le_normalClosure E' (le_sup_right (a := (hW.c k₀).Ep) ?_)⟩
  exact le_biSup (f := Ef) (hM.mem_toFinset.2 hmem) (hv u)
