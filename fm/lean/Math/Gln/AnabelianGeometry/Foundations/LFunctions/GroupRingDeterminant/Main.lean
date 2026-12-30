import Gln.AnabelianGeometry.Foundations.LFunctions.GroupRingDeterminant.TopTermFormula
import Gln.AnabelianGeometry.Foundations.LFunctions.BrauerInduction.TensorProduct
noncomputable section
open Classical Matrix Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE TwistedGroupRingMap
theorem groupRingDeterminant_implication_holds : UniversalTopTermImplication := by
  intro hTM hFG h1 _ hS l p _ ka K _ _ _ hB H Z O si χ De hH hZ hO hχ ⟨a, ha, ha'⟩ hD _ U hU hP
  have := hO.2.1
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  have : CompactSpace H := isCompact_iff_compactSpace.1 (H.isClosed_of_isOpen hH).isCompact
  have := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  obtain ⟨x1, x2⟩ := BrauerInductionTensorProduct.isMultiplicativeOn_rankOne_iff.1 hχ.1
  let χ' : H →* O := ⟨⟨fun g => ⟨χ g, (ha' g g.2).1⟩, Subtype.ext x1⟩, fun g h => Subtype.ext (x2 _ g.2 _ h.2)⟩
  have k : ∀ g : H, χ'.toHomUnits⁻¹ g = 1 ↔ o1 χ g = 1 := fun g => by
    rw [MonoidHom.inv_apply, inv_eq_one, Units.ext_iff, Subtype.ext_iff, BrauerInductionTensorProduct.o1_one]; rfl
  obtain ⟨n, h, u, hu, H'⟩ := TopTermFormula.core (O := O) hTM hFG h1 hS hB (Subtype.val_injective.comp Subtype.val_injective) hO.2.2.2.1 H Z hH hZ De hD
    χ'.toHomUnits⁻¹ (by convert hχ.2.1.preimage (continuous_subtype_val (p := (· ∈ H))); ext g; exact (k g).trans (and_iff_right g.2).symm)
    (fun g hg => (k g).2 (hχ.2.2 g g.2 hg)) a ha
    (fun g => by rw [MonoidHom.inv_apply, inv_pow, inv_eq_one]; exact Units.ext (Subtype.ext (ha' g g.2).2))
    (QuotientGroup.mk' U.toSubgroup) hP (by rw [QuotientGroup.ker_mk']; exact U.isOpen) fun g hg => (QuotientGroup.eq_one_iff _).2 (hU g hg)
  obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective _ h
  choose s s1 s2 using fun q : De.map (QuotientGroup.mk' U.toSubgroup) => q.2
  refine ⟨n, h⁻¹, u.coeff.mapDomain fun q => (s q)⁻¹, fun g hg => ?_, ?_, fun R _ _ _ d M hM hM' => ?_⟩
  · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hg)
    exact De.inv_mem (s1 q)
  · rw [Finsupp.sum_mapDomain_index (by simp) (by simp)]
    simpa [MonoidAlgebra.lift_apply] using hu
  let μ : H →* Matrix (Fin d) (Fin d) R := ⟨⟨fun g => (M (g⁻¹ : H))ᵀ, by simp [hM.1]⟩, fun g k => by
    simp only [← transpose_mul, _root_.mul_inv_rev]; rw [← hM.2 _ k⁻¹.2 _ g⁻¹.2]; rfl⟩
  let ν := QuotientGroup.lift U.toSubgroup μ fun g hg => by
    show (M (g⁻¹ : H))ᵀ = 1
    rw [hM' _ (U.toSubgroup.inv_mem hg), transpose_one]
  let ρ := MonoidAlgebra.lift O _ _ ν
  have hρ : ∀ (g : H) (c : O), ρ (MonoidAlgebra.single (QuotientGroup.mk' _ g) c) = (algebraMap (PadicAlgClosureIntegers₅ l) R c • M (g⁻¹ : H))ᵀ := fun g c => by
    rw [MonoidAlgebra.lift_single, transpose_smul, algebraMap_smul]; rfl
  convert H' R d ρ _ fun g => ?_ using 1
  · rw [det_mul, MonoidAlgebra.of_apply, hρ, det_transpose, ← det_transpose (ρ _), Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul])]
    congr 2
    · conv_rhs => rw [← u.sum_coeff_single]
      simp only [Finsupp.sum, map_sum, transpose_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← transpose_transpose (_ • _), ← hρ, s2]; simp
    · simp
  · show _ = (ρ (MonoidAlgebra.single _ _)).charpolyRev
    rw [hρ, k1, ← reverse_charpoly, ← reverse_charpoly, charpoly_transpose]; rfl
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
