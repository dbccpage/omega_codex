import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.ComponentExistence
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.KisinCrystallineRing.Main
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
noncomputable section
namespace ArtinAllFieldsProofs.CrystallineLiftingRing
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal ArtinAllFieldsProofs.CrystallinePath
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime]

theorem ringOfIntegers_eq_ints (E : PField p) : LocalLiftingRing.OE E = IntegerSubring₂ E := by
  ext x
  have e : x ∈ AutomorphyLiftingStatement.Ol p ↔ ‖x‖ ≤ 1 := by
    rw [Valuation.mem_valuationSubring_iff, PadicAlgCl.valuation_def, ← NNReal.coe_le_coe]
    simp
  show x ∈ E.toSubring ⊓ (AutomorphyLiftingStatement.Ol p).toSubring ↔ x ∈ E ∧ ‖x‖ ≤ 1
  rw [Subring.mem_inf]
  exact and_congr Iff.rfl e

def integersRingEquiv₂ (E : PField p) : IntegerSubring₂ E ≃+* LocalLiftingRing.OE E := RingEquiv.subringCongr (ringOfIntegers_eq_ints E).symm

@[simp] theorem coe_integersRingEquiv_apply (E : PField p) (a : IntegerSubring₂ E) : ((integersRingEquiv₂ E a : LocalLiftingRing.OE E) : PadicAlgCl p) = a := rfl

theorem isCrys_imp {𝒦 : PField p} {n : ℕ} {m : PadicAbsoluteGaloisGroup₂ p → Fin n → ℤ} {V V' : PadicHodge.LRep p n}
    (h : ∀ g ∈ 𝒦.fixingSubgroup, V g = V' g) (hV : IsCrys 𝒦 m V) : IsCrys 𝒦 m V' := by
  obtain ⟨⟨⟨ho, hm, hc⟩, W, hW⟩, ht⟩ := hV
  refine ⟨⟨⟨ho, fun a ha b hb => ?_, ?_⟩, W, fun g hg => ?_⟩, fun γ i => ?_⟩
  · rw [← h a ha, ← h b hb, ← h _ (mul_mem ha hb)]; exact hm a ha b hb
  · exact hc.congr fun g hg => by simp only [h g hg]
  · have := hW g hg
    unfold PadicHodge.act at this ⊢
    rwa [← h g hg]
  · have e : PadicHodge.HodgeTateSpace 𝒦.fixingSubgroup V γ i = PadicHodge.HodgeTateSpace 𝒦.fixingSubgroup V' γ i := by
      ext x
      simp only [PadicHodge.HodgeTateSpace, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_setOf_eq]
      exact and_congr_left' (forall₂_congr fun g hg => by rw [h g hg])
    rw [← e]; exact ht γ i

theorem isCrys_congr {𝒦 : PField p} {n : ℕ} {m : PadicAbsoluteGaloisGroup₂ p → Fin n → ℤ} {V V' : PadicHodge.LRep p n}
    (h : ∀ g ∈ 𝒦.fixingSubgroup, V g = V' g) : IsCrys 𝒦 m V ↔ IsCrys 𝒦 m V' :=
  ⟨isCrys_imp h, isCrys_imp fun g hg => (h g hg).symm⟩

theorem exists_large (k : DworkFamily.St.Fld) (P : Ideal DworkFamily.St.Zb) (hk : FiniteDimensional ℚ k) :
    ∃ E₀ : PField p, FiniteDimensional ℚ_[p] E₀ ∧ LocalLiftingRing.Large E₀ k P := by
  obtain ⟨α, hα⟩ := LarsenPink.prim k
  let S : Set (PadicAlgCl p) := (minpoly ℚ α).rootSet (PadicAlgCl p)
  have hS : Finite S := (Polynomial.rootSet_finite _ _).to_subtype
  have hint : ∀ x ∈ S, IsIntegral ℚ_[p] x := fun x _ => Algebra.IsIntegral.isIntegral x
  refine ⟨IntermediateField.adjoin ℚ_[p] S, IntermediateField.finiteDimensional_adjoin hint, fun j' _ a ha => ?_⟩
  have hα0 : minpoly ℚ α ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral α)
  have hjα : j' α ∈ S := by
    rw [Polynomial.mem_rootSet]
    refine ⟨hα0, ?_⟩
    have := congrArg j'.toRatAlgHom (minpoly.aeval ℚ α)
    rwa [map_zero, ← Polynomial.aeval_algHom_apply] at this
  have ha' : a ∈ IntermediateField.adjoin ℚ {α} := hα ▸ ha
  have hm : j'.toRatAlgHom a ∈ (IntermediateField.adjoin ℚ {α}).map j'.toRatAlgHom := ⟨a, ha', rfl⟩
  rw [IntermediateField.adjoin_map, Set.image_singleton] at hm
  have hle : IntermediateField.adjoin ℚ {j'.toRatAlgHom α} ≤
      (IntermediateField.adjoin ℚ_[p] S).restrictScalars ℚ :=
    IntermediateField.adjoin_simple_le_iff.2 (IntermediateField.subset_adjoin ℚ_[p] S hjα)
  exact hle hm

theorem large_mono {E E' : PField p} (h : E ≤ E') {k : DworkFamily.St.Fld} {P : Ideal DworkFamily.St.Zb} (hl : LocalLiftingRing.Large E k P) :
    LocalLiftingRing.Large E' k P := fun j hj a ha => h (hl j hj a ha)

end ArtinAllFieldsProofs.CrystallineLiftingRing
