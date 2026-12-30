import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.MultiplicationTable.SpreadingOut
import Gln.AnabelianGeometry.Foundations.Curves.Curves.MultiplicationTable.Domain
import Gln.AnabelianGeometry.Foundations.Curves.Curves.MultiplicationTable.FractionField
import Gln.AnabelianGeometry.Foundations.Curves.Curves.MultiplicationTable.RegularRepresentation
import Gln.AnabelianGeometry.Foundations.Curves.Curves.MultiplicationTable.NormalityCriterion
import Gln.AnabelianGeometry.Foundations.Curves.Curves.MultiplicationTable.StructureIdentities
import Gln.AnabelianGeometry.Foundations.Curves.Curves.MultiplicationTable.Span
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionSpreading.NormalityIdeals

noncomputable section

namespace PadicSections.G.FunctionFieldLanglands

open PadicSections.B PadicSections.V

theorem exists_degreeOnePlaceMulTable {L FL : Type} [Field L] [IsAlgClosed L] [Field FL] [Algebra L FL]
    (t : IntegralClosureTable L FL)
    [Algebra.IsSeparable (IntermediateField.adjoin L {t.x}) FL] (T : Finset FL) (hT : (0 : FL) ∉ T) :
    ∃ D : DegreeOnePlaceMulTable L FL T, D.x = t.x ∧ D.m = t.m := by
  have hNorm : TableRingIntegrallyClosed.{0} := tableRingIntegrallyClosed_holds
  have hDom : TableRingIsDomain.{0} := tableRingIsDomain_holds₂
  have hPicZeroTorsionFree : TableMonomialsIndependent.{0} := tableMonomialsIndependent_holds
  have hSpan : TableMonomialsSpan.{0} := tableMonomialsSpan_holds
  have hStr : StructureIdentitiesOfRelations.{0, 0} := structureIdentitiesOfRelations_holds
  have hFrac : TableFieldIsFractionField.{0, 0} := tableFieldIsFractionField_holds
  classical
  obtain ⟨C, hCp, hCh⟩ := exists_normality_certificate t
  have hfr := fun f => hFrac L FL t.m t.c t.x t.om t.rel t.gen f
  choose p q hq hpq using hfr
  let Z : Finset L := (Finset.univ.biUnion (fun ijk : Fin (t.m + 1) × Fin (t.m + 1) × Fin (t.m + 1) =>
      (t.c ijk.1 ijk.2.1 ijk.2.2).coeffs) ∪ CertificateCoeffs C ∪
      T.biUnion (fun f => (p f).frange ∪ (q f).frange)).filter (· ≠ 0)
  have hZ0 : (0 : L) ∉ Z := by simp [Z]
  have hcz : ∀ (P : Polynomial L), ∀ a ∈ P.coeffs, a ≠ 0 := by
    intro P a ha
    obtain ⟨n, hn, rfl⟩ := Polynomial.mem_coeffs_iff.1 ha
    exact Polynomial.mem_support_iff.1 hn
  let Λ := UnitsClosureSubring Z
  have hΛ : ∀ a ∈ Z, a ∈ Λ := fun a ha => Subring.subset_closure (Or.inl ha)
  have hΛinv : ∀ a ∈ Z, a⁻¹ ∈ Λ := fun a ha => Subring.subset_closure (Or.inr ⟨a, ha, rfl⟩)
  have hunit : ∀ a : Λ, (a : L) ∈ Z → IsUnit a := by
    intro a ha
    have hne : (a : L) ≠ 0 := fun h => hZ0 (h ▸ ha)
    exact ⟨⟨a, ⟨_, hΛinv _ ha⟩, Subtype.ext (mul_inv_cancel₀ hne), Subtype.ext (inv_mul_cancel₀ hne)⟩, rfl⟩
  have hU : ∀ a ∈ (Finset.univ.biUnion (fun ijk : Fin (t.m + 1) × Fin (t.m + 1) × Fin (t.m + 1) =>
      (t.c ijk.1 ijk.2.1 ijk.2.2).coeffs) ∪ CertificateCoeffs C ∪
      T.biUnion (fun f => (p f).frange ∪ (q f).frange)), a ∈ Λ := by
    intro a ha
    by_cases h0 : a = 0
    · rw [h0]; exact Λ.zero_mem
    · exact hΛ a (Finset.mem_filter.2 ⟨ha, h0⟩)
  have inj : Function.Injective (Λ.subtype) := fun a b h => Subtype.ext h
  let cΛ : Fin (t.m + 1) → Fin (t.m + 1) → Fin (t.m + 1) → Polynomial Λ :=
    fun i j k => PolynomialToSubring Λ (t.c i j k)
  have hcm : ∀ i j k, (cΛ i j k).map Λ.subtype = t.c i j k := fun i j k =>
    polynomialToSubring_map _ _ (fun a ha => hU a (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.2 ⟨(i, j, k), Finset.mem_univ _, ha⟩))))
  have hcm' : (fun i j k => (cΛ i j k).map Λ.subtype) = t.c := funext fun i => funext fun j =>
    funext fun k => hcm i j k
  let CΛ := CertificateToSubring Λ C
  have hCm : CertificateMap Λ.subtype CΛ = C := certificateToSubring_map Λ C (fun a ha =>
    hU a (Finset.mem_union_left _ (Finset.mem_union_right _ ha)))
  have hnd : ∀ i j k, (cΛ i j k).natDegree = (t.c i j k).natDegree := fun i j k => by
    rw [← hcm, Polynomial.natDegree_map_eq_of_injective inj]
  have hdegΛ : MulTableDegreeCondition t.m t.d cΛ := by
    obtain ⟨h0, hmod, hle, hlead⟩ := t.deg
    refine ⟨h0, hmod, fun i j k hne => ?_, fun i j => ?_⟩
    · rw [hnd]
      refine hle i j k fun h => hne ?_
      apply Polynomial.map_injective _ inj
      rw [hcm, h, Polynomial.map_zero]
    · obtain ⟨hu, he⟩ := hlead i j
      refine ⟨hunit _ ?_, by rw [hnd]; exact he⟩
      have hlc : ((cΛ i j (i + j)).leadingCoeff : L) = (t.c i j (i + j)).leadingCoeff := by
        rw [← hcm, Polynomial.leadingCoeff_map_of_injective inj]
        rfl
      rw [hlc]
      refine Finset.mem_filter.2 ⟨Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.2 ⟨(i, j, i + j), Finset.mem_univ _, ?_⟩)), hu.ne_zero⟩
      exact Polynomial.coeff_mem_coeffs hu.ne_zero
  have hrelΛ : SatisfiesMulTable ((algebraMap L FL).comp Λ.subtype) cΛ t.x t.om := by
    refine ⟨t.rel.1, fun i j => ?_⟩
    rw [t.rel.2 i j]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Polynomial.eval₂_map, hcm]
  have hpolyΛ : CertificatePolyIdentities cΛ CΛ := by
    have hmi := Polynomial.map_injective _ inj
    obtain ⟨hm, he, hab⟩ := hCp
    rw [← hCm] at hm he hab
    rw [← hcm'] at he
    refine ⟨Polynomial.monic_of_injective inj hm, hmi ?_, hmi ?_⟩
    · simp only [CertificateMap, tableDiscriminant_map] at he
      simpa only [Polynomial.map_pow, Polynomial.map_mul] using he
    · simp only [CertificateMap, Polynomial.derivative_map] at hab
      simpa only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one] using hab
  have exists_place_above₆ : ∀ (K : Type) [Field K] [IsAlgClosed K] (φ : UnitsClosureSubring Z →+* K),
      IsDomain (MulTableRing K t.m fun i j k => (cΛ i j k).map φ) ∧
        IsIntegrallyClosed (MulTableRing K t.m fun i j k => (cΛ i j k).map φ) := by
    intro K _ _ φ
    have hstrL : TableStructureIdentities t.c := hStr L FL t.m t.c t.x t.om t.rel t.indep
    have hstrΛ : TableStructureIdentities cΛ :=
      struct_pull Λ.subtype inj (by rw [hcm']; exact hstrL)
    have hfree := hPicZeroTorsionFree K t.m _ (struct_map φ hstrΛ)
    have hdom := hDom K t.m t.d _ (mulTableDegreeCondition_map φ hdegΛ) hfree
    refine ⟨hdom, hNorm K t.m _ (CertificateMap φ CΛ) (certificatePolyIdentities_map φ hpolyΛ) ?_ hdom hfree⟩
    rw [certificateElementIdentities_map_iff, ← tableRingCoeffMap_alg φ cΛ, ← tableRingCoeffMap_X φ cΛ none]
    have hY : (fun i => (Ideal.Quotient.mk (MulTableRelations K t.m fun i j k => (cΛ i j k).map φ))
        (MvPolynomial.X (some i))) =
        fun i => TableRingCoeffMap φ cΛ (Ideal.Quotient.mk _ (MvPolynomial.X (some i))) :=
      funext fun i => (tableRingCoeffMap_X φ cΛ (some i)).symm
    rw [hY]
    apply certificateElementIdentities_comp
    refine certificate_identities_in_tableRing _ hrelΛ (tableRingLiftHom_inj Λ.subtype inj hrelΛ (hSpan Λ t.m cΛ) t.indep) ?_
    rw [← certificateElementIdentities_map_iff, hCm]
    exact hCh
  have hev0 : ∀ r : ℕ × Fin (t.m + 1) →₀ L, r ≠ 0 → MulTableEval (algebraMap L FL) t.x t.om r ≠ 0 := by
    intro r hr h0
    apply hr
    refine linearIndependent_iff.1 t.indep r ?_
    rw [Finsupp.linearCombination_apply, ← h0]
    simp only [MulTableEval, Algebra.smul_def]
  have hrep : ∀ f ∈ T, ∃ p' q' : ℕ × Fin (t.m + 1) →₀ UnitsClosureSubring Z, (∃ a, IsUnit (p' a)) ∧
      (∃ a, IsUnit (q' a)) ∧
      f * MulTableEval ((algebraMap L FL).comp (UnitsClosureSubring Z).subtype) t.x t.om q' =
        MulTableEval ((algebraMap L FL).comp (UnitsClosureSubring Z).subtype) t.x t.om p' := by
    intro f hf
    have hf0 : f ≠ 0 := fun h => hT (h ▸ hf)
    have hqe := hev0 _ (hq f)
    have hpne : p f ≠ 0 := by
      intro h0
      have := hpq f
      have h00 : MulTableEval (algebraMap L FL) t.x t.om 0 = 0 := Finsupp.sum_zero_index
      rw [h0, h00] at this
      exact mul_ne_zero hf0 hqe this
    obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.2 hpne
    obtain ⟨b, hb⟩ := Finsupp.support_nonempty_iff.2 (hq f)
    have hmp : ∀ z ∈ (p f).frange, z ∈ Λ := fun z hz => hU z (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨f, hf, Finset.mem_union_left _ hz⟩))
    have hmq : ∀ z ∈ (q f).frange, z ∈ Λ := fun z hz => hU z (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨f, hf, Finset.mem_union_right _ hz⟩))
    have hlp := finsuppToSubring_map Λ (p f) hmp
    have hlq := finsuppToSubring_map Λ (q f) hmq
    refine ⟨FinsuppToSubring Λ (p f), FinsuppToSubring Λ (q f), ⟨a, hunit _ ?_⟩, ⟨b, hunit _ ?_⟩, ?_⟩
    · have := congrArg (fun g => g a) hlp
      simp only [Finsupp.mapRange_apply, Subring.coe_subtype] at this
      rw [this]
      exact Finset.mem_filter.2 ⟨Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨f, hf,
        Finset.mem_union_left _ (Finsupp.mem_frange_of_mem ha)⟩), Finsupp.mem_support_iff.1 ha⟩
    · have := congrArg (fun g => g b) hlq
      simp only [Finsupp.mapRange_apply, Subring.coe_subtype] at this
      rw [this]
      exact Finset.mem_filter.2 ⟨Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨f, hf,
        Finset.mem_union_right _ (Finsupp.mem_frange_of_mem hb)⟩), Finsupp.mem_support_iff.1 hb⟩
    · rw [mulTableEval_comp, mulTableEval_comp, hlp, hlq]
      exact hpq f
  exact ⟨⟨t.m, t.x, t.om, t.d, Z, cΛ, hZ0, hdegΛ, hrelΛ, t.indep, t.gen, exists_place_above₆, hrep⟩, rfl, rfl⟩

end PadicSections.G.FunctionFieldLanglands
