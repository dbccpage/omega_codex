import Gln.AnabelianGeometry.SectionConjecture.Statement.ConstantReduction
import Gln.AnabelianGeometry.SectionConjecture.Hurwitz.CanonicalDivisors
import Gln.AnabelianGeometry.SectionConjecture.RiemannRoch.PoleDivisor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.PlaceExtensions.ComapValuationSubring
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.FunctionFields.FiniteOverTranscendental

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂.RiemannRochCurve
open scoped IntermediateField Classical
open AlgebraicCurve Module

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

omit [IsAlgClosed k] in
theorem ord_eq (v : AlgebraicCurve.Place k F) (f : F) : FunctionField₂.ord v.toValuationSubring f = v.ord f := by
  unfold FunctionField₂.ord
  rw [dite_eq_left (inferInstance : IsDiscreteValuationRing v.toValuationSubring)]
  rfl

section
variable [Algebra.EssFiniteType k F] [IsCurveOver k F]

theorem exists_place (w : FunctionField₂.Place k F) : ∃ v : AlgebraicCurve.Place k F, v.toValuationSubring = w.1 := by
  obtain ⟨t, -, hfin, hsep⟩ := IsCurveOver.exists_separating_transcendental (K := k) (F := F)
  exact Place.exists_toValuationSubring_eq_comap_ringHom_of_isSeparable t (RingHom.id F) w.1 w.2.mem (by
    by_contra! hall
    exact w.2.ne (eq_top_iff.2 fun y _ => hall y))

variable (k F) in
def placeEquiv : AlgebraicCurve.Place k F ≃ FunctionField₂.Place k F :=
  .ofBijective (fun v => ⟨v.toValuationSubring, v.ne_top', v.algebraMap_mem'⟩)
    ⟨fun _ _ h => Place.ext (congrArg Subtype.val h), fun w => (exists_place w).imp fun _ h => Subtype.ext h⟩

theorem placeEquiv_val (v : AlgebraicCurve.Place k F) : (placeEquiv k F v).1 = v.toValuationSubring := rfl

theorem sum_equivMapDomain (D : Divisor k F) :
    (Finsupp.equivMapDomain (placeEquiv k F) D).sum (fun _ n => n) = Divisor.degree D := by
  rw [degree_eq_sum, Finsupp.sum_equivMapDomain]

theorem lSpace_eq (D : Divisor k F) : FunctionField₂.LSpace (Finsupp.equivMapDomain (placeEquiv k F) D) = AlgebraicCurve.LSpace D := by
  have key (f : F) : (∀ w : FunctionField₂.Place k F, -Finsupp.equivMapDomain (placeEquiv k F) D w ≤ FunctionField₂.ord w.1 f) ↔ ∀ v, -D v ≤ v.ord f := by
    rw [← (placeEquiv k F).forall_congr_right]
    simp [placeEquiv_val, ord_eq]
  refine le_antisymm (Submodule.span_le.2 fun f hf => mem_lSpace_iff_ord.2 (Or.inr ((key f).1 hf))) fun f hf => ?_
  rcases mem_lSpace_iff_ord.1 hf with rfl | hf
  · exact zero_mem _
  · exact Submodule.subset_span ((key f).2 hf)

theorem mem_span_iff (v : AlgebraicCurve.Place k F) (ω : Ω[F⁄k]) :
    ω ∈ Submodule.span k {ω | ∃ a ∈ v.toValuationSubring, ∃ b ∈ v.toValuationSubring, ω = a • KaehlerDifferential.D k F b} ↔
      ∃ c ∈ v.toValuationSubring, ω = c • v.dCoord := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      obtain ⟨c, hc, hbc⟩ := exists_D_eq v hb
      exact ⟨a * c, mul_mem ha hc, by rw [hbc, mul_smul]⟩
    | zero => exact ⟨0, zero_mem _, (zero_smul _ _).symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact ⟨a + b, add_mem ha hb, (add_smul _ _ _).symm⟩
    | smul a x _ hx =>
      obtain ⟨b, hb, rfl⟩ := hx
      exact ⟨algebraMap k F a * b, mul_mem (v.algebraMap_mem' a) hb, by rw [mul_smul, algebraMap_smul]⟩
  · rintro ⟨c, hc, rfl⟩
    exact Submodule.subset_span ⟨c, hc, v.uniformizer, (mem_iff_ord v).2 (Or.inr (by rw [v.ord_uniformizer]; omega)), rfl⟩

theorem smul_mem_regular {ω : Ω[F⁄k]} (hω : ω ≠ 0) (f : F) :
    f • ω ∈ regular k F ↔ f ∈ AlgebraicCurve.LSpace (canonicalDivisorOf hω) := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  have key (v : AlgebraicCurve.Place k F) :
      (∃ c ∈ v.toValuationSubring, f • ω = c • v.dCoord) ↔ -canonicalDivisorOf hω v ≤ v.ord f := by
    have h0 := v.differentialCoeff_ne_zero hω
    have h1 : f * v.differentialCoeff ω ∈ v.toValuationSubring ↔ -canonicalDivisorOf hω v ≤ v.ord f := by
      rw [mem_iff_ord, or_iff_right (mul_ne_zero hf h0), v.ord_mul hf h0, canonicalDivisorOf_apply, Place.ordDifferential]
      omega
    rw [← h1, ← v.differentialCoeff_smul]
    exact ⟨fun ⟨c, hc, e⟩ => v.differentialCoeff_unique e ▸ hc, fun hc => ⟨_, hc, (v.differentialCoeff_smul_dCoord _).symm⟩⟩
  simp only [regular, Submodule.mem_iInf]
  rw [mem_lSpace_iff_ord, or_iff_right hf]
  constructor
  · exact fun h v => (key v).1 ((mem_span_iff v _).1 (h _ (placeEquiv k F v).2))
  · intro h w hw
    obtain ⟨v, rfl⟩ := exists_place ⟨w, hw⟩
    exact (mem_span_iff v _).2 ((key v).2 (h v))

theorem genus_eq (h : RiemannRochHypotheses) : FunctionField₂.genus k F = AlgebraicCurve.genus k F := by
  obtain ⟨ω, hω⟩ := exists_ne (0 : Ω[F⁄k])
  have hs : Function.Surjective (LinearMap.toSpanSingleton F Ω[F⁄k] ω) := fun η =>
    (finrank_eq_one_iff_of_nonzero' ω hω).1 IsCurveOver.finrank_kaehler η
  let e : F ≃ₗ[k] Ω[F⁄k] := (LinearEquiv.ofBijective (LinearMap.toSpanSingleton F Ω[F⁄k] ω)
    ⟨smul_left_injective F hω, hs⟩).restrictScalars k
  have he : (AlgebraicCurve.LSpace (canonicalDivisorOf hω)).map e.toLinearMap = regular k F := by
    ext η
    obtain ⟨f, rfl⟩ := e.surjective η
    rw [Submodule.mem_map_equiv, e.symm_apply_apply]
    exact (smul_mem_regular hω f).symm
  have := finite_lSpace h (canonicalDivisorOf hω)
  rw [FunctionField₂.genus, ← he, ← (e.submoduleMap _).rank_eq, ← ell_canonical h hω, finrank_eq_rank]
end

theorem rr (h : RiemannRochHypotheses) : RiemannRochStatement := by
  intro k F _ _ _ _ hc
  obtain ⟨x, hx, hfin⟩ := hc.finite
  have := h.isCurveOver x hx
  have := essFiniteType_of_transcendental_of_finiteDimensional hx hfin
  refine ⟨fun w => ?_, fun w y hy => ?_, fun t ht => ?_, ⟨_, genus_eq h, fun D => ?_⟩, fun f w hf => ?_⟩
  · obtain ⟨v, rfl⟩ := (placeEquiv k F).surjective w
    exact inferInstanceAs (IsDiscreteValuationRing v.toValuationSubring)
  · obtain ⟨v, rfl⟩ := (placeEquiv k F).surjective w
    have := IsCurveOver.finite_residueField v
    obtain ⟨a, ha⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := v.ResidueField)).2
      (IsLocalRing.residue _ ⟨y, hy⟩)
    refine ⟨a, ?_⟩
    have h1 : (⟨y, hy⟩ : v.toValuationSubring) - algebraMap k _ a ∈ IsLocalRing.maximalIdeal v.toValuationSubring := by
      rw [← IsLocalRing.residue_eq_zero_iff, map_sub, ← ha, sub_eq_zero]
      rfl
    exact ValuationSubring.coe_mem_nonunits_iff.2 h1
  · have := finiteDimensional_adjoin_of_transcendental x ht
    obtain ⟨A, hA⟩ := exists_poleDivisor (k := k) t
    refine ⟨this, Finsupp.equivMapDomain (placeEquiv k F) A, fun w => ?_, ?_⟩
    · obtain ⟨v, rfl⟩ := (placeEquiv k F).surjective w
      simp [placeEquiv_val, ord_eq, hA]
    · rw [sum_equivMapDomain, degree_poleDivisor h ht hA]
  · obtain ⟨D, rfl⟩ := (Finsupp.equivCongrLeft (placeEquiv k F)).surjective D
    rw [Finsupp.equivCongrLeft_apply, lSpace_eq, sum_equivMapDomain]
    exact ⟨finite_lSpace h D, ell_large h D⟩
  · obtain ⟨v, rfl⟩ := (placeEquiv k F).surjective w
    have hD := D_ne_zero v ((ord_eq v f).symm.trans hf)
    refine (Finsupp.equivMapDomain (placeEquiv k F) (canonicalDivisorOf hD)).support.finite_toSet.subset fun w hw => ?_
    obtain ⟨u, rfl⟩ := (placeEquiv k F).surjective w
    obtain ⟨c, hc⟩ := hw
    have := ordDifferential_pos u hD c (ord_eq u _ ▸ hc)
    simp only [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply,
      canonicalDivisorOf_apply]
    omega

theorem canon (h : RiemannRochHypotheses) : Canon := by
  intro k F _ _ _ _ g hc hg
  obtain ⟨x, hx, hfin⟩ := hc.finite
  have := h.isCurveOver x hx
  have := essFiniteType_of_transcendental_of_finiteDimensional hx hfin
  obtain rfl : AlgebraicCurve.genus k F = g := by exact_mod_cast (genus_eq h).symm.trans hg
  refine ⟨fun w => ((placeEquiv k F).symm w).uniformizer, fun w => ?_, fun ω hω =>
    ⟨Finsupp.equivMapDomain (placeEquiv k F) (canonicalDivisorOf hω), fun w c hc => ?_, ?_⟩⟩
  · obtain ⟨v, rfl⟩ := (placeEquiv k F).surjective w
    simp only [Equiv.symm_apply_apply, placeEquiv_val, ord_eq]
    exact ⟨v.ord_uniformizer, v.dCoord_ne_zero, v.exists_eq_smul_dCoord, fun b hb => exists_D_eq v hb⟩
  · obtain ⟨v, rfl⟩ := (placeEquiv k F).surjective w
    simp only [Equiv.symm_apply_apply] at hc
    simp only [Equiv.symm_apply_apply, placeEquiv_val, ord_eq, Finsupp.equivMapDomain_apply, canonicalDivisorOf_apply]
    rw [Place.ordDifferential, v.differentialCoeff_unique hc]
  · rw [sum_equivMapDomain, degree_canonical h]

end SectionsAndComplements.FunctionField₂.RiemannRochCurve
