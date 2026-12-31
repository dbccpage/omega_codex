import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.DoubleCoverNumberField

noncomputable section
namespace ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
theorem map_subtype_topologicalClosure_of_isClosed {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] {H : Subgroup Γ} (hH : IsClosed (H : Set Γ))
    (A : Subgroup H) : A.topologicalClosure.map H.subtype = (A.map H.subtype).topologicalClosure :=
  SetLike.coe_injective (hH.isClosedEmbedding_subtypeVal.closure_image_eq (A : Set H)).symm

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {L : IntermediateField K Ω} [Algebra.IsAlgebraic L Ω] (p : ℕ)
theorem Dr_map_subtype_normal (N : Subgroup (Ge L)) (hN : (N.map (Ge L).subtype).Normal) : ((ClosedCommutatorInCompleteCurve p N).map (Ge L).subtype).Normal := by
  have := normal_map_Nu L ∅ p
  rw [ClosedCommutatorInCompleteCurve, map_subtype_topologicalClosure_of_isClosed (isClosed_Ge L), Subgroup.map_sup, Subgroup.map_commutator]
  exact Subgroup.is_normal_topologicalClosure _

theorem isClosed_Dr_map_subtype (N : Subgroup (Ge L)) : IsClosed ((ClosedCommutatorInCompleteCurve p N).map (Ge L).subtype : Set (Ω ≃ₐ[L] Ω)) := by
  rw [ClosedCommutatorInCompleteCurve, map_subtype_topologicalClosure_of_isClosed (isClosed_Ge L)]
  exact Subgroup.isClosed_topologicalClosure _

omit [Algebra.IsAlgebraic L Ω] in
theorem Nu_le_Dr (N : Subgroup (Ge L)) : MaxProPUnramifiedKernel L ∅ p ≤ ClosedCommutatorInCompleteCurve p N := le_sup_right.trans (Subgroup.le_topologicalClosure _)

omit [Algebra.IsAlgebraic L Ω] in
theorem top_map_Ge_subtype_normal : ((⊤ : Subgroup (Ge L)).map (Ge L).subtype).Normal := by
  rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
  exact Ge_normal₃ L
end

theorem exists_group_hom_T_of_normal {T} (hT : AW T) (p : ℕ) [Fact p.Prime] (h2 : p ≠ 2) {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω]
    [IsAlgClosed Ω] {L : IntermediateField K Ω} (hL : Cv L ∅) (hx : ∃ x y : Ge L, x * y * x⁻¹ * y⁻¹ ∉ MaxProPUnramifiedKernel L ∅ p)
    (N : Subgroup (Ge L)) (hN : (N.map (Ge L).subtype).Normal) :
    ∃ (E : Type) (_ : Group E) (j : (Ω ≃ₐ[L] Ω) →* E), T p K Ω E L L N j j := by
  have := hL.2.2.2.1
  have hno := Dr_map_subtype_normal p _ (Dr_map_subtype_normal p N hN)
  have hcl := isClosed_Dr_map_subtype p (ClosedCommutatorInCompleteCurve p N)
  have hle : (ClosedCommutatorInCompleteCurve p (ClosedCommutatorInCompleteCurve p N)).map (Ge L).subtype ≤ Ge L := Subgroup.map_subtype_le _
  have hnu : ∀ s ∈ MaxProPUnramifiedKernel L ∅ p, s.1 ∈ (ClosedCommutatorInCompleteCurve p (ClosedCommutatorInCompleteCurve p N)).map (Ge L).subtype := fun s hs => ⟨s, Nu_le_Dr p _ hs, rfl⟩
  generalize hM : (ClosedCommutatorInCompleteCurve p (ClosedCommutatorInCompleteCurve p N)).map (Ge L).subtype = M at hcl hno hle hnu
  refine ⟨(Ω ≃ₐ[L] Ω) ⧸ M, _, QuotientGroup.mk' M, hT p K Ω _ L L ∅ N _ _ h2 hL hL hx QuotientGroup.continuous_mk
    (QuotientGroup.mk'_surjective M) ((QuotientGroup.ker_mk' M).trans hM.symm) QuotientGroup.continuous_mk
    (QuotientGroup.mk'_surjective M) (fun s hs => (QuotientGroup.eq_one_iff _).2 (hnu s hs)) fun s t e x hx => ?_⟩
  exact (s.symm_apply_eq.1 ((mem_Ge_iff_fixes_algebraic L _).1 (hle (QuotientGroup.eq.1 e)) x hx)).symm

theorem exists_curve_commutator_not_mem_Nu (p : ℕ) [Fact p.Prime] (h2 : p ≠ 2) : ∃ (K Ω : Type) (_ : Field K) (_ : CharZero K) (_ : Algebra ℚ_[p] K)
    (_ : FiniteDimensional ℚ_[p] K) (_ : Field Ω) (_ : Algebra K Ω) (_ : IsAlgClosed Ω) (L : IntermediateField K Ω),
    IsSubPadic p K ∧ Cv L ∅ ∧ ∃ x y : Ge L, x * y * x⁻¹ * y⁻¹ ∉ MaxProPUnramifiedKernel L ∅ p := by
  obtain ⟨K, Ω, _, _, hK, _, _, _, _, _, M, L, hML, hM, hL, hG, hr⟩ := curveWithDoubleCoverExists_holds ℚ_[p] 2
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hs : IsSubPadic p K := ⟨K, _, _, intermediateField_fg_of_finiteDimensional _, ⟨RingHom.id K⟩⟩
  obtain ⟨Q, _, _, _, _, a, b, h, hS, hQ, -, -⟩ := im_core inF pk geometricGroup_comparison prp_holds p h2 le_rfl
    (inH.emb p _ K hs).1 hML hM hL hG hr
  obtain ⟨s, e⟩ := hQ.2.1 (a 0)
  obtain ⟨t, e'⟩ := hQ.2.1 (a 1)
  refine ⟨K, Ω, _, ‹_›, _, hK, _, _, ‹_›, L, hs, hL, s, t, fun H => not_commute_of_sf hS ?_⟩
  have e1 : h (s * t * s⁻¹ * t⁻¹) = 1 := hQ.2.2.1 H
  rwa [map_mul, map_mul, map_mul, map_inv, map_inv, e, e', mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at e1

theorem mem_holds₂ : Mem := by
  intro q hq h2
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨K, Ω, _, _, _, hK, _, _, _, L, hs, hL, hx⟩ := exists_curve_commutator_not_mem_Nu q h2
  have := hL.2.2.2.1
  refine ⟨fun hT => ?_, fun hT => ?_⟩
  · obtain ⟨_, _, _, h⟩ := exists_group_hom_T_of_normal hT q h2 hL hx ⊤ top_map_Ge_subtype_normal
    exact h rfl rfl hs hK
  · obtain ⟨_, _, _, h⟩ := exists_group_hom_T_of_normal hT q h2 hL hx (ClosedCommutatorInCompleteCurve q ⊤) (Dr_map_subtype_normal q _ top_map_Ge_subtype_normal)
    exact h rfl hs (Subgroup.isClosed_topologicalClosure _) (Dr_map_subtype_normal q _ top_map_Ge_subtype_normal) (Nu_le_Dr q _) rfl
end ProPGrothendieck.MetabelianQuotients
