import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.KummerKrasner.ClearingDenominators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.KummerKrasner.GeneratorApproximation

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.KummerKrasner

open AbsoluteGrothendieck.GaussFields.HyodoTheorem Polynomial

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]

theorem closure_union_singleton_eq_mul (K : Subfield CC) (x d : CC) (hd : d ∈ K) (hd0 : d ≠ 0) :
    Subfield.closure ((K : Set CC) ∪ {x}) = Subfield.closure ((K : Set CC) ∪ {d * x}) := by
  apply le_antisymm
  · rw [Subfield.closure_le]
    rintro w (hw | hw)
    · exact Subfield.subset_closure (Or.inl hw)
    · rw [Set.mem_singleton_iff.1 hw]
      have hm : d⁻¹ * (d * x) ∈ Subfield.closure ((K : Set CC) ∪ {d * x}) :=
        mul_mem (inv_mem (Subfield.subset_closure (Or.inl hd)))
          (Subfield.subset_closure (Or.inr rfl))
      rwa [← mul_assoc, inv_mul_cancel₀ hd0, one_mul] at hm
  · rw [Subfield.closure_le]
    rintro w (hw | hw)
    · exact Subfield.subset_closure (Or.inl hw)
    · rw [Set.mem_singleton_iff.1 hw]
      exact mul_mem (Subfield.subset_closure (Or.inl hd)) (Subfield.subset_closure (Or.inr rfl))

theorem mem_FF_of_mem_base_FF0 (S : gaussFieldSetting p CC) {a : CC} (ha : a ∈ S.FF0) : a ∈ S.FF := by
  rw [S.FF_eq]; exact Subfield.subset_closure (Or.inl ha)

theorem krasnerGenerator_holds : KrasnerGenerator := by
  intro p _ CC _ _ _ _ _ S E' T hFE hT hET
  classical
  have hxint : IsIntegral S.FF0 S.x := isIntegral_of_genOver (genOver_FF0_FF S)
  have hTint : ∀ s ∈ T, IsIntegral S.FF0 s := fun s hs => isAlgebraicOverSubfield_iff_isIntegral.1 (isAlgebraicOverSubfield_FF0_of_FF S (hT s hs))
  have hUint : ∀ s ∈ ((insert S.x (T : Set CC) : Set CC)), IsIntegral S.FF0 s := by
    rintro s (rfl | hs)
    · exact hxint
    · exact hTint s hs
  have hUfin : Finite ((insert S.x (T : Set CC) : Set CC)) := (T.finite_toSet.insert S.x).to_subtype
  set M := IntermediateField.adjoin S.FF0 ((insert S.x (T : Set CC) : Set CC)) with hM
  have hMfd : FiniteDimensional S.FF0 M := IntermediateField.finiteDimensional_adjoin hUint
  have hMc : IsClosed (M : Set CC) := fd_closed S M
  have hFFM : ∀ a ∈ S.FF, a ∈ M := by
    intro a ha
    rw [S.FF_eq] at ha
    have hle : Subfield.closure ((S.FF0 : Set CC) ∪ {S.x}) ≤ M.toSubfield := by
      rw [Subfield.closure_le]
      rintro w (hw | hw)
      · exact M.algebraMap_mem ⟨w, hw⟩
      · rw [Set.mem_singleton_iff.1 hw]
        exact IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
    exact hle ha
  have hTM : Subfield.closure ((S.FF : Set CC) ∪ (T : Set CC)) ≤ M.toSubfield := by
    rw [Subfield.closure_le]
    rintro a (ha | ha)
    · exact hFFM a ha
    · exact IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ ha)
  have hEM : ∀ z ∈ E', z ∈ M := by
    intro z hz
    have h2 : closure (Subfield.closure ((S.FF : Set CC) ∪ (T : Set CC)) : Set CC) ⊆
        (M : Set CC) := closure_minimal (fun w hw => hTM hw) hMc
    exact h2 (hET hz)
  have hK0E : ∀ a : S.FF0, algebraMap S.FF0 CC a ∈ E' := fun a => hFE (mem_FF_of_mem_base_FF0 S a.2)
  set E'' := E'.toIntermediateField hK0E with hE''
  have hE''fd : FiniteDimensional S.FF0 E'' :=
    FiniteDimensional.of_injective (IntermediateField.inclusion (E := E'') (F := M)
      fun z hz => hEM z hz).toLinearMap (RingHom.injective _)
  obtain ⟨x0, hx0, hx0E⟩ := exists_primitive_element_FF0 S E''
  obtain ⟨b, x1, hb, hx1, hx1int, hyp518, hx0x1⟩ := exists_approx_generator_rational_coeff S x0 hx0
  have hle01 : IntermediateField.adjoin S.FF0 {x0} ≤ IntermediateField.adjoin S.FF0 {x1} := by
    rw [IntermediateField.adjoin_simple_le_iff, ← IntermediateField.mem_toSubfield,
      adjoin_simple_toSubfield_eq_closure]
    exact hx0x1
  have hfd1 : FiniteDimensional S.FF0 (IntermediateField.adjoin S.FF0 {x1}) :=
    IntermediateField.adjoin.finiteDimensional hx1int
  have heq01 : IntermediateField.adjoin S.FF0 {x0} = IntermediateField.adjoin S.FF0 {x1} :=
    IntermediateField.eq_of_le_of_finrank_le hle01 (by
      rw [IntermediateField.adjoin.finrank hx1int, IntermediateField.adjoin.finrank hx0]
      exact hyp518)
  obtain ⟨d, F, hdK, hd0, hFm, hFn, hFx⟩ := exists_monic_eval_mul_eq_zero S _ b hb x1 hx1
  have heq12 : IntermediateField.adjoin S.FF0 {x1} = IntermediateField.adjoin S.FF0 {d * x1} := by
    rw [← IntermediateField.toSubfield_inj, adjoin_simple_toSubfield_eq_closure, adjoin_simple_toSubfield_eq_closure]
    exact closure_union_singleton_eq_mul S.FF0 x1 d hdK hd0
  have hx2int : IsIntegral S.FF0 (d * x1) :=
    (isIntegral_algebraMap (x := (⟨d, hdK⟩ : S.FF0))).mul hx1int
  have hdeg2 : F.natDegree = (minpoly S.FF0 (d * x1)).natDegree := by
    rw [hFn, ← IntermediateField.adjoin.finrank hx2int, ← heq12, ← heq01,
      IntermediateField.adjoin.finrank hx0]
  refine ⟨d * x1, F, ⟨hFm, hFx, fun q hq0 hqK hqx => ?_⟩, ?_⟩
  · obtain ⟨q', hq'⟩ := (Polynomial.mem_lifts q).1 (mem_lifts_of_coeff_mem_subfield hqK)
    have hq'0 : q' ≠ 0 := fun h => hq0 (by rw [← hq', h, Polynomial.map_zero])
    have hq'x : aeval (d * x1) q' = 0 := by
      rw [aeval_def, ← eval_map, hq']; exact hqx
    rw [hdeg2, ← hq', natDegree_map]
    exact natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ hq'0 hq'x)
  · rw [← adjoin_simple_toSubfield_eq_closure, ← heq12, ← heq01, hx0E]
    ext z
    exact Iff.rfl

end AbsoluteGrothendieck.GaussFieldAbelConverse.KummerKrasner

end
