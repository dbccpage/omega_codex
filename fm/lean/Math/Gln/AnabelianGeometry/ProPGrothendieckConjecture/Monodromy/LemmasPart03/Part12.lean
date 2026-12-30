import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.StatementPart02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart03.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Complements.Basic

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.E
open NumberField ProPGrothendieck.MotivicMarkedExtensions ProPGrothendieck.MotivicMarkedExtensions.T1 ProPGrothendieck.MotivicMarkedExtensions.T1.K ProPGrothendieck.MotivicMarkedExtensions.T1.K.M
theorem monodromy_tensor_lemma_holds : MonodromyTensorLemmas.B.MonodromyStatementThree := by
  intro p _ K κ P E _ _ _ _ _ _ _ _ _ _ _ j π _ x _ h O N Δ _ H ϖ η h1 h2 h3 h4 h5
  obtain ⟨F, _, _, _, r, C, ρ, ε, S, a, b, c, d, e, n, n0, f⟩ := h O N Δ H ϖ η h1 h2 h3 h4 h5
  have := MeasureValuedCocycles.isProfiniteGroup_galoisGroup K κ
  exact ⟨F, _, _, ‹_›, r, C, ρ, ε, S, a, b, c, d, e, (QuotientGroup.mk_surjective.denseRange.dense_image QuotientGroup.continuous_mk ((dn_d n0).preimage ((isOpenMap_of_isOpen_range₄ x.2.2.1 (by simp [x.2.2.2.1.range_eq])).comp (isOpen_layer_stabilizer x O N h1).isOpenMap_subtype_val))).mono (by
    rintro _ ⟨y, ⟨w, q, u, v, q1, t⟩, rfl⟩
    exact f w q _ u v q1 fun z z' o => (RingOfIntegers.ext (o.trans (congrFun (h4 y) _)) : z' = π y • z) ▸ t z)⟩
theorem one_mem_span_correspondences {p : ℕ} [Fact p.Prime] {κ F : Type} [Field κ] [Field F] [Algebra κ F] {r : ℕ} (C : Fin r → IntermediateField κ F) : 1 ∈ Submodule.span (⊥ : Subfield ℂ_[p]) (AbsoluteGenusZero.CurveCorrespondenceOperators p C) := by
  rw [show (1 : Module.End ℂ_[p] (AbsoluteGenusZero.CurveHomProduct p C)) = ∑ i, LinearMap.single ℂ_[p] _ i ∘ₗ LinearMap.proj i from LinearMap.ext fun v => ((LinearMap.sum_apply ..).trans (Finset.univ_sum_single v)).symm]
  refine sum_mem fun i _ => Submodule.subset_span ⟨i, i, 1, ⟨⊤, Subgroup.normal_top⟩, fun u => u, fun u z => rfl, fun l => ⟨fun k o => Pi.single_eq_of_ne o _, fun u => ?_⟩⟩
  have : Subsingleton (Ge (C i) ⧸ (⊤ : Subgroup (Ge (C i)))) := QuotientGroup.subsingleton_quotient_top
  refine Eq.trans ?_ (finsum_eq_single _ 1 fun x o => (o (this.elim _ _)).elim).symm
  rw [LinearMap.comp_apply, LinearMap.single_apply, Pi.single_eq_same]
  exact (conj_invariant_of_hasTopPowerWeightCofinally (mem_hasTopPowerWeightCofinally_of_mem_span (l i).2) _ _).symm
theorem auxiliary_result_holds : MonodromyTensorLemmas.B.MonodromyStatementFive := by
  intro p _ K κ P E _ _ _ _ _ _ _ _ _ _ _ j π _ _ _ R h O N Δ _ H ϖ η h1 h2 h3 h4 h5
  obtain ⟨F, _, _, _, r, C, ρ, S, a, b, c⟩ := h O N Δ H ϖ η h1 h2 h3 h4 h5
  exact ⟨F, _, _, ‹_›, r, C, ρ, 1, S, a, one_mem_span_correspondences C, rfl, fun _ => rfl, b, c⟩
end ProPGrothendieck.MonodromyTensorLemmas.E
