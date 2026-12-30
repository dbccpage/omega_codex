import Gln.AnabelianGeometry.Foundations.Curves.GaloisSymmetry.Part01

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (X : Src K) (om : TeichmullerMapData X.k p) [NeZero (qq X)]
  [Finite X.k] (Gt : HzMdG.Geo (WittRingOfSource X om) (p : WittRingOfSource X om) (Idx X.J X.t) (qq X))
  (Kt : IntermediateField K (AlgebraicClosure K)) (yt : Kt) (ht : Idx X.J X.t → Kt)
  (ist : Idx X.J X.t)
  (act : ∀ κ, (Kt ≃ₐ[IntermediateField.adjoin X.k {yt}] Kt) →* (Gt.A κ ≃ₐ[Wkk X om κ] Gt.A κ))

theorem cover_permuted_word_difference_mem [Fintype (ScalingSubgroup X Kt yt ht)] (hGt : Gt.IsGeometricModel) (κ n : ℕ) (w : List (LetterTuple X))
    (E' : Submodule (Wkk X om (κ + 1)) (Fin n → Gt.toModel.A (κ + 1)))
    (Is' : Set (ScalingGaloisElements X Kt yt ht → Fin n → Wkk X om (κ + 1)))
    (hIs1 : ∀ i ∈ Is', ∀ et ∈ NNt X om Gt ist κ w.length (DigitWordValue (qq X) (w.map (LetterToNat X))),
      groupRingAction X om Gt Kt yt ht act κ i et ∈ E') :
    ∀ i ∈ {i : ScalingSubgroup X Kt yt ht → Fin n → WittRingOfSource X om | ∃ i' ∈ Is', ∀ g c,
        Ideal.Quotient.mk (Ideal.span {(p : WittRingOfSource X om) ^ (κ + 1)}) (i g c) = i' (ScalingSubgroupEquiv X Kt yt ht g) c},
      ∀ x : Gt.toModel.A (κ + 1), Gt.toModel.ModelWordOperator (κ + 1) w x = x →
      x ∈ Submodule.span (Wkk X om (κ + 1)) {z | ∃ x' : Gt.toModel.A (κ + 1), Gt.toModel.ModelWordOperator (κ + 1) w x' = x' ∧
        ∃ u u' : List (LetterTuple X), u.Perm u' ∧ z = Gt.toModel.ModelWordOperator (κ + 1) u x' - Gt.toModel.ModelWordOperator (κ + 1) u' x'} →
      modelSumAction Gt.toModel (κ + 1) (LevelLinearAction X om Gt Kt yt ht act) i x ∈ E' := by
  rintro i ⟨i', hi', hii⟩ x hx hxs
  have hxN : x ∈ NNt X om Gt ist κ w.length (DigitWordValue (qq X) (w.map (LetterToNat X))) := by
    refine ⟨(action_digitWordValue_eq_model_word_action X om Gt ist hGt κ w x).trans hx, ?_⟩
    refine Submodule.span_mono ?_ hxs
    rintro z ⟨x', hx', u, u', hperm, rfl⟩
    refine ⟨x', (action_digitWordValue_eq_model_word_action X om Gt ist hGt κ w x').trans hx', u.map (LetterToNat X),
      u'.map (LetterToNat X), ?_, hperm.map _, ?_⟩
    · intro d hd j'
      obtain ⟨e, -, rfl⟩ := List.mem_map.1 hd
      exact (e j').2
    · exact congrArg₂ (fun a b : Gt.A (κ + 1) => a - b) (twoAdicTraceWeights_eq_map_letterToNat X om Gt hGt κ u x')
        (twoAdicTraceWeights_eq_map_letterToNat X om Gt hGt κ u' x')
  rw [modelSumAction_eq_groupRingAction X om Gt Kt yt ht act κ n i' i hii x]
  exact hIs1 i' hi' x hxN

end

end Hzk
end G
end PadicSections
