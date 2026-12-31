import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.Schreier.SpanningTrees
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.Schreier.SchreierFreeGenerators

namespace AbsoluteGrothendieck.CurveGroupType.SchreierSpanningTrees
noncomputable section
open Classical

theorem sc_act {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (U : Subgroup F) [Finite (F ⧸ U)] :
    ∃ (_ : MulAction F (Fin U.index)) (b : Fin U.index),
      (∀ f : F, f • b = b ↔ f ∈ U) ∧ ∀ x : Fin U.index, ∃ f : F, f • b = x := by
  let E : F ⧸ U ≃ Fin U.index := Finite.equivFin (F ⧸ U)
  refine ⟨{ smul := fun f x => E (f • E.symm x)
            one_smul := fun x => ?_
            mul_smul := fun f g x => ?_ }, E ((1 : F) : F ⧸ U), fun f => ?_, fun x => ?_⟩
  · change E ((f * g) • E.symm x) = E (f • E.symm (E (g • E.symm x)))
    rw [E.symm_apply_apply, mul_smul]
  · change E ((1 : F) • E.symm x) = x
    rw [one_smul, E.apply_symm_apply]
  · change E (f • E.symm (E ((1 : F) : F ⧸ U))) = _ ↔ _
    rw [E.symm_apply_apply, E.apply_eq_iff_eq, sc_quot_b]
  · obtain ⟨f, hf⟩ := sc_quot_tr U (E.symm x)
    refine ⟨f, ?_⟩
    change E (f • E.symm (E ((1 : F) : F ⧸ U))) = _
    rw [E.symm_apply_apply, hf, E.apply_symm_apply]

theorem schreierBasis_statement : Sch_Cut := by
  intro F _ _ _ _ _ _ ι _ e U he hU
  have : Finite (F ⧸ U) := Subgroup.quotient_finite_of_isOpen U hU
  obtain ⟨_, b, hb, htr⟩ := sc_act U
  obtain ⟨t, T, ⟨-, ht', h1, hT, hc⟩, hs⟩ := sc_tree (fun i : ι => (e i)⁻¹) b (sc_conn he hb htr hU)
  have ht : ∀ x : Fin U.index, t x • b = x := fun x => ht' x (Finset.mem_univ x)
  have hm : ∀ a : Fin U.index × ι, a ∉ (T.map (Equiv.prodComm ι (Fin U.index)).toEmbedding)ᶜ ↔ (a.2, a.1) ∈ T := by
    intro a
    rw [Finset.mem_compl, not_not, Finset.mem_map_equiv]
    rfl
  have h0 : ∀ a : Fin U.index × ι, a ∉ (T.map (Equiv.prodComm ι (Fin U.index)).toEmbedding)ᶜ →
      sc_k hb ht (e a.2) a.1 = 1 := by
    intro a ha
    have h := (hT _ ((hm a).1 ha)).2.2.2
    apply Subtype.ext
    simp only [sc_k] at h ⊢
    rw [h]
    simp
  refine ⟨fun x => (t x)⁻¹, fun f => f⁻¹ • b, fun a => sc_k hb ht (e a.2) a.1,
    (T.map (Equiv.prodComm ι (Fin U.index)).toEmbedding)ᶜ, ⟨fun f f' => ?_, fun x => ?_⟩, fun x i => ?_, h0, ?_, ?_⟩
  · rw [← hb, mul_smul, inv_smul_eq_iff, eq_comm]
  · simp only [inv_inv, ht]
  · simp only [sc_k, inv_inv, mul_inv_rev, mul_smul, ht]
  · have h := Finset.card_compl_add_card (T.map (Equiv.prodComm ι (Fin U.index)).toEmbedding)
    rw [Finset.card_map, Fintype.card_prod, Fintype.card_fin] at h
    rw [Finset.card_univ, Fintype.card_fin] at hc
    omega
  · refine sc_free he hb ht h1 hU _ h0 fun S hS h x => hs S hS ?_ x (Finset.mem_univ x)
    rintro ⟨i, y⟩ hz
    exact h (y, i) ((hm (y, i)).2 hz)

end
end AbsoluteGrothendieck.CurveGroupType.SchreierSpanningTrees
