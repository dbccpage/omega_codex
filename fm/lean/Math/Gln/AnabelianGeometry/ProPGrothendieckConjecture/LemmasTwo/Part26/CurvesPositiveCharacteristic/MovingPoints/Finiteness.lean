import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.FullFibre

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion.C Finsupp Matrix
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv LL dm)
open scoped Classical
theorem finite_agreement_of_ne {k : Type} [Field k] [IsAlgClosed k] {Y T : Fn k} {m n : CurveMapWithPlaces k Y.F T.F} (h : m.ψ ≠ n.ψ) : {τ | m.π τ = n.π τ}.Finite := by
  obtain ⟨a, h⟩ := DFunLike.ne_iff.1 h
  refine ((ord_finite (m.ψ a - n.ψ a)).union (finite_setOf_poles₃ (m.ψ a))).subset fun τ o => by_contra fun z => ?_
  simp only [Set.mem_union, Function.mem_support, not_or, not_not, Set.mem_ofPred_eq] at z o
  obtain ⟨c, e⟩ := exists_value_thm τ z.2
  have b0 : a - algebraMap k _ c ≠ 0 := fun i => h (by simp [sub_eq_zero.1 i])
  rw [← m.ψ.commutes, ← map_sub, val_lt_one_iff, or_iff_right ((_root_.map_ne_zero _).2 b0)] at e
  have i := m.ov τ (a - algebraMap k _ c)⁻¹
  rw [o, ← n.ov, mem_iff_ord, mem_iff_ord, map_inv₀, map_inv₀, ord_inv, ord_inv] at i
  have := ord_add_ge τ (g := -n.ψ (a - algebraMap k _ c)) (.inr e) (.inr (by rw [ord_neg]; omega))
  rw [map_sub, map_sub, m.ψ.commutes, n.ψ.commutes, ← sub_eq_add_neg, sub_sub_sub_cancel_right, or_iff_right (sub_ne_zero.2 h)] at this
  omega
theorem fullFibreStatement_of_curvePullback (pb : CurvePullbackStatement) : FullFibreStatement := by
  intro k _ _ Y T m h
  choose u hu using fun V : Place k Y.F => exists_isUnif_thm V
  have := Nat.finite_of_card_ne_zero (h.trans_ne ((pb k Y T).2 m u hu).2.1)
  have := infinite_places (k := k) (F := T.F)
  choose n e using fun γ : {γ : T.F ≃ₐ[k] T.F // ∀ a, γ (m.ψ a) = m.ψ a} => (pb k T T).1 γ.1
  obtain ⟨τ, o⟩ := (Set.finite_iUnion fun q : {q : _ × _ // q.1 ≠ q.2} => finite_agreement_of_ne (m := n q.1.1) (n := n q.1.2) fun i =>
    q.2 (Subtype.ext (AlgEquiv.coe_toAlgHom_injective (by rwa [e, e] at i)))).infinite_compl.nonempty
  refine ⟨m.π τ, (Set.finite_range fun γ => (n γ).π τ).toFinset, ?_, fun σ i => ?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ (Set.finite_range _), ← h]
    exact Set.ncard_range_of_injective fun γ δ i => by_contra fun z => o (Set.mem_iUnion.2 ⟨⟨(γ, δ), z⟩, i⟩)
  · obtain ⟨γ, rfl⟩ := (Set.Finite.mem_toFinset _).1 i
    exact Subtype.ext (SetLike.ext fun a => by rw [← m.ov, ← (n γ).ov, e, ← m.ov]; exact (congrArg (· ∈ τ.1) (γ.2 a)).to_iff)
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
