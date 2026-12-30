import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.FullFibre

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion.C Finsupp Matrix
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv LL dm)
open scoped Classical
theorem walkStep_holds : WalkStep := by
  intro A I _ N B S a e z s _ m h
  have := Fintype.ofFinite N
  have n : ∀ w, {c ∈ N | w + c ∈ B}.ncard = ∑ c : N, if w + c ∈ B then 1 else 0 := fun w => by
    rw [← Finset.card_filter, ← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Subtype.val_injective]
    congr 1
    ext c
    simp [and_comm]
  have q : S.card * {c ∈ N | z + c ∈ B}.ncard = ∑ i ∈ S, ∑ c : N, if z + c + a i ∈ B then 1 else 0 := by
    rw [← smul_eq_mul, ← Finset.sum_const, n]
    exact Finset.sum_congr rfl fun i o => (Fintype.sum_equiv (Equiv.addRight (⟨a i, m i o⟩ : N)) _ _ fun c => by rw [add_assoc]; rfl).symm
  rw [q, Finset.sum_comm, n, Nat.card_eq_fintype_card, mul_comm e, ← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [← Finset.card_filter]
  split_ifs with o
  · exact (Finset.card_filter_le _ _).trans (by omega)
  · have := h c c.2 (by rwa [add_right_comm])
    rwa [← Finset.coe_filter, Set.ncard_coe_finset] at this
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
