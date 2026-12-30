import Gln.GaussianModel.ArthurParameters.Satake.SecondFactorTrace

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Satake
open Matrix Cartan
variable {ι : Type} [Fintype ι] [DecidableEq ι] (C : Cartan ι)

variable {C} in
theorem exists_sum {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (V : Rep C m) {W : Rep C n} (good : ∀ l : Level (C.times C), l.Good (V.factor false))
    (small : W.IsSmall) {i a} (pos : 0 < C.A i ⬝ᵥ W.wt a) {P} (p : V.IsProjector P) : ∃ S : List _, S.sum = P ∧ ∀ Q ∈ S, V.IsProjector Q ∧ P * Q = Q ∧ IsTuned V.toDualRep Q := by
  obtain ⟨S, sum, k⟩ := Rep.Maps.exists_minimal (V := V) (Sum.forall.2 ⟨fun i => (p.e i).symm, fun i => (p.f i).symm⟩) p.idem
  refine ⟨S, sum, fun Q m => ?_⟩
  obtain ⟨min, e⟩ := k Q m
  exact ⟨⟨min.idem, fun i => (min.maps (.inl i)).symm, fun i => (min.maps (.inr i)).symm⟩, e, isTuned good min small pos⟩

theorem exists_tuned [Nonempty ι] : ∃ (m : Type) (_ : Fintype m) (_ : DecidableEq m) (V : DualRep C m) (σ : Equiv.Perm m),
    (∀ i, V.e i ≠ 0) ∧ (∀ a, V.wt (σ a) = -V.wt a) ∧ ∀ N P, (V.pow (Fin N)).IsProjector P →
      ∃ S : List _, S.sum = P ∧ ∀ Q ∈ S, (V.pow (Fin N)).IsProjector Q ∧ P * Q = Q ∧ IsTuned (V.pow (Fin N)) Q := by
  obtain ⟨m, _, _, V, σ, small, pos, dual⟩ := exists_small C
  choose a pos using pos
  refine ⟨m, _, _, V.toDualRep, σ, fun i z => (pos i).ne' (by simpa [z] using congr($(V.lie i i) (a i) (a i)).symm), dual, fun N P p => ?_⟩
  exact exists_sum (V.power N) (·.good_factor small N) small (pos (Classical.arbitrary ι)) p

end ArthurParameters.Satake
