import Gln.GaussianModel.Arakelov.Hodge.Pullback
import Gln.GaussianModel.Arakelov.Hodge.PureTypeClass
import Gln.GaussianModel.Arakelov.Hodge.DifferentialForms.CubicHolomorphicForm

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Hodge
open CategoryTheory MonoidalCategory CartesianMonoidalCategory GaussianVarieties GaussianVarieties.Weil GaussianFoundations.Laurent RamanujanBound ComplexConjugate Super Module
variable {F R : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [IsHard (lin R)] [AlgClosed R] {γ : Germs F R} [Algebra Qbar ℂ] {C : Currents γ} (s : Classes C)
  {X Y : Factor} {W : Obj} [W.HasMovingFactors] {m n : ℤ}
namespace Classes

theorem mul {a b} (h : a ∈ cycles W.S m) (k : b ∈ cycles W.S n) : s.cls (m + n) W (a * b) = s.cls m W a * s.cls n W b := by
  have := s.pull (.lift (.id W) (.id W)) (times_cycles h k)
  rw [s.times h k] at this; simpa [Arrow.times_eq, cross] using this

theorem exists_odd : ∃ X, ∃ a ∈ closed (obj X).S, a ∈ type _ 1 0 ∧ s.cls 1 (obj X) a ≠ 0 ∧ s.cls (-1) (obj X) a.bar ≠ 0 := by
  obtain ⟨X, d, ne, a, h, k, f, c, smooth, pos, e⟩ := Cubic.exists_form
  obtain ⟨t, has, nz⟩ := C.positive d ne smooth pos
  have p : a ∈ cycles (obj X).S 1 := recast (mem_cycles h k)
  have q : a * a.bar ∈ cycles (obj X).S 0 := recast (mem_cycles (mul_mem h (bar_closed h)) (type_mul k (bar_type k)))
  refine ⟨X, a, h, k, ne_zero_and_ne_zero_of_mul fun z => nz ?_⟩
  rw [← s.mul p (bar_cycles p), add_neg_cancel, s.zero q] at z
  rw [e, map_smul, C.value has q, z, mul_zero, map_zero, smul_zero]

theorem morphism {g : GaussianVarieties.Statement.Morphism X Y} (c : Choice g) {a} (h : a ∈ cycles _ m) : s.cls m (obj X) (c.pull a) = Weil.pull γ g (s.cls m (obj Y) a) := by
  have d := Classical.arbitrary (Choice (Weil.right (space (rows g)) Y))
  rw [← (d.induced.comp (Arrow.of (matrix g)).isMap.induced).unique c.induced (c.factor d) (closed_basic h.1), Weil.pull_apply]
  refine (s.pull (.of (matrix g)) (d.pull_cycles h)).trans (congrArg (H.pull (matrix g)) (seg_injective γ ?_))
  rw [seg_pullRight, ← Arrow.of_hom (seg ..), ← s.pull (.of (seg _ Y)) (d.pull_cycles h), d.seg_pull (closed_basic h.1), s.pull (.snd _ (obj Y)) h, Arrow.snd_hom]

end Classes
end Arakelov.Hodge
