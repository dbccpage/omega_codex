import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.InvariantForm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Derivations.RationalRelations
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CupProduct.ProductDecomposition
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Derivations.OperatorExistence

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open AbsoluteGrothendieck Matrix Filter
theorem cm_of (an : LogarithmConvergenceBounds) (_ : LayerCohomology) : InducedOperatorGroupLaw := by
  intro p _ X w ν T O c f nt o oO h
  obtain ⟨N, le, n, -, -, -, k⟩ := B.dc an p X O oO
  have h' : IsKilledByAugmentationPower N c f := ⟨h.1, fun l a b => h.2 l a fun x m => le (b x m)⟩
  obtain ⟨t, -, d, u, v, a, e⟩ := k c f h'
  obtain ⟨m, ρ, φ, r, -, s, -⟩ := ((an p X).2 N c n).2.2
  obtain ⟨T', o'⟩ := op_ex nt
  have z : ∀ g, IsKilledByAugmentationPower N c g → T g = T' g := fun g b => by obtain ⟨x, rfl⟩ := s g b; rw [o _ ρ φ r, o' _ ρ φ r]
  refine ⟨?_, fun x y => ?_⟩
  · obtain ⟨x, rfl⟩ := s f h'
    have := (nt.2 _ Unit ρ 1 r.1 continuous_const).1 (of fun _ i => φ i 1) (.of_forall fun e => by
      ext _ i
      simpa [mul_apply, mul_comm] using ((r.2 i).2 e 1).symm)
    rw [nu_unit_one_eq_zero nt, Matrix.zero_mul] at this
    have := congrFun (congrArg (· *ᵥ x) this) ()
    simp only [← mulVec_mulVec, zero_mulVec] at this
    rw [o _ ρ φ r]
    rw [B.baseChange_mulVec_apply_eq_row_form] at this
    exact this
  rw [B.operator_apply_mul_eq_sum_leibniz an nt o n a f h' e, z _ (t y).2, z _ (t x).1, show (fun q => f (q * y)) = ∑ k, v k y • u k from funext fun q => by simp [e, mul_comm],
    show (fun q => f (x * q)) = ∑ k, u k x • v k from funext fun q => by simp [e]]
  simp [z _ (a _).1, z _ (a _).2, Finset.sum_add_distrib, mul_comm]
end ProPGrothendieck.SurfaceGroupOuterActions.C
