import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.InvariantForm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Coderivation

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck Matrix Filter
theorem commutation_of_stableNormalLevels (an : LogarithmConvergenceBounds₂) (dc : StableNormalLevels) : OperatorGroupLawCompatibility := by
  intro p _ X w ν T O c f nt o oO h
  obtain ⟨N, le, n, -, -, -, k⟩ := dc p X O oO
  have h' : IsKilledByIteratedDifferences N c f := ⟨h.1, fun l a b => h.2 l a fun x m => le (b x m)⟩
  obtain ⟨-, -, d, u, v, a, e⟩ := k c f h'
  obtain ⟨m, ρ, φ, r, -, s, -⟩ := ((an p X).2 N c n).2.2
  have l : ∀ (b : Fin d → ℂ_[p]) (x : Fin d → Fin m → ℂ_[p]), ∑ k, b k • cb φ (x k) = cb φ (∑ k, b k • x k) := fun b x => funext fun q => by
    simp only [cb, Finset.sum_apply, Pi.smul_apply, Finset.smul_sum, smul_comm (b _)]
    exact Finset.sum_comm
  have z : ∀ (b : Fin d → ℂ_[p]) (g : Fin d → X.F), (∀ k, IsKilledByIteratedDifferences N c (g k)) → T (∑ k, b k • g k) = ∑ k, b k • T (g k) := fun b g t => by
    choose x hx using fun k => s _ (t k)
    simp only [hx, l, o _ ρ φ r, mulVec_sum, mulVec_smul]
  refine ⟨?_, fun x y => ?_⟩
  · obtain ⟨x, rfl⟩ := s f h'
    have := (nt.2 _ Unit ρ 1 r.1 continuous_const).1 (of fun _ i => φ i 1) (.of_forall fun e => by
      ext _ i
      simpa [mul_apply, mul_comm] using ((r.2 i).2 e 1).symm)
    rw [C.nu_unit_one_eq_zero nt, Matrix.zero_mul] at this
    have := congrFun (congrArg (· *ᵥ x) this) ()
    simp only [← mulVec_mulVec, zero_mulVec] at this
    rw [o _ ρ φ r]
    rw [B.baseChange_mulVec_apply_eq_row_form] at this
    exact this
  rw [coderivation_apply_mul_eq_sum an nt o n a f h' e, show (fun q => f (q * y)) = ∑ k, v k y • u k from funext fun q => by simp [e, mul_comm],
    show (fun q => f (x * q)) = ∑ k, u k x • v k from funext fun q => by simp [e], z _ _ fun k => (a k).1, z _ _ fun k => (a k).2]
  simp [Finset.sum_add_distrib, mul_comm]
end ProPGrothendieck.SurfaceGroupOuterActions.K
