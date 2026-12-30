import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.NonzeroUniformWeights.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.OperatorExistence.Main

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.U1 Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]
open Classical

theorem sum_lagrange_polynomial_eq_one (S : Finset ℤ) (hS : S.Nonempty) : ∑ k ∈ S, u1_P p S k = 1 := by
  classical
  have hmem : ∀ k ∈ S, insert (k : ℂ_[p]) (S.image fun j : ℤ => (j : ℂ_[p])) =
      S.image fun j : ℤ => (j : ℂ_[p]) := fun k hk =>
    Finset.insert_eq_of_mem (Finset.mem_image_of_mem _ hk)
  calc ∑ k ∈ S, u1_P p S k
      = ∑ k ∈ S, Lagrange.basis (S.image fun j : ℤ => (j : ℂ_[p])) id (k : ℂ_[p]) :=
        Finset.sum_congr rfl fun k hk => by rw [u1_P, hmem k hk]
    _ = ∑ x ∈ S.image (fun j : ℤ => (j : ℂ_[p])),
          Lagrange.basis (S.image fun j : ℤ => (j : ℂ_[p])) id x :=
        (Finset.sum_image (fun a _ b _ h => Int.cast_injective h)).symm
    _ = 1 := Lagrange.sum_basis (Set.injOn_id _) (hS.image _)

theorem eigenspace_eq_bot_of_not_mem {W : Type} [AddCommGroup W] [Module ℂ_[p] W] (A : Module.End ℂ_[p] W)
    (S : Finset ℤ) (hA : aeval A (∏ j ∈ S, (X - C (j : ℂ_[p]))) = 0) (k : ℤ) (hk : k ∉ S) :
    Module.End.eigenspace A (k : ℂ_[p]) = ⊥ := by
  rw [eq_bot_iff]
  intro φ hφ
  rw [Module.End.mem_eigenspace_iff] at hφ
  have hz := congrArg (fun T : Module.End ℂ_[p] W => T φ) hA
  simp only [AbsoluteGrothendieck.SenOperatorFreeProP.GaloisTransport.aeval_apply_eq_eval_smul_of_eigenvector₄ A _ φ hφ, LinearMap.zero_apply] at hz
  have hne : (∏ j ∈ S, (X - C (j : ℂ_[p]))).eval (k : ℂ_[p]) ≠ 0 := by
    rw [eval_prod, Finset.prod_ne_zero_iff]
    intro j hj
    rw [eval_sub, eval_X, eval_C, sub_ne_zero]
    intro h
    exact hk (Int.cast_injective h ▸ hj)
  exact (Submodule.mem_bot _).2 ((smul_eq_zero.1 hz).resolve_left hne)

theorem senOperatorDiagonalisable_holds : senOperatorDiagonalisable p := by
  classical
  intro H0 F _ _ _ _ _ _ ρ hyp Ph _ _ _ _ _ _ g gen pr ρt e hL N hNn hNo Th hTh
  obtain ⟨hfd, -, -, ⟨S, hS⟩, -⟩ := AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_main p H0 F ρ hyp N hNn hNo
  have kS := u1_kill p Th S (insert 0 S) (Finset.subset_insert _ _) (hS Th hTh)
  refine ⟨insert 0 S, fun k hk => ?_, ?_⟩
  · show Module.finrank ℂ_[p] (Module.End.eigenspace Th (k : ℂ_[p])) = 0
    rw [eigenspace_eq_bot_of_not_mem p Th _ kS k hk, finrank_bot]
  · apply Nat.cast_injective (R := ℂ_[p])
    push_cast
    have ht : ∀ k ∈ insert 0 S, ((mult p N Th k : ℕ) : ℂ_[p]) =
        LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p N) (aeval Th (u1_P p (insert 0 S) k)) := fun k _ =>
      ((u1_proj p Th (insert 0 S) k kS).2.2).symm
    rw [Finset.sum_congr rfl ht, ← map_sum (LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p N)),
      ← map_sum (aeval Th), sum_lagrange_polynomial_eq_one p _ (Finset.insert_nonempty _ _), map_one,
      LinearMap.trace_one]

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
