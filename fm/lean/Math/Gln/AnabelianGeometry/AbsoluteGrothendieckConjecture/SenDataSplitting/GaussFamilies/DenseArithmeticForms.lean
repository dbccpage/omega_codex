import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFamilies.ClosureAlgebraicallyClosed
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.KummerKrasner.Generators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.JetStatements

noncomputable section

namespace AbsoluteGrothendieck.W71.GaussFamilies

open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial
open scoped IntermediateField

variable {p : ℕ} [Fact p.Prime]

theorem isometry_apply_mem_closure_algebraicClosure {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (K : Subfield CC)
    (hp : ‖(p : CC)‖ = (p : ℝ)⁻¹) (io : ℂ_[p] →+* CC) (hio : ∀ a, ‖io a‖ = ‖a‖) (a : ℂ_[p]) :
    io a ∈ gh_Ab K := by
  have hcio : Continuous io := (AddMonoidHomClass.isometry_of_norm io hio).continuous
  have h1 : ∀ c : ℚ_[p], io (algebraMap ℚ_[p] ℂ_[p] c) ∈ gh_Ab K := by
    intro c
    have hc : Continuous fun c : ℚ_[p] => io (algebraMap ℚ_[p] ℂ_[p] c) :=
      (AddMonoidHomClass.isometry_of_norm (io.comp (algebraMap ℚ_[p] ℂ_[p]))
        (fun c => by simp [hio, padicComplex_norm_algebraMap])).continuous
    refine (Padic.denseRange_ratCast p).induction_on c ((gh_Ab_closed K).preimage hc) ?_
    intro r
    change io (algebraMap ℚ_[p] ℂ_[p] (r : ℚ_[p])) ∈ gh_Ab K
    rw [map_ratCast, map_ratCast]
    exact SubfieldClass.ratCast_mem _ r
  have h2 : ∀ b : PadicAlgCl p, io (algebraMap (PadicAlgCl p) ℂ_[p] b) ∈ gh_Ab K := by
    intro b
    have hb : IsIntegral ℚ_[p] b := Algebra.IsIntegral.isIntegral b
    let f : PadicAlgCl p →+* CC := io.comp (algebraMap (PadicAlgCl p) ℂ_[p])
    have hf : ∀ c : ℚ_[p], f (algebraMap ℚ_[p] (PadicAlgCl p) c) = io (algebraMap ℚ_[p] ℂ_[p] c) := by
      intro c
      change io (algebraMap (PadicAlgCl p) ℂ_[p] (algebraMap ℚ_[p] (PadicAlgCl p) c)) = _
      rw [← IsScalarTower.algebraMap_apply]
    refine gh_Ab_mem K hp _ ⟨(minpoly ℚ_[p] b).map (f.comp (algebraMap ℚ_[p] (PadicAlgCl p))),
      (Polynomial.map_ne_zero_iff (RingHom.injective _)).2 (minpoly.ne_zero hb), fun n => ?_, ?_⟩
    · rw [coeff_map, RingHom.comp_apply, hf]; exact h1 _
    · change eval (f b) _ = 0
      rw [eval_map, ← Polynomial.hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]
  refine (UniformSpace.Completion.denseRange_coe (α := PadicAlgCl p)).induction_on a
    ((gh_Ab_closed K).preimage hcio) ?_
  intro b
  exact h2 b

variable {g : ℕ} (G : GaussField₂ p g)

theorem isClosed_FF₃ : IsClosed (G.FF : Set G.CC) := by rw [G.FF_eq]; exact isClosed_closure

theorem mem_FF_of_mem_constants₃ (c : G.CC) (hc : c ∈ G.C') : c ∈ G.FF := by
  change c ∈ (G.FF : Set G.CC); rw [G.FF_eq]; exact subset_closure (Subfield.subset_closure (Or.inl hc))

theorem theta_mem_FF₂ (k : Fin g) : G.θ k ∈ G.FF := by
  change G.θ k ∈ (G.FF : Set G.CC); rw [G.FF_eq]
  exact subset_closure (Subfield.subset_closure (Or.inr ⟨k, rfl⟩))

theorem genOver_FF_self_zero_X : GaussFieldAbelConverse.GenOver G.FF G.FF 0 X := by
  refine ⟨monic_X, fun n => ⟨?_, ?_⟩, by simp, fun q hq0 _ hq => ?_, ?_⟩
  · rw [coeff_X]; split_ifs
    · exact one_mem _
    · exact zero_mem _
  · rw [coeff_X]; split_ifs <;> simp
  · rw [natDegree_X]
    by_contra h
    have h0 : q.natDegree = 0 := by omega
    rw [eq_C_of_natDegree_eq_zero h0] at hq hq0
    simp only [eval_C] at hq
    exact hq0 (by rw [hq, C_0])
  · rw [Set.union_eq_left.2 (Set.singleton_subset_iff.2 (zero_mem G.FF)), Subfield.closure_eq]

end AbsoluteGrothendieck.W71.GaussFamilies
