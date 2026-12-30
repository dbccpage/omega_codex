import Gln.AbelianVarieties.UniformBounds.Torsion.InvariantPairing
import Gln.AbelianVarieties.EffectiveTheta.Variety.Nonvacuity

set_option autoImplicit false

theorem AbelianUniformBounds.P.per : AbelianUniformBounds.PeriodLatticeExistence := by
  intro K _ A _ σ
  refine ⟨?_, ?_, ?_⟩
  · let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic K AbelianTheorem.Algebraic :=
      ⟨fun x => ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).tower_top K⟩
    exact ⟨(IsAlgClosed.lift : AbelianTheorem.Algebraic →ₐ[K] ℂ), AlgHom.comp_algebraMap _⟩
  · obtain ⟨U, t, u, h⟩ := ThetaBound.exists_isExp (AbelianUniformBounds.av A) σ
    exact ⟨u.ker, u, U, t, rfl, h.1, h.2, h.3, h.4⟩
  · rintro e g Φ Λ ⟨F, hj, -, -⟩ ⟨u, U, t, rfl, h1, h2, h3, h4⟩
    have d := F.dim_eq
    subst d
    obtain ⟨P, b, -⟩ := AbelianUniformBounds.P.InvariantFormPairing.frame F (U := U) (t := t) (u := u) ⟨h1, h2, h3, h4⟩
    exact ⟨P, by rw [hj]; exact b⟩
