import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.AxLemma.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.AxLemma.Induction

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.AxLemma

universe u v

theorem axLemmaFiniteNormal_thm : axLemmaFiniteNormal.{u, v} := by
  intro F _ _ _ _ E _ _ _ _ p hp hpF x ε hε
  have hε0 : 0 ≤ ε := by simpa [spectralNorm_zero] using hε AlgEquiv.refl
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.of_finite F E
  have : Algebra.IsAlgebraic F (AlgebraicClosure E) :=
    Algebra.IsAlgebraic.trans F E (AlgebraicClosure E)
  have hτ : ∀ τ : AlgebraicClosure E ≃ₐ[F] AlgebraicClosure E,
      spectralNorm F (AlgebraicClosure E)
        (τ (algebraMap E (AlgebraicClosure E) x) - algebraMap E (AlgebraicClosure E) x) ≤ ε := by
    intro τ
    rw [← AlgEquiv.restrictNormal_commutes τ E x, ← map_sub, ← spectralNorm.eq_of_tower]
    exact hε _
  obtain ⟨y, hy⟩ := ax_exists_spectralNorm_sub_algebraMap_le_of_conj_le (F := F) (L := AlgebraicClosure E) hp hpF _
    (algebraMap E (AlgebraicClosure E) x) rfl ε hτ
  refine ⟨y, ?_⟩
  rw [spectralNorm.eq_of_tower (L := AlgebraicClosure E), map_sub,
    ← IsScalarTower.algebraMap_apply]
  refine hy.trans (mul_le_mul_of_nonneg_right ?_ hε0)
  calc (p : ℝ) ^ axExponent p _ ≤ (p : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hp1 (axExponent_le_two _ _)
    _ = (p : ℝ) ^ 2 := by norm_cast

theorem axLemmaFiniteNormal_normed {F : Type u} [NontriviallyNormedField F] [IsUltrametricDist F]
    [CompleteSpace F] [CharZero F] {E : Type v} [NormedField E] [NormedAlgebra F E]
    [FiniteDimensional F E] [Normal F E] {p : ℕ} (hp : p.Prime) (hpF : ‖(p : F)‖ = (p : ℝ)⁻¹)
    (x : E) (ε : ℝ) (hε : ∀ σ : E ≃ₐ[F] E, ‖σ x - x‖ ≤ ε) :
    ∃ y : F, ‖x - algebraMap F E y‖ ≤ (p : ℝ) ^ 2 * ε := by
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.of_finite F E
  simp only [NormedAlgebra.norm_eq_spectralNorm F] at hε ⊢
  exact axLemmaFiniteNormal_thm F E p hp hpF x ε hε

end AbsoluteGrothendieck.PadicPeriodAnalysis.AxLemma
