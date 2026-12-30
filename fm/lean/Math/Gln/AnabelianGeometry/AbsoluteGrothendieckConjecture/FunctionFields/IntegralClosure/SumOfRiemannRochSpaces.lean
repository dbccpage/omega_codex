import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.TraceStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.RiemannRoch

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
open Module

theorem exists_place_liesOverInfty : ∃ P : Place k F, LiesOverInfty P := by
  by_contra hno
  push Not at hno
  have hreg : ∀ V : Place k F, 0 ≤ ord V (algebraMap (RatFunc k) F RatFunc.X) := by
    intro V
    apply (mem_iff_ord V _).mp
    exact (V.1.valuation_le_one_iff _).mp (not_lt.mp (hno V))
  obtain ⟨c, hc⟩ := const_of_regular hreg
  rw [IsScalarTower.algebraMap_apply k (RatFunc k) F c] at hc
  have h2 := (algebraMap (RatFunc k) F).injective hc
  rw [RatFunc.algebraMap_eq_C] at h2
  have h3 := congrArg RatFunc.intDegree h2
  rw [RatFunc.intDegree_X, RatFunc.intDegree_C] at h3
  exact one_ne_zero h3

theorem riemannRochSpace_inf (D E : Dv k F) : RiemannRochSubspace₄ D ⊓ RiemannRochSubspace₄ E = RiemannRochSubspace₄ (D ⊓ E) := by
  ext f
  rw [Submodule.mem_inf, mem_riemannRochSpace_iff₆, mem_riemannRochSpace_iff₆, mem_riemannRochSpace_iff₆]
  by_cases hf : f = 0
  · simp [hf]
  simp only [hf, false_or, Finsupp.inf_apply]
  constructor
  · rintro ⟨h1, h2⟩ V
    have := h1 V
    have := h2 V
    rcases min_choice (D V) (E V) with h | h <;> rw [h] <;> assumption
  · intro h
    refine ⟨fun V => ?_, fun V => ?_⟩
    · have := h V
      have := min_le_left (D V) (E V)
      omega
    · have := h V
      have := min_le_right (D V) (E V)
      omega

theorem riemannRochSpace_sup_of_deg_inf_ge {D E : Dv k F} (h : 2 * (gen k F : ℤ) - 1 ≤ deg (D ⊓ E)) :
    RiemannRochSubspace₄ D ⊔ RiemannRochSubspace₄ E = RiemannRochSubspace₄ (D ⊔ E) := by
  have e : D ⊓ E + D ⊔ E = D + E := by
    ext V
    simp only [Finsupp.add_apply, Finsupp.inf_apply, Finsupp.sup_apply]
    exact min_add_max (D V) (E V)
  have hdeg : deg (D ⊓ E) + deg (D ⊔ E) = deg D + deg E := by
    rw [← deg_add, ← deg_add, e]
  have hD := deg_mono (inf_le_left : D ⊓ E ≤ D)
  have hE := deg_mono (inf_le_right : D ⊓ E ≤ E)
  have h1 := (riemann_roch_of_large_deg (D := D) (by omega)).2
  have h2 := (riemann_roch_of_large_deg (D := E) (by omega)).2
  have h3 := (riemann_roch_of_large_deg (D := D ⊓ E) h).2
  have h4 := (riemann_roch_of_large_deg (D := D ⊔ E) (by omega)).2
  rw [dim_eq_finrank_riemannRochSpace] at h1 h2 h3 h4
  have : FiniteDimensional k (RiemannRochSubspace₄ D) := riemannRochSpace_finiteDimensional D
  have : FiniteDimensional k (RiemannRochSubspace₄ E) := riemannRochSpace_finiteDimensional E
  have : FiniteDimensional k (RiemannRochSubspace₄ (D ⊔ E)) := riemannRochSpace_finiteDimensional _
  have hle : RiemannRochSubspace₄ D ⊔ RiemannRochSubspace₄ E ≤ RiemannRochSubspace₄ (D ⊔ E) := sup_le (riemannRochSpace_mono₁₁ le_sup_left) (riemannRochSpace_mono₁₁ le_sup_right)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (RiemannRochSubspace₄ D) (RiemannRochSubspace₄ E)
  rw [riemannRochSpace_inf] at hsum
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  omega

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
