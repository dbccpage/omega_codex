import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSetProper.ThetaNonzero

namespace PadicSections
namespace G

theorem constantCoeff_eq_zero_of_mem_variablesIdeal {k : Type} [Field k] {g : ℕ} {f : MvPowerSeries (Fin g) k}
    (hf : f ∈ VariablesIdeal₂ k g) : MvPowerSeries.constantCoeff f = 0 := by
  have : VariablesIdeal₂ k g ≤ RingHom.ker (MvPowerSeries.constantCoeff (σ := Fin g) (R := k)) := by
    unfold VariablesIdeal₂
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    simp [MvPowerSeries.constantCoeff_X]
  exact this hf

theorem variablesIdeal_le_jacobson_bot {k : Type} [Field k] (g : ℕ) : VariablesIdeal₂ k g ≤ Ideal.jacobson ⊥ := by
  rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
  intro f hf
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
    constantCoeff_eq_zero_of_mem_variablesIdeal hf]
  exact not_isUnit_zero

theorem HMax_pow_le_span_of_le_sup_nakayama {k : Type} [Field k] (g N : ℕ) (S : Set (MvPowerSeries (Fin g) k))
    (h : VariablesIdeal₂ k g ^ N ≤ Ideal.span S ⊔ VariablesIdeal₂ k g ^ (N + 1)) : VariablesIdeal₂ k g ^ N ≤ Ideal.span S := by
  have hfg : (VariablesIdeal₂ k g).FG := Submodule.fg_span (Set.finite_range _)
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (Ideal.FG.pow hfg) (variablesIdeal_le_jacobson_bot g) ?_
  rw [smul_eq_mul, ← pow_succ']
  exact h

end G
end PadicSections
