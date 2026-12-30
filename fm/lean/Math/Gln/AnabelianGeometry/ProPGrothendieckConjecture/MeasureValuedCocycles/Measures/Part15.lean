import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.TestFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative

theorem padic_measure_lemma_fifteen : TranslationInvariantMeasures := by
  intro p _ j m hm h k φ
  let T (c : ℕ) (ψ : LC p (j + 1) k) : LC p (j + 1) k :=
    ⟨fun t => ψ fun i => t i + c, ψ.isLocallyConstant.comp_continuous (by fun_prop)⟩
  have hT (c : ℕ) (ψ : LC p (j + 1) k) : m k (T c ψ) = m k ψ := by
    induction c with
    | zero => congr 1; ext t; simp [T]
    | succ c ih =>
      rw [← ih]
      refine (h k _ _ fun t => ?_).symm
      simp only [map_one, one_pow, one_mul]
      change ψ _ = ψ _
      congr 1
      funext i
      simp only [Function.comp, Nat.cast_succ]
      ring
  obtain ⟨N, hN⟩ := exists_level_of_isLocallyConstant φ φ.isLocallyConstant
  let θ : ℤ_[p] → ZMod (p ^ k) := fun t => ((PadicInt.toZModPow (N + k) t).val / p ^ N : ℕ)
  have hp : 0 < p ^ N := pow_pos (Fact.out : p.Prime).pos _
  have hθ (t : ℤ_[p]) : θ (t + (p ^ N : ℕ)) = θ t + 1 := by
    simp only [θ]
    rw [map_add, map_natCast, ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
    generalize (PadicInt.toZModPow (N + k) t).val = v
    rw [pow_add, Nat.mod_mul_right_div_self, ZMod.natCast_mod, Nat.add_div_right _ hp, Nat.cast_succ]
  have hl : IsLocallyConstant θ := (isLocallyConstant_toZModPow₉ (N + k)).comp fun z => ((z.val / p ^ N : ℕ) : ZMod (p ^ k))
  let ψ : LC p (j + 1) k := ⟨fun t => φ t * θ (t 0), φ.isLocallyConstant.mul (hl.comp_continuous (continuous_apply 0))⟩
  have : T (p ^ N) ψ = ψ + φ := by
    ext t
    change φ _ * θ (t 0 + (p ^ N : ℕ)) = φ t * θ (t 0) + φ t
    rw [hθ, hN _ t fun i => by rw [map_add, map_natCast, ZMod.natCast_self, add_zero]]
    ring
  have h2 := hT (p ^ N) ψ
  rw [this, hm.1] at h2
  simpa using h2
end ProPGrothendieck.MeasureValuedCocycles
