import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.HeckeStatements
import Gln.AnabelianGeometry.Foundations.LFunctions.SquareCongruence.NormBounds
import Gln.AnabelianGeometry.Foundations.LFunctions.SquareCongruence.CompleteHomogeneous

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem norm_eq_one_of_near_one_sq {l : ℕ} [Fact l.Prime] (u : EllAdicAlgClosure l) (hu : ‖u - 1‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 2) : ‖u‖ = 1 := by
  have hlt : ‖u - 1‖ < ‖(1 : EllAdicAlgClosure l)‖ := by
    rw [norm_one]
    calc ‖u - 1‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 2 := hu
      _ < 1 := pow_lt_one₀ (norm_nonneg _) (ellAdicAlgClosure_norm_prime_lt_one l) (by norm_num)
  have e : u = (u - 1) + 1 := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne, max_eq_right hlt.le, norm_one]

theorem norm_normalisedTrace_sub_two_le {l : ℕ} [Fact l.Prime] {C E : Type} [Field C] [Field E] [Algebra ℚ_[l] E]
    [TopologicalSpace E] (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l) (W : HE.GK C →* Matrix.GeneralLinearGroup (Fin 2) E)
    (s : HE.GK C →* (EllAdicAlgClosure l)ˣ) (hG : IsUnramifiedOneModCube l W) (hs1 : ∀ g, ‖(s g : EllAdicAlgClosure l) - 1‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 2)
    (g : HE.GK C) : ‖y0 j W s g - 2‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 2 := by
  have hsn : ‖(s g : EllAdicAlgClosure l)‖ = 1 := norm_eq_one_of_near_one_sq _ (hs1 g)
  have hs0 : (s g : EllAdicAlgClosure l) ≠ 0 := Units.ne_zero _
  have hl1 : ‖(l : EllAdicAlgClosure l)‖ ≤ 1 := (ellAdicAlgClosure_norm_prime_lt_one l).le
  have h3 : ‖(l : EllAdicAlgClosure l)‖ ^ 3 ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg _) hl1 (by norm_num)
  have e00 := norm_le_pow_of_inPowMulIntegralClosure l 3 j _ (hG.2 g 0 0)
  have e11 := norm_le_pow_of_inPowMulIntegralClosure l 3 j _ (hG.2 g 1 1)
  simp only [Matrix.one_apply_eq, map_sub, map_one] at e00 e11
  have ht : ‖j (Matrix.trace (W g : Matrix (Fin 2) (Fin 2) E)) - 2‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 2 := by
    rw [Matrix.trace_fin_two, map_add]
    have : j ((W g : Matrix (Fin 2) (Fin 2) E) 0 0) + j ((W g : Matrix (Fin 2) (Fin 2) E) 1 1) - 2 =
        (j ((W g : Matrix (Fin 2) (Fin 2) E) 0 0) - 1) + (j ((W g : Matrix (Fin 2) (Fin 2) E) 1 1) - 1) := by
      ring
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (e00.trans h3) (e11.trans h3))
  have e : y0 j W s g - 2 =
      ((j (Matrix.trace (W g : Matrix (Fin 2) (Fin 2) E)) - 2) - 2 * ((s g : EllAdicAlgClosure l) - 1)) / (s g : EllAdicAlgClosure l) := by
    unfold y0; field_simp; ring
  rw [e, norm_div, hsn, div_one]
  refine (ultrametric_norm_sub_le_max₁₁ _ _).trans (max_le ht ?_)
  rw [norm_mul]
  have h2 : ‖(2 : EllAdicAlgClosure l)‖ ≤ 1 := by exact_mod_cast ellAdicAlgClosure_norm_natCast_le_one l 2
  calc ‖(2 : EllAdicAlgClosure l)‖ * ‖(s g : EllAdicAlgClosure l) - 1‖ ≤ 1 * ‖(l : EllAdicAlgClosure l)‖ ^ 2 :=
        mul_le_mul h2 (hs1 g) (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

theorem norm_heckeCharacter_apply_eq_one {ka K : Type} [Field ka] [Field K] [Algebra ka K] {l : ℕ} [Fact l.Prime]
    (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ) (hH : IsHecke M ch) (x : Ide ka K) :
    ‖(ch x : PadicAlgCl l)‖ = 1 := by
  obtain ⟨n, hn, h⟩ := hH.1
  apply norm_eq_one_of_pow_eq_one_of_pos _ n hn
  rw [← Units.val_pow_eq_pow_val, h x, Units.val_one]

theorem tS_const_eq_mul {ka K : Type} [Field ka] [Field K] [Algebra ka K] {R : Type} [Field R]
    (pi : B.HPlace ka K → Kˣ) (S : Finset (B.HPlace ka K)) (ch : Ide ka K →* Rˣ) (c : R) (m : ℕ) :
    tS pi S (fun _ => c) ch m = c * tS pi S (fun _ => (1 : R)) ch m := by
  unfold tS
  rw [mul_finsum]
  apply finsum_congr; intro x
  rw [finsum_eq_if, finsum_eq_if]
  split_ifs
  · ring
  · simp

end FunctionFieldLFunctionRoots
end G
end PadicSections
