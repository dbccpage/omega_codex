import Gln.ForMathlib.NumberTheory.HeckeCharacter.OfRayCharacter
import Gln.ForMathlib.NumberTheory.HeckeLFunction.FunctionalEquation
import Gln.ForMathlib.Analysis.SpecialFunctions.GammaBounds
import Gln.ForMathlib.NumberTheory.HeckeL.Defs

open NumberField ClassFieldTheory AlgebraicNumberTheory AnalyticNumberTheory HeckeCharacter HeckeLFunction

namespace Science.RayClassFields

variable {K : Type} [Field K] [NumberField K] {m : Ideal (𝓞 K)} {T : InfinityType K} {ψ : Ideal (𝓞 K) →*₀ ℂ}

theorem isRayClassCharacter (hm : m ≠ ⊥) (hT : IsFiniteOrderType T) (hψ : IsHeckeCharacter m T.eval ψ) :
    HeckeCharacters.IsRayClassCharacter m ψ :=
  ⟨norm_apply_eq_one_of_isCoprime m T ψ hm hψ, hψ.zero, fun a ha h1 hp => by
    rw [hψ.principal a ha h1, hT.eval_eq_one_of_isTotallyPositive T _ hp]
    simp [HeckeCharacters.infinityChar]⟩

theorem eval_eq_one_iff_of_neg_at (hT : IsFiniteOrderType T) {v : InfinitePlace K} (hv : v.IsReal) {a : K}
    (hneg : InfinitePlace.embedding_of_isReal hv a < 0)
    (hpos : ∀ τ : K →+* ℝ, τ ≠ InfinitePlace.embedding_of_isReal hv → 0 < τ a) :
    T.eval a = 1 ↔ T.degree v = 0 := by
  have h : ∀ {w : InfinitePlace K} (hw : w.IsReal), w.embedding a / (w a : ℝ) =
      ((InfinitePlace.embedding_of_isReal hw a / |InfinitePlace.embedding_of_isReal hw a| : ℝ) : ℂ) := fun hw => by
    rw [← InfinitePlace.norm_embedding_of_isReal hw, ← InfinitePlace.embedding_of_isReal_apply hw,
      Real.norm_eq_abs, Complex.ofReal_div]
  rw [InfinityType.eval, Finset.prod_eq_single v _ (by simp), h hv, abs_of_neg hneg, div_neg, div_self hneg.ne,
    InfinityType.degree, if_pos hv, ← Nat.even_iff, Int.natAbs_even]
  · rcases Int.even_or_odd (T.k v) with e | e
    · simp [hT.1, e, e.neg_one_zpow]
    · simp [hT.1, e, e.neg_one_zpow, neg_eq_iff_add_eq_zero]
  · intro w _ hne
    by_cases hw : w.IsReal
    · have := hpos _ fun e => hne (eq_of_embedding_of_isReal_eq hw hv e)
      rw [h hw, abs_of_pos this, div_self this.ne']
      simp [hT.1]
    · simp [hT.1, hT.2 w hw]

theorem exists_inv_gammaFactor_eq_pow_mul (hT : IsFiniteOrderType T) :
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ h 0 ≠ 0 ∧
      ∀ s, (T.gammaFactor s)⁻¹ = s ^ Nat.card {w // T.degree w = 0} * h s := by
  classical
  have hr : ∑ w, (1 - T.degree w) = Nat.card {w // T.degree w = 0} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    exact Finset.sum_congr rfl fun w _ => by split_ifs <;> omega
  refine ⟨fun s => ((Complex.Gammaℝ (s + 2))⁻¹ / (2 * Real.pi)) ^ Nat.card {w // T.degree w = 0} *
      (Complex.Gammaℝ (s + 1))⁻¹ ^ ∑ w, (T.degree w + if w.IsReal then 0 else 1),
    (((Complex.differentiable_Gammaℝ_inv.comp (by fun_prop)).div_const _).fun_pow _).mul
      ((Complex.differentiable_Gammaℝ_inv.comp (by fun_prop)).fun_pow _), ?_, fun s => ?_⟩
  · simp [Complex.Gammaℝ_one, Complex.Gammaℝ_ne_zero_of_re_pos (s := 2) (by simp)]
  · rw [hT.gammaFactor_eq_prod T, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
      hr, mul_inv, ← inv_pow, ← inv_pow, inv_Gammaℝ_eq_mul_inv_Gammaℝ_add_two, mul_pow, mul_assoc]

theorem differentiable_level_cpow (hm : m ≠ ⊥) :
    Differentiable ℂ fun s : ℂ => ((level m : ℂ) ^ (s / 2))⁻¹ := by
  have hA : (level m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (level_pos m hm).ne'
  exact (Differentiable.const_cpow (by fun_prop) (Or.inl hA)).inv fun s =>
    Complex.cpow_ne_zero_iff.2 (Or.inl hA)

theorem eq_LSeries_of_isCompletion (hm : m ≠ ⊥) {Λ : ℂ → ℂ} (h : IsCompletion m T ψ Λ 0) {s : ℂ}
    (hs : 1 < s.re) :
    Λ s * ((level m : ℂ) ^ (s / 2))⁻¹ * (T.gammaFactor s)⁻¹ = LSeries (normCoeff ψ) s := by
  have hA : (level m : ℂ) ^ (s / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.2 (Or.inl (Nat.cast_ne_zero.2 (level_pos m hm).ne'))
  have hγ := T.gammaFactor_ne_zero_of_re_pos s (by linarith)
  have e := h.eq s hs
  rw [zero_mul, add_zero] at e
  rw [e]
  field_simp

end Science.RayClassFields
