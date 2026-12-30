import Gln.ForMathlib.NumberTheory.HeckeCharacter.FinitePart
import Gln.ForMathlib.NumberTheory.HeckeCharacter.InfinityType
import Gln.ForMathlib.NumberTheory.LSeries.DirichletCharacter

noncomputable section
namespace HeckeCharacter
open NumberField Complex AnalyticNumberTheory
open scoped Classical ComplexConjugate

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [NumberField K] {m : Ideal (𝓞 K)} {ψ : Ideal (𝓞 K) →*₀ ℂ}

theorem norm_apply_eq_one_of_isCoprime (m : Ideal (𝓞 K)) (T : InfinityType K) (ψ : Ideal (𝓞 K) →*₀ ℂ) (hm : m ≠ ⊥) (hψ : IsHeckeCharacter m T.eval ψ) (J : Ideal (𝓞 K)) (hJ : J ≠ ⊥) (h : IsCoprime J m) : ‖ψ J‖ = 1 :=
  norm_apply_eq_one_of_norm_inf hm (InfinityType.isMulOffZero_eval T) hψ (InfinityType.norm_eval T) J hJ h

lemma norm_apply_le_one_of_infinityType {m : Ideal (𝓞 K)} {T : InfinityType K} {ψ : Ideal (𝓞 K) →*₀ ℂ} (hm : m ≠ ⊥)
    (hψ : IsHeckeCharacter m T.eval ψ) (J : Ideal (𝓞 K)) : ‖ψ J‖ ≤ 1 :=
  IsHeckeCharacter.norm_apply_le_one hm T.isMulOffZero_eval hψ T.norm_eval J

theorem finitePart_conjChar (m : Ideal (𝓞 K)) (T : InfinityType K) (ψ : Ideal (𝓞 K) →*₀ ℂ) (x : 𝓞 K) :
    finitePart m T.neg.eval (conjChar ψ) x = conj (finitePart m T.eval ψ x) := by
  simp only [finitePart]
  split_ifs <;> simp [conjChar, InfinityType.eval_neg]

theorem isHeckeCharacter_conjChar {T : InfinityType K} (hψ : IsHeckeCharacter m T.eval ψ) : IsHeckeCharacter m T.neg.eval (conjChar ψ) := by
  refine ⟨fun I hI => ?_, fun a ha h => ?_⟩
  · simp [conjChar, hψ.zero I hI]
  · simp [conjChar, hψ.principal a ha h, InfinityType.eval_neg]

theorem IsConductor.conjChar {T : InfinityType K} (h : IsConductor m T.eval ψ) : IsConductor m T.neg.eval (conjChar ψ) := by
  refine fun m' hle hm' => h m' hle fun a ha hc h1 => ?_
  have := hm' a ha hc h1
  rw [InfinityType.eval_neg] at this
  exact (starRingEnd ℂ).injective (this)

omit [NumberField K] in
lemma isTrivialChar_conjChar_iff {ψ : Ideal (𝓞 K) →*₀ ℂ} : IsTrivialChar (conjChar ψ) ↔ IsTrivialChar ψ :=
  forall₂_congr fun _ _ => (map_eq_one_iff (starRingEnd ℂ) (RingHom.injective _) : _)

theorem level_cast_real (m : Ideal (𝓞 K)) :
    (level m : ℝ) = |(NumberField.discr K : ℝ)| * Ideal.absNorm m := by
  simp [level, Nat.cast_natAbs]

theorem finitePart_eq_one_iff {inf : K → ℂ} {a : 𝓞 K} (ha : a ≠ 0) (h : inf a ≠ 0) :
    finitePart m inf ψ a = 1 ↔ ψ (Ideal.span {a}) = inf a := by
  simp only [finitePart, ha, if_false]
  exact div_eq_one_iff_eq h

theorem normTwist_one (Ψ : Ideal (𝓞 K) →*₀ ℂ) : normTwist Ψ 1 = Ψ := by
  ext J
  change Ψ J * (1 : ℕ →* ℂ) _ = Ψ J
  simp

theorem conjChar_normTwist_dirichletNatHom {r : ℕ} [NeZero r] (Ψ : Ideal (𝓞 K) →*₀ ℂ) (χ : DirichletCharacter ℂ r) :
    conjChar (normTwist Ψ (dirichletNatHom χ)) = normTwist (conjChar Ψ) (dirichletNatHom χ⁻¹) := by
  ext J
  change starRingEnd ℂ (Ψ J * χ ((Ideal.absNorm J : ℕ) : ZMod r)) =
    starRingEnd ℂ (Ψ J) * χ⁻¹ ((Ideal.absNorm J : ℕ) : ZMod r)
  rw [map_mul, ← MulChar.star_apply']
  rfl

end HeckeCharacter
