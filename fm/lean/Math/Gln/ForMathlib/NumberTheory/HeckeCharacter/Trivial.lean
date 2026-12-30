import Gln.ForMathlib.NumberTheory.HeckeCharacter.InfinityTypeUniqueness
import Gln.ForMathlib.NumberTheory.HeckeCharacter.RootNumber

noncomputable section
namespace HeckeCharacter
open NumberField Complex AlgebraicNumberTheory AnalyticNumberTheory
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

theorem IsTrivialChar.modulus_eq_top (m : Ideal (𝓞 K)) (ψ : Ideal (𝓞 K) →*₀ ℂ) (T : InfinityType K) (hm : m ≠ ⊥)
    (hψ : IsHeckeCharacter m T.eval ψ) (h : IsTrivialChar ψ) : m = ⊤ := by
  by_contra hne
  have : ¬ IsCoprime m m := fun hc => hne (by simpa [Ideal.isCoprime_iff_sup_eq] using hc)
  exact zero_ne_one ((hψ.zero m this).symm.trans (h m hm))

theorem IsTrivialChar.modulus_eq_top_and_t_and_degree_eq_zero (m : Ideal (𝓞 K)) (T : InfinityType K) (ψ : Ideal (𝓞 K) →*₀ ℂ) (hm : m ≠ ⊥)
    (hψ : IsHeckeCharacter m T.eval ψ) (h : IsTrivialChar ψ) : m = ⊤ ∧ T.t = 0 ∧ ∀ w, T.degree w = 0 := by
  have h1 : ∀ x : K, x ≠ 0 → T.eval x = 1 := InfinityType.eval_eq_one_of_eval_eq_one_mod m hm T fun a ha hma =>
    (hψ.principal a ha hma).symm.trans (h _ (by simpa using ha))
  exact ⟨IsTrivialChar.modulus_eq_top m ψ T hm hψ h, funext fun w => (InfinityType.t_and_degree_eq_zero_of_eval_eq_one T h1 w).1, fun w => (InfinityType.t_and_degree_eq_zero_of_eval_eq_one T h1 w).2⟩

theorem IsTrivialChar.heckeRootNumber_eq_one (m : Ideal (𝓞 K)) (T : InfinityType K) (ψ : Ideal (𝓞 K) →*₀ ℂ) (hm : m ≠ ⊥) (hψ : IsHeckeCharacter m T.eval ψ) (hT : T.IsNormalized) (h : IsTrivialChar ψ) (β : K) (c : Ideal (𝓞 K)) (ha : IsGaussSumData m β c) : heckeRootNumber m T ψ β c = 1 := by
  obtain ⟨rfl, ht, hk⟩ := IsTrivialChar.modulus_eq_top_and_t_and_degree_eq_zero m T ψ hm hψ h
  have hchi : ∀ x : 𝓞 K, finitePart ⊤ T.eval ψ x = 1 := fun x => by
    unfold finitePart
    by_cases h0 : x = 0
    · simp [h0]
    · rw [if_neg h0]
      rw [h _ (by simpa using h0), InfinityType.eval_eq_one_of_t_and_degree_eq_zero T ht hk _ (RingOfIntegers.coe_ne_zero_iff.2 h0), div_one]
  have : Subsingleton (𝓞 K ⧸ (⊤ : Ideal (𝓞 K))) := Ideal.Quotient.subsingleton_iff.2 rfl
  have hβ : β ≠ 0 := by
    rintro rfl
    obtain ⟨hc, -, he⟩ := ha
    simp [FractionalIdeal.spanSingleton_zero, eq_comm, hc] at he
  have hg : heckeGaussSum ⊤ T ψ β = 1 := by
    unfold heckeGaussSum
    rw [finsum_eq_single _ (0 : 𝓞 K ⧸ (⊤ : Ideal (𝓞 K))) fun x hx => absurd (Subsingleton.elim x 0) hx, hchi,
      one_mul]
    obtain ⟨z, hz⟩ := exists_trace_eq_int_of_mem_inverseDifferent
      (ha.mulMemInverseDifferent (Quotient.out (0 : 𝓞 K ⧸ (⊤ : Ideal (𝓞 K)))) Submodule.mem_top)
    rw [traceChar, hz, expTwoPiI, Rat.cast_intCast, mul_comm]
    exact exp_int_mul_two_pi_mul_I z
  simp [heckeRootNumber, hk, hg, h c ha.1, InfinityType.eval_eq_one_of_t_and_degree_eq_zero T ht hk β hβ]

theorem apply_span_eq_one_of_t_and_degree_eq_zero (T : InfinityType K) (ψ : Ideal (𝓞 K) →*₀ ℂ) (hψ : IsHeckeCharacter ⊤ T.eval ψ)
    (ht : T.t = 0) (hk : ∀ w, T.degree w = 0) (a : 𝓞 K) (ha : a ≠ 0) : ψ (Ideal.span {a}) = 1 := by
  rw [hψ.principal a ha Submodule.mem_top, InfinityType.eval_eq_one_of_t_and_degree_eq_zero T ht hk _ (RingOfIntegers.coe_ne_zero_iff.2 ha)]

end HeckeCharacter
