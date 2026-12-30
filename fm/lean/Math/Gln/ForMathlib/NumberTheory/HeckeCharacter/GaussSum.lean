import Gln.ForMathlib.NumberTheory.HeckeCharacter.Basic
import Gln.ForMathlib.NumberTheory.HeckeCharacter.RootNumber
import Gln.ForMathlib.NumberTheory.NumberField.IdealCosets

noncomputable section
namespace HeckeCharacter
open NumberField AlgebraicNumberTheory AnalyticNumberTheory
open scoped Classical ComplexConjugate nonZeroDivisors

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [NumberField K] {m : Ideal (𝓞 K)} {T : InfinityType K}
  {ψ : Ideal (𝓞 K) →*₀ ℂ}

theorem finitePart_mul_heckeGaussSum (hm : m ≠ ⊥) (hψ : IsHeckeCharacter m T.eval ψ) {y : K} (hy : MulMemInverseDifferent m y) (a : 𝓞 K)
    (ha : IsCoprime (Ideal.span {a}) m) : finitePart m T.eval ψ a * heckeGaussSum m T ψ ((a : K) * y) = heckeGaussSum m T ψ y := by
  have := Ideal.finiteQuotientOfFreeOfNeBot m hm
  let := Fintype.ofFinite (𝓞 K ⧸ m)
  obtain ⟨z, hz⟩ := isCoprime_span_iff_exists_mul_sub_one_mem.1 ha
  have hu : IsUnit (Ideal.Quotient.mk m a) := by
    refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk m z) ?_
    rw [← map_mul, ← map_one (Ideal.Quotient.mk m), Ideal.Quotient.eq]
    exact hz
  rw [heckeGaussSum, heckeGaussSum, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum]
  refine Fintype.sum_equiv (Units.mulRight hu.unit) _ _ fun q => ?_
  have h1 : (q * Ideal.Quotient.mk m a).out - q.out * a ∈ m := by
    conv => enter [2, 1, 1]; rw [← Ideal.Quotient.mk_out q, ← map_mul]
    exact out_mk_sub_mem m _
  simp only [Units.mulRight_apply, IsUnit.unit_spec]
  rw [finitePart_congr T.isMulOffZero_eval hψ h1, finitePart_mul T.isMulOffZero_eval hψ, traceChar_congr hy h1, traceChar_mul]
  ring

theorem heckeGaussSum_mul_left (hm : m ≠ ⊥) (hψ : IsHeckeCharacter m T.eval ψ) (hp : IsConductor m T.eval ψ) {y : K}
    (hy : MulMemInverseDifferent m y) (b : 𝓞 K) : heckeGaussSum m T ψ ((b : K) * y) = conj (finitePart m T.eval ψ b) * heckeGaussSum m T ψ y := by
  have hn := norm_finitePart hm T.isMulOffZero_eval hψ b
  by_cases hb : IsCoprime (Ideal.span {b}) m
  · rw [if_pos hb] at hn
    rw [← finitePart_mul_heckeGaussSum hm hψ hy b hb, ← mul_assoc, Complex.conj_mul', hn]
    simp
  rw [if_neg hb, norm_eq_zero] at hn
  rw [hn, map_zero, zero_mul]
  obtain ⟨n, hn'⟩ := Ideal.dvd_iff_le.2 (le_sup_right : m ≤ Ideal.span {b} ⊔ m)
  have hne : n ≠ m := by
    intro h
    rw [h] at hn'
    refine hb (Ideal.isCoprime_iff_sup_eq.2 ?_)
    exact mul_right_cancel₀ hm (hn'.symm.trans (Ideal.top_mul m).symm)
  have hle : m ≤ n := by rw [hn']; exact Ideal.mul_le_right
  have hbn : ∀ x ∈ n, b * x ∈ m := fun x hx => by
    rw [hn']; exact Ideal.mul_mem_mul (Ideal.mem_sup_left (Ideal.mem_span_singleton_self b)) hx
  by_contra hG
  refine hne (hp n hle fun a ha0 hca han => ?_)
  have hs := finitePart_mul_heckeGaussSum hm hψ (hy.mul_left b) a hca
  have heq : heckeGaussSum m T ψ ((a : K) * ((b : K) * y)) = heckeGaussSum m T ψ ((b : K) * y) := by
    refine finsum_congr fun q => ?_
    congr 1
    rw [← traceChar_mul, ← traceChar_mul, ← traceChar_mul]
    apply traceChar_congr hy
    have e : q.out * a * b - q.out * b = q.out * (b * (a - 1)) := by ring
    rw [e]
    exact m.mul_mem_left _ (hbn _ han)
  rw [heq] at hs
  have h1 : finitePart m T.eval ψ a = 1 := mul_right_cancel₀ hG (by rw [hs, one_mul])
  rw [finitePart, if_neg ha0] at h1
  have hT : T.eval (a : K) ≠ 0 := T.eval_ne_zero (by exact_mod_cast ha0)
  exact (div_eq_one_iff_eq hT).1 h1

theorem norm_heckeGaussSum_sq (hm : m ≠ ⊥) (hψ : IsHeckeCharacter m T.eval ψ) (hp : IsConductor m T.eval ψ) {y : K}
    (hy : MulMemInverseDifferent m y) (hnd : ∀ a : 𝓞 K, (a : K) * y ∈ inverseDifferent K → a ∈ m) :
    ‖heckeGaussSum m T ψ y‖ ^ 2 = (Ideal.absNorm m : ℝ) := by
  have := Ideal.finiteQuotientOfFreeOfNeBot m hm
  let := Fintype.ofFinite (𝓞 K ⧸ m)
  let φ : AddChar (𝓞 K ⧸ m) ℂ :=
    { toFun := fun q => traceChar y q.out
      map_zero_eq_one' := by
        rw [traceChar_congr hy (b := 0) (by simpa using out_mk_sub_mem m 0)]
        simp [traceChar, expTwoPiI]
      map_add_eq_mul' := fun p q => by
        rw [← traceChar_add]
        apply traceChar_congr hy
        rw [← Ideal.Quotient.eq, map_add, Ideal.Quotient.mk_out, Ideal.Quotient.mk_out, Ideal.Quotient.mk_out] }
  have hφ : φ.IsPrimitive := by
    intro d hd h
    apply hd
    rw [← Ideal.Quotient.mk_out d, Ideal.Quotient.eq_zero_iff_mem]
    refine hnd _ (mem_inverseDifferent_of_trace fun a => ?_)
    have h1 := DFunLike.congr_fun h (Ideal.Quotient.mk m a)
    change traceChar y (d * Ideal.Quotient.mk m a).out = 1 at h1
    rw [traceChar_congr hy (b := d.out * a) (by rw [← Ideal.Quotient.eq, Ideal.Quotient.mk_out, map_mul, Ideal.Quotient.mk_out]),
      traceChar, expTwoPiI, Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    refine ⟨n, ?_⟩
    rw [mul_comm (n : ℂ)] at hn
    have hn' : ((Algebra.trace ℚ K (((d.out * a : 𝓞 K) : K) * y) : ℚ) : ℂ) = (n : ℂ) :=
      mul_left_cancel₀ Complex.two_pi_I_ne_zero hn
    have hn'' : Algebra.trace ℚ K (((d.out * a : 𝓞 K) : K) * y) = (n : ℚ) := by exact_mod_cast hn'
    rw [← hn'']; push_cast; congr 1; ring
  set f : 𝓞 K ⧸ m → ℂ := fun q => finitePart m T.eval ψ q.out
  have hG : ∀ b : 𝓞 K ⧸ m, conj (f b) * heckeGaussSum m T ψ y = ∑ q, f q * φ (b * q) := fun b => by
    rw [← heckeGaussSum_mul_left hm hψ hp hy, heckeGaussSum, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun q _ => ?_
    congr 1
    rw [← traceChar_mul]
    apply traceChar_congr hy
    rw [← Ideal.Quotient.eq, map_mul, Ideal.Quotient.mk_out, Ideal.Quotient.mk_out, Ideal.Quotient.mk_out, mul_comm]
  have hcφ : ∀ q, conj (φ q) = φ (-q) := fun q => by
    rw [AddChar.map_neg_eq_inv, ← Complex.inv_eq_conj]
    exact norm_traceChar y _
  have key : (∑ b, conj (f b) * f b) * (heckeGaussSum m T ψ y * conj (heckeGaussSum m T ψ y)) =
      (∑ b, conj (f b) * f b) * (Fintype.card (𝓞 K ⧸ m) : ℂ) := by
    calc _ = ∑ b, (∑ q, f q * φ (b * q)) * conj (∑ q, f q * φ (b * q)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [← hG b, map_mul, Complex.conj_conj]; ring
      _ = ∑ q, ∑ r, f q * conj (f r) * ∑ b, φ (b * (q - r)) := by
          rw [Finset.sum_congr rfl fun b _ => by rw [map_sum, Finset.sum_mul_sum]]
          simp only [Finset.mul_sum, map_mul, hcφ]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun b _ => ?_
          rw [show b * (q - r) = b * q + -(b * r) by ring, AddChar.map_add_eq_mul]
          ring
      _ = _ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun q _ => ?_
          simp only [AddChar.sum_mulShift _ hφ, sub_eq_zero]
          rw [Finset.sum_eq_single q] <;> simp +contextual [eq_comm]
          ring
  have hS : (∑ b, conj (f b) * f b) ≠ 0 := by
    have e : ∀ b, conj (f b) * f b = ((‖f b‖ ^ 2 : ℝ) : ℂ) := fun b => by
      rw [Complex.conj_mul']; push_cast; rfl
    simp only [e, ← Complex.ofReal_sum]
    refine Complex.ofReal_ne_zero.2 (ne_of_gt (Finset.sum_pos' (fun i _ => by positivity)
      ⟨Ideal.Quotient.mk m 1, Finset.mem_univ _, ?_⟩))
    simp only [f, finitePart_congr T.isMulOffZero_eval hψ (out_mk_sub_mem m 1), norm_finitePart hm T.isMulOffZero_eval hψ]
    simp [Ideal.isCoprime_iff_sup_eq]
  have h2 := mul_left_cancel₀ hS key
  rw [Complex.mul_conj', ← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply,
    ← Ideal.absNorm_apply] at h2
  exact_mod_cast h2

theorem heckeGaussSum_mul_div_eq (hm : m ≠ ⊥) (hψ : IsHeckeCharacter m T.eval ψ) {β β' : K} {c c' : Ideal (𝓞 K)}
    (h : IsGaussSumData m β c) (h' : IsGaussSumData m β' c') :
    heckeGaussSum m T ψ β * ψ c / T.eval β = heckeGaussSum m T ψ β' * ψ c' / T.eval β' := by
  obtain ⟨g₂, d, hg₂, hspan, hd⟩ := exists_span_eq_mul_isCoprime h.1 hm
  have hd0 : d ≠ ⊥ := by
    rintro rfl
    simp [hg₂] at hspan
  have hβ := IsGaussSumData.ne_zero h
  have hβ' := IsGaussSumData.ne_zero h'
  have hmd : ((m * differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
    intro e
    have := h.2.2
    rw [e, mul_zero, eq_comm, FractionalIdeal.coeIdeal_eq_zero] at this
    exact h.1 this
  have hc : FractionalIdeal.spanSingleton (𝓞 K)⁰ β' * (c : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ β * (c' : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [← h.2.2, ← h'.2.2]; ring
  set x : K := β' / β * (g₂ : K)
  have hx : FractionalIdeal.spanSingleton (𝓞 K)⁰ x =
      ((c' * d : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
    refine mul_left_cancel₀ (FractionalIdeal.spanSingleton_ne_zero_iff.2 hβ :
      FractionalIdeal.spanSingleton (𝓞 K)⁰ β ≠ 0) ?_
    rw [FractionalIdeal.spanSingleton_mul_spanSingleton,
      show β * x = β' * (g₂ : K) by simp only [x]; field_simp,
      ← FractionalIdeal.spanSingleton_mul_spanSingleton, ← FractionalIdeal.coeIdeal_span_singleton,
      hspan, FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_mul, ← mul_assoc, hc, mul_assoc]
  have hxmem : x ∈ ((c' * d : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) :=
    hx ▸ FractionalIdeal.mem_spanSingleton_self _ x
  obtain ⟨g₁, -, hg₁⟩ := (FractionalIdeal.mem_coeIdeal _).1 hxmem
  have hs₁ : Ideal.span {g₁} = c' * d := by
    rw [← hg₁, ← FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.coeIdeal_inj] at hx
    exact hx
  have hg₁0 : g₁ ≠ 0 := by
    rintro rfl
    rw [Ideal.span_singleton_zero] at hs₁
    exact mul_ne_zero h'.1 hd0 hs₁.symm
  have hc₁ : IsCoprime (Ideal.span {g₁}) m := hs₁ ▸ h'.2.1.mul_left hd
  have hc₂ : IsCoprime (Ideal.span {g₂}) m := hspan ▸ h.2.1.mul_left hd
  have hgK₁ : (g₁ : K) ≠ 0 := by exact_mod_cast hg₁0
  have hgK₂ : (g₂ : K) ≠ 0 := by exact_mod_cast hg₂
  have hrel : (g₂ : K) * β' = (g₁ : K) * β := by
    rw [show (g₁ : K) = x from hg₁]; simp only [x]; field_simp
  have e₂ := finitePart_mul_heckeGaussSum hm hψ (IsGaussSumData.mulMemInverseDifferent h') g₂ hc₂
  have e₁ := finitePart_mul_heckeGaussSum hm hψ (IsGaussSumData.mulMemInverseDifferent h) g₁ hc₁
  rw [hrel] at e₂
  have hi : T.eval (g₂ : K) * T.eval β' = T.eval (g₁ : K) * T.eval β := by
    rw [← InfinityType.eval_mul T _ _ hgK₂ hβ', ← InfinityType.eval_mul T _ _ hgK₁ hβ, hrel]
  have hne : ∀ a : K, a ≠ 0 → T.eval a ≠ 0 := fun a ha e => by simpa [e] using InfinityType.norm_eval T a ha
  have hψd : ψ d ≠ 0 := fun e => by simpa [e] using norm_apply_eq_one_of_isCoprime m T ψ hm hψ d hd0 hd
  have p₁ : finitePart m T.eval ψ g₁ * T.eval (g₁ : K) = ψ c' * ψ d := by
    rw [finitePart, if_neg hg₁0, div_mul_cancel₀ _ (hne _ hgK₁), hs₁, map_mul]
  have p₂ : finitePart m T.eval ψ g₂ * T.eval (g₂ : K) = ψ c * ψ d := by
    rw [finitePart, if_neg hg₂, div_mul_cancel₀ _ (hne _ hgK₂), hspan, map_mul]
  rw [← e₁, ← e₂, div_eq_div_iff (hne _ hβ) (hne _ hβ')]
  refine mul_right_cancel₀ (mul_ne_zero hψd (hne _ hgK₂)) ?_
  linear_combination
    (finitePart m T.eval ψ g₁ * heckeGaussSum m T ψ ((g₁ : K) * β) * ψ c * ψ d) * hi -
    (finitePart m T.eval ψ g₁ * heckeGaussSum m T ψ ((g₁ : K) * β) * T.eval (g₁ : K) * T.eval β) * p₂ +
    (finitePart m T.eval ψ g₂ * heckeGaussSum m T ψ ((g₁ : K) * β) * T.eval (g₂ : K) * T.eval β) * p₁

theorem norm_heckeRootNumber (m : Ideal (𝓞 K)) (T : InfinityType K) (ψ : Ideal (𝓞 K) →*₀ ℂ) (hm : m ≠ ⊥) (hψ : IsHeckeCharacter m T.eval ψ) (hp : IsConductor m T.eval ψ) (β : K) (c : Ideal (𝓞 K)) (h : IsGaussSumData m β c) : ‖heckeRootNumber m T ψ β c‖ = 1 := by
  have hg : ‖heckeGaussSum m T ψ β‖ = √(Ideal.absNorm m : ℝ) := by
    rw [← norm_heckeGaussSum_sq hm hψ hp (IsGaussSumData.mulMemInverseDifferent h) (IsGaussSumData.mem_of_mul_mem_inverseDifferent h),
      Real.sqrt_sq (norm_nonneg _)]
  have h0 : (0 : ℝ) < √(Ideal.absNorm m : ℝ) :=
    Real.sqrt_pos.2 (Nat.cast_pos.2 (absNorm_pos_of_ne_bot hm))
  rw [heckeRootNumber, norm_div, norm_mul, norm_mul, norm_mul, norm_pow, InfinityType.norm_eval T β (IsGaussSumData.ne_zero h), hg,
    norm_apply_eq_one_of_isCoprime m T ψ hm hψ c h.1 h.2.1, Complex.norm_real, Real.norm_of_nonneg h0.le]
  simp [h0.ne']

theorem heckeRootNumber_eq_of_isGaussSumData (m : Ideal (𝓞 K)) (T : InfinityType K) (ψ : Ideal (𝓞 K) →*₀ ℂ) (hm : m ≠ ⊥) (hψ : IsHeckeCharacter m T.eval ψ) (β β' : K) (c c' : Ideal (𝓞 K)) (h : IsGaussSumData m β c) (h' : IsGaussSumData m β' c') : heckeRootNumber m T ψ β c = heckeRootNumber m T ψ β' c' := by
  have e : heckeGaussSum m T ψ β * ψ c / T.eval β = heckeGaussSum m T ψ β' * ψ c' / T.eval β' :=
    heckeGaussSum_mul_div_eq hm hψ h h'
  have e' : ∀ (a : ℂ) (g p i n : ℂ), a * g * p / (i * n) = a / n * (g * p / i) := fun a g p i n => by ring
  rw [heckeRootNumber, heckeRootNumber, e', e']
  exact congrArg _ e

end HeckeCharacter
