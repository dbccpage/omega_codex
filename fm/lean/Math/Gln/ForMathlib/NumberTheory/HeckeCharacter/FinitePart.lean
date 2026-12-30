import Gln.ForMathlib.NumberTheory.HeckeCharacter.Defs

noncomputable section
namespace HeckeCharacter
open Complex AlgebraicNumberTheory
open NumberField.RingOfIntegers (coe_ne_zero_iff)
open scoped NumberField Classical

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [NumberField K]

def finitePart (m : Ideal (𝓞 K)) (inf : K → ℂ) (ψ : Ideal (𝓞 K) →*₀ ℂ) (x : 𝓞 K) : ℂ :=
  if x = 0 then (if m = ⊤ then 1 else 0) else ψ (Ideal.span {x}) / inf (x : K)

example : finitePart (⊤ : Ideal (𝓞 ℚ)) (fun x => x) 1 2 = 1 / 2 := by
  rw [finitePart, if_neg two_ne_zero, MonoidWithZeroHom.one_apply_of_ne_zero (by simp)]
  simp [map_ofNat]

def finitePartExt (m : Ideal (𝓞 K)) (inf : K → ℂ) (ψ : Ideal (𝓞 K) →*₀ ℂ) (x : K) : ℂ :=
  if h : IsIntegral ℤ x then finitePart m inf ψ ⟨x, h⟩ else 0

variable {m : Ideal (𝓞 K)}

omit [NumberField K] in
theorem finitePartExt_coe (inf : K → ℂ) (ψ : Ideal (𝓞 K) →*₀ ℂ) (x : 𝓞 K) :
    finitePartExt m inf ψ (x : K) = finitePart m inf ψ x := by
  unfold finitePartExt
  rw [dif_pos (NumberField.RingOfIntegers.isIntegral_coe x)]
  rfl

variable {inf : K → ℂ} {ψ : Ideal (𝓞 K) →*₀ ℂ}

theorem apply_span_eq_finitePart_mul (hi : IsMulOffZero inf) {x : 𝓞 K} (hx : x ≠ 0) :
    ψ (Ideal.span {x}) = finitePart m inf ψ x * inf (x : K) := by
  rw [finitePart, if_neg hx, div_mul_cancel₀ _ (hi.ne _ (coe_ne_zero_iff.2 hx))]

theorem finitePart_one (hi : IsMulOffZero inf) : finitePart m inf ψ 1 = 1 := by
  have h : Ideal.span {(1 : 𝓞 K)} = 1 := by simp [Ideal.one_eq_top]
  rw [finitePart, if_neg one_ne_zero, h, map_one, show ((1 : 𝓞 K) : K) = 1 from rfl, IsMulOffZero.map_one hi, div_one]

theorem finitePart_of_not_isCoprime (hψ : IsHeckeCharacter m inf ψ) {x : 𝓞 K}
    (h : ¬ IsCoprime (Ideal.span {x}) m) : finitePart m inf ψ x = 0 := by
  by_cases hx : x = 0
  · have ht : m ≠ ⊤ := fun e => h (e ▸ isCoprime_ideal_top _)
    simp [finitePart, hx, ht]
  · simp [finitePart, hx, hψ.zero _ h]

theorem finitePart_of_eq_top (hi : IsMulOffZero inf) (hψ : IsHeckeCharacter m inf ψ) (ht : m = ⊤) (x : 𝓞 K) :
    finitePart m inf ψ x = 1 := by
  by_cases hx : x = 0
  · simp [finitePart, hx, ht]
  · rw [finitePart, if_neg hx, hψ.principal x hx (by simp [ht]), div_self (hi.ne _ (coe_ne_zero_iff.2 hx))]

theorem finitePart_mul (hi : IsMulOffZero inf) (hψ : IsHeckeCharacter m inf ψ) (x y : 𝓞 K) :
    finitePart m inf ψ (x * y) = finitePart m inf ψ x * finitePart m inf ψ y := by
  by_cases ht : m = ⊤
  · simp [finitePart_of_eq_top hi hψ ht]
  by_cases hx : x = 0
  · simp [finitePart, hx, ht]
  by_cases hy : y = 0
  · simp [finitePart, hy, ht]
  rw [finitePart, finitePart, finitePart, if_neg (mul_ne_zero hx hy), if_neg hx, if_neg hy,
    ← Ideal.span_singleton_mul_span_singleton, map_mul ψ,
    show ((x * y : 𝓞 K) : K) = x * y from rfl,
    hi.mul _ _ (coe_ne_zero_iff.2 hx) (coe_ne_zero_iff.2 hy), mul_div_mul_comm]

theorem finitePart_mul_eq_one (hi : IsMulOffZero inf) (hψ : IsHeckeCharacter m inf ψ) {x y : 𝓞 K}
    (h : x * y - 1 ∈ m) : finitePart m inf ψ x * finitePart m inf ψ y = 1 := by
  rw [← finitePart_mul hi hψ]
  by_cases h0 : x * y = 0
  · exact finitePart_of_eq_top hi hψ ((Ideal.eq_top_iff_one m).2 (by simpa [h0] using m.neg_mem h)) _
  · rw [finitePart, if_neg h0, hψ.principal _ h0 h, div_self (hi.ne _ (coe_ne_zero_iff.2 h0))]

theorem finitePart_congr (hi : IsMulOffZero inf) (hψ : IsHeckeCharacter m inf ψ) {x y : 𝓞 K}
    (h : x - y ∈ m) : finitePart m inf ψ x = finitePart m inf ψ y := by
  by_cases hx : IsCoprime (Ideal.span {x}) m
  · obtain ⟨z, hz⟩ := isCoprime_span_iff_exists_mul_sub_one_mem.1 hx
    have hz' : y * z - 1 ∈ m := by
      have e : y * z - 1 = (x * z - 1) - z * (x - y) := by ring
      rw [e]; exact m.sub_mem hz (m.mul_mem_left z h)
    have e1 := finitePart_mul_eq_one hi hψ hz
    have e2 := finitePart_mul_eq_one hi hψ hz'
    exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one e1) (e1.trans e2.symm)
  · rw [finitePart_of_not_isCoprime hψ hx, finitePart_of_not_isCoprime hψ]
    exact fun hy => hx (isCoprime_span_of_sub_mem (by simpa using m.neg_mem h) hy)

theorem finitePart_pow (hi : IsMulOffZero inf) (hψ : IsHeckeCharacter m inf ψ) (x : 𝓞 K) (n : ℕ) :
    finitePart m inf ψ (x ^ n) = finitePart m inf ψ x ^ n := by
  induction n with
  | zero => simp [finitePart_one hi]
  | succ n ih => rw [pow_succ, pow_succ, finitePart_mul hi hψ, ih]

theorem norm_finitePart_le_one (hm : m ≠ ⊥) (hi : IsMulOffZero inf) (hψ : IsHeckeCharacter m inf ψ) (x : 𝓞 K) :
    ‖finitePart m inf ψ x‖ ≤ 1 := by
  have := Ideal.finiteQuotientOfFreeOfNeBot m hm
  obtain ⟨i, j, hij, h⟩ :=
    Finite.exists_ne_map_eq_of_infinite fun n : ℕ => Ideal.Quotient.mk m (x ^ n)
  have h' := congrArg norm (finitePart_congr hi hψ (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _ |>.1 h))
  rw [finitePart_pow hi hψ, finitePart_pow hi hψ, norm_pow, norm_pow] at h'
  by_contra H
  push Not at H
  exact hij (pow_right_injective₀ (by linarith) H.ne' h')

theorem norm_finitePart (hm : m ≠ ⊥) (hi : IsMulOffZero inf) (hψ : IsHeckeCharacter m inf ψ) (x : 𝓞 K) :
    ‖finitePart m inf ψ x‖ = if IsCoprime (Ideal.span {x}) m then 1 else 0 := by
  split_ifs with hx
  · obtain ⟨y, hy⟩ := isCoprime_span_iff_exists_mul_sub_one_mem.1 hx
    have h := congrArg norm (finitePart_mul_eq_one hi hψ hy)
    rw [norm_mul, norm_one] at h
    refine le_antisymm (norm_finitePart_le_one hm hi hψ x) ?_
    rw [← h]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_finitePart_le_one hm hi hψ y)
  · rw [finitePart_of_not_isCoprime hψ hx, norm_zero]

theorem norm_apply_eq_one_of_norm_inf (hm : m ≠ ⊥) (hi : IsMulOffZero inf) (hψ : IsHeckeCharacter m inf ψ)
    (h1 : ∀ x, x ≠ 0 → ‖inf x‖ = 1) (J : Ideal (𝓞 K)) (hJ : J ≠ ⊥) (hc : IsCoprime J m) : ‖ψ J‖ = 1 := by
  obtain ⟨a, ha⟩ := exists_pow_classNumber_eq_span J
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact pow_ne_zero _ hJ (by simpa using ha)
  have h : ‖ψ J‖ ^ NumberField.classNumber K = 1 := by
    rw [← norm_pow, ← map_pow, ha, apply_span_eq_finitePart_mul (m := m) hi ha0, norm_mul, h1 _ (coe_ne_zero_iff.2 ha0), mul_one,
      norm_finitePart hm hi hψ, if_pos (ha ▸ hc.pow_left)]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (NumberField.classNumber_ne_zero K)).1 h

theorem norm_finitePartExt_le_one (hm : m ≠ ⊥) (hi : IsMulOffZero inf) (hψ : IsHeckeCharacter m inf ψ)
    (x : K) : ‖finitePartExt m inf ψ x‖ ≤ 1 := by
  unfold finitePartExt
  split_ifs
  exacts [norm_finitePart_le_one hm hi hψ _, by simp]

theorem finitePart_intCast_congr (hi : IsMulOffZero inf) (hψ : IsHeckeCharacter m inf ψ) {a b : ℤ}
    (h : (a : ZMod (level m)) = b) : finitePart m inf ψ (a : 𝓞 K) = finitePart m inf ψ (b : 𝓞 K) := by
  refine finitePart_congr hi hψ ?_
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  obtain ⟨k, hk⟩ := h
  have e : (a : 𝓞 K) - b = -((level m : 𝓞 K) * (k : 𝓞 K)) := by
    rw [← Int.cast_natCast (level m), ← Int.cast_mul, ← hk]; push_cast; ring
  rw [e]
  exact m.neg_mem (m.mul_mem_right _ (natCast_level_mem m))

theorem IsHeckeCharacter.apply_ne_zero {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) {inf : K → ℂ} (hi : IsMulOffZero inf) {ψ : Ideal (𝓞 K) →*₀ ℂ} (hψ : IsHeckeCharacter m inf ψ) (J : Ideal (𝓞 K)) (hJ : J ≠ ⊥) (hc : IsCoprime J m) : ψ J ≠ 0 := by
  obtain ⟨a, ha, b, hb, hab⟩ := Ideal.isCoprime_iff_exists.1 hc
  have ha1 : a - 1 ∈ m := by
    have e : a - 1 = -b := by rw [← hab]; ring
    rw [e]; exact m.neg_mem hb
  obtain ⟨a', ha'0, ha', ha'1⟩ : ∃ a' : 𝓞 K, a' ≠ 0 ∧ a' ∈ J ∧ a' - 1 ∈ m := by
    by_cases h0 : a = 0
    · obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
      refine ⟨x, hx0, hx, ?_⟩
      have ht : m = ⊤ := (Ideal.eq_top_iff_one m).2 (by simpa [h0] using m.neg_mem ha1)
      simp [ht]
    · exact ⟨a, h0, ha, ha1⟩
  obtain ⟨J', hJ'⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem J).2 ha')
  have h := hψ.principal a' ha'0 ha'1
  rw [hJ', map_mul] at h
  exact left_ne_zero_of_mul (h ▸ hi.ne _ (coe_ne_zero_iff.2 ha'0))

theorem finitePartExt_zsmul {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) {inf : K → ℂ} (hi : IsMulOffZero inf) {ψ : Ideal (𝓞 K) →*₀ ℂ} (hψ : IsHeckeCharacter m inf ψ) (d : ℤ) (x : K) (hx : IsIntegral ℤ x) : finitePartExt m inf ψ (d • x) = finitePart m inf ψ (d : 𝓞 K) * finitePartExt m inf ψ x := by
  obtain ⟨u, rfl⟩ : ∃ u : 𝓞 K, (u : K) = x := ⟨⟨x, hx⟩, rfl⟩
  have e : d • (u : K) = (((d : 𝓞 K) * u : 𝓞 K) : K) := by
    simp [zsmul_eq_mul]
  rw [e, finitePartExt_coe, finitePartExt_coe]
  exact finitePart_mul hi hψ _ _

theorem exists_dirichletCharacter_eq_finitePart {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) {inf : K → ℂ} (hi : IsMulOffZero inf) {ψ : Ideal (𝓞 K) →*₀ ℂ} (hψ : IsHeckeCharacter m inf ψ) : ∃ χ : DirichletCharacter ℂ (level m), ∀ d : ℤ, IsCoprime d (level m : ℤ) → χ d = finitePart m inf ψ (d : 𝓞 K) := by
  have : NeZero (level m) := ⟨(level_pos m hm).ne'⟩
  let f : ZMod (level m) →* ℂ :=
    { toFun := fun u => finitePart m inf ψ ((u.val : ℤ) : 𝓞 K)
      map_one' := by
        rw [finitePart_intCast_congr hi hψ (b := 1) (by simp)]
        simpa using finitePart_one hi
      map_mul' := fun u v => by
        rw [finitePart_intCast_congr hi hψ (b := (u.val : ℤ) * (v.val : ℤ)) (by simp),
          Int.cast_mul, finitePart_mul hi hψ] }
  refine ⟨MulChar.ofUnitHom (Units.map f), fun d hd => ?_⟩
  obtain ⟨a, b, hab⟩ := hd
  have hu : IsUnit (d : ZMod (level m)) := by
    refine IsUnit.of_mul_eq_one_right (a : ZMod (level m)) ?_
    simpa using congrArg (fun z : ℤ => (z : ZMod (level m))) hab
  rw [← hu.unit_spec, MulChar.ofUnitHom_coe]
  exact finitePart_intCast_congr hi hψ (by simp)

theorem apply_prime_of_eq_finitePart {χ : DirichletCharacter ℂ (level m)}
    (hχ : ∀ d : ℤ, IsCoprime d (level m : ℤ) → χ d = finitePart m inf ψ (d : 𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hpN : ¬ p ∣ level m) : χ p = ψ (Ideal.span {(p : 𝓞 K)}) / inf p := by
  simpa [finitePart, hp.ne_zero] using hχ p (Nat.isCoprime_iff_coprime.2 (hp.coprime_iff_not_dvd.2 hpN))

theorem IsHeckeCharacter.norm_apply_le_one {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) {inf : K → ℂ} (hi : IsMulOffZero inf) {ψ : Ideal (𝓞 K) →*₀ ℂ} (hψ : IsHeckeCharacter m inf ψ) (h1 : ∀ x, x ≠ 0 → ‖inf x‖ = 1) (J : Ideal (𝓞 K)) : ‖ψ J‖ ≤ 1 := by
  rcases eq_or_ne J ⊥ with rfl | hJ
  · exact (congrArg norm (map_zero ψ)).trans_le (by simp)
  by_cases h : IsCoprime J m
  · exact (norm_apply_eq_one_of_norm_inf hm hi hψ h1 J hJ h).le
  · simp [hψ.zero J h]

end HeckeCharacter
