import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.RingTheory.Artinian.Module
import Gln.ForMathlib.NumberTheory.HeckeCharacters.Generators

open scoped NumberField
open NumberField Ideal

namespace Science.HeckeCharacters

theorem isCoprime_span_iff {R : Type*} [CommRing R] {q : Ideal R} {x : R} :
    IsCoprime (span {x}) q ↔ ∃ y, y * x - 1 ∈ q := by
  simp only [isCoprime_iff_exists, mem_span_singleton']
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, j, hj, h⟩
    exact ⟨y, by simpa [← h] using hj⟩
  · rintro ⟨y, hy⟩
    exact ⟨_, ⟨y, rfl⟩, _, q.neg_mem hy, by ring⟩

theorem isUnit_mk_iff {R : Type*} [CommRing R] {q : Ideal R} {x : R} :
    IsUnit (Ideal.Quotient.mk q x) ↔ IsCoprime (span {x}) q := by
  simp only [isCoprime_span_iff, isUnit_iff_exists_inv', Ideal.Quotient.mk_surjective.exists,
    ← map_mul, ← Ideal.Quotient.eq, map_one]

theorem IsCoprime.span_of_sub_mem {R : Type*} [CommRing R] {q : Ideal R} {x y : R}
    (hx : IsCoprime (span {x}) q) (h : x - y ∈ q) : IsCoprime (span {y}) q := by
  rwa [← isUnit_mk_iff, ← Ideal.Quotient.eq.2 h, isUnit_mk_iff]

theorem exists_sub_mem_isCoprime {R : Type*} [CommRing R] {q q' : Ideal R} [Finite (R ⧸ q)]
    (h : q ≤ q') {x : R} (hx : IsCoprime (span {x}) q') :
    ∃ y, y - x ∈ q' ∧ IsCoprime (span {y}) q := by
  obtain ⟨n, z, hz⟩ := IsArtinian.exists_pow_succ_smul_dvd (Ideal.Quotient.mk q x) (1 : R ⧸ q)
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hz' : x ^ n * (1 - x * z) ∈ q := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simp only [smul_eq_mul, mul_one, Nat.succ_eq_add_one] at hz
    simp only [map_mul, map_sub, map_pow, map_one]
    linear_combination -hz
  refine ⟨x + (1 - x * z), ?_, ?_⟩
  · have := h hz'
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_pow,
      ((isUnit_mk_iff.2 hx).pow n).mul_right_eq_zero, Ideal.Quotient.eq_zero_iff_mem] at this
    simpa using this
  · rw [isCoprime_iff_sup_eq]
    by_contra H
    obtain ⟨m, hm, hle⟩ := exists_le_maximal _ H
    have h1 : x + (1 - x * z) ∈ m := hle (mem_sup_left (mem_span_singleton_self _))
    have h2 : x ∈ m := by
      rcases hm.isPrime.mem_or_mem (hle (mem_sup_right hz')) with h | h
      · exact hm.isPrime.mem_of_pow_mem n h
      · simpa using m.sub_mem h1 h
    exact hm.ne_top ((eq_top_iff_one m).2
      (by simpa using m.add_mem (m.sub_mem h1 h2) (m.mul_mem_right z h2)))

variable {K : Type*} [Field K] [NumberField K] {q : Ideal (𝓞 K)} {χ : Ideal (𝓞 K) →*₀ ℂ}

theorem IsHeckeCharacter.ne_zero {τ : InfinityType K} (h : IsHeckeCharacter q τ χ)
    {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (hq : IsCoprime a q) : χ a ≠ 0 :=
  norm_ne_zero_iff.1 (by simp [h.norm_eq_one a ha hq])

theorem IsRayClassCharacter.map_span_eq_of_le (h : IsRayClassCharacter q χ) (hq : q ≠ ⊥)
    {q' : Ideal (𝓞 K)} (hle : q ≤ q')
    (H : ∀ u : 𝓞 K, u ≠ 0 → u - 1 ∈ q' → IsTotallyPositive (u : K) → IsCoprime (span {u}) q →
      χ (span {u}) = 1)
    {α β : 𝓞 K} (hα : α ≠ 0) (hβ : β ≠ 0) (hαq : IsCoprime (span {α}) q)
    (hβq : IsCoprime (span {β}) q) (hαβ : α - β ∈ q') (hs : IsTotallyPositive ((α : K) * β)) :
    χ (span {α}) = χ (span {β}) := by
  obtain ⟨r, hr⟩ := isCoprime_span_iff.1 hβq
  obtain ⟨y, hy0, hy, hyβ⟩ := exists_isTotallyPositive_mul hq r hβ
  have h1 : y * β - 1 ∈ q := by
    simpa [sub_mul] using q.add_mem (q.mul_mem_right β hy) hr
  have hyq : IsCoprime (span {y}) q := isCoprime_span_iff.2 ⟨β, by rwa [mul_comm]⟩
  have h2 := h.map_span (y * β) (mul_ne_zero hy0 hβ) h1 (by simpa using hyβ)
  have h3 := H (y * α) (mul_ne_zero hy0 hα)
    (by simpa [mul_sub] using q'.add_mem (q'.mul_mem_left y hαβ) (hle h1))
    (by simpa using hyβ.trans (mul_comm (α : K) β ▸ hs))
    (span_singleton_mul_span_singleton y α ▸ hyq.mul_left hαq)
  rw [infinityChar_zero, ← h3, ← span_singleton_mul_span_singleton,
    ← span_singleton_mul_span_singleton, map_mul, map_mul] at h2
  exact (mul_left_cancel₀ (h.ne_zero (by simpa using hy0) hyq) h2).symm

theorem IsRayClassCharacter.map_span_eq (h : IsRayClassCharacter q χ) (hq : q ≠ ⊥)
    {α β : 𝓞 K} (hα : α ≠ 0) (hβ : β ≠ 0) (hαβ : α - β ∈ q)
    (hs : IsTotallyPositive ((α : K) * β)) : χ (span {α}) = χ (span {β}) := by
  by_cases hαq : IsCoprime (span {α}) q
  · exact h.map_span_eq_of_le hq le_rfl (fun u hu h1 h2 _ => by simpa using h.map_span u hu h1 h2)
      hα hβ hαq (IsCoprime.span_of_sub_mem hαq hαβ) hαβ hs
  · rw [h.eq_zero _ hαq, h.eq_zero _ fun hβq =>
      hαq (IsCoprime.span_of_sub_mem hβq (by simpa using q.neg_mem hαβ))]

theorem IsRayClassCharacter.exists_finitePart (h : IsRayClassCharacter q χ) (hq : q ≠ ⊥) :
    ∃ f : MulChar (𝓞 K ⧸ q) ℂ, ∀ α : 𝓞 K, α ≠ 0 → IsTotallyPositive (α : K) →
      f (Ideal.Quotient.mk q α) = χ (span {α}) := by
  have hrep (r : 𝓞 K ⧸ q) : ∃ y : 𝓞 K, y ≠ 0 ∧ Ideal.Quotient.mk q y = r ∧
      IsTotallyPositive (y : K) := by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨y, hy0, hy, hp⟩ := exists_isTotallyPositive_mul hq r one_ne_zero
    exact ⟨y, hy0, Ideal.Quotient.eq.2 hy, by simpa using hp⟩
  choose y hy0 hy hp using hrep
  have key (α : 𝓞 K) (hα : α ≠ 0) (hs : IsTotallyPositive (α : K)) :
      χ (span {y (Ideal.Quotient.mk q α)}) = χ (span {α}) :=
    h.map_span_eq hq (hy0 _) hα (Ideal.Quotient.eq.1 (hy _)) ((hp _).mul hs)
  refine ⟨⟨⟨⟨fun r => χ (span {y r}), ?_⟩, fun r s => ?_⟩, fun r hr => ?_⟩, key⟩
  · simpa [← one_eq_top] using key 1 one_ne_zero (by simpa using isTotallyPositive_one)
  · have := key (y r * y s) (mul_ne_zero (hy0 r) (hy0 s)) (by simpa using (hp r).mul (hp s))
    rwa [map_mul, hy, hy, ← span_singleton_mul_span_singleton, map_mul] at this
  · exact h.eq_zero _ (by rwa [← isUnit_mk_iff, hy])

theorem IsRayClassCharacter.exists_inducing (h : IsRayClassCharacter q χ) (hq : q ≠ ⊥)
    {q' : Ideal (𝓞 K)} (hle : q ≤ q')
    (H : ∀ u : 𝓞 K, u ≠ 0 → u - 1 ∈ q' → IsTotallyPositive (u : K) → IsCoprime (span {u}) q →
      χ (span {u}) = 1) :
    ∃ χ', IsRayClassCharacter q' χ' ∧ ∀ a, IsCoprime a q → χ' a = χ a := by
  classical
  have : Finite (𝓞 K ⧸ q) := absNorm_ne_zero_iff q |>.1 (mt absNorm_eq_zero_iff.1 hq)
  let V : Ideal (𝓞 K) → ℂ → Prop := fun a z => ∃ (c : Ideal (𝓞 K)) (α α' : 𝓞 K), α ≠ 0 ∧ α' ≠ 0 ∧
    IsCoprime c q ∧ IsCoprime (span {α'}) q ∧ IsTotallyPositive (α : K) ∧
    IsTotallyPositive (α' : K) ∧ a * c = span {α} ∧ α' - α ∈ q' ∧ z * χ c = χ (span {α'})
  have hne {a c : Ideal (𝓞 K)} {α : 𝓞 K} (hα : α ≠ 0) (e : a * c = span {α}) : c ≠ ⊥ := by
    rintro rfl
    exact hα (by simpa using e.symm)
  have hco {c : Ideal (𝓞 K)} (hc : IsCoprime c q) : IsCoprime c q' :=
    hc.of_isCoprime_of_dvd_right (dvd_iff_le.2 hle)
  have hex (a) (ha : a ≠ ⊥) (haq : IsCoprime a q') : ∃ z, V a z := by
    obtain ⟨c, α, hα, hc, hp, e⟩ := exists_mul_eq_span hq ha
    obtain ⟨y, hy, hyq⟩ := exists_sub_mem_isCoprime hle (e ▸ haq.mul_left (hco hc))
    obtain ⟨α', h0, h1, h2⟩ := exists_isTotallyPositive_mul hq y one_ne_zero
    exact ⟨_, c, α, α', hα, h0, hc, IsCoprime.span_of_sub_mem hyq (by simpa using q.neg_mem h1), hp,
      by simpa using h2, e, by simpa using q'.add_mem (hle h1) hy,
      div_mul_cancel₀ _ (h.ne_zero (hne hα e) hc)⟩
  have huniq {a z z'} (h1 : V a z) (h2 : V a z') : z = z' := by
    obtain ⟨c, α, α', hα, hα', hc, hα'q, pα, pα', e, m, hz⟩ := h1
    obtain ⟨d, β, β', hβ, hβ', hd, hβ'q, pβ, pβ', f, n, hz'⟩ := h2
    obtain ⟨k, γ, hγ, hk, pγ, g⟩ := exists_mul_eq_span hq (hne hα e)
    obtain ⟨δ, hδ0, hδ, pδ, h4⟩ := exists_mul_eq_span_of_mul_eq_span hβ hα hγ pγ (pβ.mul pα)
      (mul_comm a d ▸ f) (mul_comm a c ▸ e) g
    have h5 := h.map_span_eq_of_le hq hle H (mul_ne_zero hα' hδ0) (mul_ne_zero hβ' hγ)
      (span_singleton_mul_span_singleton α' δ ▸ hα'q.mul_left (h4 ▸ hd.mul_left hk))
      (span_singleton_mul_span_singleton β' γ ▸ hβ'q.mul_left (g ▸ hc.mul_left hk))
      (by
        convert q'.sub_mem (q'.mul_mem_right δ m) (q'.mul_mem_right γ n) using 1
        linear_combination hδ)
      (by simpa using (pα'.mul pδ).mul (pβ'.mul pγ))
    rw [← span_singleton_mul_span_singleton, ← span_singleton_mul_span_singleton, ← h4, ← g,
      map_mul, map_mul, map_mul, map_mul, ← hz, ← hz'] at h5
    have h6 := mul_ne_zero (mul_ne_zero (h.ne_zero (hne hα e) hc) (h.ne_zero (hne hβ f) hd))
      (h.ne_zero (hne hγ g) hk)
    exact mul_right_cancel₀ h6 (by linear_combination h5)
  have hmul {a a' z z'} (h1 : V a z) (h2 : V a' z') : V (a * a') (z * z') := by
    obtain ⟨c, α, α', hα, hα', hc, hα'q, pα, pα', e, m, hz⟩ := h1
    obtain ⟨d, β, β', hβ, hβ', hd, hβ'q, pβ, pβ', f, n, hz'⟩ := h2
    refine ⟨c * d, α * β, α' * β', mul_ne_zero hα hβ, mul_ne_zero hα' hβ', hc.mul_left hd,
      span_singleton_mul_span_singleton α' β' ▸ hα'q.mul_left hβ'q, by simpa using pα.mul pβ,
      by simpa using pα'.mul pβ', ?_, ?_, ?_⟩
    · rw [← span_singleton_mul_span_singleton, ← e, ← f]
      ring
    · convert q'.add_mem (q'.mul_mem_right β' m) (q'.mul_mem_left α n) using 1
      ring
    · rw [← span_singleton_mul_span_singleton, map_mul, map_mul, ← hz, ← hz']
      ring
  have hspan (α : 𝓞 K) (hα : α ≠ 0) (m : α - 1 ∈ q') (p : IsTotallyPositive (α : K)) :
      V (span {α}) 1 :=
    ⟨1, α, 1, hα, one_ne_zero, isCoprime_one_left, by simpa [← one_eq_top] using isCoprime_one_left,
      p, by simpa using isTotallyPositive_one, mul_one _, by simpa using q'.neg_mem m,
      by simp [← one_eq_top]⟩
  choose! z hz using hex
  let f : Ideal (𝓞 K) → ℂ := fun a => if a ≠ ⊥ ∧ IsCoprime a q' then z a else 0
  have hf {a w} (ha : a ≠ ⊥) (haq : IsCoprime a q') (hw : V a w) : f a = w :=
    (if_pos ⟨ha, haq⟩).trans (huniq (hz a ha haq) hw)
  have hf1 (α : 𝓞 K) (hα : α ≠ 0) (m : α - 1 ∈ q') (p : IsTotallyPositive (α : K)) :
      f (span {α}) = 1 :=
    hf (by simpa using hα) (isCoprime_span_iff.2 ⟨1, by simpa using m⟩) (hspan α hα m p)
  have hone : f 1 = 1 := by
    simpa using hf1 1 one_ne_zero (by simp) (by simpa using isTotallyPositive_one)
  have hfmul (a b) : f (a * b) = f a * f b := by
    by_cases h1 : (a ≠ ⊥ ∧ IsCoprime a q') ∧ b ≠ ⊥ ∧ IsCoprime b q'
    · exact (hf (mul_ne_zero h1.1.1 h1.2.1) (h1.1.2.mul_left h1.2.2)
        (hmul (hz a h1.1.1 h1.1.2) (hz b h1.2.1 h1.2.2))).trans (by simp [f, h1])
    · have h2 : ¬(a * b ≠ ⊥ ∧ IsCoprime (a * b) q') := fun h2 => h1 (by
        rw [Ne, mul_eq_bot, not_or, IsCoprime.mul_left_iff] at h2
        tauto)
      rcases not_and_or.1 h1 with h3 | h3 <;> simp only [f, if_neg h2, if_neg h3] <;> simp
  refine ⟨⟨⟨f, if_neg (by simp)⟩, hone, hfmul⟩, ⟨fun a ha haq => ?_,
    fun a ha => if_neg (by simp [ha]),
    fun α hα m p => (hf1 α hα m p).trans (infinityChar_zero _).symm⟩, fun a ha => ?_⟩
  · obtain ⟨c, α, α', hα, hα', hc, hα'q, -, -, e, -, hz⟩ := hz a ha haq
    have := congrArg norm hz
    rw [norm_mul, h.norm_eq_one _ (hne hα e) hc, h.norm_eq_one _ (by simpa using hα') hα'q,
      mul_one] at this
    exact (congrArg norm (if_pos ⟨ha, haq⟩)).trans this
  · by_cases h0 : a = ⊥
    · exact (if_neg (by simp [h0])).trans (by rw [h0, ← zero_eq_bot, map_zero])
    obtain ⟨c, α, hα, hc, p, e⟩ := exists_mul_eq_span hq h0
    exact hf h0 (hco ha) ⟨c, α, α, hα, hα, hc, e ▸ ha.mul_left hc, p, p, e, by simp,
      by rw [← map_mul, e]⟩

theorem IsPrimitiveRayClassCharacter.exists_ne_one (h : IsPrimitiveRayClassCharacter q χ)
    (hq : q ≠ ⊥) {q' : Ideal (𝓞 K)} (hlt : q < q') :
    ∃ u : 𝓞 K, u ≠ 0 ∧ u - 1 ∈ q' ∧ IsTotallyPositive (u : K) ∧ IsCoprime (span {u}) q ∧
      χ (span {u}) ≠ 1 := by
  by_contra! H
  obtain ⟨χ', h1, h2⟩ := h.isRayClassCharacter.exists_inducing hq hlt.le H
  exact hlt.ne' (h.eq_of_induced q' χ' (dvd_iff_le.2 hlt.le) h1 h2)

end Science.HeckeCharacters
