import Gln.ForMathlib.NumberTheory.HeckeCharacters.RayClass
import Gln.ForMathlib.NumberTheory.HeckeL.Defs

open scoped NumberField
open NumberField Ideal

namespace Science.HeckeL

open Science.HeckeCharacters

variable {K : Type*} [Field K] [NumberField K] {q : Ideal (𝓞 K)} {χ : Ideal (𝓞 K) →*₀ ℂ}

omit [NumberField K] in
theorem principal_apply {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (h : IsCoprime a q) : principal q a = 1 :=
  ite_eq_left ⟨ha, h⟩

omit [NumberField K] in
private theorem principal_apply_of_not {a : Ideal (𝓞 K)} (h : ¬ (a ≠ ⊥ ∧ IsCoprime a q)) :
    principal q a = 0 :=
  ite_eq_right h

omit [NumberField K] in
private theorem isCoprime_span_of_sub_one_mem {α : 𝓞 K} (h : α - 1 ∈ q) : IsCoprime (span {α}) q :=
  isCoprime_span_iff.2 ⟨1, by rwa [one_mul]⟩

theorem isRayClassCharacter_principal (q : Ideal (𝓞 K)) : IsRayClassCharacter q (principal q) where
  norm_eq_one a ha h := by rw [principal_apply ha h, norm_one]
  eq_zero a h := principal_apply_of_not fun h' => h h'.2
  map_span α hα h _ := by
    rw [principal_apply (by simpa using hα) (isCoprime_span_of_sub_one_mem h), infinityChar_zero]

theorem norm_le_one {τ : InfinityType K} (h : IsHeckeCharacter q τ χ) (a : Ideal (𝓞 K)) : ‖χ a‖ ≤ 1 := by
  by_cases ha : a = ⊥
  · rw [ha, ← zero_eq_bot, map_zero, norm_zero]; exact zero_le_one
  by_cases hc : IsCoprime a q
  · exact (h.norm_eq_one a ha hc).le
  · rw [h.eq_zero a hc, norm_zero]; exact zero_le_one

omit [NumberField K] in
private theorem mul_mem_rayPrincipals {c d : Ideal (𝓞 K)} (hc : c ∈ rayPrincipals q)
    (hd : d ∈ rayPrincipals q) : c * d ∈ rayPrincipals q := by
  obtain ⟨α, h1, h2, h3, rfl⟩ := hc
  obtain ⟨β, k1, k2, k3, rfl⟩ := hd
  exact ⟨α * β, mul_ne_zero h1 k1, by simpa using q.mul_sub_mul_mem h2 k2, by simpa using h3.mul k3,
    span_singleton_mul_span_singleton α β⟩

theorem RayEquiv.equivalence (q : Ideal (𝓞 K)) : Equivalence (RayEquiv q) where
  refl a :=
    have h : span {1} ∈ rayPrincipals q :=
      ⟨1, one_ne_zero, by simp, by simpa using isTotallyPositive_one, rfl⟩
    ⟨_, h, _, h, rfl⟩
  symm := fun ⟨c, hc, d, hd, e⟩ => ⟨d, hd, c, hc, e.symm⟩
  trans := fun ⟨c, hc, d, hd, e⟩ ⟨c', hc', d', hd', f⟩ =>
    ⟨_, mul_mem_rayPrincipals hc hc', _, mul_mem_rayPrincipals hd' hd, by
      rw [← mul_assoc, e, mul_right_comm, f, mul_assoc]⟩

theorem RayEquiv.map_eq (h : IsRayClassCharacter q χ) {a b : Ideal (𝓞 K)} (e : RayEquiv q a b) :
    χ a = χ b := by
  obtain ⟨_, ⟨α, h1, h3, h5, rfl⟩, _, ⟨β, h2, h4, h6, rfl⟩, e⟩ := e
  have := congrArg χ e
  rwa [map_mul, map_mul, h.map_span α h1 h3 h5, h.map_span β h2 h4 h6, infinityChar_zero,
    infinityChar_zero, mul_one, mul_one] at this

theorem RayEquiv.mul_left_iff {a b c : Ideal (𝓞 K)} (hc : c ≠ ⊥) :
    RayEquiv q (c * a) (c * b) ↔ RayEquiv q a b := by
  simp only [RayEquiv, mul_assoc, mul_right_inj' (show c ≠ 0 from hc)]

theorem RayEquiv.ne_bot_and_isCoprime {a b : Ideal (𝓞 K)} (e : RayEquiv q a b) (hb : b ≠ ⊥)
    (h : IsCoprime b q) : a ≠ ⊥ ∧ IsCoprime a q := by
  have := e.map_eq (isRayClassCharacter_principal q)
  rw [principal_apply hb h] at this
  by_contra H
  simp [principal_apply_of_not H] at this

theorem exists_mul_eq_span_ray (hq : q ≠ ⊥) {b : Ideal (𝓞 K)} (hb : b ≠ ⊥) (h : IsCoprime b q) :
    ∃ (c : Ideal (𝓞 K)) (α : 𝓞 K), c ≠ ⊥ ∧ IsCoprime c q ∧ α ≠ 0 ∧ α - 1 ∈ q ∧
      IsTotallyPositive (α : K) ∧ b * c = span {α} := by
  obtain ⟨c, α, hα, hc, pα, e⟩ := exists_mul_eq_span hq hb
  obtain ⟨r, hr⟩ := isCoprime_span_iff.1 (e ▸ h.mul_left hc)
  obtain ⟨y, hy0, hy, py⟩ := exists_isTotallyPositive_mul hq r hα
  have h1 : y * α - 1 ∈ q := by simpa [sub_mul] using q.add_mem (q.mul_mem_right α hy) hr
  have e' : b * (span {y} * c) = span {y * α} := by
    rw [← span_singleton_mul_span_singleton, ← e, mul_left_comm]
  refine ⟨span {y} * c, y * α, fun h0 => mul_ne_zero hy0 hα (by simpa [h0] using e'.symm),
    (e' ▸ isCoprime_span_of_sub_one_mem h1).of_mul_left_right, mul_ne_zero hy0 hα, h1,
    by simpa using py, e'⟩

theorem rayEquiv_iff {a b c : Ideal (𝓞 K)} {α : 𝓞 K} (hα : α ≠ 0) (h1 : α - 1 ∈ q)
    (pα : IsTotallyPositive (α : K)) (e : b * c = span {α}) : RayEquiv q a b ↔
      ∃ γ : 𝓞 K, γ ≠ 0 ∧ γ - 1 ∈ q ∧ IsTotallyPositive (γ : K) ∧ a * c = span {γ} := by
  constructor
  · rintro ⟨_, ⟨β, k1, k3, k5, rfl⟩, _, ⟨δ, k2, k4, k6, rfl⟩, f⟩
    have f1 : span {β} * (a * c) = span {α * δ} := by
      rw [← span_singleton_mul_span_singleton, ← e, mul_right_comm, ← f]; ring
    obtain ⟨γ, hγ⟩ : β ∣ α * δ :=
      mem_span_singleton.1 ((span_singleton_le_iff_mem _).1 (f1 ▸ mul_le_left))
    refine ⟨γ, fun h => mul_ne_zero hα k2 (by simp [hγ, h]), ?_, ?_, ?_⟩
    · have := q.sub_mem (hγ ▸ q.mul_sub_mul_mem h1 k4) (q.mul_mem_right γ k3)
      simpa [sub_mul] using this
    · refine IsTotallyPositive.of_mul_left ?_ k5
      have := pα.mul k6
      rw [← map_mul (algebraMap (𝓞 K) K), hγ] at this
      simpa using this
    · rw [hγ, ← span_singleton_mul_span_singleton] at f1
      exact mul_left_cancel₀ (by simpa using k1) f1
  · rintro ⟨γ, k1, k2, k3, f⟩
    exact ⟨_, ⟨α, hα, h1, pα, rfl⟩, _, ⟨γ, k1, k2, k3, rfl⟩, by rw [← e, ← f]; ring⟩

private theorem rayEquiv_of_sub_mem (hq : q ≠ ⊥) {a a' b : Ideal (𝓞 K)} {g g' : 𝓞 K} (ha : a ≠ ⊥)
    (hc : IsCoprime a q) (hb : b ≠ ⊥) (ha' : a' ≠ ⊥) (e : a * b = span {g})
    (e' : a' * b = span {g'}) (p : IsTotallyPositive ((g' : K) * g)) (h : g' - g ∈ q * b) :
    RayEquiv q a' a := by
  obtain ⟨c, α, hc0, hcq, hα, h1, pα, f⟩ := exists_mul_eq_span_ray hq ha hc
  have hg : g ≠ 0 := fun h => mul_ne_zero ha hb (by simpa [h] using e)
  have hg' : g' ≠ 0 := fun h => mul_ne_zero ha' hb (by simpa [h] using e')
  obtain ⟨δ, hδ0, hδ, pδ, f'⟩ := exists_mul_eq_span_of_mul_eq_span hg' hg hα pα p e' e f
  refine (rayEquiv_iff hα h1 pα f).2 ⟨δ, hδ0, ?_, pδ, f'⟩
  have h2 : (δ - α) * g ∈ span {g} * (c * q) := by
    rw [sub_mul, hδ, ← mul_sub, ← e,
      show a * b * (c * q) = span {α} * (q * b) by rw [← f]; ring]
    exact mul_mem_mul (mem_span_singleton_self α) h
  obtain ⟨z, hz, hz'⟩ := mem_span_singleton_mul.1 h2
  have h3 : z = δ - α := mul_left_cancel₀ hg (by rw [hz', mul_comm])
  rw [← sub_add_sub_cancel δ α 1, ← h3]
  exact q.add_mem (mul_le_right hz) h1

theorem exists_rayClass_reps (hq : q ≠ ⊥) : ∃ S : Finset (Ideal (𝓞 K)),
    (∀ b ∈ S, b ≠ ⊥ ∧ IsCoprime b q) ∧
      ∀ a, a ≠ ⊥ → IsCoprime a q → ∃! b, b ∈ S ∧ RayEquiv q a b := by
  classical
  obtain ⟨k, cls, b, g, B, hb, hg⟩ := exists_generators K
  let m := q * ∏ i, b i
  have hm : m ≠ ⊥ := mul_ne_zero hq (Finset.prod_ne_zero_iff.2 fun i _ => hb i)
  have : Finite (𝓞 K ⧸ m) := absNorm_ne_zero_iff m |>.1 (mt absNorm_eq_zero_iff.1 hm)
  let s : Setoid {a : Ideal (𝓞 K) // a ≠ ⊥ ∧ IsCoprime a q} :=
    Setoid.comap Subtype.val ⟨_, RayEquiv.equivalence q⟩
  have : Finite (Quotient s) := by
    refine Finite.of_injective (fun c => (cls c.out.1, Ideal.Quotient.mk m (g c.out.1)))
      fun c c' h => ?_
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    simp only at h1 h2
    rw [← c.out_eq, ← c'.out_eq]
    refine Quotient.sound (rayEquiv_of_sub_mem hq c'.out.2.1 c'.out.2.2 (hb _) c.out.2.1
      (hg _ c'.out.2.1).1 (h1 ▸ (hg _ c.out.2.1).1)
      ((hg _ c.out.2.1).2.2 _ c'.out.2.1 h1) ?_)
    exact le_of_dvd (mul_dvd_mul_left q (Finset.dvd_prod_of_mem b (Finset.mem_univ _)))
      (Ideal.Quotient.eq.1 h2)
  let _ := Fintype.ofFinite (Quotient s)
  refine ⟨Finset.univ.image fun c : Quotient s => c.out.1, fun b hb => ?_, fun a ha hc => ?_⟩
  · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hb
    exact c.out.2
  · refine ⟨(Quotient.mk s ⟨a, ha, hc⟩).out.1, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
      (RayEquiv.equivalence q).symm (Quotient.mk_out (s := s) ⟨a, ha, hc⟩)⟩, ?_⟩
    rintro _ ⟨hb, e⟩
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hb
    have e' : s.r ⟨a, ha, hc⟩ c.out := e
    have e2 : Quotient.mk s ⟨a, ha, hc⟩ = c :=
      (Quotient.sound (s := s) (a := ⟨a, ha, hc⟩) (b := c.out) e').trans c.out_eq
    exact congrArg (fun d : Quotient s => d.out.1) e2.symm

theorem sum_reps_eq_zero (h : IsRayClassCharacter q χ) (hχ : χ ≠ principal q)
    {S : Finset (Ideal (𝓞 K))} (h1 : ∀ b ∈ S, b ≠ ⊥ ∧ IsCoprime b q)
    (h2 : ∀ a, a ≠ ⊥ → IsCoprime a q → ∃! b, b ∈ S ∧ RayEquiv q a b) : ∑ b ∈ S, χ b = 0 := by
  obtain ⟨c, hc0, hc, hne⟩ : ∃ c, c ≠ ⊥ ∧ IsCoprime c q ∧ χ c ≠ 1 := by
    by_contra H
    push Not at H
    refine hχ (DFunLike.ext _ _ fun a => ?_)
    by_cases ha : a = ⊥
    · rw [ha, ← zero_eq_bot, map_zero, map_zero]
    by_cases hc : IsCoprime a q
    · rw [H a ha hc, principal_apply ha hc]
    · rw [h.eq_zero a hc, principal_apply_of_not fun h' => hc h'.2]
  choose π hπ using fun b : S =>
    (h2 (c * b) (mul_ne_zero hc0 (h1 _ b.2).1) (hc.mul_left (h1 _ b.2).2)).exists
  have E := RayEquiv.equivalence q
  have hi : Function.Injective fun b : S => (⟨π b, (hπ b).1⟩ : S) := fun b b' e => by
    have e1 : π b = π b' := congrArg Subtype.val e
    have e2 := (RayEquiv.mul_left_iff hc0).1 (E.trans (hπ b).2 (e1 ▸ E.symm (hπ b').2))
    exact Subtype.ext ((h2 b (h1 _ b.2).1 (h1 _ b.2).2).unique ⟨b.2, E.refl _⟩ ⟨b'.2, e2⟩)
  have h3 := (Finite.injective_iff_bijective.1 hi).sum_comp fun b : S => χ b
  simp only [← fun b => (hπ b).2.map_eq h, map_mul, ← Finset.mul_sum] at h3
  rw [← Finset.sum_coe_sort]
  exact (mul_eq_zero.1 (show (χ c - 1) * _ = 0 by rw [sub_mul, h3, one_mul, sub_self])).resolve_left
    (sub_ne_zero.2 hne)

theorem exists_rayUnits (hq : q ≠ ⊥) : ∃ U : Subgroup (𝓞 K)ˣ, U.FiniteIndex ∧
    ∀ u : (𝓞 K)ˣ, u ∈ U ↔ (u : 𝓞 K) - 1 ∈ q ∧ IsTotallyPositive ((u : 𝓞 K) : K) := by
  classical
  have : Finite (𝓞 K ⧸ q) := absNorm_ne_zero_iff q |>.1 (mt absNorm_eq_zero_iff.1 hq)
  let f : 𝓞 K →* (𝓞 K ⧸ q) × ((K →+* ℝ) → SignType) :=
    { toFun := fun x => (Ideal.Quotient.mk q x, fun σ => SignType.sign (σ x))
      map_one' := by ext <;> simp
      map_mul' := fun x y => by ext <;> simp [sign_mul] }
  refine ⟨(Units.map f).ker, inferInstance, fun u => ?_⟩
  rw [MonoidHom.mem_ker, Units.ext_iff, ← Ideal.Quotient.eq, map_one]
  simp [f, Prod.ext_iff, funext_iff, IsTotallyPositive, sign_eq_one_iff]

end Science.HeckeL
