import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Basic

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Example

open Filter MonoidAlgebra PadicInt

variable {p : ℕ} [Fact p.Prime] {A : Type} [CommGroup A]

variable (p) in
def laurentTrace (c : ℕ) (t : A) : ℤ_[p][A] :=
  c - (of ℤ_[p] A t - 1) ^ 8 - 4 * (of ℤ_[p] A t⁻¹ - 1) ^ 2 * (of ℤ_[p] A t - 1) ^ 2

theorem coeff_laurentTrace (c : ℕ) {t y : A} (h : ∀ a ∈ Finset.Icc (-2 : ℤ) 7, t ^ a ≠ y) :
    (laurentTrace p c t).coeff y = -Finsupp.single (t ^ (8 : ℤ)) 1 y := by
  obtain ⟨b, hb⟩ : ∃ b : Fin 10 → ℤ,
      laurentTrace p c t = ∑ k, b k • of ℤ_[p] A (t ^ (k - 2 : ℤ)) - of _ _ (t ^ (8 : ℤ)) := by
    refine ⟨![-4, 16, c - 25, 24, -32, 56, -70, 56, -28, 8], ?_⟩
    have ht : of ℤ_[p] A t⁻¹ * of _ _ t = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    simp [-of_apply, -inv_pow, ← inv_pow, laurentTrace, Fin.sum_univ_succ, zpow_ofNat]
    linear_combination -4 * (of ℤ_[p] A t⁻¹ * of _ _ t - 2 * of _ _ t⁻¹ - 2 * of _ _ t + 5) * ht
  have h' (k : Fin 10) : t ^ (k - 2 : ℤ) ≠ y := h _ (Finset.mem_Icc.2 (by omega))
  simp [-zsmul_eq_mul, hb, h']

theorem eventually_toZModPow_ne {a b : ℤ_[p]} (h : a ≠ b) : ∀ᶠ k in atTop, toZModPow k a ≠ toZModPow k b := by
  obtain ⟨k, hk⟩ := not_forall.1 (mt ext_of_toZModPow.1 h)
  exact eventually_atTop.2 ⟨k, fun l hl h => hk (by rw [← cast_toZModPow k l hl, h, cast_toZModPow k l hl])⟩

theorem exists_mul_pow_notMem {m : ℤ_[p]} (h₀ : m ≠ 0) (h₁ : m ≠ 1) :
    ∃ i : ℕ, ∀ a ∈ Finset.Icc (-2 : ℤ) 8, (a : ℤ_[p]) ≠ 8 * m ^ i := by
  by_contra! h
  obtain ⟨⟨a, ha, hm⟩, b, -, hb⟩ := And.intro (h 1) (h 4)
  have hab : a ^ 4 = 512 * b := Int.cast_injective (α := ℤ_[p]) (by push_cast; rw [hm, hb]; ring)
  obtain ⟨ha, ha'⟩ := Finset.mem_Icc.1 ha
  obtain rfl | rfl : a = 0 ∨ a = 8 := by interval_cases a <;> omega
  all_goals simp [h₀, h₁] at hm

theorem exists_coeff_laurentTrace_ne (c : ℕ) {m : ℤ_[p]} (h₀ : m ≠ 0) (h₁ : m ≠ 1) :
    ∃ k, ∀ j : ℕ, j = toZModPow k m → ∃ y : Multiplicative (ZMod (p ^ k)),
      ((laurentTrace p c (.ofAdd 1)).coeff (y ^ j)).toZMod ≠ ((laurentTrace p c (.ofAdd 1)).coeff y).toZMod := by
  have key {s : Finset ℤ} {z : ℤ_[p]} (h : ∀ a ∈ s, (a : ℤ_[p]) ≠ z) :
      ∀ᶠ k in atTop, ∀ a ∈ s, Multiplicative.ofAdd 1 ^ a ≠ Multiplicative.ofAdd (toZModPow k z) :=
    s.eventually_all.2 fun a ha => (eventually_toZModPow_ne (h a ha)).mono fun k hk => by
      rwa [← ofAdd_zsmul, Multiplicative.ofAdd.injective.ne_iff, zsmul_one, ← map_intCast (toZModPow k)]
  obtain ⟨i, hi⟩ := exists_mul_pow_notMem h₀ h₁
  obtain ⟨k, hk, hk'⟩ := ((key hi).and (key (s := .Icc (-2) 7) (z := 8) fun a ha => by
    have := Finset.mem_Icc.1 ha
    norm_cast
    omega)).exists
  refine ⟨k, fun j hj => ?_⟩
  by_contra! h
  have h (i : ℕ) : ((laurentTrace p c (Multiplicative.ofAdd 1)).coeff
      (.ofAdd (toZModPow k (8 * m ^ i)))).toZMod = -1 := by
    induction i with
    | zero =>
      rw [pow_zero, mul_one, coeff_laurentTrace c hk', ← ofAdd_zsmul, zsmul_one, map_ofNat]
      simp
    | succ i ih =>
      rwa [← h, ← ofAdd_nsmul, nsmul_eq_mul', hj, ← map_mul, mul_assoc, ← pow_succ] at ih
  specialize h i
  rw [coeff_laurentTrace c fun a ha => hk a (Finset.Icc_subset_Icc_right (by norm_num) ha),
    Finsupp.single_eq_of_ne' (hk 8 (by simp))] at h
  simp at h

theorem toZMod_coeff_eval_pow {H : Type} [Group H] [TopologicalSpace H] (W : OpenNormalSubgroup H)
    [Finite (H ⧸ W.toSubgroup)] (χ : H →* A) (hχ : IsOpen (((of ℤ_[p] A).comp χ).ker : Set H))
    (hW : W.toSubgroup ≤ χ.ker) {j : ℕ} (hH : W.toSubgroup.index.Coprime j) (hA : (Nat.card A).Coprime j)
    {a : Iwasawa p H}
    (h : ∀ δ, ((Iwasawa.proj p W a).coeff (δ ^ j)).toZMod = ((Iwasawa.proj p W a).coeff δ).toZMod) (y : A) :
    ((Iwasawa.eval p _ hχ a).coeff (y ^ j)).toZMod = ((Iwasawa.eval p _ hχ a).coeff y).toZMod := by
  classical
  have := Fintype.ofFinite (H ⧸ W.toSubgroup)
  have hχ' (δ : H ⧸ W.toSubgroup) : χ δ.out = QuotientGroup.lift _ χ hW δ := congr(QuotientGroup.lift _ χ hW $δ.out_eq')
  rw [Iwasawa.eval_eq_sum _ hχ W fun x hx => (congrArg (of ℤ_[p] A) (hW hx)).trans (map_one _)]
  simp only [coeff_sum, Finsupp.finsetSum_apply, map_sum]
  refine (Fintype.sum_bijective _ hH.pow_left_bijective _ _ fun δ => ?_).symm
  simp [hχ', Finsupp.single_apply, hA.pow_left_bijective.1.eq_iff, apply_ite toZMod, h]

end MainClauses.AnabelianReciprocity.Tower.Exact.Example
