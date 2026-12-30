import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.ValuationBounds
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.ValuesOnPowers

noncomputable section

namespace PadicSections
namespace G
namespace PsiLocalImage

open InverseFrobeniusLinearOrders DiscretePlaceValuationBounds PsiValuesOnPowers

theorem dist_aux (p : ℤ) (hp : 0 < p) (d a : ℤ) (ha1 : -p < a) (ha2 : a < p) (h : d * p = a) : a = 0 := by
  rcases lt_trichotomy d 0 with h1 | h1 | h1
  · nlinarith
  · subst h1; omega
  · nlinarith

theorem ceil_U (p : ℕ) [NeZero p] (a m e : ℤ) (hm : m = ⌈((a : ℤ) : ℚ) / p⌉) (h : a ≤ p * e) : m ≤ e := by
  have hp : (0 : ℚ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  rw [hm, Int.ceil_le, div_le_iff₀ hp]
  have : ((a : ℤ) : ℚ) ≤ ((p * e : ℤ) : ℚ) := by exact_mod_cast h
  push_cast at this; linarith

theorem ceil_L (p : ℕ) [NeZero p] (a m : ℤ) (hm : m = ⌈((a : ℤ) : ℚ) / p⌉) : a ≤ p * m := by
  have hp : (0 : ℚ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have h := Int.le_ceil (((a : ℤ) : ℚ) / p)
  rw [← hm, div_le_iff₀ hp] at h
  have : ((a : ℤ) : ℚ) ≤ ((p * m : ℤ) : ℚ) := by push_cast; linarith
  exact_mod_cast this

variable {K : Type} [Field K] (v : ValuationSubring K) {t : K} (ht : OrdOne v t)
  (h0 : v.valuation t ≠ 0)

theorem pw (a : ℤ) (n : ℕ) : (v.valuation t ^ a) ^ n = v.valuation t ^ (a * n) := by
  rw [← zpow_natCast, ← zpow_mul]

include h0 in
theorem term_val {p : ℕ} (hdisc : ∀ x : K, x ≠ 0 → ∃ e : ℤ, v.valuation x = v.valuation t ^ e)
    (b s : K) (σ : ℤ) (hs : v.valuation s = v.valuation t ^ σ) (hb : b ≠ 0) (k : ℕ) :
    ∃ e : ℤ, v.valuation (b ^ p * s ^ k) = v.valuation t ^ (e * p + σ * k) := by
  obtain ⟨e, he⟩ := hdisc b hb
  refine ⟨e, ?_⟩
  rw [map_mul, map_pow, map_pow, he, hs, pw v, pw v, ← zpow_add₀ h0]

include ht h0 in
theorem distinct {p : ℕ} [NeZero p] (hdisc : ∀ x : K, x ≠ 0 → ∃ e : ℤ, v.valuation x = v.valuation t ^ e)
    (b : Fin p → K) (s : K) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (hs : v.valuation s = v.valuation t ^ σ) :
    ∀ i ∈ (Finset.univ : Finset (Fin p)), ∀ i' ∈ (Finset.univ : Finset (Fin p)), i ≠ i' →
      v.valuation (b i ^ p * s ^ (i : ℕ)) ≠ 0 →
      v.valuation (b i ^ p * s ^ (i : ℕ)) ≠ v.valuation (b i' ^ p * s ^ (i' : ℕ)) := by
  intro i _ i' _ hne hz heq
  have hb : ∀ j : Fin p, v.valuation (b j ^ p * s ^ (j : ℕ)) ≠ 0 → b j ≠ 0 := by
    intro j hj hbj; apply hj; rw [hbj, zero_pow (NeZero.ne p), zero_mul, map_zero]
  obtain ⟨e, he⟩ := term_val v h0 hdisc (b i) s σ hs (hb i hz) i
  obtain ⟨e', he'⟩ := term_val v h0 hdisc (b i') s σ hs (hb i' (heq ▸ hz)) i'
  rw [he, he'] at heq
  have hz' := valuation_zpow_injective₂ v ht h0 heq
  have hp : (0 : ℤ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hi := i.2; have hi' := i'.2
  apply hne; apply Fin.ext
  rcases hσ with rfl | rfl
  · have := dist_aux p hp (e - e') ((i' : ℤ) - i) (by omega) (by omega) (by linarith)
    omega
  · have := dist_aux p hp (e - e') ((i : ℤ) - i') (by omega) (by omega) (by linarith)
    omega


variable {p : ℕ} [Fact p.Prime] [NeZero p] [CharP K p] (Dq : PsiSemilinearData.Dat K p) (hsi : ∀ x, Dq.si x = x ^ p)
  (hdisc : ∀ x : K, x ≠ 0 → ∃ e : ℤ, v.valuation x = v.valuation t ^ e)
include ht h0 hsi hdisc

theorem locInf (htt : t = Dq.y⁻¹) (ka : ℤ) (hka : ka = 0) (j : ℤ) :
    PsiSemilinearData.psi Dq '' {x | OrderAtLeast₃ v x j} = {x | OrderAtLeast₃ v x ⌈((j + ka : ℤ) : ℚ) / p⌉} := by
  set m := ⌈((j + ka : ℤ) : ℚ) / p⌉ with hm
  have hVy : v.valuation Dq.y = v.valuation t ^ (-1 : ℤ) := by
    rw [zpow_neg_one, htt, map_inv₀, inv_inv]
  have hp0 : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  ext x; constructor
  · rintro ⟨c, hc, rfl⟩
    rw [Set.mem_ofPred_eq, orderAtLeast_iff_valuation_le v ht] at hc ⊢
    obtain ⟨b, rfl⟩ := exp Dq hsi c
    have hs := valuation_le_valuation_sum_of_distinct v Finset.univ (fun i : Fin p => b i ^ p * Dq.y ^ (i : ℕ))
      (distinct v ht h0 hdisc b Dq.y (-1) (Or.inr rfl) hVy) ⟨0, hp0⟩ (Finset.mem_univ _)
    simp only [pow_zero, mul_one] at hs
    rw [psi_dec Dq hsi]
    apply conv v ht h0 (b ⟨0, hp0⟩) 0 j m hdisc
    · rw [zpow_zero, mul_one, ← map_pow]; exact hs.trans hc
    · intro e he; exact ceil_U p (j + ka) m e hm (by rw [hka]; linarith)
  · intro hd
    rw [Set.mem_ofPred_eq, orderAtLeast_iff_valuation_le v ht] at hd
    refine ⟨x ^ p, ?_, ?_⟩
    · rw [Set.mem_ofPred_eq, orderAtLeast_iff_valuation_le v ht, map_pow]
      calc v.valuation x ^ p ≤ (v.valuation t ^ m) ^ p := pow_le_pow_left' hd p
        _ = v.valuation t ^ (m * p) := pw v m p
        _ ≤ v.valuation t ^ j := (valuation_zpow_le_zpow_iff v ht h0 _ _).2 (by
            have := ceil_L p (j + ka) m hm; rw [hka] at this; linarith)
    · have h1 := psi_smul Dq hsi x 1
      rw [mul_one] at h1
      have h2 := psi_y_pow_eq_ite₂ Dq hsi 0 hp0
      simp only [pow_zero, if_true] at h2
      rw [h1, h2, mul_one]

theorem locPt (B : K) (hB : v.valuation B = 1) (htt : t = Dq.y - B ^ p) (ka : ℤ) (hka : ka = 1 - p)
    (j : ℤ) :
    PsiSemilinearData.psi Dq '' {x | OrderAtLeast₃ v x j} = {x | OrderAtLeast₃ v x ⌈((j + ka : ℤ) : ℚ) / p⌉} := by
  set m := ⌈((j + ka : ℤ) : ℚ) / p⌉ with hm
  have hp0 : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hVt : v.valuation t = v.valuation t ^ (1 : ℤ) := (zpow_one _).symm
  have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
  have hpt : ∀ k < p, PsiSemilinearData.psi Dq (t ^ k) = (-B) ^ k := fun k hk => by
    rw [htt]; exact psi_y_sub_pow_pow_eq_neg_pow Dq hsi B k hk
  ext x; constructor
  · rintro ⟨c, hc, rfl⟩
    rw [Set.mem_ofPred_eq, orderAtLeast_iff_valuation_le v ht] at hc ⊢
    obtain ⟨cc, rfl⟩ := exists_decomposition_sub_pow Dq hsi B c
    rw [← htt] at hc ⊢
    have hk : ∀ k : Fin p, v.valuation (cc k) ≤ v.valuation t ^ m := by
      intro k
      have hs := valuation_le_valuation_sum_of_distinct v Finset.univ (fun i : Fin p => cc i ^ p * t ^ (i : ℕ))
        (distinct v ht h0 hdisc cc t 1 (Or.inl rfl) hVt) k (Finset.mem_univ _)
      apply conv v ht h0 (cc k) (k : ℕ) j m hdisc
      · rw [zpow_natCast, ← map_pow, ← map_pow, ← map_mul]; exact hs.trans hc
      · intro e he
        have := k.2
        exact ceil_U p (j + ka) m e hm (by rw [hka]; omega)
    rw [← psiAddMonoidHom_apply, map_sum]
    apply Valuation.map_sum_le
    intro k _
    rw [psiAddMonoidHom_apply, psi_smul Dq hsi, hpt k k.2, map_mul, map_pow,
      Valuation.map_neg, hB, one_pow, mul_one]
    exact hk k
  · intro hd
    rw [Set.mem_ofPred_eq, orderAtLeast_iff_valuation_le v ht] at hd
    have hB0 : B ≠ 0 := by intro h; rw [h, map_zero] at hB; exact zero_ne_one hB
    set u := (-B) ^ (p - 1) with hu
    have hu0 : u ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 hB0)
    have hVu : v.valuation u⁻¹ = 1 := by
      rw [map_inv₀, hu, map_pow, Valuation.map_neg, hB, one_pow, inv_one]
    refine ⟨(x * u⁻¹) ^ p * t ^ (p - 1), ?_, ?_⟩
    · rw [Set.mem_ofPred_eq, orderAtLeast_iff_valuation_le v ht, map_mul, map_pow, map_mul, hVu, mul_one, map_pow]
      calc v.valuation x ^ p * v.valuation t ^ (p - 1)
          ≤ (v.valuation t ^ m) ^ p * v.valuation t ^ (p - 1) := by
            gcongr
        _ = v.valuation t ^ (m * p + ((p - 1 : ℕ) : ℤ)) := by
            rw [pw v m p, zpow_add₀ h0, zpow_natCast]
        _ ≤ v.valuation t ^ j := (valuation_zpow_le_zpow_iff v ht h0 _ _).2 (by
            have := ceil_L p (j + ka) m hm; rw [hka] at this; rw [hp1]; linarith)
    · rw [psi_smul Dq hsi, htt, psi_y_sub_pow_pow_eq_neg_pow Dq hsi B (p - 1) (by omega), ← hu, mul_assoc,
        inv_mul_cancel₀ hu0, mul_one]

end PsiLocalImage
end G
end PadicSections
