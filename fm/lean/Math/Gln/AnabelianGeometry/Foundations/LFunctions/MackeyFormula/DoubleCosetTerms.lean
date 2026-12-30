import Mathlib

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem conj_zpow_mem_iff_dvd {Q : Type} [Group Q] (C : Subgroup Q) (h F : Q) (f : ℕ) (hf1 : 1 ≤ f)
    (hfC : h * F ^ f * h⁻¹ ∈ C) (hmin : ∀ f', 1 ≤ f' → f' < f → h * F ^ f' * h⁻¹ ∉ C) (n : ℤ) :
    h * F ^ n * h⁻¹ ∈ C ↔ (f : ℤ) ∣ n := by
  have hz : ∀ q : ℤ, h * F ^ ((f : ℤ) * q) * h⁻¹ = (h * F ^ f * h⁻¹) ^ q := by
    intro q
    rw [zpow_mul, ← conj_zpow]
    simp
  constructor
  · intro hn
    have hf0 : (0 : ℤ) < f := by exact_mod_cast hf1
    have hdec := Int.mul_ediv_add_emod n f
    have hr0 := Int.emod_nonneg n hf0.ne'
    have hrl := Int.emod_lt_of_pos n hf0
    have hmem : h * F ^ (n % (f : ℤ)) * h⁻¹ ∈ C := by
      have e : h * F ^ (n % (f : ℤ)) * h⁻¹ =
          (h * F ^ ((f : ℤ) * (n / f)) * h⁻¹)⁻¹ * (h * F ^ n * h⁻¹) := by
        have hF : F ^ n = F ^ ((f : ℤ) * (n / f)) * F ^ (n % (f : ℤ)) := by
          rw [← zpow_add, hdec]
        rw [hF]
        group
      rw [e, hz]
      exact C.mul_mem (C.inv_mem (C.zpow_mem hfC _)) hn
    by_contra hnd
    have hpos : 0 < n % (f : ℤ) := by
      rcases hr0.lt_or_eq with h' | h'
      · exact h'
      · exact absurd (Int.dvd_of_emod_eq_zero h'.symm) hnd
    obtain ⟨t, ht⟩ : ∃ t : ℕ, n % (f : ℤ) = t := ⟨(n % (f : ℤ)).toNat, (Int.toNat_of_nonneg hr0).symm⟩
    rw [ht] at hmem hpos hrl
    exact hmin t (by exact_mod_cast hpos) (by exact_mod_cast hrl) (by exact_mod_cast hmem)
  · rintro ⟨q, rfl⟩
    rw [hz]
    exact C.zpow_mem hfC q

noncomputable def extendCharByOne {Q E : Type} [Group Q] [Field E] (C : Subgroup Q) [DecidablePred (· ∈ C)]
    (η : C →* Eˣ) (q : Q) : E :=
  if hq : q ∈ C then ((η ⟨q, hq⟩ : Eˣ) : E) else 1

theorem extendCharByOne_conj {Q E : Type} [Group Q] [Field E] (C : Subgroup Q) [DecidablePred (· ∈ C)]
    (η : C →* Eˣ) {c z : Q} (hc : c ∈ C) (hz : z ∈ C) :
    extendCharByOne C η (c * z * c⁻¹) = extendCharByOne C η z := by
  unfold extendCharByOne
  rw [dif_pos (C.mul_mem (C.mul_mem hc hz) (C.inv_mem hc)), dif_pos hz]
  have e : (⟨c * z * c⁻¹, C.mul_mem (C.mul_mem hc hz) (C.inv_mem hc)⟩ : C) =
      ⟨c, hc⟩ * ⟨z, hz⟩ * (⟨c, hc⟩ : C)⁻¹ := rfl
  rw [e, map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]

theorem extendCharByOne_pow {Q E : Type} [Group Q] [Field E] (C : Subgroup Q) [DecidablePred (· ∈ C)]
    (η : C →* Eˣ) {z : Q} (hz : z ∈ C) (q : ℕ) :
    extendCharByOne C η (z ^ q) = extendCharByOne C η z ^ q := by
  unfold extendCharByOne
  rw [dif_pos (C.pow_mem hz q), dif_pos hz]
  have e : (⟨z ^ q, C.pow_mem hz q⟩ : C) = (⟨z, hz⟩ : C) ^ q := rfl
  rw [e, map_pow, Units.val_pow_eq_pow_val]

theorem indFun_summand_doubleCoset_eq_ite {Q E : Type} [Group Q] [Field E] (C : Subgroup Q) [DecidablePred (· ∈ C)]
    (η : C →* Eˣ) (h F : Q) (f : ℕ) (hf1 : 1 ≤ f) (hfC : h * F ^ f * h⁻¹ ∈ C)
    (hmin : ∀ f', 1 ≤ f' → f' < f → h * F ^ f' * h⁻¹ ∉ C) (c : Q) (hc : c ∈ C) (a k : ℕ) :
    (if hx : (c * h * F ^ a) * F ^ k * (c * h * F ^ a)⁻¹ ∈ C then
        ((η ⟨_, hx⟩ : Eˣ) : E) else 0) =
      if f ∣ k then extendCharByOne C η (h * F ^ f * h⁻¹) ^ (k / f) else 0 := by
  have e : (c * h * F ^ a) * F ^ k * (c * h * F ^ a)⁻¹ = c * (h * F ^ k * h⁻¹) * c⁻¹ := by
    rw [mul_assoc (c * h) (F ^ a) (F ^ k), (Commute.pow_pow_self F a k).eq]
    group
  have hiff : h * F ^ k * h⁻¹ ∈ C ↔ f ∣ k := by
    have := conj_zpow_mem_iff_dvd C h F f hf1 hfC hmin (k : ℤ)
    rw [zpow_natCast] at this
    rw [this]
    exact Int.natCast_dvd_natCast
  by_cases hk : f ∣ k
  · have hz : h * F ^ k * h⁻¹ ∈ C := hiff.2 hk
    have hx : (c * h * F ^ a) * F ^ k * (c * h * F ^ a)⁻¹ ∈ C := by
      rw [e]
      exact C.mul_mem (C.mul_mem hc hz) (C.inv_mem hc)
    rw [dif_pos hx, if_pos hk]
    have h1 : ((η ⟨_, hx⟩ : Eˣ) : E) = extendCharByOne C η ((c * h * F ^ a) * F ^ k * (c * h * F ^ a)⁻¹) := by
      unfold extendCharByOne
      rw [dif_pos hx]
    rw [h1, e, extendCharByOne_conj C η hc hz]
    obtain ⟨q, rfl⟩ := hk
    have hq : h * F ^ (f * q) * h⁻¹ = (h * F ^ f * h⁻¹) ^ q := by
      rw [pow_mul, ← conj_pow]
    rw [hq, extendCharByOne_pow C η hfC, Nat.mul_div_cancel_left q hf1]
  · have hx : (c * h * F ^ a) * F ^ k * (c * h * F ^ a)⁻¹ ∉ C := by
      rw [e]
      intro hm
      apply hk
      apply hiff.1
      have := C.mul_mem (C.mul_mem (C.inv_mem hc) hm) hc
      simpa [mul_assoc] using this
    rw [dif_neg hx, if_neg hk]

end FunctionFieldLFunctionRoots
end G
end PadicSections
