import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Regular

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exponent

open Iwasawa IsFree

variable {p : ℕ} [hp : Fact p.Prime] {T : Type} [CommGroup T] [TopologicalSpace T] [IsFree p T]

theorem eq_one_of_pow_eq_one (hodd : Odd p) {m : ℤ_[p]} (hm : (p : ℤ_[p]) ∣ m - 1) {n : ℕ}
    (hn : n ≠ 0) (h : m ^ n = 1) : m = 1 := by
  obtain ⟨a, n, hpn, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.out.ne_one
  have hP := PadicInt.prime_p (p := p)
  have hm' : ¬(p : ℤ_[p]) ∣ m := (dvd_iff_dvd_of_dvd_sub hm).not.2 hP.not_dvd_one
  have := emultiplicity_pow_sub_pow_of_prime hP (hm.trans (sub_dvd_pow_sub_pow m 1 (p ^ a)))
    (mt hP.dvd_of_dvd_pow hm') (n := n)
    (by rwa [← PadicInt.norm_lt_one_iff_dvd, PadicInt.norm_natCast_lt_one_iff])
  rw [emultiplicity_pow_prime_pow_sub_pow_prime_pow hP hodd hm hm', ← pow_mul, h, one_pow, one_pow,
    sub_self, emultiplicity_zero_right] at this
  by_contra h1
  rw [(FiniteMultiplicity.of_prime_left hP (sub_ne_zero.2 h1)).emultiplicity_eq_multiplicity,
    ← Nat.cast_add] at this
  exact WithTop.top_ne_coe this

theorem of_powerMap_sub_mem (m : ℤ_[p]) (x : T) :
    of p (powerMap m x) - 1 - m • (of p x - 1) ∈ augmentationIdeal p T ^ 2 := by
  have := isTopologicalGroup p T
  refine PadicInt.denseRange_natCast.induction_on m ((isClosed_ideal _).preimage
    (((continuous_of.comp (continuous_powerMap continuous_id continuous_const)).sub
      continuous_const).sub (continuous_id.smul continuous_const))) fun n => ?_
  rw [powerMap_natCast, map_pow, Nat.cast_smul_eq_nsmul]
  refine Ideal.mem_of_dvd _ ?_ (Ideal.pow_mem_pow (of_sub_one_mem x) 2)
  convert sq_dvd_add_pow_sub_sub (of p x - 1) 1 n using 1
  rw [add_sub_cancel]
  ring

theorem map_powerMap_sub_mem (m : ℤ_[p]) (n : ℕ) {a : Iwasawa p T}
    (ha : a ∈ augmentationIdeal p T ^ n) :
    map p (powerMap m) a - m ^ n • a ∈ augmentationIdeal p T ^ (n + 1) := by
  obtain ⟨_, _, _⟩ := profinite p T
  have h1 {b : Iwasawa p T} (hb : b ∈ augmentationIdeal p T) :
      map p (powerMap m) b - m • b ∈ augmentationIdeal p T ^ 2 := by
    have := mem_of_augmentation_eq_zero (S := ((augmentationIdeal p T ^ 2).restrictScalars ℤ_[p]).comap
      ((map p (powerMap m : T →ₜ* T)).toLinearMap - m • (1 : Module.End ℤ_[p] (Iwasawa p T))))
      ((isClosed_ideal _).preimage ((continuous_map _).sub (continuous_const_smul m)))
      (fun x => by
        change map p (powerMap m) _ - m • (of p x - 1) ∈ augmentationIdeal p T ^ 2
        rw [map_sub, map_one, map_of]
        exact of_powerMap_sub_mem m x) (mem_augmentationIdeal.1 hb)
    simpa using this
  induction n generalizing a with
  | zero => simp [mem_augmentationIdeal, augmentation_map]
  | succ n ih =>
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha (fun a ha b hb => ?_) fun a b ha hb => ?_
    · have h2 := Ideal.mul_mem_mul (ih ha) (J := augmentationIdeal p T)
        ((augmentation_map (powerMap m) b).trans hb)
      have h3 := Ideal.mul_mem_mul ha (h1 hb)
      rw [← pow_succ] at h2
      rw [← pow_add] at h3
      convert add_mem h2 (Submodule.smul_of_tower_mem _ (m ^ n) h3) using 1
      simp only [map_mul, Algebra.smul_def, map_pow]
      ring
    · rw [map_add, smul_add, add_sub_add_comm]
      exact add_mem ha hb

theorem eq_augmentation_of_map_powerMap {m : ℤ_[p]} (hm : ∀ n, m ^ (n + 1) ≠ 1) {a : Iwasawa p T}
    (ha : map p (powerMap m) a = a) : a = algebraMap _ _ (augmentation p T a) := by
  rw [← sub_eq_zero]
  have hI := sub_augmentation_mem a
  have hb : map p (powerMap m) (a - algebraMap _ _ (augmentation p T a)) =
      a - algebraMap _ _ (augmentation p T a) := by rw [map_sub, ha, AlgHom.commutes]
  generalize a - algebraMap _ _ (augmentation p T a) = b at hI hb ⊢
  have key (n : ℕ) : ∃ c : ℤ_[p], c ≠ 0 ∧ c • b ∈ augmentationIdeal p T ^ (n + 1) := by
    induction n with
    | zero => exact ⟨1, one_ne_zero, by simpa using hI⟩
    | succ n ih =>
      obtain ⟨c, hc, h⟩ := ih
      refine ⟨(1 - m ^ (n + 1)) * c, mul_ne_zero (sub_ne_zero.2 (hm n).symm) hc, ?_⟩
      simpa only [map_smul, hb, mul_smul, sub_smul, one_smul] using map_powerMap_sub_mem m _ h
  let S := Localization.AtPrime (augmentationIdeal p T)
  refine IsLocalization.injective S (augmentationIdeal p T).primeCompl_le_nonZeroDivisors ?_
  rw [map_zero, ← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isLocalRing (IsLocalRing.maximalIdeal S)
    Ideal.IsPrime.ne_top', Ideal.mem_iInf]
  intro n
  obtain ⟨c, hc, h⟩ := key n
  rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow,
    IsLocalization.algebraMap_mem_map_algebraMap_iff (augmentationIdeal p T).primeCompl]
  exact ⟨algebraMap _ _ c, fun h => hc (((augmentation p T).commutes c).symm.trans h),
    Algebra.smul_def c b ▸ Ideal.pow_le_pow_right n.le_succ h⟩

end MainClauses.AnabelianReciprocity.Tower.Exponent
