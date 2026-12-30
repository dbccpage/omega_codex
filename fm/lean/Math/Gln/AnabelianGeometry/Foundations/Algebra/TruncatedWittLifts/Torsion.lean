import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.WittLift.Monic

noncomputable section

namespace PadicSections
namespace G
namespace TruncatedWittTorsion

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel

theorem a0_tor {R : Type} [CommRing R] (p : ℕ) (Y : Finset R) (i j : ℕ)
    (hR : ∀ c : R, (p : R) ^ i * c = 0 → (p : R) ^ j ∣ c) (x : A0 R Y)
    (hx : (p : A0 R Y) ^ i * x = 0) : (p : A0 R Y) ^ j ∣ x := by
  obtain ⟨⟨P, s⟩, rfl⟩ := IsLocalization.mk'_surjective
    (Submonoid.powers (X * ∏ a ∈ Y, (X - C a) : R[X])) x
  have h1 : (p : A0 R Y) ^ i = algebraMap R[X] (A0 R Y) ((p : R[X]) ^ i) := by
    rw [map_pow, map_natCast]
  rw [h1, IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_eq_zero_iff] at hx
  obtain ⟨⟨t, n, rfl⟩, ht⟩ := hx
  have hm : ((X * ∏ a ∈ Y, (X - C a) : R[X]) ^ n).Monic :=
    (monic_X.mul (monic_prod_of_monic _ _ fun a _ => monic_X_sub_C a)).pow n
  have h2 : C ((p : R) ^ i) * P = 0 := by
    rw [C_pow, map_natCast]
    exact hm.mul_right_eq_zero_iff.mp ht
  have h3 : C ((p : R) ^ j) ∣ P := (C_dvd_iff_dvd_coeff _ _).mpr (fun m => hR _ (by
    have := congrArg (fun Q => Q.coeff m) h2
    simpa only [coeff_C_mul, coeff_zero] using this))
  obtain ⟨P', rfl⟩ := h3
  refine ⟨IsLocalization.mk' _ P' s, ?_⟩
  show IsLocalization.mk' _ (C ((p : R) ^ j) * P') s = _
  rw [← IsLocalization.mul_mk'_eq_mk'_of_mul]
  congr 1
  rw [C_pow, map_pow, map_natCast C, map_natCast]

theorem adj_tor {A : Type} [CommRing A] (p : ℕ) (F : A[X]) (hF : F.Monic) (i j : ℕ)
    (hA : ∀ x : A, (p : A) ^ i * x = 0 → (p : A) ^ j ∣ x) (a : AdjoinRoot F)
    (ha : (p : AdjoinRoot F) ^ i * a = 0) : (p : AdjoinRoot F) ^ j ∣ a := by
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective a
  rcases subsingleton_or_nontrivial A with hs | hs
  · exact ⟨0, by rw [Subsingleton.elim g 0, map_zero, mul_zero]⟩
  have hdiv := modByMonic_add_div g F
  have hgr : AdjoinRoot.mk F g = AdjoinRoot.mk F (g %ₘ F) :=
    AdjoinRoot.mk_eq_mk.mpr ⟨g /ₘ F, by linear_combination -hdiv⟩
  rw [hgr] at ha ⊢
  have hp : (p : AdjoinRoot F) ^ i * AdjoinRoot.mk F (g %ₘ F) =
      AdjoinRoot.mk F (C ((p : A) ^ i) * (g %ₘ F)) := by
    rw [map_mul, AdjoinRoot.mk_C, map_pow, map_natCast]
  rw [hp, AdjoinRoot.mk_eq_zero] at ha
  have hz : C ((p : A) ^ i) * (g %ₘ F) = 0 := by
    by_contra hne
    refine hF.not_dvd_of_degree_lt hne ?_ ha
    rw [← smul_eq_C_mul]
    exact lt_of_le_of_lt (degree_smul_le _ _) (degree_modByMonic_lt g hF)
  have h3 : C ((p : A) ^ j) ∣ g %ₘ F := (C_dvd_iff_dvd_coeff _ _).mpr (fun m => hA _ (by
    have := congrArg (fun Q => Q.coeff m) hz
    simpa only [coeff_C_mul, coeff_zero] using this))
  obtain ⟨r', hr'⟩ := h3
  exact ⟨AdjoinRoot.mk F r', by rw [hr', map_mul, AdjoinRoot.mk_C, map_pow, map_natCast]⟩

theorem rk_tor {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (om : TeichmullerMapData k p) (q κ i : ℕ)
    (c : WittLevelRing om q (κ + 1)) (hc : (p : WittLevelRing om q (κ + 1)) ^ i * c = 0) :
    (p : WittLevelRing om q (κ + 1)) ^ (κ + 1 - i) ∣ c := by
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective c
  by_cases hi : i ≤ κ + 1
  · rw [← map_natCast (Ideal.Quotient.mk _), ← map_pow, ← map_mul,
      Ideal.Quotient.eq_zero_iff_mem] at hc
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.mp hc
    have hp0 : (p : ConstructionWittRing om q) ≠ 0 := by
      intro h
      have h2 : ((p : ConstructionWittRing om q) : PadicAlgCl p) = 0 := by rw [h]; rfl
      norm_num at h2
      exact (Fact.out : p.Prime).ne_zero h2
    have hw : w = (p : ConstructionWittRing om q) ^ (κ + 1 - i) * v := by
      apply mul_left_cancel₀ (pow_ne_zero i hp0)
      rw [← hv, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hi, mul_comm]
    exact ⟨Ideal.Quotient.mk _ v, by rw [hw, map_mul, map_pow, map_natCast]⟩
  · exact ⟨Ideal.Quotient.mk _ w, by rw [show κ + 1 - i = 0 by omega, pow_zero, one_mul]⟩

theorem f1 {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (om : TeichmullerMapData k p) (q κ : ℕ)
    (Fs : Finset k) (Fb : Polynomial (Polynomial k)) (hM : Fb.Monic) (i : ℕ)
    (a : LevelAdjoinRootRing om q (κ + 1) Fs Fb) (ha : (p : LevelAdjoinRootRing om q (κ + 1) Fs Fb) ^ i * a = 0) :
    ∃ c, a = (p : LevelAdjoinRootRing om q (κ + 1) Fs Fb) ^ (κ + 1 - i) * c :=
  adj_tor p _ (TeichmullerLiftMonic.teichmullerLift_monic p k om q Fs Fb (κ + 1) hM) i (κ + 1 - i)
    (a0_tor p _ i (κ + 1 - i) (rk_tor om q κ i)) a ha

end TruncatedWittTorsion
end G
end PadicSections
