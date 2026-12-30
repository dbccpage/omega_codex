import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuation.Statement
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuation.Fractions

namespace PadicSections.G.HR

open Polynomial

theorem gaussSetIsValuationRingAll_val_of_decomp {K : Type} [Field K] (S : Subring K) (ϖ : K) (hϖ : ϖ ∈ S)
    (h : ∀ w : K, w ≠ 0 → ∃ i : ℤ, ∃ w' : K, w' ∈ S ∧ w'⁻¹ ∈ S ∧ w = ϖ ^ i * w') :
    ∀ x : K, x ∈ S ∨ x⁻¹ ∈ S := by
  intro x
  by_cases hx : x = 0
  · left; rw [hx]; exact S.zero_mem
  obtain ⟨i, w', hw, hwi, rfl⟩ := h x hx
  rcases i with n | n
  · left
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact S.mul_mem (S.pow_mem hϖ n) hw
  · right
    rw [mul_inv, zpow_negSucc, inv_inv]
    exact S.mul_mem (S.pow_mem hϖ _) hwi

variable {F : Type} [Field F]

theorem gaussSetIsValuationRingAll_fin_inj : Function.Injective (algebraMap F[X] (RatFunc F)) :=
  RatFunc.algebraMap_injective F

theorem gaussSetIsValuationRingAll_fin_ne {q : F[X]} (hq : q ≠ 0) : algebraMap F[X] (RatFunc F) q ≠ 0 :=
  (map_ne_zero_iff _ (RatFunc.algebraMap_injective F)).2 hq

theorem gaussSetIsValuationRingAll_fin_par (a : F) :
    algebraMap F[X] (RatFunc F) (X - C a) = RatFunc.X - algebraMap F (RatFunc F) a := by
  rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

theorem exists_div_eq_X_sub_C_zpow_mul (a : F) {p q : F[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    ∃ i : ℤ, ∃ p' q' : F[X], p'.eval a ≠ 0 ∧ q'.eval a ≠ 0 ∧
      algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q =
        (RatFunc.X - algebraMap F (RatFunc F) a) ^ i *
          (algebraMap F[X] (RatFunc F) p' / algebraMap F[X] (RatFunc F) q') := by
  obtain ⟨p', hp1, hp2⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp a
  obtain ⟨q', hq1, hq2⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq a
  have hpe : p'.eval a ≠ 0 := fun h => hp2 (dvd_iff_isRoot.2 h)
  have hqe : q'.eval a ≠ 0 := fun h => hq2 (dvd_iff_isRoot.2 h)
  have hq0 : q' ≠ 0 := by rintro rfl; exact hqe (eval_zero)
  have hϖ : RatFunc.X - algebraMap F (RatFunc F) a ≠ 0 := by
    rw [← gaussSetIsValuationRingAll_fin_par]; exact gaussSetIsValuationRingAll_fin_ne (X_sub_C_ne_zero a)
  refine ⟨(p.rootMultiplicity a : ℤ) - q.rootMultiplicity a, p', q', hpe, hqe, ?_⟩
  have hAq' := gaussSetIsValuationRingAll_fin_ne hq0
  rw [zpow_sub₀ hϖ, zpow_natCast, zpow_natCast]
  conv_lhs => rw [hp1, hq1, map_mul, map_mul, map_pow, map_pow, gaussSetIsValuationRingAll_fin_par]
  field_simp

theorem gaussSetIsValuationRingAll_fin_decomp (a : F) (w : RatFunc F) (hw : w ≠ 0) :
    ∃ i : ℤ, ∃ p' q' : F[X], p'.eval a ≠ 0 ∧ q'.eval a ≠ 0 ∧
      w = (RatFunc.X - algebraMap F (RatFunc F) a) ^ i *
          (algebraMap F[X] (RatFunc F) p' / algebraMap F[X] (RatFunc F) q') := by
  obtain ⟨i, p', q', h1, h2, h3⟩ := exists_div_eq_X_sub_C_zpow_mul a (RatFunc.num_ne_zero hw) w.denom_ne_zero
  exact ⟨i, p', q', h1, h2, by rw [← h3, RatFunc.num_div_denom]⟩

theorem gaussSetIsValuationRingAll_fin_val (a : F) :
    ∀ x : RatFunc F, x ∈ fractionSetNonvanishingDenom (algebraMap F[X] (RatFunc F)) (evalRingHom a) ∨
      x⁻¹ ∈ fractionSetNonvanishingDenom (algebraMap F[X] (RatFunc F)) (evalRingHom a) := by
  have := gaussSetIsValuationRingAll_val_of_decomp
    (fractionSubringNonvanishingDenom (algebraMap F[X] (RatFunc F)) (evalRingHom a) gaussSetIsValuationRingAll_fin_inj)
    (RatFunc.X - algebraMap F (RatFunc F) a)
    ⟨X - C a, 1, by simp, by rw [map_one, div_one, gaussSetIsValuationRingAll_fin_par]⟩
    (fun w hw => by
      obtain ⟨i, p', q', h1, h2, h3⟩ := gaussSetIsValuationRingAll_fin_decomp a w hw
      exact ⟨i, _, ⟨p', q', by simpa using h2, rfl⟩, ⟨q', p', by simpa using h1, by rw [inv_div]⟩, h3⟩)
  exact this

theorem gaussSetIsValuationRingAll_fin_surj (a : F) :
    ∀ y : F, ∃ f g : F[X], evalRingHom a g ≠ 0 ∧ evalRingHom a f / evalRingHom a g = y :=
  fun y => ⟨C y, 1, by simp, by simp⟩

noncomputable def finitePointResidueData (a : F) : residueMapData (RatFunc F) F :=
  fractionResidueData (algebraMap F[X] (RatFunc F)) (evalRingHom a) gaussSetIsValuationRingAll_fin_inj
    (gaussSetIsValuationRingAll_fin_val a) (gaussSetIsValuationRingAll_fin_surj a)

theorem finitePointResidueData_S (a : F) (x : RatFunc F) :
    x ∈ (finitePointResidueData a).S ↔ x ∈ projLineLocalRing (some a) := by
  show x ∈ fractionSetNonvanishingDenom _ _ ↔ _
  simp [fractionSetNonvanishingDenom, projLineLocalRing]

theorem finitePointResidueData_Φ (a : F) (p q : F[X]) (hq : q.eval a ≠ 0) :
    (finitePointResidueData a).Φ (algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q) =
      p.eval a / q.eval a :=
  fractionResidueMap_eq (algebraMap F[X] (RatFunc F)) (evalRingHom a) gaussSetIsValuationRingAll_fin_inj p q hq

theorem finitePointResidueData_decomp (a : F) (w : RatFunc F) (hw : w ≠ 0) :
    ∃ i : ℤ, ∃ w' ∈ (finitePointResidueData a).S, (finitePointResidueData a).Φ w' ≠ 0 ∧
      w = (RatFunc.X - algebraMap F (RatFunc F) a) ^ i * w' := by
  obtain ⟨i, p', q', h1, h2, h3⟩ := gaussSetIsValuationRingAll_fin_decomp a w hw
  refine ⟨i, _, ⟨p', q', by simpa using h2, rfl⟩, ?_, h3⟩
  rw [finitePointResidueData_Φ a p' q' h2]
  exact div_ne_zero h1 h2

theorem finitePointResidueData_const (a : F) (r : F) :
    (finitePointResidueData a).Φ (algebraMap F (RatFunc F) r) = r := by
  have e : algebraMap F (RatFunc F) r =
      algebraMap F[X] (RatFunc F) (C r) / algebraMap F[X] (RatFunc F) 1 := by
    rw [map_one, div_one, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
  rw [e, finitePointResidueData_Φ a _ _ (by simp)]
  simp

end PadicSections.G.HR
