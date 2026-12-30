import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.ExponentCalculus.FixedPointBrackets

noncomputable section
set_option linter.unusedSectionVars false

namespace PadicSections
namespace G
namespace HR

open B FrattiniFrame

variable {p l n : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* HE.GK K}

namespace UnitMultisetProductFrobeniusPow

open SupportedGroupRingBracket BracketAtFixedPoints

variable (X : ExponentCalculusContext p l n π)

open Classical in
theorem bracketPowerInRing_of_nowhereZero (hB : ExponentCalculusHypotheses X) {i : ℕ} (hi1 : 1 ≤ i) (hi : IsBracketExponentNowhereZero X i) : BracketPowerInRing X i := by
  intro N be hbe
  have hring := (X5_of_HB X hB).2.2.2.2.2.2.2.2.1
  have hone := (X5_of_HB X hB).2.2.2.2.2.2.2.2.2.1
  let be1 : (s : {s // s ∈ X.PL}) → (Fin (X.r₀ + N) → HPlace (kF (K := K) p) (X.C.L s.1)) → kF (K := K) p :=
    fun s x => be s x + (1 + -(be s x * (be s x)⁻¹))
  have hinv := (hring _ be hbe be hbe).2.2.2
  have hm := (hring _ be hbe _ hinv).2.1
  have hn := (hring _ _ hm _ hm).2.2.1
  have hs := (hring _ _ (hone _) _ hn).1
  have hbe1 : be1 ∈ DXf X.C X.PL X.ze X.m X.b (X.r₀ + N) := (hring _ _ hbe _ hs).1
  have hnz : ∀ s x, be1 s x ≠ 0 := by
    intro s x
    by_cases h : be s x = 0
    · simp [be1, h]
    · simp [be1, h]
  have hZ := X2_of_HB X hB N be hbe
  have hφ := (UUs X hB N).mul_mem ((UUs X hB N).sub_mem (UUs X hB N).one_mem hZ) (hi N be1 hbe1 hnz)
  refine congr X hφ (fun t => bracket_mem₂ X hB _ t) ?_
  filter_upwards [eventually_te_eq_om_of_HB X hB] with o ho t ht hto
  subst hto
  have hq := dvd_pow_sub_one_of_fixedPoint X hB t ht ho
  have hex := ex_pos X hB t ht hq
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply]
  by_cases h0 : be (tsub X.C X.PL X.Gla X.m X.b t) (furtherPlacesOnCurve X.C X.PL X.Gla X.m X.b t) = 0
  · rw [fixedPointBracket_zero X be t i hi1 hex h0, if_pos h0, sub_self, zero_mul]
  · rw [if_neg h0, sub_zero, one_mul, fixedPointBracket_congr X _ (fun s x => be1 s x ^ i) t (by simp [be1, h0])]


open Polynomial in
theorem multiset_eq_of_prod_one_sub_C_mul_X_eq {F : Type*} [Field F] (A B : Multiset Fˣ)
    (h : (A.map fun a : Fˣ => (1 - PowerSeries.C (a : F) * PowerSeries.X : PowerSeries F)).prod =
      (B.map fun a : Fˣ => (1 - PowerSeries.C (a : F) * PowerSeries.X : PowerSeries F)).prod) : A = B := by
  have hc : ∀ S : Multiset Fˣ, (((S.map fun a : Fˣ => (1 - Polynomial.C (a : F) * Polynomial.X : F[X])).prod : F[X]) :
      PowerSeries F) = (S.map fun a : Fˣ => (1 - PowerSeries.C (a : F) * PowerSeries.X : PowerSeries F)).prod := by
    intro S
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_multiset_prod, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro a _
    simp only [Function.comp, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
  have hp : (A.map fun a : Fˣ => (1 - Polynomial.C (a : F) * Polynomial.X : F[X])).prod =
      (B.map fun a : Fˣ => (1 - Polynomial.C (a : F) * Polynomial.X : F[X])).prod :=
    Polynomial.coe_injective F (by rw [hc, hc, h])
  have hr : ∀ S : Multiset Fˣ, ((S.map fun a : Fˣ => (1 - Polynomial.C (a : F) * Polynomial.X : F[X])).prod).roots =
      S.map fun a : Fˣ => ((a : F))⁻¹ := by
    intro S
    have e1 : (S.map fun a : Fˣ => (1 - Polynomial.C (a : F) * Polynomial.X : F[X])).prod =
        (S.map fun a : Fˣ => Polynomial.C (-(a : F))).prod * (S.map fun a : Fˣ => Polynomial.X - Polynomial.C ((a : F))⁻¹).prod := by
      rw [← Multiset.prod_map_mul]
      congr 1
      apply Multiset.map_congr rfl
      intro a _
      rw [map_neg, neg_mul, mul_sub, ← map_mul, mul_inv_cancel₀ (Units.ne_zero a), map_one]
      ring
    have e2 : (S.map fun a : Fˣ => Polynomial.C (-(a : F))).prod = Polynomial.C ((S.map fun a : Fˣ => -(a : F)).prod) := by
      rw [map_multiset_prod, Multiset.map_map]; rfl
    have e3 : (S.map fun a : Fˣ => Polynomial.X - Polynomial.C ((a : F))⁻¹).prod =
        ((S.map fun a : Fˣ => ((a : F))⁻¹).map fun b => Polynomial.X - Polynomial.C b).prod := by
      rw [Multiset.map_map]; rfl
    have hne : (S.map fun a : Fˣ => -(a : F)).prod ≠ 0 := Multiset.prod_ne_zero (by simp)
    rw [e1, e2, e3, Polynomial.roots_C_mul _ hne, Polynomial.roots_multiset_prod_X_sub_C]
  have h3 := congrArg Polynomial.roots hp
  rw [hr, hr] at h3
  exact Multiset.map_injective (fun a b hab => Units.ext (by simpa using hab)) h3

theorem sumCongr_pow {α β : Type*} (σ : Equiv.Perm β) (j : ℕ) (x : α ⊕ β) :
    ((Equiv.sumCongr (1 : Equiv.Perm α) σ) ^ j) x = Equiv.sumCongr (1 : Equiv.Perm α) (σ ^ j) x := by
  induction j generalizing x with
  | zero => rw [pow_zero, pow_zero]; cases x <;> rfl
  | succ j ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih, pow_succ]
    cases x <;> rfl

theorem piPow {ι α : Type*} (τ : Equiv.Perm α) (j : ℕ) (y : ι → α) (i : ι) :
    (((Equiv.piCongrRight fun _ : ι => τ) ^ j) y) i = (τ ^ j) (y i) := by
  induction j generalizing y with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ j ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih, pow_succ, Equiv.Perm.mul_apply]
    rfl

theorem pointFrobenius_mul_degree_eq_pow {A : FrobeniusPointData} (hA : A.Hyp) {r N : ℕ} (t : PointWithPlaces A n r N) (ht : t.1.2.1 ∈ A.Dg t.1.1) (j : ℕ)
    (hj : 1 ≤ j) (k : ℕ) :
    phA A n k (⟨⟨t.1.1, t.1.2.1 * j, t.1.2.2⟩, t.2⟩ : PointWithPlaces A n r N) = phA A n k t ^ j := by
  ext y i
  show frA A n t.1.1 (t.1.2.1 * j) (y i) = ((Equiv.piCongrRight fun _ => frA A n t.1.1 t.1.2.1) ^ j) y i
  rw [piPow]
  rw [show frA A n t.1.1 (t.1.2.1 * j) = Equiv.sumCongr 1 (A.fr t.1.1 t.1.2.1 ^ j) by
    unfold frA; rw [hA.2.2.1 _ _ _ ht hj]]
  rw [show frA A n t.1.1 t.1.2.1 = Equiv.sumCongr 1 (A.fr t.1.1 t.1.2.1) from rfl, sumCongr_pow]

end UnitMultisetProductFrobeniusPow
end HR
end G
end PadicSections
