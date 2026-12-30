import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.KummerSelmerCount.DivisorArithmetic

noncomputable section

namespace PadicSections
namespace G

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem finite_pic0_of_finP (hF : FunctionFieldLFunctionRoots.DivisorPlaceFiniteness ka K) : Finite (B.PicardZero ka K) := by
  obtain ⟨S, hS⟩ := hF.2.1 0
  have hch : ∀ x : B.PicardZero ka K, ∃ D' ∈ S, (x.out : B.HDiv ka K) - D' ∈ B.Prin ka K := fun x =>
    hS _ (by have := x.out.2; exact this)
  choose f hfS hf using hch
  have hinj : Function.Injective (fun x => (⟨f x, hfS x⟩ : S)) := by
    intro x y hxy
    simp only [Subtype.mk.injEq] at hxy
    rw [← QuotientAddGroup.out_eq' x, ← QuotientAddGroup.out_eq' y]
    refine QuotientAddGroup.eq.2 ?_
    rw [AddSubgroup.mem_addSubgroupOf]
    have h1 := hf x
    have h2 := hf y
    rw [hxy] at h1
    have := (B.Prin ka K).sub_mem h2 h1
    have e : ((-x.out + y.out : B.DegreeZeroDivisors ka K) : B.HDiv ka K) =
        ((y.out : B.HDiv ka K) - f y) - ((x.out : B.HDiv ka K) - f y) := by
      push_cast; abel
    rw [e]; exact this
  exact Finite.of_injective _ hinj

theorem exists_algebraMap_eq_of_pow_eq_algebraMap (hK : B.IsFunField ka K) {n : ℕ} (hn : 0 < n) {k : K} {c : ka}
    (h : k ^ n = algebraMap ka K c) : ∃ c' : ka, algebraMap ka K c' = k := by
  have halg : IsAlgebraic ka k := by
    refine ⟨Polynomial.X ^ n - Polynomial.C c, Polynomial.X_pow_sub_C_ne_zero hn c, ?_⟩
    simp [h]
  obtain ⟨c', hc'⟩ := hK.2.2 k halg
  exact ⟨c', hc'⟩

theorem dvd_of_generator_zpow_eq_pow [Finite ka] {g : kaˣ} (hg : ∀ x : kaˣ, x ∈ Subgroup.zpowers g)
    {n : ℕ} (hn : n ∣ Nat.card ka - 1) {m : ℤ} {c : kaˣ} (h : g ^ m = c ^ n) : (n : ℤ) ∣ m := by
  obtain ⟨s, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hg c)
  have hord : orderOf g = Nat.card ka - 1 := by
    classical
    have : Fintype ka := Fintype.ofFinite ka
    rw [← Nat.card_zpowers, (Subgroup.eq_top_iff' _).2 hg, Subgroup.card_top,
      Nat.card_eq_fintype_card, Fintype.card_units, Nat.card_eq_fintype_card]
  have h2 : g ^ (m - n * s) = 1 := by
    rw [zpow_sub, h, ← zpow_natCast, ← zpow_mul, mul_comm (s : ℤ), mul_inv_cancel]
  have h3 := orderOf_dvd_iff_zpow_eq_one.2 h2
  rw [hord] at h3
  have h4 : (n : ℤ) ∣ m - n * s := (Int.natCast_dvd_natCast.2 hn).trans h3
  have h5 : (n : ℤ) ∣ n * s := dvd_mul_right _ _
  simpa using dvd_add h4 h5

end G
end PadicSections
