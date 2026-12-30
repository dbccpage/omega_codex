import Gln.AnabelianGeometry.Foundations.Curves.WeilDifferentials.ScalingByFunction
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.WeakApproximation

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

theorem zpow_lt_zpow_of_lt_one_of_ne_zero {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a : Γ} (ha0 : a ≠ 0) (ha1 : a < 1)
    {m n : ℤ} (h : m < n) : a ^ n < a ^ m := by
  set k : ℕ := (n - m).toNat
  have hk1 : 1 ≤ k := by omega
  have hk : n = m + (k : ℤ) := by omega
  rw [hk, zpow_add₀ ha0, zpow_natCast]
  have hak : a ^ k < 1 := by
    calc a ^ k = a * a ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk1]
      _ ≤ a * 1 := by gcongr; exact pow_le_one' ha1.le _
      _ = a := mul_one a
      _ < 1 := ha1
  have := mul_lt_mul_of_pos_left hak (zero_lt_iff.2 (zpow_ne_zero m ha0))
  rwa [mul_one] at this

theorem zpow_injective_of_lt_one_of_ne_zero {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a : Γ} (ha0 : a ≠ 0) (ha1 : a < 1)
    {m n : ℤ} (h : a ^ m = a ^ n) : m = n := by
  rcases lt_trichotomy m n with hmn | hmn | hmn
  · exact absurd h (zpow_lt_zpow_of_lt_one_of_ne_zero ha0 ha1 hmn).ne'
  · exact hmn
  · exact absurd h (zpow_lt_zpow_of_lt_one_of_ne_zero ha0 ha1 hmn).ne

theorem exists_function_divisor_eq_neg_canonical_on {ka K : Type} [Field ka] [Field K] [Algebra ka K] (hF : B.IsFunField ka K) {g : ℤ}
    {K0 : B.HDiv ka K} {om : (B.HPlace ka K → K) →ₗ[ka] ka}
    (hW : WeilDifferentialData ka K g K0 om) (Y : Finset (B.HPlace ka K)) :
    ∃ (f : K) (E : B.HDiv ka K), f ≠ 0 ∧ B.IsDivOf ka K f E ∧ ∀ x ∈ Y, E x = -(K0 x) := by
  choose t ht using hW.2.2.1
  set N : ℤ := ∑ V ∈ Y, |K0 V| + 1
  obtain ⟨x, hx⟩ := WeakApproximationPlaces.approx hF Y (fun V => t V ^ (-(K0 V))) t N (fun V _ => ht V)
  have hv : ∀ V ∈ Y, V.1.valuation x = V.1.valuation (t V) ^ (-(K0 V)) := by
    intro V hV
    have ht0 : V.1.valuation (t V) ≠ 0 := by rw [Ne, Valuation.zero_iff]; exact ne_zero_of_isUnif₇ (ht V)
    have hN : -(K0 V) < N := by
      have h1 := Finset.single_le_sum (f := fun V => |K0 V|) (fun _ _ => abs_nonneg _) hV
      have h2 := neg_le_abs (K0 V)
      omega
    have hlt : V.1.valuation (x - t V ^ (-(K0 V))) < V.1.valuation (t V ^ (-(K0 V))) := by
      calc _ ≤ V.1.valuation (t V) ^ N := hx V hV
        _ < V.1.valuation (t V) ^ (-(K0 V)) := zpow_lt_zpow_of_lt_one_of_ne_zero ht0 (ht V).1 hN
        _ = _ := (map_zpow₀ _ _ _).symm
    rw [Valuation.map_eq_of_sub_lt _ hlt, map_zpow₀]
  by_cases hY : Y = ∅
  · subst hY
    obtain ⟨E, hE⟩ := hW.2.2.2.1 1 one_ne_zero
    exact ⟨1, E, one_ne_zero, hE, by simp⟩
  · obtain ⟨V0, hV0⟩ := Finset.nonempty_iff_ne_empty.2 hY
    have hx0 : x ≠ 0 := by
      intro h
      have h1 := hv V0 hV0
      rw [h, map_zero] at h1
      exact zpow_ne_zero _ (by rw [Ne, Valuation.zero_iff]; exact ne_zero_of_isUnif₇ (ht V0)) h1.symm
    obtain ⟨E, hE⟩ := hW.2.2.2.1 x hx0
    refine ⟨x, E, hx0, hE, fun V hV => ?_⟩
    have ht0 : V.1.valuation (t V) ≠ 0 := by rw [Ne, Valuation.zero_iff]; exact ne_zero_of_isUnif₇ (ht V)
    exact zpow_injective_of_lt_one_of_ne_zero ht0 (ht V).1 ((hE V (t V) (ht V)).symm.trans (hv V hV))

theorem weilDataMovable_holds : WeilDataMovable := by
  intro ka K _ _ _ _ hF g K0 om Y hW
  obtain ⟨f, E, hf0, hE, hY⟩ := exists_function_divisor_eq_neg_canonical_on hF hW Y
  exact ⟨K0 + E, _, wDat_comp_lsmul_of_isDivOf hF hW hf0 hE, fun x hx => by rw [Finsupp.add_apply, hY x hx]; ring⟩

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
