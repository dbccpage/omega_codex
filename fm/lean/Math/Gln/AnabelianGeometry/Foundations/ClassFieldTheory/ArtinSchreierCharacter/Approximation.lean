import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ArtinSchreierCharacter.Statement
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.HeckeCharacters.Main
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.Main

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def isOneModModulus (m : B.HDiv ka K) (x : Ide ka K) (a : K) : Prop :=
  ∀ v ∈ m.support, Og v (a * ((x : B.HPlace ka K → Kˣ) v : K) - 1) (m v)

theorem og_iff_valuation_le_unif_zpow (v : B.HPlace ka K) {s : K} (hs : B.IsUnif v s) (y : K) (k : ℤ) :
    Og v y k ↔ v.1.valuation y ≤ v.1.valuation s ^ k :=
  ⟨fun h => h s hs, fun h t ht => by rwa [valuation_eq_of_isUnif₁₆ v ht hs]⟩

theorem valuation_uniformizer_zpow_lt_one {v : B.HPlace ka K} {s : K} (hs : B.IsUnif v s) {k : ℤ} (hk : 1 ≤ k) :
    v.1.valuation s ^ k < 1 := by
  have h0 : 0 < v.1.valuation s := zero_lt_iff.2 (B.Voc_unif_ne_zero v hs)
  calc v.1.valuation s ^ k ≤ v.1.valuation s ^ (1 : ℤ) := (zpow_right_strictAnti₀ h0 hs.1).antitone hk
    _ < 1 := by rw [zpow_one]; exact hs.1

theorem valuation_uniformizer_zpow_le_one {v : B.HPlace ka K} {s : K} (hs : B.IsUnif v s) {k : ℤ} (hk : 0 ≤ k) :
    v.1.valuation s ^ k ≤ 1 := by
  have h0 : 0 < v.1.valuation s := zero_lt_iff.2 (B.Voc_unif_ne_zero v hs)
  calc v.1.valuation s ^ k ≤ v.1.valuation s ^ (0 : ℤ) := (zpow_right_strictAnti₀ h0 hs.1).antitone hk
    _ = 1 := zpow_zero _

theorem one_le_coeff_of_mem_support_of_nonneg {m : B.HDiv ka K} (hm : 0 ≤ m) {v : B.HPlace ka K} (hv : v ∈ m.support) :
    1 ≤ m v := by
  have h1 : (0 : B.HDiv ka K) v ≤ m v := hm v
  have h2 := Finsupp.mem_support_iff.1 hv
  simp only [Finsupp.coe_zero, Pi.zero_apply] at h1
  omega

theorem exists_ne_zero_isOneModModulus (hB : FunctionFieldBasicProperties ka K) (pi : B.HPlace ka K → Kˣ) (hpi : ∀ V, B.IsUnif V (pi V : K))
    (m : B.HDiv ka K) (hm : 0 ≤ m) (x : Ide ka K) : ∃ a : K, a ≠ 0 ∧ isOneModModulus m x a := by
  obtain ⟨Dx, hDx⟩ := hB.2.2.2.2.2.2.2.2 x
  set n : ℤ := 1 + ∑ V ∈ m.support, (|Dx V| + |m V|) with hn
  obtain ⟨c, hc⟩ := hB.2.2.2.2.2.2.2.1 m.support (fun V => (((x : B.HPlace ka K → Kˣ) V)⁻¹ : Kˣ))
    (fun V => (pi V : K)) n (fun V _ => hpi V)
  have claim : ∀ V ∈ m.support, V.1.valuation (c * ((x : B.HPlace ka K → Kˣ) V : K) - 1) ≤
      V.1.valuation (pi V : K) ^ (m V) := by
    intro V hV
    have e : c * ((x : B.HPlace ka K → Kˣ) V : K) - 1 =
        (c - ((((x : B.HPlace ka K → Kˣ) V)⁻¹ : Kˣ) : K)) * ((x : B.HPlace ka K → Kˣ) V : K) := by
      rw [sub_mul, Units.inv_mul]
    rw [e, map_mul, hDx V _ (hpi V)]
    have h0 : 0 < V.1.valuation (pi V : K) := zero_lt_iff.2 (B.Voc_unif_ne_zero V (hpi V))
    have h1 := (hpi V).1
    have hle : m V ≤ n + Dx V := by
      have := Finset.single_le_sum (f := fun V => |Dx V| + |m V|)
        (fun i _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) hV
      have := neg_abs_le (Dx V)
      have := le_abs_self (m V)
      beta_reduce at *
      rw [hn]; linarith
    calc V.1.valuation (c - ((((x : B.HPlace ka K → Kˣ) V)⁻¹ : Kˣ) : K)) *
          V.1.valuation (pi V : K) ^ Dx V
        ≤ V.1.valuation (pi V : K) ^ n * V.1.valuation (pi V : K) ^ Dx V := by
          gcongr
          exact hc V hV
      _ = V.1.valuation (pi V : K) ^ (n + Dx V) := (zpow_add₀ h0.ne' _ _).symm
      _ ≤ V.1.valuation (pi V : K) ^ (m V) := (zpow_right_strictAnti₀ h0 h1).antitone hle
  by_cases hc0 : c = 0
  · refine ⟨1, one_ne_zero, fun v hv => absurd (claim v hv) ?_⟩
    rw [hc0, zero_mul, zero_sub, Valuation.map_neg, Valuation.map_one, not_le]
    exact valuation_uniformizer_zpow_lt_one (hpi v) (one_le_coeff_of_mem_support_of_nonneg hm hv)
  · exact ⟨c, hc0, fun V hV => (og_iff_valuation_le_unif_zpow V (hpi V) _ _).2 (claim V hV)⟩

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
