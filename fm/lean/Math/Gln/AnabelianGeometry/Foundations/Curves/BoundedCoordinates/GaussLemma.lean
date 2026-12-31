import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.BoundedCoordinates.TraceStatements

namespace PadicSections
namespace G

open Polynomial

theorem GrdNineCCutTGauss_lift {k : Type} [Field k] (O : ValuationSubring k) (F : k[X]) (h : ∀ n, F.coeff n ∈ O) :
    ∃ F' : O[X], F'.map (algebraMap O k) = F :=
  (lifts_iff_coeff_lifts F).2 (fun n => ⟨⟨_, h n⟩, rfl⟩)

theorem GrdNineCCutTGauss_prim {k : Type} [Field k] (O : ValuationSubring k) (F : k[X]) (hF : F ≠ 0) :
    ∃ m₀, F.coeff m₀ ≠ 0 ∧ ∀ n, O.valuation (F.coeff n) ≤ O.valuation (F.coeff m₀) := by
  obtain ⟨m₀, hm₀, hmax⟩ := F.support.exists_max_image (fun m => O.valuation (F.coeff m))
    (nonempty_support_iff.mpr hF)
  refine ⟨m₀, mem_support_iff.mp hm₀, fun n => ?_⟩
  by_cases hn : n ∈ F.support
  · exact hmax n hn
  · rw [notMem_support_iff.mp hn, map_zero]; exact zero_le

theorem GrdNineCCutTGauss_red {k : Type} [Field k] (O : ValuationSubring k) (F' : O[X]) (m : ℕ)
    (hm : (F'.coeff m : k) = 1) : F'.map (IsLocalRing.residue O) ≠ 0 := by
  intro h
  have := congrArg (fun P => P.coeff m) h
  simp only [coeff_map, coeff_zero] at this
  have h1 : F'.coeff m = 1 := Subtype.val_injective hm
  rw [h1, map_one] at this
  exact one_ne_zero this

theorem GrdNineCCutTGauss_zero {k : Type} [Field k] (O : ValuationSubring k) (D G : k[X])
    (hD : ∀ n, D.coeff n ∈ O) (m : ℕ) (hm : D.coeff m = 1)
    (hDG : ∀ n, (D * G).coeff n ∈ O) : ∀ n, G.coeff n ∈ O := by
  by_contra hc
  simp only [not_forall] at hc
  obtain ⟨n₁, hn₁⟩ := hc
  have hG0 : G ≠ 0 := by rintro rfl; exact hn₁ (by simp)
  obtain ⟨n₀, hn₀, hmax⟩ := GrdNineCCutTGauss_prim O G hG0
  set c := G.coeff n₀
  have hcO : c ∉ O := by
    intro h
    apply hn₁
    rw [← O.valuation_le_one_iff] at h ⊢
    exact (hmax n₁).trans h
  have hci : c⁻¹ ∈ O := (O.mem_or_inv_mem c).resolve_left hcO
  have hcm : O.valuation c⁻¹ < 1 := by
    rw [map_inv₀]
    have : 1 < O.valuation c := by
      by_contra h; rw [not_lt] at h; exact hcO ((O.valuation_le_one_iff c).1 h)
    exact inv_lt_one_of_one_lt₀ this
  set G₀ := C c⁻¹ * G with hG₀
  have hG₀O : ∀ n, G₀.coeff n ∈ O := by
    intro n
    rw [hG₀, coeff_C_mul, ← O.valuation_le_one_iff, map_mul, map_inv₀]
    exact inv_mul_le_one_of_le₀ (hmax n) zero_le
  have hG₀1 : G₀.coeff n₀ = 1 := by rw [hG₀, coeff_C_mul, inv_mul_cancel₀ hn₀]
  obtain ⟨D', hD'⟩ := GrdNineCCutTGauss_lift O D hD
  obtain ⟨G', hG'⟩ := GrdNineCCutTGauss_lift O G₀ hG₀O
  have hrD := GrdNineCCutTGauss_red O D' m (by show algebraMap O k (D'.coeff m) = 1; rw [← coeff_map, hD', hm])
  have hrG := GrdNineCCutTGauss_red O G' n₀ (by show algebraMap O k (G'.coeff n₀) = 1; rw [← coeff_map, hG', hG₀1])
  apply mul_ne_zero hrD hrG
  rw [← Polynomial.map_mul]
  ext n
  rw [coeff_map, coeff_zero, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff]
  intro hu
  have hval : O.valuation ((D' * G').coeff n : k) = 1 := (O.valuation_eq_one_iff _).1 hu
  have hcoe : ((D' * G').coeff n : k) = c⁻¹ * (D * G).coeff n := by
    show algebraMap O k ((D' * G').coeff n) = _
    rw [← coeff_map, Polynomial.map_mul, hD', hG', hG₀, mul_left_comm, coeff_C_mul]
  rw [hcoe, map_mul] at hval
  have h2 : O.valuation ((D * G).coeff n) ≤ 1 := (O.valuation_le_one_iff _).2 (hDG n)
  have : O.valuation c⁻¹ * O.valuation ((D * G).coeff n) < 1 :=
    calc O.valuation c⁻¹ * O.valuation ((D * G).coeff n) ≤ O.valuation c⁻¹ * 1 := by gcongr
      _ = O.valuation c⁻¹ := mul_one _
      _ < 1 := hcm
  rw [hval] at this
  exact lt_irrefl _ this

theorem GrdNineCCutTGauss_main {k₁ : Type} [Field k₁] (O : ValuationSubring k₁) (Δ : Polynomial k₁) (hΔ : Δ ≠ 0)
    (hO : ∀ n, Δ.coeff n ∈ O) : ∃ a₀ : O, a₀ ≠ 0 ∧ ∀ F : Polynomial k₁,
      (∀ n, (Δ * F).coeff n ∈ O) → ∀ n, (a₀ : k₁) * F.coeff n ∈ O := by
  obtain ⟨m₀, hm₀, hmax⟩ := GrdNineCCutTGauss_prim O Δ hΔ
  refine ⟨⟨_, hO m₀⟩, fun h => hm₀ (congrArg Subtype.val h), ?_⟩
  intro F hF n
  set a := Δ.coeff m₀
  have hDO : ∀ n, (C a⁻¹ * Δ).coeff n ∈ O := by
    intro n
    rw [coeff_C_mul, ← O.valuation_le_one_iff, map_mul, map_inv₀]
    exact inv_mul_le_one_of_le₀ (hmax n) zero_le
  have hD1 : (C a⁻¹ * Δ).coeff m₀ = 1 := by rw [coeff_C_mul, inv_mul_cancel₀ hm₀]
  have hprod : C a⁻¹ * Δ * (C a * F) = Δ * F := by
    rw [mul_mul_mul_comm, ← C_mul, inv_mul_cancel₀ hm₀, C_1, one_mul]
  have := GrdNineCCutTGauss_zero O (C a⁻¹ * Δ) (C a * F) hDO m₀ hD1 (by rw [hprod]; exact hF) n
  rwa [coeff_C_mul] at this

theorem GrdNineCCutTGauss_holds : GaussLemmaBoundedDenominator := by
  intro k₁ _ O Δ hΔ hO
  exact GrdNineCCutTGauss_main O Δ hΔ hO

end G
end PadicSections
