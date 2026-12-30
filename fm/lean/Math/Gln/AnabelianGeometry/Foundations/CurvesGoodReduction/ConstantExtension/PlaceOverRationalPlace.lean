import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ConstantExtension.ValuationExtension

universe u

namespace PadicSections
namespace V

open B

section DescP

variable {K k F₀ F : Type u} [Field K] [Field k] [Field F₀] [Field F] [Algebra K k]
  [Algebra k F] [Algebra F₀ F] [Algebra K F₀] [Algebra K F] [IsScalarTower K k F]
  [IsScalarTower K F₀ F]

omit [Algebra K k] [IsScalarTower K k F] [IsScalarTower K F₀ F] [Algebra K F] [Algebra k F] in
theorem CPDescP_one (V₀ : HPlace K F₀) (B : ValuationSubring F)
    (hB : ∀ b : F₀, algebraMap F₀ F b ∈ B ↔ b ∈ V₀.1) (x : F₀)
    (hx : B.valuation (algebraMap F₀ F x) = 1) : V₀.1.valuation x = 1 := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have h1 : x ∈ V₀.1 := (hB x).1 ((B.valuation_le_one_iff _).1 hx.le)
  have h2 : x⁻¹ ∈ V₀.1 := by
    apply (hB _).1
    rw [← B.valuation_le_one_iff, map_inv₀, map_inv₀, hx, inv_one]
  have h1' := (V₀.1.valuation_le_one_iff _).2 h1
  have h2' := (V₀.1.valuation_le_one_iff _).2 h2
  rw [map_inv₀] at h2'
  have hne : V₀.1.valuation x ≠ 0 := by simpa using hx0
  exact le_antisymm h1' ((inv_le_one₀ (zero_lt_iff.mpr hne)).mp h2')

omit [Algebra K k] [IsScalarTower K k F] [IsScalarTower K F₀ F] [Algebra K F] [Algebra k F] in
theorem CPDescP_disc (V₀ : HPlace K F₀) (B : ValuationSubring F)
    (hB : ∀ b : F₀, algebraMap F₀ F b ∈ B ↔ b ∈ V₀.1) {tP : F} (htP0 : B.valuation tP ≠ 0)
    (htP1 : B.valuation tP < 1)
    (hord : ∀ f : F, f ≠ 0 → ∃ n : ℤ, B.valuation f = B.valuation tP ^ n) :
    ∃ t₀ : F₀, V₀.1.valuation t₀ < 1 ∧ t₀ ≠ 0 ∧
      ∀ b : F₀, b ≠ 0 → ∃ q : ℤ, V₀.1.valuation (b * t₀ ^ q) = 1 := by
  classical
  set g := B.valuation tP with hg
  have hg0 : 0 < g := zero_lt_iff.mpr htP0
  have hlt1 : ∀ n : ℤ, g ^ n < 1 ↔ 0 < n := fun n => by
    rw [← zpow_zero g]
    exact (zpow_right_strictAnti₀ hg0 htP1).lt_iff_gt
  have hS : ∃ m : ℕ, ∃ b : F₀, b ≠ 0 ∧ B.valuation (algebraMap F₀ F b) = g ^ ((m : ℤ) + 1) := by
    obtain ⟨b, hbV⟩ : ∃ b : F₀, b ∉ V₀.1 := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact V₀.2.2 (eq_top_iff.2 fun x _ => h x)
    have hb0 : b ≠ 0 := fun h => hbV (h ▸ V₀.1.zero_mem)
    have h1 : 1 < B.valuation (algebraMap F₀ F b) := by
      rw [← not_le, B.valuation_le_one_iff, hB]; exact hbV
    obtain ⟨n, hn⟩ := hord (algebraMap F₀ F b⁻¹) (by simpa using hb0)
    have h2 : g ^ n < 1 := by
      rw [← hn, map_inv₀, map_inv₀]
      exact inv_lt_one_of_one_lt₀ h1
    have hn0 := (hlt1 n).1 h2
    refine ⟨(n - 1).toNat, b⁻¹, inv_ne_zero hb0, ?_⟩
    rw [hn]
    congr 1
    omega
  set e := Nat.find hS with he
  obtain ⟨t₀, ht₀0, ht₀v⟩ := Nat.find_spec hS
  have hmin : ∀ m : ℕ, m < e → ¬ ∃ b : F₀, b ≠ 0 ∧
      B.valuation (algebraMap F₀ F b) = g ^ ((m : ℤ) + 1) := fun m hm => Nat.find_min hS hm
  refine ⟨t₀, ?_, ht₀0, fun b hb => ?_⟩
  · have h1 : B.valuation (algebraMap F₀ F t₀) < 1 := by
      rw [← he] at ht₀v
      rw [ht₀v, hlt1]; omega
    have h2 : t₀ ∈ V₀.1 := (hB t₀).1 ((B.valuation_le_one_iff _).1 h1.le)
    have h3 : t₀⁻¹ ∉ V₀.1 := by
      rw [← hB, ← B.valuation_le_one_iff, map_inv₀, map_inv₀, not_le]
      have hne : B.valuation (algebraMap F₀ F t₀) ≠ 0 := by simpa using ht₀0
      exact (one_lt_inv₀ (zero_lt_iff.mpr hne)).mpr h1
    have h4 := (V₀.1.valuation_le_one_iff _).2 h2
    rcases lt_or_eq_of_le h4 with h5 | h5
    · exact h5
    · exfalso; apply h3
      rw [← V₀.1.valuation_le_one_iff, map_inv₀, h5, inv_one]
  · obtain ⟨n, hn⟩ := hord (algebraMap F₀ F b) (by simpa using hb)
    set E : ℤ := (e : ℤ) + 1 with hE
    have hEpos : 0 < E := by omega
    refine ⟨-(n / E), CPDescP_one V₀ B hB _ ?_⟩
    have hv : B.valuation (algebraMap F₀ F (b * t₀ ^ (-(n / E)))) = g ^ (n % E) := by
      rw [map_mul, map_mul, map_zpow₀, map_zpow₀, hn, ← he] at *
      rw [ht₀v, ← zpow_mul, ← zpow_add₀ (ne_of_gt hg0)]
      congr 1
      rw [Int.emod_def]
      ring
    rw [hv]
    have hr0 := Int.emod_nonneg n (ne_of_gt hEpos)
    have hrE := Int.emod_lt_of_pos n hEpos
    rcases lt_or_eq_of_le hr0 with hr | hr
    · exfalso
      apply hmin ((n % E) - 1).toNat (by omega)
      refine ⟨b * t₀ ^ (-(n / E)), mul_ne_zero hb (zpow_ne_zero _ ht₀0), ?_⟩
      rw [hv]
      congr 1
      omega
    · rw [← hr, zpow_zero]

theorem CPDescP_order (hC : IsAlgebraicConstantExtension K k F₀ F) (V₀ : HPlace K F₀) (hV₀ : V₀.deg = 1)
    {t₀ : F₀} (ht₀1 : V₀.1.valuation t₀ < 1) (ht₀0 : t₀ ≠ 0)
    (hdisc : ∀ b : F₀, b ≠ 0 → ∃ q : ℤ, V₀.1.valuation (b * t₀ ^ q) = 1) (x : F) (hx : x ≠ 0) :
    ∃ (N : ℤ) (y : F), x = algebraMap F₀ F t₀ ^ N * y ∧ ∀ Q : ValuationSubring F,
      (∀ b : F₀, algebraMap F₀ F b ∈ Q ↔ b ∈ V₀.1) → (∀ c : k, algebraMap k F c ∈ Q) →
        Q.valuation y = 1 := by
  classical
  obtain ⟨n, a, b, ha, rfl⟩ := CPDescP_rep hC.1 hC.2.1 x
  choose! q hq using hdisc
  set s := Finset.univ.filter (fun i : Fin n => b i ≠ 0) with hs
  have hsne : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hx
    refine Finset.sum_eq_zero fun i _ => ?_
    have hbi : b i = 0 := by
      by_contra hbi
      have hi : i ∈ s := by simp [hs, hbi]
      rw [h] at hi; simp at hi
    rw [hbi, map_zero, mul_zero]
  obtain ⟨j, hjs, hjmax⟩ := Finset.exists_max_image s (fun i => q (b i)) hsne
  have hbj : b j ≠ 0 := by simpa [hs] using hjs
  set M := q (b j) with hM
  have hv0 : 0 < V₀.1.valuation t₀ := zero_lt_iff.mpr (by simpa using ht₀0)
  refine ⟨-M, ∑ i, algebraMap k F (a i) * algebraMap F₀ F (b i * t₀ ^ M), ?_,
    fun Q hQ hk => ?_⟩
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have ht : algebraMap F₀ F t₀ ≠ 0 := by simpa using ht₀0
    rw [map_mul, map_zpow₀, zpow_neg]
    field_simp
  · refine CPDescP_unit V₀ hV₀ Q hQ hk a ha _ (fun i => ?_) j ?_
    · by_cases hbi : b i = 0
      · rw [hbi, zero_mul]; exact V₀.1.zero_mem
      · rw [← V₀.1.valuation_le_one_iff]
        have hi : i ∈ s := by simp [hs, hbi]
        have hle : q (b i) ≤ M := hjmax i hi
        have e1 : b i * t₀ ^ M = (b i * t₀ ^ q (b i)) * t₀ ^ (M - q (b i)) := by
          rw [mul_assoc, ← zpow_add₀ ht₀0]; congr 2; ring
        rw [e1, map_mul, hq _ hbi, one_mul, map_zpow₀]
        calc V₀.1.valuation t₀ ^ (M - q (b i)) ≤ V₀.1.valuation t₀ ^ (0 : ℤ) :=
              (zpow_le_zpow_iff_right_of_lt_one₀ hv0 ht₀1).mpr (by omega)
          _ = 1 := zpow_zero _
    · exact hq _ hbj

theorem CPDescP_all : CurveBasicProperties.{u} → FixedPlaceOverDegreeOne.{u} := by
  intro hBase K k F₀ F _ _ _ _ _ _ _ _ _ _ _ _ _ hC hF₀ hF V₀ hV₀
  obtain ⟨-, hU, hDiv, -, -, -, -⟩ := hBase k F hF
  obtain ⟨B, hB⟩ := CPDescP_ext (K := K) (F := F) V₀
  have hk := CPDescP_const hC.1 V₀ B hB
  have hne := CPDescP_ne_top V₀ B hB
  let P : HPlace k F := ⟨B, hk, hne⟩
  obtain ⟨tP, htP⟩ := hU P
  have hord : ∀ f : F, f ≠ 0 → ∃ n : ℤ, B.valuation f = B.valuation tP ^ n := fun f hf => by
    obtain ⟨D, hD⟩ := hDiv f hf
    exact ⟨D P, hD P tP htP⟩
  obtain ⟨t₀, ht₀1, ht₀0, hdisc⟩ :=
    CPDescP_disc V₀ B hB (Voc_unif_ne_zero P htP) htP.1 hord
  have hrep := CPDescP_order hC V₀ hV₀ ht₀1 ht₀0 hdisc
  have hmem : ∀ Q : ValuationSubring F, (∀ b : F₀, algebraMap F₀ F b ∈ Q ↔ b ∈ V₀.1) →
      ∀ (x : F) (N : ℤ) (y : F), x = algebraMap F₀ F t₀ ^ N * y →
        Q.valuation y = 1 → (x ∈ Q ↔ 0 ≤ N) := by
    intro Q hQ x N y hxy hy
    have hlt := valuation_algebraMap_lt_one_of_lies_over V₀ Q hQ ht₀1
    have h0 : 0 < Q.valuation (algebraMap F₀ F t₀) := zero_lt_iff.mpr (by simpa using ht₀0)
    rw [← Q.valuation_le_one_iff, hxy, map_mul, map_zpow₀, hy, mul_one]
    have := zpow_le_zpow_iff_right_of_lt_one₀ h0 hlt (m := N) (n := 0)
    rwa [zpow_zero] at this
  have huniq : ∀ Q : ValuationSubring F, (∀ b : F₀, algebraMap F₀ F b ∈ Q ↔ b ∈ V₀.1) →
      (∀ c : k, algebraMap k F c ∈ Q) → Q = B := by
    intro Q hQ hkQ
    ext x
    by_cases hx : x = 0
    · simp [hx, Q.zero_mem, B.zero_mem]
    obtain ⟨N, y, hxy, hy⟩ := hrep x hx
    rw [hmem Q hQ x N y hxy (hy Q hQ hkQ), hmem B hB x N y hxy (hy B hB hk)]
  have hlt := valuation_algebraMap_lt_one_of_lies_over V₀ B hB ht₀1
  have h0 : 0 < B.valuation (algebraMap F₀ F t₀) := zero_lt_iff.mpr (by simpa using ht₀0)
  refine ⟨P, algebraMap F₀ F t₀, ⟨hlt, fun a ha => ?_⟩, fun s hs => ⟨?_, hs t₀⟩⟩
  · change B.valuation a < 1 at ha
    change B.valuation a ≤ B.valuation (algebraMap F₀ F t₀)
    by_cases ha0 : a = 0
    · rw [ha0, map_zero]; exact zero_le
    obtain ⟨N, y, hxy, hy⟩ := hrep a ha0
    rw [hxy, map_mul, map_zpow₀, hy B hB hk, mul_one] at ha ⊢
    have hN : 0 < N := by
      by_contra hN
      rw [not_lt] at hN
      have h1 := (zpow_le_zpow_iff_right_of_lt_one₀ h0 hlt (m := 0) (n := N)).mpr hN
      rw [zpow_zero] at h1
      exact absurd ha (not_lt.mpr h1)
    calc B.valuation (algebraMap F₀ F t₀) ^ N ≤ B.valuation (algebraMap F₀ F t₀) ^ (1 : ℤ) :=
          (zpow_le_zpow_iff_right_of_lt_one₀ h0 hlt).mpr (by omega)
      _ = B.valuation (algebraMap F₀ F t₀) := zpow_one _
  · apply Subtype.ext
    apply huniq
    · intro b
      have h1 := CPDesc_gal_inv (F₀ := F₀) hs b
      change s.σ.symm (algebraMap F₀ F b) ∈ B ↔ _
      rw [show s.σ.symm (algebraMap F₀ F b) = algebraMap F₀ F b from h1]
      exact hB b
    · exact (HPlace.push s P).2.1

theorem CPDescP_main : CurveBasicProperties.{0} → FixedPlaceOverDegreeOne.{0} := CPDescP_all.{0}

end DescP

end V
end PadicSections
