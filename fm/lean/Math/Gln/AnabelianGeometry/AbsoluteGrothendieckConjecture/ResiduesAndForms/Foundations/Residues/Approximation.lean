import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Statement

noncomputable section

open Polynomial
open scoped Classical

namespace AbsoluteGrothendieck.ResiduesAndForms.C.Res

section Generic

variable {F : Type*} [Field F]

def approx_Arch (V : ValuationSubring F) : Prop :=
  ∀ a b : F, V.valuation a < 1 → b ≠ 0 → ∃ n : ℕ, V.valuation a ^ n ≤ V.valuation b

theorem approx_exists_gt (V : ValuationSubring F) (hV : V ≠ ⊤) : ∃ x : F, 1 < V.valuation x := by
  by_contra h
  push_neg at h
  exact hV (eq_top_iff.mpr fun x _ => (V.valuation_le_one_iff x).mp (h x))

theorem approx_one_lt_of_not_mem (V : ValuationSubring F) {x : F} (hx : x ∉ V) :
    1 < V.valuation x := by
  by_contra h
  push_neg at h
  exact hx ((V.valuation_le_one_iff x).mp h)

theorem approx_ne_zero_of_one_lt (V : ValuationSubring F) {x : F} (hx : 1 < V.valuation x) :
    x ≠ 0 := by
  rintro rfl
  simp at hx

theorem approx_le_of_le {V W : ValuationSubring F} (hVW : V ≤ W) (hW : W ≠ ⊤)
    (hV : approx_Arch V) : W ≤ V := by
  intro w hw
  by_contra hwV
  obtain ⟨s, hs⟩ : ∃ s, s ∉ W := by
    by_contra h
    push_neg at h
    exact hW (eq_top_iff.mpr fun x _ => h x)
  have hs0 : s ≠ 0 := fun h => hs (h ▸ W.zero_mem)
  have hw1 : 1 < V.valuation w := approx_one_lt_of_not_mem V hwV
  have hw0 : w ≠ 0 := approx_ne_zero_of_one_lt V hw1
  have hwi : V.valuation w⁻¹ < 1 := by
    rw [map_inv₀]
    exact (inv_lt_one₀ (zero_lt_one.trans hw1)).mpr hw1
  obtain ⟨n, hn⟩ := hV w⁻¹ s⁻¹ hwi (inv_ne_zero hs0)
  have h1 : 1 ≤ V.valuation (s⁻¹ * w ^ n) := by
    have e1 : V.valuation (w⁻¹ ^ n * w ^ n) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hw0, one_pow, map_one]
    have e2 : V.valuation (w⁻¹ ^ n) * V.valuation (w ^ n) ≤
        V.valuation s⁻¹ * V.valuation (w ^ n) :=
      mul_le_mul_of_nonneg_right (by rw [map_pow]; exact hn) zero_le'
    rw [← e1, map_mul, map_mul]
    exact e2
  have hpos : 0 < V.valuation (s⁻¹ * w ^ n) := zero_lt_one.trans_le h1
  have hmem : (s⁻¹ * w ^ n)⁻¹ ∈ V := by
    rw [← V.valuation_le_one_iff, map_inv₀]
    exact (inv_le_one₀ hpos).mpr h1
  have hwn : w ^ n ∈ W := W.pow_mem hw n
  have : s = (s⁻¹ * w ^ n)⁻¹ * w ^ n := by
    field_simp
  exact hs (this ▸ mul_mem (hVW hmem) hwn)

theorem approx_sep {V W : ValuationSubring F} (hV : V ≠ ⊤) (hW : W ≠ ⊤) (hVa : approx_Arch V)
    (hWa : approx_Arch W) (hne : V ≠ W) :
    ∃ y : F, 1 < V.valuation y ∧ W.valuation y < 1 := by
  have hVW : ¬ V ≤ W := fun h => hne (le_antisymm h (approx_le_of_le h hW hVa))
  have hWV : ¬ W ≤ V := fun h => hne (le_antisymm (approx_le_of_le h hV hWa) h)
  obtain ⟨a, haV, haW⟩ := Set.not_subset.mp hVW
  obtain ⟨b, hbW, hbV⟩ := Set.not_subset.mp hWV
  have haW1 : 1 < W.valuation a := approx_one_lt_of_not_mem W haW
  have ha0 : a ≠ 0 := approx_ne_zero_of_one_lt W haW1
  have hbV1 : 1 < V.valuation b := approx_one_lt_of_not_mem V hbV
  refine ⟨b * a⁻¹, ?_, ?_⟩
  · rw [map_mul, map_inv₀]
    have haV1 : V.valuation a ≤ 1 := (V.valuation_le_one_iff a).mpr haV
    have hpos : 0 < V.valuation a := (Valuation.pos_iff _).mpr ha0
    exact one_lt_mul_of_lt_of_le hbV1 ((one_le_inv₀ hpos).mpr haV1)
  · rw [map_mul, map_inv₀]
    have hbW1 : W.valuation b ≤ 1 := (W.valuation_le_one_iff b).mpr hbW
    exact mul_lt_one_of_nonneg_of_lt_one_right hbW1 zero_le'
      ((inv_lt_one₀ (zero_lt_one.trans haW1)).mpr haW1)

theorem approx_pow_lt {W : ValuationSubring F} (hWa : approx_Arch W) {z b : F}
    (hz : W.valuation z < 1) (hb : b ≠ 0) :
    ∃ N : ℕ, ∀ m, N ≤ m → W.valuation z ^ m < W.valuation b := by
  obtain ⟨n, hn⟩ := hWa z b hz hb
  refine ⟨n + 1, fun m hm => ?_⟩
  have hbpos : 0 < W.valuation b := (Valuation.pos_iff _).mpr hb
  calc W.valuation z ^ m ≤ W.valuation z ^ (n + 1) :=
        pow_le_pow_of_le_one zero_le' hz.le hm
    _ = W.valuation z ^ n * W.valuation z := pow_succ _ _
    _ ≤ W.valuation b * W.valuation z := mul_le_mul_of_nonneg_right hn zero_le'
    _ < W.valuation b := mul_lt_of_lt_one_right hbpos hz

theorem approx_pow_lt_fin (S : Finset (ValuationSubring F)) (hS : ∀ W ∈ S, approx_Arch W)
    {z b : F} (hz : ∀ W ∈ S, W.valuation z < 1) (hb : b ≠ 0) :
    ∃ N : ℕ, ∀ W ∈ S, ∀ m, N ≤ m → W.valuation z ^ m < W.valuation b := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert W₀ S hW₀ ih =>
    obtain ⟨N₁, hN₁⟩ := ih (fun W hW => hS W (Finset.mem_insert_of_mem hW))
      (fun W hW => hz W (Finset.mem_insert_of_mem hW))
    obtain ⟨N₂, hN₂⟩ := approx_pow_lt (hS W₀ (Finset.mem_insert_self _ _))
      (hz W₀ (Finset.mem_insert_self _ _)) hb
    refine ⟨max N₁ N₂, fun W hW m hm => ?_⟩
    rcases Finset.mem_insert.mp hW with rfl | hW
    · exact hN₂ m (le_trans (le_max_right _ _) hm)
    · exact hN₁ W hW m (le_trans (le_max_left _ _) hm)

theorem approx_exists_z (V : ValuationSubring F) (hV : V ≠ ⊤) (hVa : approx_Arch V)
    (S : Finset (ValuationSubring F)) (hS : ∀ W ∈ S, W ≠ ⊤ ∧ approx_Arch W ∧ W ≠ V) :
    ∃ z : F, 1 < V.valuation z ∧ ∀ W ∈ S, W.valuation z < 1 := by
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ := approx_exists_gt V hV
    exact ⟨x, hx, by simp⟩
  | insert W₀ S hW₀ ih =>
    obtain ⟨z, hzV, hzS⟩ := ih (fun W hW => hS W (Finset.mem_insert_of_mem hW))
    obtain ⟨hW₀t, hW₀a, hW₀V⟩ := hS W₀ (Finset.mem_insert_self _ _)
    obtain ⟨y, hyV, hyW₀⟩ := approx_sep hV hW₀t hVa hW₀a (Ne.symm hW₀V)
    have hy0 : y ≠ 0 := approx_ne_zero_of_one_lt V hyV
    have hSa : ∀ W ∈ S, approx_Arch W := fun W hW => (hS W (Finset.mem_insert_of_mem hW)).2.1
    obtain ⟨N, hN⟩ := approx_pow_lt_fin S hSa hzS (inv_ne_zero hy0)
    have hsmall : ∀ W ∈ S, ∀ m, N ≤ m → W.valuation (z ^ m * y) < 1 := by
      intro W hW m hm
      have h1 := hN W hW m hm
      have hypos : 0 < W.valuation y := (Valuation.pos_iff _).mpr hy0
      rw [map_mul, map_pow]
      calc W.valuation z ^ m * W.valuation y < W.valuation y⁻¹ * W.valuation y :=
            mul_lt_mul_of_pos_right h1 hypos
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hy0, map_one]
    rcases lt_trichotomy (W₀.valuation z) 1 with h | h | h
    · refine ⟨z, hzV, fun W hW => ?_⟩
      rcases Finset.mem_insert.mp hW with rfl | hW
      · exact h
      · exact hzS W hW
    · refine ⟨z ^ N * y, ?_, fun W hW => ?_⟩
      · rw [map_mul, map_pow]
        exact one_lt_mul_of_le_of_lt (one_le_pow₀ hzV.le) hyV
      · rcases Finset.mem_insert.mp hW with rfl | hW
        · rw [map_mul, map_pow, h, one_pow, one_mul]; exact hyW₀
        · exact hsmall W hW N le_rfl
    · set M := max N 1 with hM
      have hM1 : M ≠ 0 := by omega
      have norms_le_uniformBound : ∀ U : ValuationSubring F, 1 < U.valuation z →
          U.valuation (1 + z ^ M) = U.valuation (z ^ M) := by
        intro U hU
        apply Valuation.map_add_eq_of_lt_right
        rw [map_one, map_pow]
        exact one_lt_pow₀ hU hM1
      have hlow : ∀ U : ValuationSubring F, U.valuation z < 1 →
          U.valuation (1 + z ^ M) = 1 := by
        intro U hU
        rw [Valuation.map_add_eq_of_lt_left, map_one]
        rw [map_one, map_pow]
        exact pow_lt_one₀ zero_le' hU hM1
      have hz0 : z ≠ 0 := approx_ne_zero_of_one_lt V hzV
      have hzM : z ^ M ≠ 0 := pow_ne_zero _ hz0
      refine ⟨z ^ M * y / (1 + z ^ M), ?_, fun W hW => ?_⟩
      · rw [map_div₀, norms_le_uniformBound V hzV, map_mul, mul_div_cancel_left₀]
        · exact hyV
        · exact (Valuation.ne_zero_iff _).mpr hzM
      · rcases Finset.mem_insert.mp hW with rfl | hW
        · rw [map_div₀, norms_le_uniformBound W h, map_mul, mul_div_cancel_left₀]
          · exact hyW₀
          · exact (Valuation.ne_zero_iff _).mpr hzM
        · rw [map_div₀, hlow W (hzS W hW), div_one]
          exact hsmall W hW M (le_max_left _ _)

theorem approx_exists_of_arch (V : ValuationSubring F) (hV : V ≠ ⊤) (hVa : approx_Arch V)
    (S : Finset (ValuationSubring F)) (hS : ∀ W ∈ S, W ≠ ⊤ ∧ approx_Arch W ∧ W ≠ V) (c : F) :
    ∃ e : F, (e - 1) * c ∈ V ∧ ∀ W ∈ S, e * c ∈ W := by
  by_cases hc : c = 0
  · exact ⟨0, by simp [hc], fun W _ => by simp [hc]⟩
  obtain ⟨z, hzV, hzS⟩ := approx_exists_z V hV hVa S hS
  have hz0 : z ≠ 0 := approx_ne_zero_of_one_lt V hzV
  have hzi : V.valuation z⁻¹ < 1 := by
    rw [map_inv₀]; exact (inv_lt_one₀ (zero_lt_one.trans hzV)).mpr hzV
  obtain ⟨n, hn⟩ := hVa z⁻¹ c⁻¹ hzi (inv_ne_zero hc)
  obtain ⟨N, hN⟩ := approx_pow_lt_fin S (fun W hW => (hS W hW).2.1) hzS (inv_ne_zero hc)
  set M := max (max n N) 1 with hM
  have hM1 : M ≠ 0 := by omega
  have hzM : z ^ M ≠ 0 := pow_ne_zero _ hz0
  have hVM : V.valuation (1 + z ^ M) = V.valuation (z ^ M) := by
    apply Valuation.map_add_eq_of_lt_right
    rw [map_one, map_pow]
    exact one_lt_pow₀ hzV hM1
  have h1z : 1 + z ^ M ≠ 0 := by
    intro h
    have := hVM
    rw [h, map_zero] at this
    exact hzM ((Valuation.zero_iff _).mp this.symm)
  refine ⟨z ^ M / (1 + z ^ M), ?_, fun W hW => ?_⟩
  · have he : (z ^ M / (1 + z ^ M) - 1) * c = -(c / (1 + z ^ M)) := by
      field_simp
      ring
    rw [he, ← V.valuation_le_one_iff, Valuation.map_neg, map_div₀, hVM]
    have hpos : 0 < V.valuation (z ^ M) := (Valuation.pos_iff _).mpr hzM
    rw [div_le_one₀ hpos]
    have hcn : V.valuation c ≤ V.valuation (z ^ n) := by
      have e1 : V.valuation (z⁻¹ ^ n * z ^ n) = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hz0, one_pow, map_one]
      have hc0 : 0 < V.valuation c := (Valuation.pos_iff _).mpr hc
      have h2 : V.valuation z⁻¹ ^ n * V.valuation (z ^ n) ≤ V.valuation c⁻¹ * V.valuation (z ^ n) :=
        mul_le_mul_of_nonneg_right hn zero_le'
      rw [← map_pow, ← map_mul, e1, map_inv₀] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hc0)
      rwa [mul_one, ← mul_assoc, mul_inv_cancel₀ hc0.ne', one_mul] at h3
    calc V.valuation c ≤ V.valuation (z ^ n) := hcn
      _ ≤ V.valuation (z ^ M) := by
        rw [map_pow, map_pow]
        exact pow_le_pow_right₀ hzV.le (by omega)
  · have hlow : W.valuation (1 + z ^ M) = 1 := by
      rw [Valuation.map_add_eq_of_lt_left, map_one]
      rw [map_one, map_pow]
      exact pow_lt_one₀ zero_le' (hzS W hW) hM1
    rw [← W.valuation_le_one_iff, map_mul, map_div₀, hlow, div_one]
    have h1 := hN W hW M (by omega)
    have hc0 : 0 < W.valuation c := (Valuation.pos_iff _).mpr hc
    rw [map_pow]
    calc W.valuation z ^ M * W.valuation c ≤ W.valuation c⁻¹ * W.valuation c :=
          mul_le_mul_of_nonneg_right h1.le zero_le'
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hc, map_one]

end Generic

end AbsoluteGrothendieck.ResiduesAndForms.C.Res
