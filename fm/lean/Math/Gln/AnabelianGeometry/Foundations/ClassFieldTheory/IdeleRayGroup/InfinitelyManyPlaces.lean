import Gln.AnabelianGeometry.Foundations.LFunctions.GaussSums.CongruenceSubgroups
import Gln.AnabelianGeometry.Foundations.Adeles.FunctionFieldIdeles.DivisorsAndWeilDifferentials
noncomputable section
open scoped Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
open FunctionFieldLFunctionRoots FunctionFieldLFunctionRoots₂
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem valuation_algebraMap_const_eq_one₁₃ (v : B.HPlace ka K) {c : ka} (hc : c ≠ 0) : v.1.valuation (algebraMap ka K c) = 1 := by
  have h1 := (v.1.valuation_le_one_iff _).2 (v.2.1 c)
  have h2 := (v.1.valuation_le_one_iff _).2 (v.2.1 c⁻¹)
  have h0 : 0 < v.1.valuation (algebraMap ka K c) := by
    rw [Valuation.pos_iff]; simpa using hc
  rw [map_inv₀, map_inv₀, inv_le_one₀ h0] at h2
  exact le_antisymm h1 h2

theorem eq_one_of_integral_of_congruent_one (hB : FunctionFieldBasicProperties ka K) {a : K} (ha : ∀ v : B.HPlace ka K, v.1.valuation a ≤ 1)
    (z : B.HPlace ka K) (hz : z.1.valuation (a - 1) < 1) : a = 1 := by
  have h1 : (1 : K) ∈ B.LSp (0 : B.HDiv ka K) := Submodule.subset_span fun V t _ => by simp
  have h2 : a ∈ B.LSp (0 : B.HDiv ka K) := Submodule.subset_span fun V t _ => by simpa using ha V
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨1, h1⟩ : B.LSp (0 : B.HDiv ka K))
    (by simp)).1 hB.2.2.2.1 ⟨a, h2⟩
  have hc' : a = algebraMap ka K c := by
    have := congrArg Subtype.val hc
    simp only [Submodule.coe_smul] at this
    rw [← this, Algebra.algebraMap_eq_smul_one]
  by_cases h : c - 1 = 0
  · rw [hc', sub_eq_zero.1 h, map_one]
  · have := valuation_algebraMap_const_eq_one₁₃ z h
    rw [map_sub, map_one, ← hc'] at this
    exact absurd this hz.ne

theorem valuation_geom_sum_eq_one₂ (v : B.HPlace ka K) {t : K} (ht : v.1.valuation t < 1) (n : ℕ) :
    v.1.valuation (∑ j ∈ Finset.range (n + 1), t ^ j) = 1 := by
  have := congrArg v.1.valuation (mul_neg_geom_sum t (n + 1))
  rw [map_mul, Valuation.map_one_sub_of_lt _ ht, one_mul, Valuation.map_one_sub_of_lt] at this
  · exact this
  · rw [map_pow]; exact pow_lt_one₀ zero_le ht (by omega)

theorem exists_place_valuation_geom_sum_lt_one (hB : FunctionFieldBasicProperties ka K) (S : Finset (B.HPlace ka K)) (z : B.HPlace ka K) (hz : z ∈ S) (n : ℕ) :
    ∃ v, v ∉ S ∧ ∃ t : K, v.1.valuation (∑ j ∈ Finset.range (n + 2), t ^ j) < 1 := by
  choose pi hpi using hB.1
  obtain ⟨t, ht⟩ := hB.2.2.2.2.2.2.2.1 S pi pi 2 fun V _ => hpi V
  have hv : ∀ V ∈ S, V.1.valuation t = V.1.valuation (pi V) := fun V hV => by
    refine Valuation.map_eq_of_sub_lt _ ((ht V hV).trans_lt ?_)
    have h0 := zero_lt_iff.2 (B.Voc_unif_ne_zero V (hpi V))
    rw [zpow_two]
    exact mul_lt_of_lt_one_right h0 (hpi V).1
  have hl : ∀ V ∈ S, V.1.valuation t < 1 := fun V hV => hv V hV ▸ (hpi V).1
  by_contra hcon
  push Not at hcon
  set f := ∑ j ∈ Finset.range (n + 2), t ^ j with hf
  have hz1 : z.1.valuation f = 1 := valuation_geom_sum_eq_one₂ z (hl z hz) _
  have hf0 : f ≠ 0 := fun h => by simp [h] at hz1
  have hf1 : f - 1 = t * ∑ j ∈ Finset.range (n + 1), t ^ j := by
    rw [hf, geom_sum_succ]; ring
  have hz2 : z.1.valuation (f - 1) = z.1.valuation (pi z) := by
    rw [hf1, map_mul, valuation_geom_sum_eq_one₂ z (hl z hz), mul_one, hv z hz]
  have : f⁻¹ = 1 := by
    refine eq_one_of_integral_of_congruent_one hB (fun v => ?_) z ?_
    · rw [map_inv₀]
      refine inv_le_one_of_one_le₀ ?_
      by_cases h : v ∈ S
      · exact (valuation_geom_sum_eq_one₂ v (hl v h) _).ge
      · exact hcon v h t
    · have : f⁻¹ - 1 = -(f - 1) * f⁻¹ := by field_simp; ring
      rw [this, map_mul, map_inv₀, hz1, Valuation.map_neg, hz2, inv_one, mul_one]
      exact (hpi z).1
  rw [inv_eq_one.1 this, sub_self, map_zero] at hz2
  exact B.Voc_unif_ne_zero z (hpi z) hz2.symm

theorem og_pow_two_of_valuation_lt_one (v : B.HPlace ka K) {y : K} (hy : v.1.valuation y < 1) {p : ℕ} (hp : 2 ≤ p) :
    Og v (y ^ p) 2 := by
  intro t ht
  rw [map_pow, zpow_ofNat]
  exact (pow_le_pow_of_le_one zero_le hy.le hp).trans (pow_le_pow_left₀ zero_le (ht.2 y hy) 2)

theorem exists_place_unit_pow_prime_congruent_one [Finite ka] (hB : FunctionFieldBasicProperties ka K) (S : Finset (B.HPlace ka K)) (z : B.HPlace ka K) (hz : z ∈ S)
    {i : ℕ} (hi : i.Prime) : ∃ v, v ∉ S ∧ ∃ u : Kˣ, v.1.valuation (u : K) = 1 ∧
      Og v ((u : K) ^ i - 1) 2 ∧ ¬ Og v ((u : K) - 1) 2 := by
  obtain ⟨p, hp⟩ := CharP.exists ka
  have hpp : p.Prime := CharP.char_is_prime ka p
  have := Fact.mk hpp
  have hK : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by have := hi.two_le; omega⟩
  obtain ⟨v, hv, t, ht⟩ := exists_place_valuation_geom_sum_lt_one hB S z hz n
  obtain ⟨w, hw⟩ := hB.1 v
  have h0 := zero_lt_iff.2 (B.Voc_unif_ne_zero v hw)
  have hlt : v.1.valuation w ^ (2 : ℤ) < v.1.valuation w := by
    rw [zpow_two]; exact mul_lt_of_lt_one_right h0 hw.1
  suffices h : ∃ u : K, v.1.valuation u = 1 ∧ Og v (u ^ (n + 2) - 1) 2 ∧ ¬ Og v (u - 1) 2 by
    obtain ⟨u, h1, h2⟩ := h
    exact ⟨v, hv, Units.mk0 u fun h => by simp [h] at h1, h1, h2⟩
  by_cases hip : n + 2 = p
  · refine ⟨1 + w, Valuation.map_one_add_of_lt _ hw.1, ?_, fun h => ?_⟩
    · rw [hip, add_pow_char, one_pow, add_sub_cancel_left]
      exact og_pow_two_of_valuation_lt_one v hw.1 hpp.two_le
    · have := h w hw
      rw [add_sub_cancel_left] at this
      exact absurd this hlt.not_ge
  · have e := congrArg v.1.valuation (geom_sum_mul t (n + 2))
    rw [map_mul] at e
    have ht1 : v.1.valuation t = 1 := by
      rcases lt_trichotomy (v.1.valuation t) 1 with h | h | h
      · exact absurd (valuation_geom_sum_eq_one₂ v h _) ht.ne
      · exact h
      · exfalso
        have hp1 : v.1.valuation t ≤ v.1.valuation t ^ (n + 2) := le_self_pow₀ h.le (by omega)
        rw [Valuation.map_sub_eq_of_lt_left _ (by simpa using h),
          Valuation.map_sub_eq_of_lt_left _ (by rw [map_one, map_pow]; exact h.trans_le hp1), map_pow] at e
        have := mul_lt_of_lt_one_left (zero_lt_one.trans h) ht
        rw [e] at this
        exact absurd this hp1.not_gt
    have hle : v.1.valuation (t - 1) ≤ 1 := (Valuation.map_sub _ _ _).trans (by simp [ht1])
    have hti : v.1.valuation (t ^ (n + 2) - 1) < 1 := e ▸ (mul_le_of_le_one_right' hle).trans_lt ht
    have hne : ¬ v.1.valuation (t - 1) < 1 := by
      intro h
      have hj : ∀ j : ℕ, v.1.valuation (t ^ j - 1) < 1 := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          have : t ^ (j + 1) - 1 = t * (t ^ j - 1) + (t - 1) := by ring
          rw [this]
          exact Valuation.map_add_lt _ (by rwa [map_mul, ht1, one_mul]) h
      have hs : v.1.valuation (∑ j ∈ Finset.range (n + 2), (t ^ j - 1)) < 1 :=
        Valuation.map_sum_lt _ one_ne_zero fun j _ => hj j
      have hc : ((n + 2 : ℕ) : ka) ≠ 0 := fun h0 =>
        hip ((Nat.prime_dvd_prime_iff_eq hpp hi).1 ((CharP.cast_eq_zero_iff ka p _).1 h0)).symm
      have h1 := valuation_algebraMap_const_eq_one₁₃ v hc
      have h2 := Valuation.map_sub_lt _ ht hs
      rw [Finset.sum_sub_distrib, sub_sub_cancel, Finset.sum_const, Finset.card_range, nsmul_one] at h2
      rw [map_natCast] at h1
      exact h2.ne h1
    refine ⟨t ^ p, by rw [map_pow, ht1, one_pow], ?_, fun h => ?_⟩
    · have : (t ^ p) ^ (n + 2) - 1 = (t ^ (n + 2) - 1) ^ p := by
        rw [sub_pow_char, one_pow, pow_right_comm]
      rw [this]
      exact og_pow_two_of_valuation_lt_one v hti hpp.two_le
    · have h1 := h w hw
      have : t ^ p - 1 = (t - 1) ^ p := by rw [sub_pow_char, one_pow]
      rw [this, map_pow, le_antisymm hle (not_lt.1 hne), one_pow] at h1
      exact absurd (hlt.trans hw.1) h1.not_gt

theorem infinite_places_unit_pow_prime_congruent_one [Finite ka] (hB : FunctionFieldBasicProperties ka K) (z : B.HPlace ka K) {i : ℕ} (hi : i.Prime) :
    {v : B.HPlace ka K | ∃ u : Kˣ, v.1.valuation (u : K) = 1 ∧
      Og v ((u : K) ^ i - 1) 2 ∧ ¬ Og v ((u : K) - 1) 2}.Infinite := by
  intro h
  obtain ⟨v, hv, hu⟩ := exists_place_unit_pow_prime_congruent_one hB (insert z h.toFinset) z (Finset.mem_insert_self _ _) hi
  exact hv (Finset.mem_insert_of_mem (h.mem_toFinset.2 hu))

end PadicSections.G.FunctionFieldLanglands.B2
