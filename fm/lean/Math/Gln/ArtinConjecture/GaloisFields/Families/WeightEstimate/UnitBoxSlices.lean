import Gln.ArtinConjecture.GaloisFields.Families.WeightEstimate.RealProjection
set_option autoImplicit false
open MeasureTheory Real
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TraceWeightEstimate

theorem sin_ge_of_mem (d x : ℝ) (hd : 0 ≤ d) (hdx : d ≤ x) (hx : x ≤ π - d) (hdπ : d ≤ π / 2) : sin d ≤ sin x := by
  by_cases h : x ≤ π / 2
  · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) h hdx
  · rw [← sin_pi_sub x]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

theorem cos_gap (u u' : ℝ) (hu : u ∈ Set.Icc 0 π) (hu' : u' ∈ Set.Icc 0 π) :
    2 * (u - u') ^ 2 / π ^ 2 ≤ |cos u - cos u'| := by
  obtain ⟨hu0, hu1⟩ := hu
  obtain ⟨hu0', hu1'⟩ := hu'
  set d := |u - u'| / 2 with hd
  have hd0 : 0 ≤ d := by positivity
  have hdπ : d ≤ π / 2 := by rw [hd]; cases abs_cases (u - u') <;> linarith
  have hs1 : sin d ≤ sin ((u + u') / 2) := by
    refine sin_ge_of_mem d _ hd0 ?_ ?_ hdπ
    · rw [hd]; cases abs_cases (u - u') <;> linarith
    · rw [hd]; cases abs_cases (u - u') <;> linarith
  have hsd : |sin ((u - u') / 2)| = sin d := by
    rw [hd]
    cases abs_cases (u - u') with
    | inl h => rw [h.1, abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]
    | inr h =>
      rw [h.1, show (u - u') / 2 = -(-(u - u') / 2) by ring, sin_neg, abs_neg,
        abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]
  have hsd0 : 0 ≤ sin d := sin_nonneg_of_nonneg_of_le_pi hd0 (by linarith [pi_pos])
  have hJ : 2 / π * d ≤ sin d := mul_le_sin hd0 hdπ
  have hsum0 : 0 ≤ sin ((u + u') / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [cos_sub_cos, abs_mul, abs_mul, hsd, abs_of_nonneg hsum0]
  norm_num
  have hπ : 0 < π := pi_pos
  have h1 : (2 / π * d) ^ 2 ≤ sin d ^ 2 := pow_le_pow_left₀ (by positivity) hJ 2
  have h2 : (u - u') ^ 2 = 4 * d ^ 2 := by rw [hd, div_pow, sq_abs]; ring
  rw [h2]
  have h3 : 2 * sin d * sin d ≤ 2 * sin ((u + u') / 2) * sin d := by nlinarith
  have h4 : 2 * (4 * d ^ 2) / π ^ 2 = 2 * (2 / π * d) ^ 2 := by field_simp; ring
  rw [h4]
  nlinarith


theorem piece_diam (ν a s ε : ℝ) (hν : 0 < ν) (k : ℤ) (θ θ' : ℝ)
    (hθ : Int.floor ((2 * π * ν * θ + a) / π) = k) (hθ' : Int.floor ((2 * π * ν * θ' + a) / π) = k)
    (h1 : |cos (2 * π * ν * θ + a) - s| ≤ ε) (h2 : |cos (2 * π * ν * θ' + a) - s| ≤ ε) :
    |θ - θ'| ≤ Real.sqrt ε / (2 * ν) := by
  have hπ : 0 < π := pi_pos
  set u := 2 * π * ν * θ + a - k * π with hu
  set u' := 2 * π * ν * θ' + a - k * π with hu'
  have hmem : ∀ x, Int.floor (x / π) = k → x - k * π ∈ Set.Icc 0 π := fun x hx => by
    have a1 := Int.floor_le (x / π)
    have a2 := Int.lt_floor_add_one (x / π)
    rw [hx] at a1 a2
    rw [le_div_iff₀ hπ] at a1
    rw [div_lt_iff₀ hπ] at a2
    constructor <;> nlinarith
  have hcu : cos (2 * π * ν * θ + a) = (-1) ^ k * cos u := by
    rw [← cos_add_int_mul_pi]; congr 1; rw [hu]; ring
  have hcu' : cos (2 * π * ν * θ' + a) = (-1) ^ k * cos u' := by
    rw [← cos_add_int_mul_pi]; congr 1; rw [hu']; ring
  have hsgn : |((-1 : ℝ) ^ k)| = 1 := by rw [abs_zpow, abs_neg, abs_one, one_zpow]
  have hdiff : |cos u - cos u'| ≤ 2 * ε := by
    have : |cos (2 * π * ν * θ + a) - cos (2 * π * ν * θ' + a)| ≤ 2 * ε := by
      calc |cos (2 * π * ν * θ + a) - cos (2 * π * ν * θ' + a)|
          = |(cos (2 * π * ν * θ + a) - s) - (cos (2 * π * ν * θ' + a) - s)| := by ring_nf
        _ ≤ |cos (2 * π * ν * θ + a) - s| + |cos (2 * π * ν * θ' + a) - s| := abs_sub _ _
        _ ≤ 2 * ε := by linarith
    rw [hcu, hcu', ← mul_sub, abs_mul, hsgn, one_mul] at this
    exact this
  have hg := cos_gap u u' (hmem _ hθ) (hmem _ hθ')
  have hsq : (u - u') ^ 2 ≤ π ^ 2 * ε := by
    have := hg.trans hdiff
    rw [div_le_iff₀ (by positivity)] at this
    nlinarith
  have huu : |u - u'| ≤ π * Real.sqrt ε := by
    rw [← Real.sqrt_sq (abs_nonneg (u - u')), sq_abs]
    calc Real.sqrt ((u - u') ^ 2) ≤ Real.sqrt (π ^ 2 * ε) := Real.sqrt_le_sqrt hsq
      _ = π * Real.sqrt ε := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hπ.le]
  have e : u - u' = 2 * π * ν * (θ - θ') := by rw [hu, hu']; ring
  rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π * ν)] at huu
  rw [le_div_iff₀ (by positivity)]
  have : 2 * π * ν * |θ - θ'| = π * (2 * ν * |θ - θ'|) := by ring
  rw [this] at huu
  have := le_of_mul_le_mul_left huu hπ
  linarith


theorem small1D (ν a s ε : ℝ) (hν : 1 / 2 ≤ ν) (hε : 0 ≤ ε) :
    volume {θ : ℝ | θ ∈ Set.Icc (0 : ℝ) 1 ∧ |cos (2 * π * ν * θ + a) - s| ≤ ε} ≤ ENNReal.ofReal (6 * Real.sqrt ε) := by
  have hπ : 0 < π := pi_pos
  have hν0 : 0 < ν := by linarith
  set S := {θ : ℝ | θ ∈ Set.Icc (0 : ℝ) 1 ∧ |cos (2 * π * ν * θ + a) - s| ≤ ε} with hS
  set k₀ : ℤ := Int.floor (a / π)
  set k₁ : ℤ := Int.floor ((2 * π * ν + a) / π)
  set Sk : ℤ → Set ℝ := fun k => {θ | θ ∈ S ∧ Int.floor ((2 * π * ν * θ + a) / π) = k} with hSk
  have hcover : S ⊆ ⋃ k ∈ Finset.Icc k₀ k₁, Sk k := by
    intro θ hθ
    have h01 := hθ.1
    refine Set.mem_biUnion (x := Int.floor ((2 * π * ν * θ + a) / π)) ?_ ⟨hθ, rfl⟩
    rw [Finset.coe_Icc, Set.mem_Icc]
    constructor
    · refine Int.floor_mono (div_le_div_of_nonneg_right ?_ hπ.le)
      have : 0 ≤ 2 * π * ν * θ := by have := h01.1; positivity
      linarith
    · refine Int.floor_mono (div_le_div_of_nonneg_right ?_ hπ.le)
      have : 2 * π * ν * θ ≤ 2 * π * ν := by
        have := h01.2; nlinarith [mul_pos (mul_pos two_pos hπ) hν0]
      linarith
  set D := Real.sqrt ε / (2 * ν) with hD
  have exists_opens_agree_mem : ∀ k, volume (Sk k) ≤ ENNReal.ofReal (2 * D) := by
    intro k
    by_cases hne : (Sk k).Nonempty
    · obtain ⟨θ₀, hθ₀⟩ := hne
      have hsub : Sk k ⊆ Set.Icc (θ₀ - D) (θ₀ + D) := by
        intro θ hθ
        have := piece_diam ν a s ε hν0 k θ θ₀ hθ.2 hθ₀.2 hθ.1.2 hθ₀.1.2
        rw [Set.mem_Icc]; constructor <;> cases abs_le.1 this <;> linarith
      refine (measure_mono hsub).trans (le_of_eq ?_)
      rw [Real.volume_Icc]; congr 1; ring
    · rw [Set.not_nonempty_iff_eq_empty.1 hne, measure_empty]; exact bot_le
  have hcard : ((Finset.Icc k₀ k₁).card : ℝ) ≤ 2 * ν + 2 := by
    rw [Int.card_Icc]
    have e : (2 * π * ν + a) / π = 2 * ν + a / π := by field_simp
    have a1 : (k₁ : ℝ) ≤ 2 * ν + a / π := by rw [← e]; exact Int.floor_le _
    have a2 : a / π < (k₀ : ℝ) + 1 := Int.lt_floor_add_one _
    have : ((k₁ + 1 - k₀ : ℤ) : ℝ) < 2 * ν + 2 := by push_cast; linarith
    by_cases h : 0 ≤ k₁ + 1 - k₀
    · rw [show ((k₁ + 1 - k₀).toNat : ℝ) = ((k₁ + 1 - k₀ : ℤ) : ℝ) by exact_mod_cast Int.toNat_of_nonneg h]
      push_cast; linarith
    · rw [Int.toNat_of_nonpos (by omega)]; push_cast; linarith
  calc volume S ≤ volume (⋃ k ∈ Finset.Icc k₀ k₁, Sk k) := measure_mono hcover
    _ ≤ ∑ k ∈ Finset.Icc k₀ k₁, volume (Sk k) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _k ∈ Finset.Icc k₀ k₁, ENNReal.ofReal (2 * D) := Finset.sum_le_sum fun k _ => exists_opens_agree_mem k
    _ = ENNReal.ofReal ((Finset.Icc k₀ k₁).card * (2 * D)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal (6 * Real.sqrt ε) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hs : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg _
        have h2D : 2 * D = Real.sqrt ε / ν := by rw [hD]; field_simp
        rw [h2D]
        calc ((Finset.Icc k₀ k₁).card : ℝ) * (Real.sqrt ε / ν) ≤ (2 * ν + 2) * (Real.sqrt ε / ν) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = (2 + 2 / ν) * Real.sqrt ε := by field_simp
          _ ≤ 6 * Real.sqrt ε := by
              have : 2 / ν ≤ 4 := by rw [div_le_iff₀ hν0]; linarith
              nlinarith


def unitBox₂ (k : ℕ) : Set (Fin k → ℝ) := Set.univ.pi fun _ : Fin k => Set.Ioc (0 : ℝ) 1

theorem measurableSet_unitBox₂ (k : ℕ) : MeasurableSet (unitBox₂ k) := MeasurableSet.univ_pi fun _ => measurableSet_Ioc

theorem volume_unitBox₂ (k : ℕ) : volume (unitBox₂ k) = 1 := by
  rw [unitBox₂, volume_pi, Measure.pi_pi]; simp

theorem cons_mem_unitBox_iff (k : ℕ) (t : ℝ) (y : Fin k → ℝ) :
    (Fin.cons t y : Fin (k + 1) → ℝ) ∈ unitBox₂ (k + 1) ↔ t ∈ Set.Ioc (0 : ℝ) 1 ∧ y ∈ unitBox₂ k := by
  simp only [unitBox₂, Set.mem_univ_pi]
  constructor
  · intro h; exact ⟨h 0, fun j => h j.succ⟩
  · rintro ⟨h1, h2⟩ j
    refine Fin.cases ?_ (fun j => ?_) j
    · exact h1
    · simpa using h2 j

theorem slice_le (k : ℕ) (S : Set (Fin (k + 1) → ℝ)) (hS : MeasurableSet S) (b : (Fin k → ℝ) → ENNReal)
    (h : ∀ y ∈ unitBox₂ k, volume {t : ℝ | t ∈ Set.Ioc (0 : ℝ) 1 ∧ (Fin.cons t y : Fin (k + 1) → ℝ) ∈ S} ≤ b y) :
    volume (S ∩ unitBox₂ (k + 1)) ≤ ∫⁻ y in unitBox₂ k, b y := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0 with he
  have hmp : MeasurePreserving e (volume : Measure (Fin (k + 1) → ℝ)) ((volume : Measure ℝ).prod (volume : Measure (Fin k → ℝ))) := by
    exact measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => (volume : Measure ℝ)) 0
  set A := S ∩ unitBox₂ (k + 1) with hA
  have hAm : MeasurableSet A := hS.inter (measurableSet_unitBox₂ _)
  set Bs := e.symm ⁻¹' A with hBs
  have hBm : MeasurableSet Bs := e.symm.measurable hAm
  have e1 : volume A = ((volume : Measure ℝ).prod (volume : Measure (Fin k → ℝ))) Bs := by
    rw [← hmp.measure_preimage hBm.nullMeasurableSet]
    congr 1
    ext x; simp [hBs]
  rw [e1, Measure.prod_apply_symm hBm, ← lintegral_indicator (measurableSet_unitBox₂ k)]
  refine lintegral_mono fun y => ?_
  have hsec : (fun x => (x, y)) ⁻¹' Bs = if y ∈ unitBox₂ k then {t : ℝ | t ∈ Set.Ioc (0 : ℝ) 1 ∧ (Fin.cons t y : Fin (k + 1) → ℝ) ∈ S} else ∅ := by
    ext t
    simp only [hBs, hA, Set.mem_preimage, Set.mem_inter_iff]
    have : e.symm (t, y) = (Fin.cons t y : Fin (k + 1) → ℝ) := by
      rw [he]; simp [MeasurableEquiv.piFinSuccAbove]; rfl
    rw [this, cons_mem_unitBox_iff]
    split_ifs with hy <;> simp [hy] <;> tauto
  rw [hsec]
  by_cases hy : y ∈ unitBox₂ k
  · rw [if_pos hy, Set.indicator_of_mem hy]; exact h y hy
  · rw [if_neg hy, measure_empty]; exact bot_le

end ArtinGaloisProofs.TraceWeightEstimate
