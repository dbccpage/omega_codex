import Gln.AnabelianGeometry.TameKummerData.DworkLemma

namespace TameKummerData

open MvPowerSeries

variable (p : ℕ) [Fact p.Prime]

def dOrd (r : ℕ) (F : PadicBivariateSeries p) : Prop := ∀ k : Fin 2 →₀ ℕ, k 0 + k 1 < r → coeff k F = 0

def dJ (m N : ℕ) (S : PadicBivariateSeries p) : Prop :=
  ∃ a b r : PadicBivariateSeries p, Integ p a ∧ Integ p b ∧ Integ p r ∧
    S = a * (B4T p 0 ^ (p ^ m) - 1) + b * (B4T p 1 ^ (p ^ m) - 1) + C ((p : ℚ_[p]) ^ N) * r

variable {p}

noncomputable abbrev padicIntInclusion : ℤ_[p] →+* ℚ_[p] := PadicInt.Coe.ringHom

theorem d_integ_iff_map {F : PadicBivariateSeries p} :
    Integ p F ↔ ∃ G : MvPowerSeries (Fin 2) ℤ_[p], map (padicIntInclusion (p := p)) G = F := by
  constructor
  · intro h
    have h' : ∀ k, ‖coeff k F‖ ≤ 1 := h
    refine ⟨fun k => (⟨coeff k F, h' k⟩ : ℤ_[p]), ?_⟩
    ext k
    exact coeff_map _ _ _
  · rintro ⟨G, rfl⟩ k
    rw [coeff_map]
    exact PadicInt.norm_le_one _

theorem d_integ_map (G : MvPowerSeries (Fin 2) ℤ_[p]) : Integ p (map (padicIntInclusion (p := p)) G) :=
  d_integ_iff_map.2 ⟨G, rfl⟩

theorem d_integ_zero : Integ p 0 := by
  simpa using d_integ_map (p := p) 0
theorem d_integ_one : Integ p 1 := by
  simpa using d_integ_map (p := p) 1
theorem d_integ_add {F G : PadicBivariateSeries p} (hF : Integ p F) (hG : Integ p G) : Integ p (F + G) := by
  obtain ⟨A, rfl⟩ := d_integ_iff_map.1 hF
  obtain ⟨B, rfl⟩ := d_integ_iff_map.1 hG
  rw [← map_add]; exact d_integ_map _
theorem d_integ_neg {F : PadicBivariateSeries p} (hF : Integ p F) : Integ p (-F) := by
  obtain ⟨A, rfl⟩ := d_integ_iff_map.1 hF
  rw [← map_neg]; exact d_integ_map _
theorem d_integ_sub {F G : PadicBivariateSeries p} (hF : Integ p F) (hG : Integ p G) : Integ p (F - G) := by
  rw [sub_eq_add_neg]; exact d_integ_add hF (d_integ_neg hG)
theorem d_integ_mul {F G : PadicBivariateSeries p} (hF : Integ p F) (hG : Integ p G) : Integ p (F * G) := by
  obtain ⟨A, rfl⟩ := d_integ_iff_map.1 hF
  obtain ⟨B, rfl⟩ := d_integ_iff_map.1 hG
  rw [← map_mul]; exact d_integ_map _
theorem d_integ_pow {F : PadicBivariateSeries p} (hF : Integ p F) (n : ℕ) : Integ p (F ^ n) := by
  obtain ⟨A, rfl⟩ := d_integ_iff_map.1 hF
  rw [← map_pow]; exact d_integ_map _
theorem d_integ_C {a : ℚ_[p]} (ha : ‖a‖ ≤ 1) : Integ p (C a) := by
  intro k
  rw [coeff_C]
  split_ifs
  · exact ha
  · rw [norm_zero]; exact zero_le_one
theorem d_integ_X (i : Fin 2) : Integ p (X i : PadicBivariateSeries p) := by
  have := d_integ_map (p := p) (X i)
  rwa [map_X] at this
theorem d_integ_sum {ι : Type*} (s : Finset ι) (F : ι → PadicBivariateSeries p) (h : ∀ i ∈ s, Integ p (F i)) :
    Integ p (∑ i ∈ s, F i) :=
  Finset.sum_induction F (Integ p) (fun _ _ => d_integ_add) d_integ_zero h
theorem d_const_inv {F : PadicBivariateSeries p} (h1 : constantCoeff F = 1) : constantCoeff F⁻¹ = 1 := by
  rw [MvPowerSeries.constantCoeff_inv, h1, inv_one]
theorem d_mul_inv {F : PadicBivariateSeries p} (h1 : constantCoeff F = 1) : F * F⁻¹ = 1 :=
  MvPowerSeries.mul_inv_cancel F (by rw [h1]; exact one_ne_zero)
theorem d_integ_inv {F : PadicBivariateSeries p} (hF : Integ p F) (h1 : constantCoeff F = 1) : Integ p F⁻¹ := by
  obtain ⟨G, rfl⟩ := d_integ_iff_map.1 hF
  have hG : constantCoeff G = ((1 : ℤ_[p]ˣ) : ℤ_[p]) := by
    apply Subtype.ext
    have h2 := h1
    rw [constantCoeff_map] at h2
    exact h2
  have hinv := MvPowerSeries.mul_invOfUnit G 1 hG
  have key : map (padicIntInclusion (p := p)) (invOfUnit G 1) = (map (padicIntInclusion (p := p)) G)⁻¹ := by
    rw [MvPowerSeries.eq_inv_iff_mul_eq_one (by rw [h1]; exact one_ne_zero), ← map_mul,
      mul_comm (invOfUnit G 1) G, hinv, map_one]
  rw [← key]; exact d_integ_map _

theorem d_ord_mono {r s : ℕ} {F : PadicBivariateSeries p} (h : dOrd p s F) (hrs : r ≤ s) : dOrd p r F :=
  fun k hk => h k (by omega)
theorem d_ord_add {r : ℕ} {F G : PadicBivariateSeries p} (hF : dOrd p r F) (hG : dOrd p r G) :
    dOrd p r (F + G) := fun k hk => by rw [map_add, hF k hk, hG k hk, add_zero]
theorem d_ord_sub {r : ℕ} {F G : PadicBivariateSeries p} (hF : dOrd p r F) (hG : dOrd p r G) :
    dOrd p r (F - G) := fun k hk => by rw [map_sub, hF k hk, hG k hk, sub_zero]
theorem d_ord_mul {r s : ℕ} {F G : PadicBivariateSeries p} (hF : dOrd p r F) (hG : dOrd p s G) :
    dOrd p (r + s) (F * G) := by
  classical
  intro k hk
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have h0 : x.1 0 + x.2 0 = k 0 := by rw [← hx, Finsupp.add_apply]
  have h1 : x.1 1 + x.2 1 = k 1 := by rw [← hx, Finsupp.add_apply]
  by_cases h : x.1 0 + x.1 1 < r
  · rw [hF _ h, zero_mul]
  · rw [hG _ (by omega), mul_zero]
theorem d_ord_mul_left {r : ℕ} {F : PadicBivariateSeries p} (G : PadicBivariateSeries p) (hF : dOrd p r F) : dOrd p r (G * F) := by
  have := d_ord_mul (r := 0) (G := F) (F := G) (fun k hk => absurd hk (Nat.not_lt_zero _)) hF
  rwa [zero_add] at this
theorem d_ord_all {F : PadicBivariateSeries p} (h : ∀ r, dOrd p r F) : F = 0 := by
  ext k
  rw [h (k 0 + k 1 + 1) k (by omega), map_zero]
theorem isOneModDegreeTwo_iff_order_sub_one {F : PadicBivariateSeries p} : IsOneModDegreeTwo p F ↔ dOrd p 2 (F - 1) := Iff.rfl

theorem d_pow_norm {c : ℤ_[p]} (hc : ‖c - 1‖ < 1) (m : ℕ) :
    ‖c ^ (p ^ m) - 1‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := by
  have h1 : (p : ℤ_[p]) ∣ c - 1 := (PadicInt.norm_lt_one_iff_dvd _).1 hc
  have h2 := dvd_sub_pow_of_dvd_sub h1 m
  rw [one_pow] at h2
  have h3 : (p : ℤ_[p]) ^ m ∣ c ^ (p ^ m) - 1 := (pow_dvd_pow _ (Nat.le_succ m)).trans h2
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
  exact h3

end TameKummerData
