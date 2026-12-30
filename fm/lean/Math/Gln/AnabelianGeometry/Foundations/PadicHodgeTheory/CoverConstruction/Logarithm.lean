import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CoverConstruction.ContractingMap
noncomputable section
open Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

section C1lC
variable {K : Type} [NormedCommRing K]

theorem log_add_of_mem_level_one {l : ℕ} (C : Ce K) (hq : C.IsScaledPrimeInvertible l) (L : C.Q → K) (hL : C.Lo l L) {a b : C.Q}
    (ha : a ∈ C.G 1) (hb : b ∈ C.G 1) : L (a + b) = L a + L b := by
  obtain ⟨z, -, hz1, -, rfl⟩ := (mem_filtration_iff_normalForm C 1 zero_le_one _).1 ha
  obtain ⟨w, -, hw1, -, rfl⟩ := (mem_filtration_iff_normalForm C 1 zero_le_one _).1 hb
  have hu := oneUnit_one_add C hz1
  have hv := oneUnit_one_add C hw1
  have huv := oneUnit_mul_oneUnit C hu hv
  rw [← (unitClass_mul_and_eq_iff C _ _ (isUnit_of_oneUnit C hu) (isUnit_of_oneUnit C hv)).1, hL _ huv, hL _ hu, hL _ hv,
    (((padicLogarithm_of_oneUnitNormalForm oneUnitNormalForm_holds) l K C hq).1 _ hu).2.2.2.2 _ hv, map_add]

theorem ce_at_add {l : ℕ} (C : Ce K) (x y : C.Z l) (n : ℕ) : C.at (x + y) n = C.at x n + C.at y n := rfl

theorem ce_at_nsmul {l : ℕ} (C : Ce K) (k : ℕ) (x : C.Z l) (n : ℕ) : C.at (k • x) n = k • C.at x n := by
  induction k with
  | zero => simp [Ce.at]
  | succ k ih => rw [succ_nsmul, ce_at_add, ih, succ_nsmul]

def LogLevelZeroHom {l : ℕ} (C : Ce K) (hq : C.IsScaledPrimeInvertible l) (L : C.Q → K) (hL : C.Lo l L) : C.Z l →+ K where
  toFun y := L (C.at y 0)
  map_zero' := by
    have h0 : (0 : C.Q) ∈ C.G 1 := zero_mem _
    have := log_add_of_mem_level_one C hq L hL h0 h0
    rw [add_zero] at this
    show L (C.at 0 0) = 0
    have e : C.at (0 : C.Z l) 0 = 0 := rfl
    rw [e]; linear_combination -this
  map_add' x y := by
    show L (C.at (x + y) 0) = L (C.at x 0) + L (C.at y 0)
    rw [ce_at_add]; exact log_add_of_mem_level_one C hq L hL (x.1 0).2 (y.1 0).2

theorem logLevelZeroHom_apply {l : ℕ} (C : Ce K) (hq : C.IsScaledPrimeInvertible l) (L : C.Q → K) (hL : C.Lo l L) (y : C.Z l) :
    LogLevelZeroHom C hq L hL y = L (C.at y 0) := rfl

theorem norm_natCast_pow_mul {l : ℕ} (C : Ce K) (hq : C.IsScaledPrimeInvertible l) (m : ℕ) (w : K) : ‖(l : K) ^ m * w‖ = ‖w‖ / (l : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, mul_comm ((l : K) ^ m), mul_assoc, hq.2.2, ih, pow_succ, div_div]


theorem log_eq_of_mem_filtration_one {l : ℕ} (C : Ce K) (L L0 : C.Q → K) (hL : C.Lo l L) (hL0 : C.Lo l L0) {g : C.Q} (hg : g ∈ C.G 1) :
    L g = L0 g := by
  obtain ⟨z, -, hz1, -, rfl⟩ := (mem_filtration_iff_normalForm C 1 zero_le_one _).1 hg
  have hu := oneUnit_one_add C hz1
  rw [hL _ hu, hL0 _ hu]

theorem eq_zero_of_norm_le_div_pow {D : K} {B : ℝ} {l : ℕ} (hl : 1 < l) (h : ∀ m : ℕ, ‖D‖ ≤ B / (l : ℝ) ^ m) : D = 0 := by
  by_contra hne
  have hpos : 0 < ‖D‖ := norm_pos_iff.2 hne
  have hl1 : (1 : ℝ) < l := by exact_mod_cast hl
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (B / ‖D‖) hl1
  have h1 := h m
  rw [le_div_iff₀ (pow_pos (zero_lt_one.trans hl1) m)] at h1
  rw [div_lt_iff₀ hpos] at hm
  linarith [mul_comm ‖D‖ ((l : ℝ) ^ m)]

variable {l : ℕ} [Fact l.Prime]

theorem logLevelZeroHom_natCast_smul (C : Ce K) [Module ℚ_[l] (C.Z l)] (hq : C.IsScaledPrimeInvertible l) (L : C.Q → K) (hL : C.Lo l L)
    (E : ℚ_[l] →+* K) (n : ℕ) (y : C.Z l) :
    LogLevelZeroHom C hq L hL ((n : ℚ_[l]) • y) = E n * LogLevelZeroHom C hq L hL y := by
  rw [Nat.cast_smul_eq_nsmul, map_nsmul, map_natCast, nsmul_eq_mul]

theorem logLevelZeroHom_smul_of_norm_le_one (C : Ce K) [Module ℚ_[l] (C.Z l)] (hmd : C.IsFilteredModule l) (hq : C.IsScaledPrimeInvertible l) (L : C.Q → K) (hL : C.Lo l L)
    (E : ℚ_[l] →+* K) (hE : ∀ d w, ‖d‖ ≤ 1 → ‖E d * w‖ ≤ ‖w‖) (c : ℚ_[l]) (hc : ‖c‖ ≤ 1) (y : C.Z l) :
    LogLevelZeroHom C hq L hL (c • y) = E c * LogLevelZeroHom C hq L hL y := by
  have := C.um.1
  set Λ := LogLevelZeroHom C hq L hL
  have hy : C.at y 0 ∈ C.G 1 := (y.1 0).2
  obtain ⟨z, -, hz1, -, hg⟩ := (mem_filtration_iff_normalForm C 1 zero_le_one _).1 hy
  have hu := oneUnit_one_add C hz1
  have hyt : C.at y 0 ∈ C.G ‖z‖ := by rw [hg]; exact class_mem_of_norm_sub_one_le C hu (by simp)
  obtain ⟨L0, hL0, hb⟩ := ((padicLogarithm_of_oneUnitNormalForm oneUnitNormalForm_holds) l K C hq).2.2
  obtain ⟨_c, M, hM⟩ := hb ‖z‖ hz1
  have hl1 : 1 < l := (Fact.out : l.Prime).one_lt
  apply sub_eq_zero.1
  refine eq_zero_of_norm_le_div_pow (B := max M ‖Λ y‖) hl1 fun m => ?_
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℤ_[l], (c0 : ℚ_[l]) = c := ⟨⟨c, hc⟩, rfl⟩
  obtain ⟨a, ha⟩ := (Ideal.mem_span_singleton' ).1 (PadicInt.appr_spec m c0)
  set N := PadicInt.appr c0 m
  have hc' : c = (N : ℚ_[l]) + ((l ^ m : ℕ) : ℚ_[l]) * (a : ℚ_[l]) := by
    have h2 := congrArg (fun x : ℤ_[l] => (x : ℚ_[l])) ha
    push_cast at h2 ⊢
    rw [← hc0]; linear_combination -h2
  have hsm : c • y = (N : ℚ_[l]) • y + ((l ^ m : ℕ) : ℚ_[l]) • ((a : ℚ_[l]) • y) := by
    rw [← mul_smul, ← add_smul, ← hc']
  have hat : C.at ((a : ℚ_[l]) • y) 0 ∈ C.G ‖z‖ := hmd _ y 0 _ (PadicInt.norm_le_one a) hyt
  have hΛa : ‖Λ ((a : ℚ_[l]) • y)‖ ≤ M := by
    have hG : C.at ((a : ℚ_[l]) • y) 0 ∈ C.G 1 := (((a : ℚ_[l]) • y).1 0).2
    rw [logLevelZeroHom_apply, log_eq_of_mem_filtration_one C L L0 hL hL0 hG]; exact (hM _ hat).1
  have hdiff : Λ (c • y) - E c * Λ y = (l : K) ^ m * (Λ ((a : ℚ_[l]) • y) - E a * Λ y) := by
    rw [hsm, map_add, logLevelZeroHom_natCast_smul C hq L hL E, logLevelZeroHom_natCast_smul C hq L hL E, hc']
    simp only [Λ, map_add, map_mul, Nat.cast_pow, map_pow, map_natCast]
    ring
  rw [hdiff, norm_natCast_pow_mul C hq]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact (ultrametric_norm_sub_le_max₉ C _ _).trans (max_le_max hΛa (hE _ _ (PadicInt.norm_le_one a)))

theorem logLevelZeroHom_smul (C : Ce K) [Module ℚ_[l] (C.Z l)] (hmd : C.IsFilteredModule l) (hq : C.IsScaledPrimeInvertible l) (L : C.Q → K) (hL : C.Lo l L)
    (E : ℚ_[l] →+* K) (hE : ∀ d w, ‖d‖ ≤ 1 → ‖E d * w‖ ≤ ‖w‖) (c : ℚ_[l]) (y : C.Z l) :
    LogLevelZeroHom C hq L hL (c • y) = E c * LogLevelZeroHom C hq L hL y := by
  set Λ := LogLevelZeroHom C hq L hL
  have hl1 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ‖c‖ hl1
  set c' : ℚ_[l] := ((l ^ k : ℕ) : ℚ_[l]) * c
  have hne : ((l ^ k : ℕ) : ℚ_[l]) ≠ 0 := by exact_mod_cast (pow_pos (Fact.out : l.Prime).pos k).ne'
  have hc' : ‖c'‖ ≤ 1 := by
    simp only [c', norm_mul, Nat.cast_pow, norm_pow, Padic.norm_p]
    rw [inv_pow, inv_mul_le_iff₀ (by positivity), mul_one]; exact hk.le
  set w := (((l ^ k : ℕ) : ℚ_[l]))⁻¹ • (c' • y)
  have hw : c • y = w := by
    simp only [w, c', smul_smul, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  have h1 : Λ (c' • y) = ((l ^ k : ℕ) : K) * Λ w := by
    have : c' • y = ((l ^ k : ℕ) : ℚ_[l]) • w := by
      simp only [w, smul_smul, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    rw [this, logLevelZeroHom_natCast_smul C hq L hL E, map_natCast]
  have hEk : E (((l ^ k : ℕ) : ℚ_[l]))⁻¹ * ((l ^ k : ℕ) : K) = 1 := by
    rw [← map_natCast E, ← map_mul, inv_mul_cancel₀ hne, map_one]
  have hcc : c = (((l ^ k : ℕ) : ℚ_[l]))⁻¹ * c' := by simp only [c', ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  rw [hw]
  calc Λ w = E (((l ^ k : ℕ) : ℚ_[l]))⁻¹ * (((l ^ k : ℕ) : K) * Λ w) := by rw [← mul_assoc, hEk, one_mul]
    _ = E (((l ^ k : ℕ) : ℚ_[l]))⁻¹ * (E c' * Λ y) := by rw [← h1, logLevelZeroHom_smul_of_norm_le_one C hmd hq L hL E hE c' hc' y]
    _ = E c * Λ y := by rw [← mul_assoc, ← map_mul, ← hcc]

end C1lC
end PadicSections.G.LocalCurveModels
