import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.Components
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.FractionFieldNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.QuotientRule

namespace AbsoluteGrothendieck.DiscClassDeformation.ComponentNorms
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf MvPowerSeries Filter Topology
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] {m : ℕ} {r : Fin (m + 1) → ℝ}

open Classical in
def exponentRestriction (Q : (Fin (m + 1) →₀ ℕ) → Prop) (f : PS m CC) : PS m CC := fun I => if Q I then coeff I f else 0
def divSPowPart (B : ℕ) (f : PS m CC) : PS m CC := fun I => coeff (Finsupp.single 0 B + I) f

open Classical in
theorem coeff_exponentRestriction (Q : (Fin (m + 1) →₀ ℕ) → Prop) (f : PS m CC) (I : Fin (m + 1) →₀ ℕ) :
    coeff I (exponentRestriction Q f) = if Q I then coeff I f else 0 := rfl
theorem D_coeff (B : ℕ) (f : PS m CC) (I : Fin (m + 1) →₀ ℕ) :
    coeff I (divSPowPart B f) = coeff (Finsupp.single 0 B + I) f := rfl
theorem exponentRestriction_sub (Q : (Fin (m + 1) →₀ ℕ) → Prop) (f g : PS m CC) : exponentRestriction Q (f - g) = exponentRestriction Q f - exponentRestriction Q g := by
  ext I; simp only [map_sub, coeff_exponentRestriction]; split_ifs <;> simp
theorem exponentRestriction_sum (Q : (Fin (m + 1) →₀ ℕ) → Prop) {ι : Type} (s : Finset ι) (f : ι → PS m CC) :
    exponentRestriction Q (∑ a ∈ s, f a) = ∑ a ∈ s, exponentRestriction Q (f a) := by
  ext I; simp only [map_sum, coeff_exponentRestriction]; split_ifs <;> simp
theorem M_M (Q : (Fin (m + 1) →₀ ℕ) → Prop) (f : PS m CC) : exponentRestriction Q (exponentRestriction Q f) = exponentRestriction Q f := by
  ext I; simp only [coeff_exponentRestriction]; split_ifs <;> simp
theorem exponentRestriction_eq_zero_iff (Q : (Fin (m + 1) →₀ ℕ) → Prop) (f : PS m CC) :
    exponentRestriction Q f = 0 ↔ ∀ I, Q I → coeff I f = 0 := by
  refine ⟨fun h0 I hI => ?_, fun h0 => ?_⟩
  · have := congrArg (coeff I) h0
    rwa [coeff_exponentRestriction, if_pos hI, map_zero] at this
  · ext I; rw [coeff_exponentRestriction]; split_ifs with hI
    · simpa using h0 I hI
    · simp
theorem divSPowPart_sub (B : ℕ) (f g : PS m CC) : divSPowPart B (f - g) = divSPowPart B f - divSPowPart B g := by
  ext I; simp only [map_sub, D_coeff]
theorem divSPowPart_add (B : ℕ) (f g : PS m CC) : divSPowPart B (f + g) = divSPowPart B f + divSPowPart B g := by
  ext I; simp only [map_add, D_coeff]
theorem divSPowPart_sum (B : ℕ) {ι : Type} (s : Finset ι) (f : ι → PS m CC) :
    divSPowPart B (∑ a ∈ s, f a) = ∑ a ∈ s, divSPowPart B (f a) := by
  ext I; simp only [map_sum, D_coeff]
theorem divSPowPart_zero_left (f : PS m CC) : divSPowPart 0 f = f := by ext I; simp [D_coeff]
theorem coeff_single_add_X_zero_pow_mul (c : ℕ) (f : PS m CC) (I : Fin (m + 1) →₀ ℕ) :
    coeff (Finsupp.single 0 c + I) (X 0 ^ c * f) = coeff I f := by
  rw [X_pow_eq, coeff_add_monomial_mul, one_mul]
theorem coeff_X_pow_lt (c : ℕ) (f : PS m CC) (I : Fin (m + 1) →₀ ℕ) (hI : I 0 < c) :
    coeff I (X 0 ^ c * f) = 0 := X_pow_dvd_iff.mp (dvd_mul_right _ _) I hI
theorem divSPowPart_add_X_pow_mul (B c : ℕ) (f : PS m CC) : divSPowPart (B + c) (X 0 ^ c * f) = divSPowPart B f := by
  ext I
  rw [D_coeff, D_coeff, add_comm B c, Finsupp.single_add, add_assoc, coeff_single_add_X_zero_pow_mul]
theorem exists_eq_single_zero_add_of_le (c : ℕ) (I : Fin (m + 1) →₀ ℕ) (hI : c ≤ I 0) : ∃ J, I = Finsupp.single 0 c + J :=
  exists_add_of_le (Finsupp.single_le_iff.mpr hI)
theorem eq_exponentRestriction_add_X_pow_mul_divSPowPart (B : ℕ) (f : PS m CC) : f = exponentRestriction (fun I => I 0 < B) f + X 0 ^ B * divSPowPart B f := by
  ext I
  rw [map_add, coeff_exponentRestriction]
  split_ifs with hI
  · rw [coeff_X_pow_lt _ _ _ hI, add_zero]
  · obtain ⟨J, rfl⟩ := exists_eq_single_zero_add_of_le B I (not_lt.mp hI)
    rw [coeff_single_add_X_zero_pow_mul, zero_add, D_coeff]

theorem exponentRestriction_lt_mul_of_degree_zero (φ : (Fin (m + 1) →₀ ℕ) → ℕ) (hφ : ∀ I J, φ (I + J) = φ I + φ J) (n : ℕ) {A : PS m CC}
    (hA : ∀ I, φ I ≠ 0 → coeff I A = 0) (f : PS m CC) :
    exponentRestriction (fun I => φ I < n) (A * f) = A * exponentRestriction (fun I => φ I < n) f := by
  classical
  ext I
  simp only [coeff_exponentRestriction, coeff_mul]
  have key : ∀ q ∈ Finset.HasAntidiagonal.antidiagonal I, coeff q.1 A * (if φ q.2 < n then coeff q.2 f else 0) =
      if φ I < n then coeff q.1 A * coeff q.2 f else 0 := fun q hq => by
    by_cases h1 : φ q.1 = 0
    · have : φ I = φ q.2 := by rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hq, hφ, h1, zero_add]
      rw [this]; split_ifs <;> simp
    · simp [hA _ h1]
  split_ifs with hI
  · exact Finset.sum_congr rfl fun q hq => by have := key q hq; rw [if_pos hI] at this; convert this.symm
  · exact (Finset.sum_eq_zero fun q hq => by have := key q hq; rw [if_neg hI] at this; convert this).symm
theorem M_mul_left (φ : (Fin (m + 1) →₀ ℕ) → ℕ) (hφ : ∀ I J, φ (I + J) = φ I + φ J) (n : ℕ) (A f : PS m CC) :
    exponentRestriction (fun I => φ I < n) (A * f) = exponentRestriction (fun I => φ I < n) (exponentRestriction (fun I => φ I < n) A * f) := by
  classical
  ext I
  simp only [coeff_exponentRestriction, coeff_mul]
  split_ifs with hI
  · refine Finset.sum_congr rfl fun q hq => ?_
    have : φ I = φ q.1 + φ q.2 := by rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hq, hφ]
    rw [if_pos (by omega)]
  · rfl
theorem divSPowPart_mul_of_free_of_s (B : ℕ) {A : PS m CC} (hA : ∀ I : Fin (m + 1) →₀ ℕ, I 0 ≠ 0 → coeff I A = 0) (f : PS m CC) :
    divSPowPart B (A * f) = A * divSPowPart B f := by
  conv_lhs => rw [eq_exponentRestriction_add_X_pow_mul_divSPowPart B f, mul_add, ← exponentRestriction_lt_mul_of_degree_zero (fun I => I 0) (fun _ _ => rfl) B hA, mul_left_comm]
  have e := divSPowPart_add_X_pow_mul 0 B (A * divSPowPart B f)
  rw [zero_add, divSPowPart_zero_left] at e
  rw [divSPowPart_add, e]
  have : divSPowPart B (exponentRestriction (fun I => I 0 < B) (A * f)) = 0 := by
    ext I; rw [D_coeff, coeff_exponentRestriction, if_neg (by simp)]; simp
  rw [this, zero_add]

theorem M_Le (hr : ∀ i, 0 ≤ r i) (Q : (Fin (m + 1) →₀ ℕ) → Prop) {f : PS m CC} {K : ℝ} (hf : HasGaussNormLe r f K) :
    HasGaussNormLe r (exponentRestriction Q f) K := by
  have key : ∀ I : Fin (m + 1) →₀ ℕ, ‖coeff I (exponentRestriction Q f)‖ * ∏ i, r i ^ I i ≤ ‖coeff I f‖ * ∏ i, r i ^ I i :=
    fun I => mul_le_mul_of_nonneg_right (by rw [coeff_exponentRestriction]; split_ifs <;> simp) (prod_pow_multiIndex_nonneg hr I)
  refine ⟨?_, fun I => (key I).trans (hf.2 I)⟩
  have h1 := hf.1
  unfold IsRestricted at h1 ⊢
  simp only [finsupp_prod_pow_eq_prod] at h1 ⊢
  exact squeeze_zero (fun I => mul_nonneg (norm_nonneg _) (prod_pow_multiIndex_nonneg hr I)) key h1
theorem prod_pow_single_zero_add (r : Fin (m + 1) → ℝ) (B : ℕ) (I : Fin (m + 1) →₀ ℕ) :
    ∏ i, r i ^ (Finsupp.single 0 B + I : Fin (m + 1) →₀ ℕ) i = r 0 ^ B * ∏ i, r i ^ I i := by
  rw [prod_pow_multiIndex_add]; congr 1
  rw [Finset.prod_eq_single 0 (fun k _ hk => by simp [hk]) (fun h => absurd (Finset.mem_univ 0) h)]
  simp
theorem D_Le (hr : ∀ i, 0 < r i) (B : ℕ) {f : PS m CC} {K : ℝ} (hf : HasGaussNormLe r f (K * r 0 ^ B)) :
    HasGaussNormLe r (divSPowPart B f) K := by
  have hB : 0 < r 0 ^ B := pow_pos (hr 0) B
  refine ⟨?_, fun I => ?_⟩
  · have h1 := hf.1
    unfold IsRestricted at h1 ⊢
    simp only [finsupp_prod_pow_eq_prod] at h1 ⊢
    have h2 := (h1.comp (add_right_injective (Finsupp.single (0 : Fin (m + 1)) B)).tendsto_cofinite).div_const
      (r 0 ^ B)
    rw [zero_div] at h2
    refine h2.congr fun I => ?_
    simp only [Function.comp_apply, D_coeff]
    rw [prod_pow_single_zero_add]; field_simp
  · have := hf.2 (Finsupp.single 0 B + I)
    rw [prod_pow_single_zero_add] at this
    rw [D_coeff]
    exact le_of_mul_le_mul_right (by linarith) hB

end
end AbsoluteGrothendieck.DiscClassDeformation.ComponentNorms
