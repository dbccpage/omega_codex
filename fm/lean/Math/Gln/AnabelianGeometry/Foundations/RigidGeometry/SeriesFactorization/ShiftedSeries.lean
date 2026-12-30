import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.OrthogonalDecomposition
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

section K1
variable {r : ℕ} {S K : Type} [NormedField S] [NormedCommRing K] (L : Lr r S K)

def ShiftedDiscSeries (x : K) (j : Fin (r + 1)) (M : ℕ) : PowerSeries S := PowerSeries.mk fun n : ℕ => L.co x j ((n : ℤ) - M)

theorem laurentRing_ext_coeff {x y : K} (h : ∀ j i, L.co x j i = L.co y j i) : x = y := by
  have h0 : ‖x - y‖ ≤ 0 := (L.nr _ 0 le_rfl).2 fun j i => by rw [map_sub, Pi.sub_apply, Pi.sub_apply, h, sub_self, norm_zero]
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

theorem coeff_mul_eq_sum_Icc₂ (x y : K) (j : Fin (r + 1)) (M M' : ℕ) (hx : ∀ i < -(M : ℤ), L.co x j i = 0)
    (hy : ∀ i < -(M' : ℤ), L.co y j i = 0) (n : ℤ) :
    L.co (x * y) j n = ∑ i ∈ Finset.Icc (-(M : ℤ)) (n + M'), L.co x j i * L.co y j (n - i) := by
  refine (L.mu x y j n).unique (hasSum_sum_of_ne_finset_zero fun i hi => ?_)
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hi
  rcases hi with hi | hi
  · rw [hx i hi, zero_mul]
  · rw [hy (n - i) (by omega), mul_zero]

theorem coeff_mul_eq_zero_of_lt (x y : K) (j : Fin (r + 1)) (M M' : ℕ) (hx : ∀ i < -(M : ℤ), L.co x j i = 0)
    (hy : ∀ i < -(M' : ℤ), L.co y j i = 0) : ∀ n < -((M + M' : ℕ) : ℤ), L.co (x * y) j n = 0 := by
  intro n hn
  rw [coeff_mul_eq_sum_Icc₂ L x y j M M' hx hy n, Finset.Icc_eq_empty (by push_cast at hn; omega), Finset.sum_empty]

theorem shiftedDiscSeries_mul (x y : K) (j : Fin (r + 1)) (M M' : ℕ) (hx : ∀ i < -(M : ℤ), L.co x j i = 0)
    (hy : ∀ i < -(M' : ℤ), L.co y j i = 0) :
    ShiftedDiscSeries L (x * y) j (M + M') = ShiftedDiscSeries L x j M * ShiftedDiscSeries L y j M' := by
  ext k
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
    PowerSeries.coeff a (ShiftedDiscSeries L x j M) * PowerSeries.coeff b (ShiftedDiscSeries L y j M')) k]
  simp only [ShiftedDiscSeries, PowerSeries.coeff_mk]
  rw [coeff_mul_eq_sum_Icc₂ L x y j M M' hx hy]
  have hI : Finset.Icc (-(M : ℤ)) ((k : ℤ) - ((M + M' : ℕ) : ℤ) + M') =
      (Finset.range (k + 1)).image (fun a : ℕ => (a : ℤ) - M) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(i + M).toNat, by push_cast at h2; omega, by omega⟩
    · rintro ⟨a, ha, rfl⟩
      push_cast; omega
  rw [hI, Finset.sum_image (fun a _ b _ h => by simpa using h)]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_range] at ha
  congr 2
  push_cast [Nat.cast_sub (Nat.lt_succ_iff.1 ha)]
  ring_nf
end K1

section K1b
variable {r : ℕ} {S K : Type} [NormedField S] [NormedCommRing K] (L : Lr r S K)

theorem shiftedDiscSeries_add (x y : K) (j : Fin (r + 1)) (M : ℕ) :
    ShiftedDiscSeries L (x + y) j M = ShiftedDiscSeries L x j M + ShiftedDiscSeries L y j M := by
  ext n; simp [ShiftedDiscSeries, map_add]

theorem shiftedDiscSeries_sub (x y : K) (j : Fin (r + 1)) (M : ℕ) :
    ShiftedDiscSeries L (x - y) j M = ShiftedDiscSeries L x j M - ShiftedDiscSeries L y j M := by
  ext n; simp [ShiftedDiscSeries, map_sub]

theorem laurent_coeff_const (s : S) (j : Fin (r + 1)) (i : ℤ) : L.co (L.c s) j i = if i = 0 then s else 0 := L.cs s j i

theorem coeff_const_mul_shifted (s : S) (x : K) (j : Fin (r + 1)) (n : ℤ) : L.co (L.c s * x) j n = s * L.co x j n := by
  refine (L.mu (L.c s) x j n).unique ?_
  convert hasSum_single (f := fun i => L.co (L.c s) j i * L.co x j (n - i)) (0 : ℤ)
    (fun i hi => by rw [L.cs, if_neg hi, zero_mul]) using 1
  rw [L.cs, if_pos rfl, sub_zero]

theorem shiftedSeries_const_mul (s : S) (x : K) (j : Fin (r + 1)) (M : ℕ) :
    ShiftedDiscSeries L (L.c s * x) j M = PowerSeries.C s * ShiftedDiscSeries L x j M := by
  ext n; simp [ShiftedDiscSeries, coeff_const_mul_shifted, PowerSeries.coeff_C_mul]

theorem shiftedDiscSeries_const (s : S) (j : Fin (r + 1)) : ShiftedDiscSeries L (L.c s) j 0 = PowerSeries.C s := by
  ext n; simp only [ShiftedDiscSeries, PowerSeries.coeff_mk, L.cs, PowerSeries.coeff_C]
  rcases n with _ | n
  · simp
  · simp; intro h; omega

theorem shiftedDiscSeries_one (j : Fin (r + 1)) : ShiftedDiscSeries L 1 j 0 = 1 := by
  rw [← map_one L.c, shiftedDiscSeries_const, map_one]
end K1b

section K1c
variable {S : Type} [NormedField S] [IsUltrametricDist S]

theorem norm_coeff_mul_le_one (f g : PowerSeries S) (hf : ∀ n, ‖PowerSeries.coeff n f‖ ≤ 1) (hg : ∀ n, ‖PowerSeries.coeff n g‖ ≤ 1) :
    ∀ n, ‖PowerSeries.coeff n (f * g)‖ ≤ 1 := by
  intro n
  rw [PowerSeries.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun p _ => ?_
  rw [norm_mul]; exact mul_le_one₀ (hf _) (norm_nonneg _) (hg _)

theorem norm_powerSeries_coeff_inv_le_one (f : PowerSeries S) (h0 : ‖PowerSeries.constantCoeff f‖ = 1) (hf : ∀ n, ‖PowerSeries.coeff n f‖ ≤ 1) :
    ∀ n, ‖PowerSeries.coeff n f⁻¹‖ ≤ 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [PowerSeries.coeff_inv]
    split_ifs with hn
    · rw [norm_inv, h0, inv_one]
    · rw [norm_mul, norm_neg, norm_inv, h0, inv_one, one_mul]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun p _ => ?_
      split_ifs with hp
      · rw [norm_mul]; exact mul_le_one₀ (hf _) (norm_nonneg _) (ih _ hp)
      · simp
end K1c
end PadicSections.G.LocalCurveModels
