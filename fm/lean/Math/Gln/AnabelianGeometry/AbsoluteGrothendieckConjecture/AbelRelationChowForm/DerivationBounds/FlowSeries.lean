import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.SpecificLimits.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.RungeTheorem.TaylorProjector

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.X2
open Finset
noncomputable section
variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]

def x2_ser (D : CC → CC) (t y : CC) (n : ℕ) : CC := t ^ n * D^[n] y / (n.factorial : CC)

def x2_phi (D : CC → CC) (t y : CC) : CC := ∑' n, x2_ser D t y n

section
variable (L : Subfield CC) (D : CC → CC) (hDL : ∀ a ∈ L, D a ∈ L)
  (hadd : ∀ a ∈ L, ∀ b ∈ L, D (a + b) = D a + D b)
  (hmul : ∀ a ∈ L, ∀ b ∈ L, D (a * b) = a * D b + b * D a)
include hDL

theorem x2_iter_mem (n : ℕ) : ∀ y ∈ L, D^[n] y ∈ L := by
  induction n with
  | zero => exact fun y hy => hy
  | succ n ih => exact fun y hy => by rw [Function.iterate_succ_apply']; exact hDL _ (ih y hy)

include hadd
omit hDL in
theorem x2_D_zero : D 0 = 0 := by
  have h := hadd 0 L.zero_mem 0 L.zero_mem
  rw [add_zero] at h
  exact (left_eq_add.mp h)

theorem x2_iter_add (n : ℕ) : ∀ a ∈ L, ∀ b ∈ L, D^[n] (a + b) = D^[n] a + D^[n] b := by
  induction n with
  | zero => exact fun a _ b _ => rfl
  | succ n ih =>
    intro a ha b hb
    simp only [Function.iterate_succ_apply']
    rw [ih a ha b hb, hadd _ (x2_iter_mem L D hDL n a ha) _ (x2_iter_mem L D hDL n b hb)]

omit hDL in
theorem x2_D_sum {ι : Type} (s : Finset ι) (f : ι → CC) (hf : ∀ i ∈ s, f i ∈ L) :
    D (∑ i ∈ s, f i) = ∑ i ∈ s, D (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using x2_D_zero L D hadd
  | insert j s hj ih =>
    rw [sum_insert hj, sum_insert hj, hadd _ (hf j (mem_insert_self j s)) _
      (L.sum_mem fun i hi => hf i (mem_insert_of_mem hi)), ih fun i hi => hf i (mem_insert_of_mem hi)]

omit hDL in
theorem x2_D_nsmul (k : ℕ) (x : CC) (hx : x ∈ L) : D (k • x) = k • D x := by
  induction k with
  | zero => simpa using x2_D_zero L D hadd
  | succ k ih => rw [succ_nsmul, hadd _ (L.nsmul_mem hx k) _ hx, ih, succ_nsmul]

include hmul
theorem x2_iter_mul (n : ℕ) : ∀ a ∈ L, ∀ b ∈ L, D^[n] (a * b) =
    ∑ ij ∈ antidiagonal n, n.choose ij.1 • (D^[ij.1] a * D^[ij.2] b) := by
  have hm : ∀ i, ∀ y ∈ L, D^[i] y ∈ L := fun i => x2_iter_mem L D hDL i
  induction n with
  | zero => intro a _ b _; simp
  | succ n ih =>
    intro a ha b hb
    rw [Function.iterate_succ_apply', ih a ha b hb,
      x2_D_sum L D hadd _ _ (fun ij _ => L.nsmul_mem (L.mul_mem (hm _ a ha) (hm _ b hb)) _),
      Finset.sum_antidiagonal_choose_succ_nsmul (fun i j => D^[i] a * D^[j] b) n, ← sum_add_distrib]
    refine sum_congr rfl fun ij hij => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hij
    rw [x2_D_nsmul L D hadd _ _ (L.mul_mem (hm _ a ha) (hm _ b hb)), hmul _ (hm _ a ha) _ (hm _ b hb),
      ← Nat.choose_symm_of_eq_add hij.symm, smul_add]
    simp only [Function.iterate_succ_apply']
    rw [mul_comm (D^[ij.2] b)]

omit hDL in
theorem x2_D_one : D 1 = 0 := by
  have h := hmul 1 L.one_mem 1 L.one_mem
  rw [one_mul, one_mul] at h
  exact (left_eq_add.mp h)

omit hDL hmul in
theorem x2_iter_zero (n : ℕ) : D^[n] 0 = 0 :=
  Function.iterate_fixed (x2_D_zero L D hadd) n

end

section
variable [CompleteSpace CC] [CharZero CC]

theorem x2_ser_norm {p : ℕ} (hp : p.Prime) (hpK : ‖(p : CC)‖ = (p : ℝ)⁻¹) (D : CC → CC) (t y : CC)
    (n : ℕ) (B : ℝ) (hB : ‖D^[n] y‖ ≤ B) : ‖x2_ser D t y n‖ ≤ (‖t‖ * p) ^ n * B := by
  unfold x2_ser
  have hf := AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem.norm_factorial_ge (K := CC) hp hpK n
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hf0 : (0 : ℝ) < ‖((n.factorial : ℕ) : CC)‖ := lt_of_lt_of_le (by positivity) hf
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  rw [norm_div, norm_mul, norm_pow, div_le_iff₀ hf0]
  calc ‖t‖ ^ n * ‖D^[n] y‖ ≤ ‖t‖ ^ n * B := by gcongr
    _ = (‖t‖ * p) ^ n * B * ((p : ℝ) ^ n)⁻¹ := by
        rw [mul_pow]; field_simp
    _ ≤ (‖t‖ * p) ^ n * B * ‖((n.factorial : ℕ) : CC)‖ := by gcongr

theorem x2_ser_bd {p : ℕ} (hp : p.Prime) (hpK : ‖(p : CC)‖ = (p : ℝ)⁻¹) (D : CC → CC) (t y : CC)
    (Λ C : ℝ) (hC : ∀ n : ℕ, ‖D^[n] y‖ ≤ C * Λ ^ n) (n : ℕ) :
    ‖x2_ser D t y n‖ ≤ C * (‖t‖ * Λ * p) ^ n := by
  refine (x2_ser_norm hp hpK D t y n _ (hC n)).trans (le_of_eq ?_)
  rw [mul_pow, mul_pow, mul_pow]; ring

theorem summable_norm_flowSeries {p : ℕ} (hp : p.Prime) (hpK : ‖(p : CC)‖ = (p : ℝ)⁻¹) (D : CC → CC) (t y : CC)
    (Λ C : ℝ) (hΛ : 0 ≤ Λ) (hρ : ‖t‖ * Λ * p < 1) (hC : ∀ n : ℕ, ‖D^[n] y‖ ≤ C * Λ ^ n) :
    Summable (fun n => ‖x2_ser D t y n‖) := by
  have hp0 : (0 : ℝ) ≤ p := by exact_mod_cast hp.pos.le
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (x2_ser_bd hp hpK D t y Λ C hC)
    ((summable_geometric_of_lt_one (by positivity) hρ).mul_left C)

end
end
end AbsoluteGrothendieck.PointsSpecialisationsForms.X2
