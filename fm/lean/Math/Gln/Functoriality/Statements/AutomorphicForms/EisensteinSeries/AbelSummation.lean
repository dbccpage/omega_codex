import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.Statement
open scoped Classical
noncomputable section
namespace IsobaricSumTheory
namespace AbelSummationFin

variable {r : ℕ}

def extN (α : Fin r → ℝ) (n : ℕ) : ℝ := if h : n < r then α ⟨n, h⟩ else 0

def diffs (α : Fin r → ℝ) (c : ℝ) (i : Fin r) : ℝ :=
  if h : i.val + 1 < r then α i - α ⟨i.val + 1, h⟩ else c

theorem sum_diffs (α : Fin r → ℝ) (c : ℝ) : ∀ (n : ℕ), n < r →
    ∑ i with i.val < n, diffs α c i = extN α 0 - extN α n := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    have hn' : n < r := by omega
    have hs : (Finset.univ.filter fun i : Fin r => i.val < n + 1) =
        insert (⟨n, hn'⟩ : Fin r) (Finset.univ.filter fun i : Fin r => i.val < n) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [hs, Finset.sum_insert (by simp), ih hn']
    simp only [diffs, extN, hn, hn', dite_true]
    ring

theorem abel (α h : Fin r → ℝ) (c : ℝ) :
    ∑ i, α i * h i = extN α 0 * ∑ i, h i - ∑ i, diffs α c i * tail h i := by
  have key : ∑ i, diffs α c i * tail h i = ∑ j, h j * (extN α 0 - α j) := by
    simp only [tail, Finset.sum_filter, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := sum_diffs α c j.val j.2
    have e : extN α j.val = α j := by simp [extN]
    rw [e] at hj
    rw [← hj, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hij : i < j
    · have hv : i.val < j.val := hij
      simp only [hij, hv, if_true]
      ring
    · have hv : ¬ i.val < j.val := hij
      simp only [hij, hv, if_false]
      ring
  rw [key, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end AbelSummationFin

open AbelSummationFin in
theorem abelSummationBound_holds : AbelSummationBound := by
  intro r ρ x σ₀ hρ
  have hM0 : 0 ≤ ∑ i, |x i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hP0 : 0 ≤ ∑ i, |ρ i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hx : ∀ i, |x i| ≤ ∑ i, |x i| := fun i =>
    Finset.single_le_sum (f := fun i => |x i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
  have hp : ∀ i, |ρ i| ≤ ∑ i, |ρ i| := fun i =>
    Finset.single_le_sum (f := fun i => |ρ i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
  generalize (∑ i, |x i|) = M at hM0 hx
  generalize (∑ i, |ρ i|) = P at hP0 hp
  have hs0 := abs_nonneg σ₀
  refine ⟨|σ₀| + 2 * M, by positivity, fun R => ⟨2 * (M + |R| * P) + |σ₀|, fun t ht1 ht2 => ?_⟩⟩
  have ht0 : 0 ≤ t := by linarith
  have htR : |t| ≤ |R| := by
    rw [abs_of_nonneg ht0]
    exact (ht2.le).trans (le_abs_self R)
  have hRP : 0 ≤ |R| * P := mul_nonneg (abs_nonneg R) hP0
  have hα : ∀ i, |x i + t * ρ i| ≤ M + |R| * P := fun i => by
    refine (abs_add_le _ _).trans (add_le_add (hx i) ?_)
    rw [abs_mul]
    exact mul_le_mul htR (hp i) (abs_nonneg _) (abs_nonneg _)
  refine ⟨extN (fun i => x i + t * ρ i) 0, diffs (fun i => x i + t * ρ i) σ₀, ?_, fun i => ?_,
    fun h => abel (fun i => x i + t * ρ i) h σ₀⟩
  · have : |extN (fun i => x i + t * ρ i) 0| ≤ M + |R| * P := by
      unfold extN
      split_ifs with h0
      · exact hα _
      · simpa using add_nonneg hM0 hRP
    linarith
  · unfold diffs
    split_ifs with h
    · have hlt : ρ ⟨i.val + 1, h⟩ + 1 ≤ ρ i := hρ i ⟨i.val + 1, h⟩ (by
        rw [Fin.lt_def]; simp)
      have h1 := abs_le.mp (hx i)
      have h2 := abs_le.mp (hx ⟨i.val + 1, h⟩)
      have h3 := abs_le.mp (hα i)
      have h4 := abs_le.mp (hα ⟨i.val + 1, h⟩)
      have h5 : t ≤ t * (ρ i - ρ ⟨i.val + 1, h⟩) := by nlinarith
      have h6 := le_abs_self σ₀
      constructor
      · simp only
        nlinarith
      · simp only
        linarith [h3.2, h4.1]
    · refine ⟨le_refl _, ?_⟩
      have h6 := le_abs_self σ₀
      linarith

end IsobaricSumTheory
end
