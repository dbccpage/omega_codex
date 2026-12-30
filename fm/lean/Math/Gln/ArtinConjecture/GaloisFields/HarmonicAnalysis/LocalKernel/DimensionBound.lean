import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.LocalKernel.Translation
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
set_option autoImplicit false
open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LocalKernelBound

theorem summable_poly_cube_mul_geometric (M : ℕ) (r : ℝ) (hr0 : 0 < r) (hr : r < 1) :
    Summable (fun l : ℕ => ((M : ℝ) * (1 + (l : ℝ)) ^ M) ^ 3 * r ^ l) := by
  have h1 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) (3 * M) (r := r)
    (by rw [Real.norm_eq_abs, abs_of_pos hr0]; exact hr)
  have h2 := (summable_nat_add_iff 1).mpr h1
  have h3 := h2.mul_left ((M : ℝ) ^ 3 * r⁻¹)
  refine h3.congr (fun l => ?_)
  push_cast
  rw [mul_pow, ← pow_mul, pow_succ]
  field_simp
  ring

theorem exists_card_sq_sum_le_rpow (M : ℕ) (ς : ℝ) (hς : 0 < ς) : ∃ K : ℝ, ∀ (q : ℕ), 2 ≤ q → ∀ (d : ℕ) (j : Fin d → ℕ),
    (∀ l, ((Finset.univ.filter (j · = l)).card : ℝ) ≤ M * (1 + (l : ℝ)) ^ M) → ∀ k : ℕ,
    ∑ a, ∑ b, (if k < j a + j b then (q : ℝ) ^ (-(j a : ℝ) * ς / 2) * (q : ℝ) ^ (-(j b : ℝ) * ς / 2) *
      (((Finset.univ.filter (j · = j a)).card : ℝ) * ((Finset.univ.filter (j · = j b)).card : ℝ)) ^ 2 else 0)
      ≤ K * (q : ℝ) ^ (-((k : ℝ) + 1) * ς / 3) := by
  set r : ℝ := (2 : ℝ) ^ (-ς / 6) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set S := ∑' l : ℕ, ((M : ℝ) * (1 + (l : ℝ)) ^ M) ^ 3 * r ^ l with hS
  refine ⟨S ^ 2, fun q hq d j hN k => ?_⟩
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  set Q := (q : ℝ) ^ (-((k : ℝ) + 1) * ς / 3) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set N : ℕ → ℝ := fun l => ((Finset.univ.filter (j · = l)).card : ℝ) with hNdef
  have hrn : ∀ n : ℕ, r ^ n = (2 : ℝ) ^ (-(n : ℝ) * ς / 6) := by
    intro n; rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
  have hw : ∀ a b : Fin d, k < j a + j b →
      (q : ℝ) ^ (-(j a : ℝ) * ς / 2) * (q : ℝ) ^ (-(j b : ℝ) * ς / 2) ≤ Q * (r ^ j a * r ^ j b) := by
    intro a b hk
    have hs : ((k : ℝ) + 1) ≤ (j a : ℝ) + j b := by exact_mod_cast hk
    rw [← Real.rpow_add hq0, ← pow_add, hrn, hQ]
    calc (q : ℝ) ^ (-(j a : ℝ) * ς / 2 + -(j b : ℝ) * ς / 2)
        ≤ (q : ℝ) ^ (-((k : ℝ) + 1) * ς / 3 + (-(((j a + j b : ℕ) : ℝ)) * ς / 6)) := by
          apply Real.rpow_le_rpow_of_exponent_le hq1
          push_cast; nlinarith
      _ = (q : ℝ) ^ (-((k : ℝ) + 1) * ς / 3) * (q : ℝ) ^ (-(((j a + j b : ℕ) : ℝ)) * ς / 6) :=
          Real.rpow_add hq0 _ _
      _ ≤ (q : ℝ) ^ (-((k : ℝ) + 1) * ς / 3) * (2 : ℝ) ^ (-(((j a + j b : ℕ) : ℝ)) * ς / 6) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.rpow_le_rpow_of_nonpos (by norm_num) hq2
          have : (0 : ℝ) ≤ ((j a + j b : ℕ) : ℝ) := Nat.cast_nonneg _
          nlinarith
  have step2 : ∑ a, ∑ b, (if k < j a + j b then (q : ℝ) ^ (-(j a : ℝ) * ς / 2) * (q : ℝ) ^ (-(j b : ℝ) * ς / 2) *
      (N (j a) * N (j b)) ^ 2 else 0) ≤ Q * (∑ a, r ^ j a * N (j a) ^ 2) ^ 2 := by
    rw [sq (∑ a, r ^ j a * N (j a) ^ 2), Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum (fun a _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun b _ => ?_)
    split_ifs with hk
    · have hNN : 0 ≤ (N (j a) * N (j b)) ^ 2 := sq_nonneg _
      calc (q : ℝ) ^ (-(j a : ℝ) * ς / 2) * (q : ℝ) ^ (-(j b : ℝ) * ς / 2) * (N (j a) * N (j b)) ^ 2
          ≤ Q * (r ^ j a * r ^ j b) * (N (j a) * N (j b)) ^ 2 := mul_le_mul_of_nonneg_right (hw a b hk) hNN
        _ = Q * (r ^ j a * N (j a) ^ 2 * (r ^ j b * N (j b) ^ 2)) := by ring
    · have : 0 ≤ r ^ j a * N (j a) ^ 2 * (r ^ j b * N (j b) ^ 2) := by positivity
      exact mul_nonneg hQ0 this
  have step3 : ∑ a, r ^ j a * N (j a) ^ 2 ≤ S := by
    rw [Finset.sum_comp (fun l => r ^ l * N l ^ 2) j]
    calc ∑ l ∈ Finset.univ.image j, (Finset.univ.filter (fun a => j a = l)).card • (r ^ l * N l ^ 2)
        = ∑ l ∈ Finset.univ.image j, N l ^ 3 * r ^ l := by
          refine Finset.sum_congr rfl (fun l _ => ?_)
          rw [nsmul_eq_mul]; simp only [hNdef]; ring
      _ ≤ ∑ l ∈ Finset.univ.image j, ((M : ℝ) * (1 + (l : ℝ)) ^ M) ^ 3 * r ^ l := by
          refine Finset.sum_le_sum (fun l _ => mul_le_mul_of_nonneg_right ?_ (by positivity))
          exact pow_le_pow_left₀ (by positivity) (hN l) 3
      _ ≤ S := Summable.sum_le_tsum _ (fun l _ => by positivity) (summable_poly_cube_mul_geometric M r hr0 hr1)
  have hsum0 : 0 ≤ ∑ a, r ^ j a * N (j a) ^ 2 := Finset.sum_nonneg (fun a _ => by positivity)
  calc _ ≤ Q * (∑ a, r ^ j a * N (j a) ^ 2) ^ 2 := step2
    _ ≤ Q * S ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsum0 step3 2) hQ0
    _ = S ^ 2 * Q := by ring

theorem card_le {G : Type} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] (E : ℕ → Submodule ℂ (G → ℂ)) (hd : ∀ l, Module.Finite ℂ (E l))
    {d : ℕ} (e : Fin d → G → ℂ) (hc : ∀ a, Continuous (e a))
    (hon : ∀ a b, ∫ x, e a x * conj (e b x) ∂μ = if a = b then 1 else 0)
    (j : Fin d → ℕ) (hjE : ∀ a, e a ∈ E (j a)) (l : ℕ) :
    (Finset.univ.filter (j · = l)).card ≤ Module.finrank ℂ (E l) := by
  haveI := hd l
  let v : {a // j a = l} → E l := fun a => ⟨e a, by have h := hjE a.1; rwa [a.2] at h⟩
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i₀
    have h1 : ∀ x, ∑ i, g i * e i.1 x = 0 := by
      intro x
      have := congrArg (fun f : E l => (f : G → ℂ) x) hg
      simpa [v] using this
    have h2 : ∫ x, (∑ i, g i * e i.1 x) * conj (e i₀.1 x) ∂μ = g i₀ := by
      simp_rw [Finset.sum_mul]
      rw [integral_finset_sum]
      · simp_rw [mul_assoc, integral_const_mul, hon]
        simp [Subtype.val_inj]
      · intro i _
        have := hc i.1; have := hc i₀.1
        exact intg μ (by fun_prop)
    rw [← h2]; simp [h1]
  have := hli.fintype_card_le_finrank
  simpa [Fintype.card_subtype] using this

end ArtinGaloisProofs.LocalKernelBound
