import Gln.Functoriality.SmallRank.LFunctions.DirichletSeriesPositivity.Places
open Finset Filter Topology
namespace TotallyRealAndCMFunctoriality
open DirichletSeriesPositivity

theorem vandermonde_norm_bound {d : ℕ} (ζ : Fin d → ℂ) (hζ : Function.Injective ζ) : ∃ C > 0, ∀ (a : Fin d → ℂ) (j : Fin d),
    ‖a j‖ ≤ C * ∑ i : Fin d, ‖∑ j', ζ j' ^ (i : ℕ) * a j'‖ := by
  set M : Matrix (Fin d) (Fin d) ℂ := (Matrix.vandermonde ζ).transpose with hM
  have hd : IsUnit M.det := by
    rw [hM, Matrix.det_transpose, isUnit_iff_ne_zero]
    exact Matrix.det_vandermonde_ne_zero_iff.2 hζ
  refine ⟨1 + ∑ j, ∑ i, ‖M⁻¹ j i‖, by positivity, fun a j => ?_⟩
  have e : a = M⁻¹.mulVec (M.mulVec a) := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hd, Matrix.one_mulVec]
  have e2 : a j = ∑ i, M⁻¹ j i * ∑ j', ζ j' ^ (i : ℕ) * a j' := by
    refine (congrFun e j).trans ?_
    simp [Matrix.mulVec, dotProduct, hM, Matrix.vandermonde_apply]
  rw [e2, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul]
  gcongr
  have h1 := Finset.single_le_sum (f := fun i => ‖M⁻¹ j i‖) (fun _ _ => norm_nonneg _) (mem_univ i)
  have h2 := Finset.single_le_sum (f := fun j => ∑ i, ‖M⁻¹ j i‖) (fun _ _ => by positivity) (mem_univ j)
  linarith

theorem lower : ∃ c > 0, ∃ R : ℝ, ∀ (t : Multiset ℂ) (r : ℝ), t.card ≤ 5 → DirichletSeriesPositivity.Stable t →
    DirichletSeriesPositivity.IsMaxMod t r → R ≤ r → c * r ^ 4 ≤ ‖DirichletSeriesPositivity.trPow t 1‖ ^ 4 + ‖DirichletSeriesPositivity.trPow t 2‖ ^ 2 := by
  refine ⟨1 / 64, by norm_num, 21, fun t r h1 h2 h3 h => ?_⟩
  have a := traceLower5 _ _ h1 h2 h3 h
  have e : 1 / 64 * r ^ 4 = (r ^ 2 / 8) ^ 2 := by ring
  rw [e]
  rcases le_max_iff.1 a with a | a
  · refine le_add_of_le_of_nonneg ((pow_le_pow_left₀ (by positivity) a 2).trans_eq ?_)
      (by positivity)
    ring
  · exact le_add_of_nonneg_of_le (by positivity) (pow_le_pow_left₀ (by positivity) a 2)
end TotallyRealAndCMFunctoriality
