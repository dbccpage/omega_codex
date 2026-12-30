import Gln.GaussianModel.RankTwo.Lattices.PrimeSums
import Mathlib.NumberTheory.NumberField.House
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

namespace Grand.Pencil
open Finset NumberField Module IsDedekindDomain
open RankTwoForms.Lattices.PrimeSums (len frame len_nonneg)

variable {K : Type} [Field K] [NumberField K]

theorem house_le_iff {x : K} {r : ℝ} : house x ≤ r ↔ ∀ σ : K →+* ℂ, ‖σ x‖ ≤ r := canonicalEmbedding.norm_le_iff ..

variable (K) in
theorem exists_house_le_len : ∃ H : ℕ, 0 < H ∧ ∀ a : 𝓞 K, house (a : K) ≤ H * len a := by
  obtain ⟨H, l⟩ := exists_nat_ge (∑ i, house ((frame i : 𝓞 K) : K))
  refine ⟨H + 1, H.succ_pos, fun a => house_le_iff.2 fun σ => (RankTwoForms.Lattices.PrimeSums.norm_le (σ.comp (algebraMap (𝓞 K) K)).toAddMonoidHom a).trans ?_⟩
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right ((sum_le_sum fun i _ => norm_embedding_le_house _ σ).trans (l.trans (by simp))) (len_nonneg a)

theorem absNorm_le_house (a : 𝓞 K) : (Ideal.span {a}).absNorm ≤ house (a : K) ^ finrank ℚ K := by
  obtain ⟨σ⟩ : Nonempty (K →+* ℂ) := inferInstance
  have h := norm_norm_le_norm_mul_house_pow (a : K) σ
  have := house_nonneg (a : K)
  grw [norm_embedding_le_house, mul_pow_sub_one finrank_pos.ne', ← Algebra.coe_norm_int] at h
  simpa [Int.norm_eq_abs] using h

theorem eq_zero_of_house {I : Ideal (𝓞 K)} {a} (m : a ∈ I) (l : house (a : K) ^ finrank ℚ K < I.absNorm) : a = 0 := by_contra fun n =>
  l.not_ge ((absNorm_le_house a).trans' (Nat.cast_le.2 (Nat.le_of_dvd (Nat.pos_of_ne_zero (by simpa))
    (Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 m)))))

theorem house_det_le {m : ℕ} {A : Matrix (Fin m) (Fin m) (𝓞 K)} {R : ℝ} (h : ∀ i j, house (A i j : K) ≤ R) : house (A.det : K) ≤ m.factorial * R ^ m :=
  house_le_iff.2 fun σ => by
    have := Matrix.det_le (abv := NormedField.toAbsoluteValue ℂ) (A := (σ.comp (algebraMap (𝓞 K) K)).mapMatrix A) fun i j => house_le_iff.1 (h i j) σ
    rwa [← RingHom.map_det, Fintype.card_fin, nsmul_eq_mul] at this

variable (K) in
theorem exists_prime_near : ∃ D : ℕ, ∀ x : ℕ, 0 < x → ∃ P : Ideal (𝓞 K), P.IsMaximal ∧ x < P.absNorm ∧ P.absNorm ≤ D * x := by
  have fin (x : ℝ) : {v : HeightOneSpectrum (𝓞 K) | v.asIdeal.absNorm ≤ x}.Finite :=
    ((Ideal.finite_setOfPred_absNorm_le ⌊x⌋₊).preimage (f := fun v : HeightOneSpectrum (𝓞 K) => v.asIdeal) fun _ _ _ _ => HeightOneSpectrum.ext).subset
      fun v h => Nat.le_floor (n := v.asIdeal.absNorm) h
  obtain ⟨C, c, h⟩ := RankTwoForms.Lattices.PrimeSums.mertens (K := K) Function.injective_id (by simp) (S := fun x => (fin x).toFinset) (by simp)
  obtain ⟨D, big, one⟩ := (((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop (2 * C)).and (Filter.eventually_ge_atTop 1)).exists
  refine ⟨D, fun x pos => by_contra fun no => ?_⟩
  have ⟨x1, D1⟩ : (1 : ℝ) ≤ x ∧ (1 : ℝ) ≤ D := ⟨mod_cast pos, mod_cast one⟩
  have a := (abs_le.1 (h x x1)).2
  have b := (abs_le.1 (h (D * x) (one_le_mul_of_one_le_of_one_le D1 x1))).1
  have := sum_le_sum_of_subset_of_nonneg (s := (fin (D * x)).toFinset) (t := (fin x).toFinset) (f := fun v => Real.log v.asIdeal.absNorm / v.asIdeal.absNorm)
    (fun v m => (fin x).mem_toFinset.2 ((Nat.cast_le (α := ℝ)).2 <| not_lt.1 fun l => no ⟨v.asIdeal, v.isMaximal, l, by exact_mod_cast ((fin _).mem_toFinset.1 m).out⟩))
    fun _ _ _ => by positivity
  rw [Real.log_mul (by positivity) (by positivity)] at b
  simp only [id, Function.comp_apply] at a b big; linarith

end Grand.Pencil
