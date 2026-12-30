import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.PrimeIdealZeta.EulerProductBound
namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.Z
open NumberField IsDedekindDomain Filter Topology
noncomputable section

variable (K : Type) [Field K] [NumberField K]

theorem z_mem_iff_dvd (W : Finset (HeightOneSpectrum (𝓞 K))) (w : HeightOneSpectrum (𝓞 K)) :
    w ∈ W ↔ w.asIdeal ∣ ∏ v ∈ W, v.asIdeal := by
  constructor
  · intro h
    exact Finset.dvd_prod_of_mem _ h
  · intro h
    obtain ⟨v, hv, hd⟩ := (Prime.dvd_finsetProd_iff w.prime _).1 h
    have := (Prime.dvd_prime_iff_associated w.prime v.prime).1 hd
    rw [associated_iff_eq] at this
    rw [HeightOneSpectrum.ext this]
    exact hv

theorem z_prod_le {s : ℝ} (hs : 1 < s) (U : Finset (HeightOneSpectrum (𝓞 K))) :
    ∏ v ∈ U, (1 + (Ideal.absNorm v.asIdeal : ℝ) ^ (-s)) ≤ realDedekindZetaSum K s := by
  classical
  rw [Finset.prod_one_add]
  have hinj : Set.InjOn (fun W : Finset (HeightOneSpectrum (𝓞 K)) ↦ ∏ v ∈ W, v.asIdeal)
      U.powerset := by
    intro W _ W' _ h
    ext w
    rw [z_mem_iff_dvd K W w, z_mem_iff_dvd K W' w]
    simp only at h
    rw [h]
  have hval : ∀ W : Finset (HeightOneSpectrum (𝓞 K)),
      ∏ v ∈ W, (Ideal.absNorm v.asIdeal : ℝ) ^ (-s) =
        (Ideal.absNorm (∏ v ∈ W, v.asIdeal) : ℝ) ^ (-s) := by
    intro W
    rw [map_prod, Nat.cast_prod, Real.finsetProd_rpow _ _ (fun _ _ ↦ by positivity)]
  simp_rw [hval]
  rw [← Finset.sum_image (f := fun I : Ideal (𝓞 K) ↦ (Ideal.absNorm I : ℝ) ^ (-s)) hinj]
  exact z_sum_le K hs _

theorem z_x_le {s : ℝ} (hs : 1 < s) (v : HeightOneSpectrum (𝓞 K)) :
    (Ideal.absNorm v.asIdeal : ℝ) ^ (-s) ≤ 1 / 2 := by
  have h2 : (2 : ℝ) ≤ Ideal.absNorm v.asIdeal := by exact_mod_cast z_two_le K v
  calc (Ideal.absNorm v.asIdeal : ℝ) ^ (-s) ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ = (Ideal.absNorm v.asIdeal : ℝ)⁻¹ := Real.rpow_neg_one _
    _ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) h2

theorem z_sq_le {s : ℝ} (hs : 1 < s) (v : HeightOneSpectrum (𝓞 K)) :
    ((Ideal.absNorm v.asIdeal : ℝ) ^ (-s)) ^ 2 ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (-2 : ℝ) := by
  have h1 : (1 : ℝ) ≤ Ideal.absNorm v.asIdeal :=
    Nat.one_le_cast.2 (by have := z_two_le K v; omega)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le h1 (by push_cast; linarith)

theorem z_log_ge {x : ℝ} (hx : 0 ≤ x) : x - x ^ 2 ≤ Real.log (1 + x) := by
  have h1 : 0 < 1 + x := by linarith
  have := Real.one_sub_inv_le_log_of_pos h1
  have h2 : (1 + x)⁻¹ ≤ 1 - x + x ^ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ h1]
    nlinarith [pow_nonneg hx 3]
  linarith

theorem z_inv_le_exp {x : ℝ} (_hx : 0 ≤ x) (hx2 : x ≤ 1 / 2) :
    (1 - x)⁻¹ ≤ Real.exp (x + 2 * x ^ 2) := by
  have h1 : 0 < 1 - x := by linarith
  have e1 : x / (1 - x) + 1 = (1 - x)⁻¹ := by
    rw [div_add_one h1.ne', show x + (1 - x) = 1 by ring, one_div]
  have e2 : x / (1 - x) ≤ x + 2 * x ^ 2 := by
    rw [div_le_iff₀ h1]
    nlinarith [mul_nonneg (sq_nonneg x) (by linarith : (0 : ℝ) ≤ 1 - 2 * x)]
  rw [← e1]
  exact (Real.add_one_le_exp _).trans (Real.exp_le_exp.2 e2)

theorem z_geom_le {x : ℝ} (hx : 0 ≤ x) (hx2 : x ≤ 1 / 2) (N : ℕ) :
    ∑ k ∈ Finset.range N, x ^ k ≤ Real.exp (x + 2 * x ^ 2) := by
  refine le_trans ?_ (z_inv_le_exp hx hx2)
  rw [← tsum_geometric_of_lt_one hx (by linarith)]
  exact (summable_geometric_of_lt_one hx (by linarith)).sum_le_tsum _
    (fun _ _ ↦ pow_nonneg hx _)

end
end AbsoluteGrothendieck.DegreeOnePrimeRigidity.Z
