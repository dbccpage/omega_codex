import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.Main

namespace AbsoluteGrothendieck.W83.Pr
open AbsoluteGrothendieck.ProPSurfaceGroupDuality Matrix PowerSeries
noncomputable section
variable {K : Type} [Field K] {g n R : ℕ}

theorem rescale_neg_one_C (c : K) : rescale (-1 : K) (C c) = C c := by
  ext k
  rw [coeff_rescale, coeff_C]
  split_ifs with h <;> simp [h]

theorem exists_eq_mul_constantCoeff_rho {ι : Type} [Fintype ι] (D : ι → Fin R → K⟦X⟧) (ρ : ι → K⟦X⟧)
    (h1 : ∀ w : Fin R → K⟦X⟧, ∃ h : ι → K⟦X⟧, ∀ r, w r = ∑ t, h t * D t r)
    (h2 : ∀ h : ι → K⟦X⟧, (∀ r, (0 : Fin R → K⟦X⟧) r = ∑ t, h t * D t r) → ∃ f : K⟦X⟧, h = f • ρ) (k : ι → K)
    (hk : ∀ r, ∑ t, k t * constantCoeff (D t r) = 0) : ∃ c : K, ∀ t, k t = c * constantCoeff (ρ t) := by
  have h3 : ∀ r, ∃ w' : K⟦X⟧, ∑ t, C (k t) * D t r = X * w' := fun r => X_dvd_iff.mpr (by simpa using hk r)
  choose w' hw' using h3
  obtain ⟨h', hh'⟩ := h1 w'
  obtain ⟨f, hf⟩ := h2 (fun t => C (k t) - X * h' t) fun r => by
    simp only [sub_mul, Finset.sum_sub_distrib, hw', hh', Finset.mul_sum, mul_assoc, sub_self, Pi.zero_apply]
  exact ⟨constantCoeff f, fun t => by simpa using congrArg constantCoeff (congrFun hf t)⟩

theorem relG_one : surfaceRelator₄ (1 : Gen g n → Kˣ) = 1 := by simp [surfaceRelator₄]

theorem rho_one_eq_zero : (∀ i, rho (1 : Gen g n → Kˣ) (ga i) = 0) ∧ ∀ i, rho (1 : Gen g n → Kˣ) (gb i) = 0 := by
  classical
  obtain ⟨-, -, -, -, -, h1, -, -, -, h2⟩ := openSubgroupFormulation_holds₃ K g n 1 relG_one
  have h3 : ∀ h' : Gen g n → K, ∑ i : Fin g,
      (rho (1 : Gen g n → Kˣ) (ga i) * h' (gb i) - rho (1 : Gen g n → Kˣ) (gb i) * h' (ga i)) = 0 := fun h' => by
    rw [← h2 rfl, h1]
    simp [bd, dotProduct]
  refine ⟨fun i => ?_, fun i => ?_⟩
  · simpa [Pi.single_apply] using h3 (Pi.single (gb i) 1)
  · simpa [Pi.single_apply] using h3 (Pi.single (ga i) 1)

theorem coeff_one_pairing_eq_zero (u : Gen g n → K⟦X⟧ˣ) (hu : surfaceRelator₄ u = 1) (h0 : ∀ t, constantCoeff (u t : K⟦X⟧) = 1)
    (hi : ∀ t, rescale (-1 : K) (u t : K⟦X⟧) = ((u t)⁻¹ : K⟦X⟧ˣ)) (h h' : Gen g n → K⟦X⟧) (hc : bd u ⬝ᵥ h = 0)
    (ha : ∀ i, constantCoeff (h (ga i)) = 0) (hb : ∀ i, constantCoeff (h (gb i)) = 0) (c : K)
    (hh : ∀ t, constantCoeff (h' t) = c * constantCoeff (rho u t)) :
    coeff 1 (bf u h fun t => rescale (-1 : K) (h' t)) = 0 := by
  have h3 : ∀ t, ∃ k : K⟦X⟧, h' t - C c * rho u t = X * k := fun t => X_dvd_iff.mpr (by simp [hh])
  choose k hk using h3
  have h4 := (leafBaseOverGaussField_holds.1 _ _ (rescale (-1 : K)) g n u u⁻¹ hu hi).1
  have h5 := (leafBaseOverGaussField_holds.1 _ _ (constantCoeff (R := K)) g n u 1 hu h0).2.2
  have h6 : (fun t => rescale (-1 : K) (h' t)) =
      (C c : K⟦X⟧) • rho u⁻¹ - (X : K⟦X⟧) • fun t => rescale (-1 : K) (k t) := funext fun t => by
    rw [eq_add_of_sub_eq (hk t), h4]
    simp only [map_add, map_mul, rescale_neg_one_C, rescale_neg_one_X, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Function.comp_apply]
    ring
  have h7 := (openSubgroupFormulation_holds₃ _ g n u hu).2.2.2.2.2.2.1 h
  rw [hc, neg_zero, bf] at h7
  rw [h6, bf, sub_dotProduct, smul_dotProduct, smul_dotProduct, h7, smul_zero, zero_sub, map_neg, smul_eq_mul,
    coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply, neg_eq_zero]
  have h8 := (openSubgroupFormulation_holds₃ K g n 1 relG_one).2.2.2.2.2.2.2.2.2 rfl (fun t => constantCoeff (h t))
    fun t => constantCoeff (rescale (-1 : K) (k t))
  simp only [ha, hb, zero_mul, sub_self, Finset.sum_const_zero] at h8
  rw [← h8, bf, h5]
  simp [dotProduct, mulVec]

theorem coeff_one_pairing_bilinear {d e : ℕ} (u : Gen g n → K⟦X⟧ˣ) (h : Fin d → Gen g n → K⟦X⟧) (h' : Fin e → Gen g n → K⟦X⟧)
    (la : Fin d → K) (μ : Fin e → K) :
    coeff 1 (bf u (∑ i, (C (la i) : K⟦X⟧) • h i) fun t => rescale (-1 : K) ((∑ k, (C (μ k) : K⟦X⟧) • h' k) t)) =
      ∑ i, ∑ k, la i * μ k * coeff 1 (bf u (h i) fun t => rescale (-1 : K) (h' k t)) := by
  have h1 : (fun t => rescale (-1 : K) ((∑ k, (C (μ k) : K⟦X⟧) • h' k) t)) =
      ∑ k, (C (μ k) : K⟦X⟧) • fun t => rescale (-1 : K) (h' k t) := funext fun t => by
    simp [Finset.sum_apply, rescale_neg_one_C]
  rw [h1]
  simp only [bf, mulVec_sum, mulVec_smul, dotProduct_sum, sum_dotProduct, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, map_sum, coeff_C_mul, Finset.mul_sum, mul_assoc]

end
end AbsoluteGrothendieck.W83.Pr
