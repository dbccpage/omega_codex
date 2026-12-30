import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.GaussHyperplaneBound.PencilPolynomial

namespace AbsoluteGrothendieck.CrossedProductTowers.GaussHyperplaneBound
open AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {g n : ℕ}

theorem sum_hyperplane_mul_eq_sum_ap {Ω : Type} [Field Ω] [Algebra ℂ_[p] Ω] (w : Fin g → Fin n → ℂ_[p]) (x : Fin g → Ω)
    (v : Fin n → Ω) : ∑ j, (∑ k, x k * algebraMap ℂ_[p] Ω (w k j)) * v j = ∑ k, x k * ap p (w k) v := by
  simp only [ap, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

theorem sum_mul_hyperplane_eq_sum_ap {Ω : Type} [Field Ω] [Algebra ℂ_[p] Ω] (w : Fin g → Fin n → ℂ_[p]) (x : Fin g → Ω)
    (v : Fin n → Ω) : ∑ j, v j * (∑ k, x k * algebraMap ℂ_[p] Ω (w k j)) = ∑ k, x k * ap p (w k) v := by
  rw [← sum_hyperplane_mul_eq_sum_ap]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem algebraMap_sum_mul_apply {Ω : Type} [Field Ω] [Algebra ℂ_[p] Ω] (w : Fin g → Fin n → ℂ_[p]) (a : Fin g → ℂ_[p])
    (j : Fin n) : algebraMap ℂ_[p] Ω (∑ k, a k * w k j) =
      ∑ k, algebraMap ℂ_[p] Ω (a k) * algebraMap ℂ_[p] Ω (w k j) := by
  simp [map_sum]

theorem pi_norm_comp_of_norm_map {K : Type*} [NormedField K] {m : ℕ} (ι : ℂ_[p] →+* K) (hι : ∀ a, ‖ι a‖ = ‖a‖)
    (v : Fin m → ℂ_[p]) : ‖fun k => ι (v k)‖ = ‖v‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun k => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k => ?_)
  · rw [hι]; exact norm_le_pi_norm v k
  · rw [← hι]; exact norm_le_pi_norm (fun k => ι (v k)) k

theorem norm_sum_theta_mul_le {g : ℕ} (G : GaussField₂ p g) (b : Fin g → G.CC) : ‖∑ k, G.θ k * b k‖ ≤ ‖b‖ := by
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun k _ => ?_
  rw [norm_mul, norm_theta_eq_one, one_mul]; exact norm_le_pi_norm b k

theorem ne_zero_of_linProd_ne_zero {Ω : Type} [Field Ω] {δ : ℕ} {c : Ω} {y : Fin δ → Fin n → Ω} (h : linProd c y ≠ 0) :
    c ≠ 0 ∧ ∀ i, y i ≠ 0 := by
  refine ⟨fun hc => h (by simp [linProd, hc]), fun i hi => h ?_⟩
  simp only [linProd]
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]

end
end AbsoluteGrothendieck.CrossedProductTowers.GaussHyperplaneBound
