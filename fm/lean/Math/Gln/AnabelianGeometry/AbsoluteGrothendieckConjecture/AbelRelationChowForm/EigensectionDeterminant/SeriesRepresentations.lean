import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.EigensectionDeterminant.CoefficientDerivation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.EigensectionDeterminant.CoefficientRingMaps

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.EigensectionDeterminant
open AbsoluteGrothendieck.L0 PowerSeries Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h : ℕ}

theorem conv_add_of_nonneg {r : ℝ} (hr : 0 ≤ r) {u v : PowerSeries CC} (hu : Conv r u) (hv : Conv r v) :
    Conv r (u + v) := by
  unfold Conv at hu hv ⊢
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) (by simpa using hu.add hv)
  rw [map_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)

theorem conv_sub_of_nonneg {r : ℝ} (hr : 0 ≤ r) {u v : PowerSeries CC} (hu : Conv r u) (hv : Conv r v) :
    Conv r (u - v) := by
  unfold Conv at hu hv ⊢
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) (by simpa using hu.add hv)
  rw [map_sub, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)

theorem map_rep_part_eq_self_of_map_eq_self (φ : CC →+* CC) (hφ : ∀ a, ‖φ a‖ = ‖a‖) {β : (Fin h → ℤ_[p]) → CC} {r : ℝ} (hr : 0 ≤ r)
    {Ξ : Finset (Fin h → ℤ_[p])} (hΞ : ∀ g, Rep β r 0 Ξ g → ∀ a ∈ Ξ, g a = 0) (hβ : ∀ a, φ (β a) = β a)
    {f : PowerSeries CC} {g : (Fin h → ℤ_[p]) → PowerSeries CC} (hR : Rep β r f Ξ g)
    (hf : PowerSeries.map φ f = f) : ∀ a ∈ Ξ, PowerSeries.map φ (g a) = g a := by
  have hR' := rep_map_of_fixes_beta φ hφ hR hβ
  rw [hf] at hR'
  intro a ha
  refine sub_eq_zero.1 (hΞ (fun b => PowerSeries.map φ (g b) - g b) ⟨?_, fun b hb =>
    conv_sub_of_nonneg hr (hR'.2 b hb) (hR.2 b hb)⟩ a ha)
  rw [Finset.sum_congr rfl fun b _ => mul_sub (es (β b)) _ _, Finset.sum_sub_distrib, ← hR'.1, ← hR.1, sub_self]

variable {L : Subfield CC} {D : CC → CC}

theorem coeffwiseMap_sum (hD : isSubfieldDerivation L D) {ι : Type} (s : Finset ι) (u : ι → PowerSeries CC)
    (hu : ∀ i ∈ s, coeffsInSubfield₂ L (u i)) : coeffwiseMap D (∑ i ∈ s, u i) = ∑ i ∈ s, coeffwiseMap D (u i) := by
  ext n
  simp only [coeffwiseMap, coeff_mk, map_sum]
  exact isSubfieldDerivation_map_sum hD s _ fun i hi => hu i hi n

theorem coeffwiseMap_rep (hD : isSubfieldDerivation L D) {K : ℝ} (hK : ∀ a ∈ L, ‖D a‖ ≤ K * ‖a‖) {β : (Fin h → ℤ_[p]) → CC}
    {r : ℝ} (hr : 0 ≤ r) {f : PowerSeries CC} {T : Finset (Fin h → ℤ_[p])} {g : (Fin h → ℤ_[p]) → PowerSeries CC}
    (hR : Rep β r f T g) (hg : ∀ a ∈ T, coeffsInSubfield₂ L (g a)) (hβ : ∀ a ∈ T, β a ∈ L) :
    Rep β r (coeffwiseMap D f) T (fun a => coeffwiseMap D (g a) + X * (C (D (β a)) * g a)) ∧
      ∀ a ∈ T, coeffsInSubfield₂ L (coeffwiseMap D (g a) + X * (C (D (β a)) * g a)) := by
  refine ⟨⟨?_, fun a ha => conv_add_of_nonneg hr (conv_coeffwiseMap_of_bounded hK hr (hg a ha) (hR.2 a ha))
    (conv_X_mul (eigenDet_conv_C_mul _ (hR.2 a ha)))⟩, fun a ha =>
    coeffsInSubfield₂_add (coeffsInSubfield_coeffwiseMap hD (hg a ha))
      (coeffsInSubfield₂_mul coeffsInSubfield₂_X (coeffsInSubfield₂_mul (coeffsInSubfield₂_C (hD.1 _ (hβ a ha))) (hg a ha)))⟩
  rw [hR.1, coeffwiseMap_sum hD _ _ fun a ha => coeffsInSubfield₂_mul (coeffsInSubfield_es (hβ a ha)) (hg a ha)]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [coeffwiseMap_mul hD (coeffsInSubfield_es (hβ a ha)) (hg a ha), coeffwiseMap_es hD (hβ a ha)]
  ring

theorem coeffwiseMap_tau (hD : isSubfieldDerivation L D) {K : ℝ} (hK : ∀ a ∈ L, ‖D a‖ ≤ K * ‖a‖) {β : (Fin h → ℤ_[p]) → CC}
    {r : ℝ} (hr : 0 ≤ r) {ψ : AddChar (Fin h → ℤ_[p]) CC} {f : PowerSeries CC} {T : Finset (Fin h → ℤ_[p])}
    {g : (Fin h → ℤ_[p]) → PowerSeries CC} (hR : Rep β r f T g) (hg : ∀ a ∈ T, coeffsInSubfield₂ L (g a))
    (hβ : ∀ a ∈ T, β a ∈ L) (hψ : ∀ a, ψ a ∈ L) (hψ0 : ∀ a, D (ψ a) = 0) :
    isCharacterTwist β r ψ (coeffwiseMap D f) (coeffwiseMap D (∑ a ∈ T, C (ψ a) * (es (β a) * g a))) := by
  refine ⟨T, _, (coeffwiseMap_rep hD hK hr hR hg hβ).1, ?_⟩
  rw [coeffwiseMap_sum hD _ _ fun a ha =>
    coeffsInSubfield₂_mul (coeffsInSubfield₂_C (hψ a)) (coeffsInSubfield₂_mul (coeffsInSubfield_es (hβ a ha)) (hg a ha))]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [coeffwiseMap_mul hD (coeffsInSubfield₂_C (hψ a)) (coeffsInSubfield₂_mul (coeffsInSubfield_es (hβ a ha)) (hg a ha)), coeffwiseMap_C₂ hD,
    hψ0, map_zero, zero_mul, zero_add, coeffwiseMap_mul hD (coeffsInSubfield_es (hβ a ha)) (hg a ha),
    coeffwiseMap_es hD (hβ a ha)]
  ring

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.EigensectionDeterminant
