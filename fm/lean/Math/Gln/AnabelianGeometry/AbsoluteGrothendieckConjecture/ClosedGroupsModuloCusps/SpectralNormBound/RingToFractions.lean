import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SpectralNormBound.NormedFractionField
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SpectralNormBound.DerivationBounds
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SpectralNormBound.DependentEigenvectorFamilies

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.Bd
open Matrix AbsoluteGrothendieck.LeafAlmostInvariantDescent.De

theorem bd_ring (H : C3_Cut) (k : ℕ) (la δ M : ℝ) (hδ : 0 < δ) (hM : 0 < M) : ∃ C : ℝ, ∀ (R : Type) [CommRing R]
    [Nontrivial R] (ν : R → ℝ) (d : R →+ R) (F : Type) [NormedField F] (c : F →+* R) (s : R) (W : Subring R)
    (ι : Type) (Ξ : Finset ι) (b : ι → R) (e : ι → F) (η : ℝ) (A : Matrix (Fin k) (Fin k) R) (q : ℕ)
    (ε : Fin q → Fin k → R) (x : Fin q → F) (a : Fin q → R) (x0 : F) [DecidablePred fun j => x j = x0] (K : ℝ),
    isMulUltrametricNorm ν → (∀ f g, d (f * g) = d f * g + f * d g) → (∀ f, ν (d f) ≤ la * ν f) → (∀ y, ν (c y) = ‖y‖) →
    s ≠ 0 → (∀ i j, ν (A i j) ≤ la * ν s) → (∀ j, ‖x j‖ ≤ la) →
    (∀ j i, s * d (ε j i) + (A *ᵥ ε j) i = c (x j) * s * ε j i) →
    (∀ w ∈ W, d w ∈ W) → (∀ y, c y ∈ W) → (∀ ξ, d (b ξ) = c (e ξ) * b ξ) → (∀ ξ, ν (b ξ) ≤ 1) → η < δ →
    (∀ i j, x i ≠ x j → ∀ ξ, δ ≤ ‖e ξ + (x j - x i)‖) → (∀ w ∈ W, ν (d w) ≤ η * ν w) →
    (∀ f, ∃ u : ι → R, (∀ ξ ∈ Ξ, u ξ ∈ W) ∧ f = ∑ ξ ∈ Ξ, b ξ * u ξ) →
    (∀ w : ι → R, (∀ ξ ∈ Ξ, w ξ ∈ W) → ∀ ξ ∈ Ξ, ν (w ξ) ≤ M * ν (∑ ξ ∈ Ξ, b ξ * w ξ)) →
    (∀ i, ν (∑ j, a j * ε j i) ≤ K) →
    ∀ i, ν (∑ j ∈ Finset.univ.filter (fun j => x j = x0), a j * ε j i) ≤ C * K := by
  obtain ⟨C, hC0, hC⟩ := bd_c3 H k la (δ / M) (div_pos hδ hM)
  refine ⟨C, ?_⟩
  intro R _ _ ν d F _ c s W ι Ξ b e η A q ε x a x0 _ K hν hd hdl hc hs hA hx he hW hcW hb hb1 hη hsep hdW dec cmp
    hK i
  have := noZeroDivisors_of_mulUltrametricNorm hν
  have : IsDomain R := NoZeroDivisors.to_isDomain R
  obtain ⟨Ψ, _, _, j, D, hj, hz, hD, hDj⟩ := bd_frac hν d hd
  have hj0 : ∀ f, j f = 0 → f = 0 := fun f hf => (hν.zero f).1 (by rw [← hj, hf, norm_zero])
  have hs' : j s ≠ 0 := fun h => hs (hj0 s h)
  have hinj : Function.Injective (j.comp c) := (j.comp c).injective
  have key := hC Ψ D (fun i l => j (A i l) / j s) q (fun t i => j (ε t i)) (fun t => j (c (x t))) (fun t => x t = x0)
    hD (fun z => ?_) (fun i l => ?_) (fun t => by rw [hj, hc]; exact hx t) (fun t i => ?_)
    (fun i l h1 h2 => by rw [h1, h2]) (fun i l h1 h2 h3 => h2 (h1 ▸ (hinj h3).symm)) (fun i l hne z => ?_)
    fun t => j (a t)
  · have hK0 : 0 ≤ K := (hν.nn _).trans (hK i)
    have h1 := (norm_le_pi_norm _ i).trans (key.trans (mul_le_mul_of_nonneg_left
      ((pi_norm_le_iff_of_nonneg hK0).2 fun l => le_trans (le_of_eq ?_) (hK l)) hC0))
    · rw [← hj]; simpa using h1
    · rw [← hj]; simp
  · obtain ⟨f, g, hg, rfl⟩ := hz z
    exact (bd_quot hD (fun h => hg (hj0 g h)) (by rw [hDj, hj, hj]; exact hdl f)
      (by rw [hDj, hj, hj]; exact hdl g)).2
  · rw [norm_div, div_le_iff₀ (norm_pos_iff.2 hs'), hj, hj]; exact hA i l
  · have := congrArg j (he t i)
    simp only [Matrix.mulVec, dotProduct, map_add, map_mul, map_sum] at this ⊢
    rw [hDj]
    refine mul_left_cancel₀ hs' ?_
    rw [mul_add, Finset.mul_sum, mul_left_comm, ← mul_assoc, ← this]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by field_simp
  · have h1 := bd_low j hj0 hz hD d hDj W hW Ξ b (fun ξ => c (e ξ)) (c (x l - x i)) (fun _ => hcW _) (hcW _) hb
      (fun ξ => by rw [hj]; exact hb1 ξ) hδ hM.le hη
      (fun ξ => by rw [hj, ← map_add, hc]; exact hsep i l (fun h => hne (by rw [h])) ξ)
      (fun w hw => by rw [hj, hj]; exact hdW w hw) dec
      (fun w hw ξ hξ => by rw [hj, hj]; exact cmp w hw ξ hξ) z
    rw [map_sub, map_sub] at h1
    rw [div_mul_eq_mul_div, div_le_iff₀' hM]
    exact h1

end AbsoluteGrothendieck.ClosedSurfaceClasses.Bd
