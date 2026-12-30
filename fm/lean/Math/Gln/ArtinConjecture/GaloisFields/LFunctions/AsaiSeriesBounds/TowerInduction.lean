import Gln.ArtinConjecture.GaloisFields.LFunctions.AsaiSeriesBounds.ChangeOfEulerFactors
set_option autoImplicit false
open NumberField Complex Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_s3a
open ArtinGalois.AsaiFamilyMasses ArtinGalois.PW ArtinGalois.AW DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW.Places

set_option maxHeartbeats 800000 in
theorem towInd : ArtinGaloisProofs.a12_s3a.TowInd := by
  intro ha r C k _ _ k' L K _ _ hS T gc hb Tw Tw' n n' hx e he
  have hq : ∀ v, 2 ≤ (base T).q v := (ha.pl k).1
  obtain ⟨M, hM⟩ := (ha.pl k).2
  obtain ⟨KB, hKB⟩ := (ha.b41 k k' L K hS T gc hb).1 (r + 1)
  set θ := th (r + 1) with hθdef
  have hθ : 0 < θ := by rw [hθdef, th]; positivity
  set K₀ := max KB 0 with hK₀
  have hK0 : 0 ≤ K₀ := le_max_right _ _
  obtain ⟨K₁, hK₁⟩ := hx e he
  set F := (W0 T Tw n gc).S ∪ (W0 T Tw' n' gc).S with hF
  set Z := ∑' p : (base T).P, (if pl p ∈ F then (nm p : ℝ) ^ (-(θ / 4)) else 0) with hZ
  refine ⟨K₁ * Real.exp (2 * (K₀ + K₀ ^ 2) * Z), fun c π hπ z hz1 hz2 => ?_⟩
  have hθeq : -1 / ((((r + 1 : ℕ) : ℝ)) ^ 2 + 1) = -θ := by rw [hθdef, th, neg_div]
  have hxb : ∀ p, ‖(base T).dat π p‖ ≤ K₀ * (nm p : ℝ) ^ (-θ) := fun p =>
    (hKB π p (le_of_eq hπ)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hr : -1 / (((base T).rank π : ℝ) ^ 2 + 1) ≤ -(3 * θ / 4) := by
    rw [hπ, hθeq]; linarith
  have hrel : ∀ p, pl p ∉ F → ((c : ℤ) : ℂ) * mu p * (W0 T Tw' n' gc).dat π p = ((c : ℤ) : ℂ) * mu p * (W0 T Tw n gc).dat π p ∧
      (W0 T Tw' n' gc).dat π p * (W0 T Tw' n' gc).dat π (bar p) = (W0 T Tw n gc).dat π p * (W0 T Tw n gc).dat π (bar p) := by
    intro p hp
    have h1 : pl p ∉ (W0 T Tw n gc).S := fun h => hp (Finset.mem_union_left _ h)
    have h2 : pl p ∉ (W0 T Tw' n' gc).S := fun h => hp (Finset.mem_union_right _ h)
    simp [TowerWithFamilies.dat, off, place_conjugate_prime, h1, h2]
  have hz : -(3 * θ / 4) < (z / 2).re := by
    have : -θ ≤ z.re := by rw [← hθeq]; exact hz1
    simp only [div_ofNat_re]; linarith
  have htr := asc_transfer hq M hM hθ hK0 (ha.as k k' L K hS T gc hb Tw' n' c π).1 (ha.as k k' L K hS T gc hb Tw n c π).1
    hr hr (off_bd _ _ hK0 hxb) (off_bd _ _ hK0 hxb) F hrel (z / 2) hz
  have hEb := (series_fin hq hθ hK0 (off_bd (W0 T Tw' n' gc).S _ hK0 hxb) (off_bd (W0 T Tw n gc).S _ hK0 hxb) F c c).2
    (z / 2) hz.le
  rw [htr, norm_mul, Complex.norm_exp]
  have hex : Real.exp (FinitePlacesExponent F c c ((W0 T Tw' n' gc).dat π) ((W0 T Tw n gc).dat π) (z / 2)).re ≤
      Real.exp (2 * (K₀ + K₀ ^ 2) * Z) :=
    Real.exp_le_exp.mpr ((re_le_norm _).trans hEb)
  have h0 := hK₁ c π hπ z hz1 hz2
  calc ‖AsC (W0 T Tw n gc) c π (z / 2)‖ * Real.exp (FinitePlacesExponent F c c ((W0 T Tw' n' gc).dat π) ((W0 T Tw n gc).dat π) (z / 2)).re
      ≤ (K₁ * ‖z + 1‖ * ((base T).cond π * (1 + ‖z‖)) ^ (C * max (-z.re) 0 + e)) * Real.exp (2 * (K₀ + K₀ ^ 2) * Z) :=
        mul_le_mul h0 hex (Real.exp_pos _).le (le_trans (norm_nonneg _) h0)
    _ = K₁ * Real.exp (2 * (K₀ + K₀ ^ 2) * Z) * ‖z + 1‖ * ((base T).cond π * (1 + ‖z‖)) ^ (C * max (-z.re) 0 + e) := by ring

end ArtinGaloisProofs.a12_s3a
