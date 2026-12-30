import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SemilinearSubstitution.Part02
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SemilinearSubstitution.TransportedLifts
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SemilinearSubstitution.NearPointDifferences
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SubstitutionOnClasses.DifferenceQuotientCoefficients
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory WeierstrassCurve.Affine
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section U5Uj0
variable {l : ℕ} [Fact l.Prime]

theorem norm_tsum_series_le_one {u : ℤ → ℂ_[l]} (hu : ∀ n, ‖u n‖ ≤ 1) {x : ℂ_[l]} (hx : ‖x‖ < 1) :
    ‖∑' n : ℕ, u n * x ^ n‖ ≤ 1 := by
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg zero_le_one (fun n => ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_one₀ (hu _) (by positivity) (pow_le_one₀ (norm_nonneg _) hx.le)

theorem norm_tsum_series_sub_le_max {u : ℤ → ℂ_[l]} (hu : ∀ n, ‖u n‖ ≤ 1) {x y : ℂ_[l]} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    ‖∑' n : ℕ, u n * x ^ n - ∑' n : ℕ, u n * y ^ n‖ ≤ max ‖x‖ ‖y‖ := by
  have hsx : Summable (fun n : ℕ => u n * x ^ n) := by simpa using summable_shift_mul_pow_of_norm_lt_one hu hx (-1)
  have hsy : Summable (fun n : ℕ => u n * y ^ n) := by simpa using summable_shift_mul_pow_of_norm_lt_one hu hy (-1)
  rw [← hsx.tsum_sub hsy]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (le_max_of_le_left (norm_nonneg x)) (fun n => ?_)
  rw [← mul_sub, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (hu _)).trans ?_
  rcases n with _ | n
  · simp only [pow_zero, sub_self, norm_zero]; exact le_max_of_le_left (norm_nonneg x)
  · refine (lipschitz_norm_pow_sub_pow_le_norm_sub₆ hx.le hy.le _).trans ?_
    exact (ultrametric_norm_sub_le_max₄ _ _).trans le_rfl

theorem norm_symm_apply_of_isometry (σ : Au l) (hσ : Iso σ) : ∀ z, ‖(σ.symm : ℂ_[l] ≃+* ℂ_[l]).toRingHom z‖ = ‖z‖ := by
  intro z
  have := hσ (σ.symm z)
  simp only [RingEquiv.apply_symm_apply] at this
  exact this.symm

theorem norm_apply_of_isometry (σ : Au l) (hσ : Iso σ) : ∀ z, ‖(σ : ℂ_[l] ≃+* ℂ_[l]).toRingHom z‖ = ‖z‖ := fun z => hσ z

theorem norm_param_sub_frobeniusTwistMap_le (φ : ℂ_[l] →+* ℂ_[l]) (hφ : ∀ z, ‖φ z‖ = ‖z‖) (m : ℕ) {ρ η θ : ℝ} (hρ : (l : ℝ)⁻¹ ≤ ρ)
    (hη : ρ ≤ η) (hη1 : η < 1) (hθ1 : θ < 1) {la : ℂ_[l]} (h2 : ‖(2 : ℂ_[l])‖ = 1) (hl : ‖la‖ = 1)
    (hl1 : ‖la - 1‖ = 1) (hlB : ‖la - RingHomPrimePowerMap φ m la‖ ≤ η) {p1 p0 P1 P0 : Pt la} {x1 y1 x0 y0 X1 Y1 X0 Y0 : ℂ_[l]}
    (c1 : HasAffineCoordinates₂ p1 x1 y1) (c0 : HasAffineCoordinates₂ p0 x0 y0) (C1 : HasAffineCoordinates₂ P1 X1 Y1) (C0 : HasAffineCoordinates₂ P0 X0 Y0) (hx1 : ‖x1‖ ≤ 1) (hx0 : ‖x0‖ ≤ 1)
    (hdx : ‖x1 - x0‖ ≤ θ) (hdy : ‖y1 - y0‖ ≤ θ) (eX1 : ‖X1 - RingHomPrimePowerMap φ m x1‖ ≤ η) (eY1 : ‖Y1 - RingHomPrimePowerMap φ m y1‖ ≤ η)
    (eX0 : ‖X0 - RingHomPrimePowerMap φ m x0‖ ≤ η) (eY0 : ‖Y0 - RingHomPrimePowerMap φ m y0‖ ≤ η) :
    ‖tc (P1 - P0) - RingHomPrimePowerMap φ m (tc (p1 - p0))‖ ≤ η := by
  obtain ⟨h1, rfl⟩ := c1
  obtain ⟨h0, rfl⟩ := c0
  obtain ⟨H1, rfl⟩ := C1
  obtain ⟨H0, rfl⟩ := C0
  have hρ0 : 0 ≤ ρ := le_trans (by positivity) hρ
  exact norm_param_sub_near_points_le (nh_frobeniusTwistMap φ hφ m hρ) (isNormContracting_frobeniusTwistMap φ hφ m) hρ0 hη hη1 hθ1 h2 hl hl1 hlB h1 h0 hx1 hx0 hdx hdy H1 H0
    eX1 eY1 eX0 eY0

end U5Uj0
section U5Uj
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {r : ℕ}
  {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F}
  {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {C : PolarGapLaurentChart D ℂ_[l] K}

theorem disc_index_eq_of_push_eq (X : ModelInDiscsAtInfinity M τ C) (s : ConstantPreservingAut₃ Ω F) (he : PreservesIntegralConstants b M.t s.σ) {j j1 : Fin (r + 1)} {z z1 : Ω}
    (hz : ‖b.j z‖ < 1) (hz1 : ‖b.j z1‖ < 1) (hp : HPlace.push s (X.Q j z) = X.Q j1 z1) : j1 = ImageDisc X he j := by
  have h1 : M.PlaceReducesTo₂ (X.Q j z) (X.w j) := (((X.pt j z hz).1 (X.Q j z)).1 rfl).1
  have h2 : M.PlaceReducesTo₂ (X.Q j1 z1) (X.w j1) := (((X.pt j1 z1 hz1).1 (X.Q j1 z1)).1 rfl).1
  have h3 := push_place_over_imageDisc X s he j _ h1
  rw [hp] at h3
  exact disc_eq_of_place_over X _ h3 h2

theorem component_eq_of_valuationRing_comap (X : ModelInDiscsAtInfinity M τ C) (s : ConstantPreservingAut₃ Ω F) (he : PreservesIntegralConstants b M.t s.σ) {i i' : Fin M.n}
    (hV : ∀ z, z ∈ M.V i' ↔ s.σ z ∈ M.V i) (j : Fin (r + 1)) (hj : (X.w (ImageDisc X he j)).1 = i) :
    (X.w j).1 = i' := by
  apply M.ff.2.2.1
  ext a
  constructor
  · intro ha
    have h1 := map_mem_valuationRing_imageDisc X he j a ha
    rw [hj] at h1
    exact (hV a).2 h1
  · intro ha
    have h1 : s.σ a ∈ M.V (X.w (ImageDisc X he j)).1 := by rw [hj]; exact (hV a).1 ha
    exact mem_valuationRing_of_map_mem_imageDisc X he j a h1

end U5Uj
end PadicSections.G.LocalCurveModels
