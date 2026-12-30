import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.NearbyVarieties.OddOrderPoints
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Conjugates

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Model.Nearby
open Matrix ProP.Family
open ProP.Count (Mat)
open Reduction.Fock (toReal)

variable {ι : ℂ ≃+* ℂ_[2]} {g N : ℕ} {Ω : Mat g ℂ} {σ : ℂ ≃+* ℂ}

theorem torsionPoint_eq_of_congr (hΩ : IsPeriodMatrix Ω) (hN : N ≠ 0) {m m' : Fin (g + g) → ℤ}
    (h : ∀ i, (m i : ZMod (N ^ 2)) = m' i) : torsionPoint Ω N m' = torsionPoint Ω N m := by
  choose n hn using fun i => (ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 (h i)
  ext β
  simp only [torsionPoint, ← thetaGerm_ofReal]
  refine .trans ?_ ((thetaGerm_mem hΩ β).2.2 (fun i => 2 * N * n i) _)
  rw [cocycle, Complex.exp_eq_one_iff.2 ⟨32 * n ⬝ᵥ riemannForm ℤ g *ᵥ m, ?_⟩, one_mul]
  · exact congrArg _ (by ext i; simp [eq_add_of_sub_eq (hn i)]; field)
  simp only [dotProduct, mulVec, map_apply]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by field

theorem exists_common_factor (hΩ : IsPeriodMatrix Ω) (conjugate : IsConjugate σ Ω Ω)
    (h : ∀ N m m' (c : ℂ), Odd N → σ ∘ torsionPoint Ω N m = c • torsionPoint Ω N m' → ∀ i, (m i : ZMod N) = m' i) :
    ∃ c : ℂ, ∀ N m, Odd N → σ ∘ torsionPoint Ω N m = c • torsionPoint Ω N m := by
  obtain ⟨c, hc⟩ := Varieties.exists_matrix_level hΩ hΩ conjugate
  refine ⟨c, fun N m hN => ?_⟩
  have ne := hN.pos.ne'
  obtain ⟨U, hU, -⟩ := hc (N ^ 2) (by positivity)
  have law (m) : σ ∘ torsionPoint Ω (N ^ 2) m = c • torsionPoint Ω (N ^ 2) (U *ᵥ m) := by
    simpa only [mulVec_smul, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_ofNat, torsionPoint] using
      hU ((8 : ℤ) • m)
  have level (m) : torsionPoint Ω (N ^ 2) ((N : ℤ) • m) = torsionPoint Ω N m :=
    congrArg (coord Ω) (by ext; simp; field)
  simpa only [mulVec_smul, level, torsionPoint_eq_of_congr hΩ ne (h _ _ _ c hN.pow (law m))] using law ((N : ℤ) • m)

theorem inertiaActsTrivially (coordinates : CoordinatesExist ι) (generators : GeneratorsAreAlgebraic ι)
    (models : ModelsExist ι) (law : LawIsIntegral ι) (points : ModelsHavePoints ι) (series : ModelsHaveSeries ι) :
    InertiaActsTrivially ι := by
  classical
  intro g Ω hΩ good
  obtain ⟨M, -⟩ := models g Ω hΩ good
  obtain ⟨β₀, ne⟩ : ∃ β, null Ω β ≠ 0 := Function.ne_iff.1 (Varieties.null_ne_zero hΩ)
  obtain ⟨n, s, algebraic, generates⟩ := generators g Ω hΩ good β₀ ne
  refine ⟨.image (fun p : _ × _ => s p.1 p.2 * null Ω β₀) .univ, Finset.forall_mem_image.2 fun _ _ => algebraic _ _,
    fun σ fixes conjugate inertial => ?_⟩
  have expand (i x) : thetaForm Ω (s i) (toComplex x) = ∑ β, s i β * null Ω β₀ * (coord Ω (toReal x) β / null Ω β₀) :=
    (thetaForm_toComplex ..).trans (Finset.sum_congr rfl fun β _ => by field)
  have reduces (x x') (c : ℂ) (h : σ ∘ coord Ω (toReal x) = c • coord Ω (toReal x')) :
      ReducesToZero ι Ω (x - x') := by
    refine (coordinates g Ω hΩ good).difference _ _ generates _ _ (c * null Ω β₀ / σ (null Ω β₀)) fun i => ?_
    have eq : σ (thetaForm Ω (s i) (toComplex x)) = c * null Ω β₀ / σ (null Ω β₀) * thetaForm Ω (s i) (toComplex x') := by
      rw [expand, thetaForm_toComplex, dotProduct, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [map_mul, fixes _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, β))), map_div₀,
        show σ (coord Ω _ β) = c * _ from congrFun h β]
      ring
    rw [← eq, near_symm]
    refine inertial _ ?_ (((generates _).1 (Submodule.subset_span ⟨i, rfl⟩)).2 x)
    rw [expand]
    refine (Subalgebra.algebraicClosure (moduliField Ω) ℂ).sum_mem fun β _ =>
      IsAlgebraic.mul ((algebraic i β).tower_top _) ?_
    simpa using! Varieties.isAlgebraic_coord hΩ x 0 β β₀
  have H := points g Ω M
  exact ⟨fun x x' c h => by simpa using (H.add 0 _ H.zero.1 (reduces x x' c h)).2.1,
    exists_common_factor hΩ conjugate fun N m m' c hN h =>
      label_eq_of_reducesToZero law H (series g Ω M) hN (reduces _ _ c (by simpa only [coord_torsionPointOfLabel] using h))⟩

end MainClauses.AnabelianReciprocity.ProP.Two.Model.Nearby
