import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.CramerRegularPairs
import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.HalvesDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.RankOneLaplace
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂ ArtinAllFields.EF.MC ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open ArtinAllFields.EF.An (HolOn IsPt)
open ArtinAllFields.EF.LocalAtP (OfType IsOrd V2)
open scoped ArtinAllFields.EF.An
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {R : Type} [CommRing R] [IsCNL R] [PComplete p R] {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R}
variable [Algebra (Z2 p) R] {M : Loc.Model 𝔈 u.K}

omit [Fact (7 ≤ p)] [B.Over F.G] [Algebra (Z2 p) R] in
theorem regPair_free {A G : Type} [CommRing A] [IsCNL A] [PComplete p A] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {g : Fin 2 → G}
    (hg : IsFreeFamily p g) (α : Fin 2 → A) (hα : ∀ i, α i - 1 ∈ maximalIdeal A) (v w : (Iwasawa A G)ˣ) :
    RegPair (v.1 * (algebraMap A _ (α 0) * Iwasawa.of A (g 0) - 1)) (w.1 * (algebraMap A _ (α 1) * Iwasawa.of A (g 1) - 1)) := by
  obtain ⟨N, _, Φ, -, hΦ⟩ := hg.exists_powerSeries (maximalIdeal A) (PComplete.mem_maximalIdeal p A) α hα
  refine ⟨mem_nonZeroDivisors_of_injective (f := Φ) Φ.injective ?_, fun x y e => ?_⟩
  · rw [map_mul, hΦ]
    exact mul_mem (IsUnit.mem_nonZeroDivisors (v.isUnit.map Φ)) MvPowerSeries.X_mem_nonzeroDivisors
  · have e' := congrArg Φ e
    simp only [map_mul, hΦ] at e'
    have hd : (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) (Iwasawa A N)) ∣ Φ (w.1 * y) := by
      rw [MvPowerSeries.X_dvd_iff]
      intro m hm
      have h := congrArg (MvPowerSeries.coeff (Finsupp.single 1 1 + m)) e'
      rw [show Φ v.1 * MvPowerSeries.X 0 * Φ x = MvPowerSeries.X 0 * (Φ v.1 * Φ x) by ring,
        show Φ w.1 * MvPowerSeries.X 1 * Φ y = MvPowerSeries.X 1 * (Φ w.1 * Φ y) by ring] at h
      rw [MvPowerSeries.X_def (1 : Fin 2), MvPowerSeries.coeff_add_monomial_mul, one_mul] at h
      rw [map_mul, ← h]
      exact MvPowerSeries.X_dvd_iff.1 (dvd_mul_right _ _) _ (by simp [hm])
    obtain ⟨q, hq⟩ := hd
    refine ⟨((v⁻¹ : (Iwasawa A G)ˣ) : Iwasawa A G) * (w⁻¹ : (Iwasawa A G)ˣ) * Φ.symm q, Φ.injective ?_⟩
    simp only [map_mul, hΦ, AlgEquiv.apply_symm_apply]
    calc Φ y = Φ (w⁻¹ : (Iwasawa A G)ˣ) * Φ (w.1 * y) := by rw [← map_mul, ← mul_assoc, Units.inv_mul, one_mul]
      _ = (Φ v.1 * Φ (v⁻¹ : (Iwasawa A G)ˣ)) * (Φ (w⁻¹ : (Iwasawa A G)ˣ) * (MvPowerSeries.X 0 * q)) := by rw [← map_mul Φ v.1, Units.mul_inv, map_one, one_mul, hq]
      _ = _ := by ring

end ArtinAllFieldsProofs.RankOneLaplace
