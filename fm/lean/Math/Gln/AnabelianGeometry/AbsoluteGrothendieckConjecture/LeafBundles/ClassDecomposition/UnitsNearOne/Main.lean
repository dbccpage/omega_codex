import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.UnitsNearOne.GeometricSeriesInverse
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.HorizontalGeneration.UnitsNearOneStatement

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem polyradius_nonneg (S : W4Base p Cp G) (i : Fin S.g) : 0 ≤ S.rad i := by
  refine Fin.cases ?_ (fun l => ?_) i
  · simp [W4Base.rad]
  · simp [W4Base.rad]

theorem unitOfSmallWeights_holds (S : W4Base p Cp G) : unitOfSmallWeights S := by
  intro f hf h1 hw
  have hfr : IsRestricted S.rad f := (Subring.mem_inf.mp hf).1
  set g : S.PS := 1 - f with hg_def
  have hfg : f = 1 - g := by simp [hg_def]
  have hg0 : constantCoeff g = 0 := by simp [hg_def, h1]
  have hgw : ∀ I, ‖coeff I g‖ * I.prod (S.rad · ^ ·) ≤ 1 / 2 := by
    intro I
    by_cases hI : I = 0
    · subst hI
      rw [coeff_zero_eq_constantCoeff_apply, hg0]
      simp
    · have hc : coeff I g = -coeff I f := by simp [hg_def, coeff_one, hI]
      rw [hc, norm_neg]
      exact hw I hI
  have hgr : IsRestricted S.rad g := by
    have hmem : g ∈ MvPowerSeries.IsRestricted.subring (R := Cp) S.rad :=
      Subring.sub_mem _ (Subring.one_mem _) hfr
    exact hmem
  refine ⟨f⁻¹, Subring.mem_inf.mpr ⟨?_, fun I => Subfield.mem_top _⟩, ?_⟩
  · have h := isRestricted_inv_one_sub S.rad (polyradius_nonneg S) hg0 hgr hgw
    rw [← hfg] at h
    exact h
  · exact MvPowerSeries.inv_mul_cancel f (by rw [h1]; exact one_ne_zero)

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
