import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CentralContraction.CommutingDirection
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Matrix Topology Classical Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData latticeImage Repr IsIsotypicVector)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.HarmonicClassKunneth
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ}

theorem harmonic_contraction_centralDirection {p : ParabolicData S} (hp : Cen p) (w : S.CoefficientSystem δ) (g : Glob G Gf) {M : AutomorphicComparison.Rp Gf}
    {i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)} (hM : AutomorphicCohomology.Harm w g M i) {hr : M.Y →ₗ[ℂ] AutomorphicCohomology.Frm G Gf ι δ}
    (hh : AutomorphicCohomology.HarmonicRepresentatives w g i hr) (L : ArithmeticGroupCohomology.Level ℂ Gf) (Z : Submodule ℂ g.π.E) (hI : g.π.IrrSub Z) {y : M.Y}
    (hZ : ∀ q, i y q ∈ Z) (hiso : LocallySymmetricDeRham.IsIsotypicVector L M y) :
    ∃ y' : M.Y, (∀ q, i y' q ∈ Z) ∧ LocallySymmetricDeRham.IsIsotypicVector L M y' ∧
      hr y' = fun x => (contr p.a ⊗ₖ (1 : Matrix δ δ ℂ)) *ᵥ hr y x := by
  rcases eq_or_ne y 0 with rfl | hy0
  · exact ⟨0, fun q => by simp, fun k => by simp, by funext x; simp⟩
  obtain ⟨hCo, hSm⟩ := (hM.range (i y)).1 (LinearMap.mem_range_self _ y)
  have hcZ : ∀ q, AutomorphicCohomology.ExteriorContractionOperators.op (AutomorphicCohomology.ExteriorContractionOperators.ez p.a)ᵀ (i y) q ∈ Z := fun q => AutomorphicCohomology.ExteriorContractionOperators.op_mem _ (i y) Z hZ q
  have hcS : ∀ q, AutomorphicCohomology.ExteriorContractionOperators.op (AutomorphicCohomology.ExteriorContractionOperators.ez p.a)ᵀ (i y) q ∈ LocalHarmonicAnalysis.OpenFixedVectors g.π g.j2 := fun q =>
    AutomorphicCohomology.ExteriorContractionOperators.op_mem _ (i y) _ (fun q => (hSm q).1) q
  obtain ⟨⟨y', hy'⟩, -⟩ := hM.closed Z hI ⟨y, hy0, hZ⟩ _
    (AutomorphicCohomology.ExteriorContractionOperators.op_Co w _ _ (fun k hk => AutomorphicCohomology.ExteriorContractionOperators.exteriorPower_commute_contraction _ (S.adjointP_orthogonal k hk) p.a (adp_mulVec_a hp hk)) hCo)
    (fun q => ⟨hcZ q, hcS q⟩)
  have he : hr y' = fun x => (contr p.a ⊗ₖ (1 : Matrix δ δ ℂ)) *ᵥ hr y x := by
    refine funext fun x => funext fun q => ?_
    have r := repr_op (AutomorphicCohomology.ExteriorContractionOperators.ez p.a)ᵀ (i y) (hr y) (hh.rep y) q
    rw [← hy'] at r
    rw [contr_eq_cpx_ez_transpose]
    exact congrFun (LocallySymmetricDeRham.ArchimedeanCentralAction.reprUniq (hh.rep y' q) r) x
  refine ⟨y', fun q => by rw [hy']; exact hcZ q, fun k => hh.inj ?_, he⟩
  funext x
  rw [hh.eqv, map_smul, Pi.smul_apply]
  simp only [he]
  rw [← hh.eqv, hiso k, map_smul, Pi.smul_apply, Matrix.mulVec_smul]
end ArtinGaloisProofs.HarmonicClassKunneth
