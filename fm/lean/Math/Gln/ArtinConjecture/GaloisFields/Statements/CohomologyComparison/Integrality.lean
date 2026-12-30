import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.ExplicitComparisonMap
set_option autoImplicit false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)
def CentralCharacterIntegral : Prop := ∀ (B : Base) (D : Datum B) (φ : RamanujanSelberg.G D.K D.N → ℂ), RamanujanSelberg.IsCuspForm φ → ArtinGalois.Aut.Sph φ →
  HasWt (basic D) φ → ∀ w : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ D.P w → ∀ σw : LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N, ArtinGalois.Aut.Loc w φ σw →
  ∀ (cc : ℕ) (ϖ : (LocalCorrespondence.lf w).Kˣ) (χw : (LocalCorrespondence.lf w).K →*₀ ℂ), 1 ≤ cc → ArtinGalois.CyclicBaseChangeInputs.IsChi cc ϖ χw →
    let vpi : ℝ := 1 / (w.asIdeal.ramificationIdx ℤ : ℝ)
    let s : Fin D.N → ℝ := fun k => -vpi * ∑ᶠ ι : {ι : D.K →+* Ql B.p // Ind ι w}, ((basic D).a (rs D.hFK ι.1) k : ℝ)
    let S : ℕ → ℝ := fun i => ∑ k : Fin D.N with k.val < i, s k
    let vq : ℝ := ArtinGalois.ParahoricJacquetModule.val B.iC ((LocalCorrespondence.lf w).q : ℂ)
    (∀ ω : (LocalCorrespondence.lf w).Kˣ →* ℂˣ, σw.IsCentralCharacter ω → ArtinGalois.ParahoricJacquetModule.val B.iC (ω ϖ : ℂ) = S D.N)
def HeckeEigenvalueIntegral : Prop := ∀ (B : Base) (D : Datum B) (φ : RamanujanSelberg.G D.K D.N → ℂ), RamanujanSelberg.IsCuspForm φ → ArtinGalois.Aut.Sph φ →
  HasWt (basic D) φ → ∀ w : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ D.P w → ∀ σw : LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N, ArtinGalois.Aut.Loc w φ σw →
  ∀ (cc : ℕ) (ϖ : (LocalCorrespondence.lf w).Kˣ) (χw : (LocalCorrespondence.lf w).K →*₀ ℂ), 1 ≤ cc → ArtinGalois.CyclicBaseChangeInputs.IsChi cc ϖ χw →
    let vpi : ℝ := 1 / (w.asIdeal.ramificationIdx ℤ : ℝ)
    let s : Fin D.N → ℝ := fun k => -vpi * ∑ᶠ ι : {ι : D.K →+* Ql B.p // Ind ι w}, ((basic D).a (rs D.hFK ι.1) k : ℝ)
    let S : ℕ → ℝ := fun i => ∑ k : Fin D.N with k.val < i, s k
    let vq : ℝ := ArtinGalois.ParahoricJacquetModule.val B.iC ((LocalCorrespondence.lf w).q : ℂ)
    ∀ (i : ℕ) (v : σw.V) (e : ℂ), 0 < i → i < D.N → v ≠ 0 → v ∈ ArtinGalois.ParahoricJacquetModule.InvertiblePartEigenspace σw (D.N - 1) cc ϖ χw → e ≠ 0 →
      ArtinGalois.ParahoricJacquetModule.GEv (ArtinGalois.ParahoricJacquetModule.hkJ σw (D.N - 1) χw (ArtinGalois.CyclicBaseChangeInputs.lp i ϖ)) e v → vq * (i * (D.N - i) / 2 : ℝ) + S i ≤ ArtinGalois.ParahoricJacquetModule.val B.iC e
def IntegralityOfCentralAndEigenvalue : Prop := CentralCharacterIntegral → HeckeEigenvalueIntegral → CuspFormLocalIntegrality
def CountOpsN : Prop := (∀ {B : Base} (D : Datum B), ArtinGalois.CuspidalCohomologyInputs.P2c D ∧ ArtinGalois.CuspidalCohomologyInputs.BottomDegreeDescription D) → ArtinGalois.ParahoricJacquetModule.OrdinaryEigenspaceLine → ArtinGalois.ParahoricJacquetModule.TwoBlockEigenspaceLine →
  ArtinGalois.CuspidalCohomologyInputs.GenIn → ArtinGalois.CuspidalCohomologyInputs.FlathFactorisationOpenLevel → ArtinGalois.Fam.StrongMultiplicityOneHypothesis → LocalCorrespondence.LLC → PadicComplexComparison → CuspFormLocalIntegrality → CountOps
end ArtinGalois.Fam
