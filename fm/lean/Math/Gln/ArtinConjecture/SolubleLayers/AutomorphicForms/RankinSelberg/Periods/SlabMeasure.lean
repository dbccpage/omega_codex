import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.Periods.FixedPoints
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.Periods.Characters
open NumberField MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace ArtinSoluble.X.A12.Per
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding
open ArtinSoluble.X.A12.Norm (above)
variable {k : Fld} [NumberField k] [IsCMField k]

local notation "F" => maximalRealSubfield k

theorem exists_emb_chi (_ : Hyps) (g : GlobalChoices k) : ∃ E : _root_.CMBaseChange.Emb F k, ∀ r, ArtinSoluble.X.A12.Norm.chi (g.Z r) = _root_.CMBaseChange.χa E.δ := by
  obtain ⟨E⟩ := CyclicBaseChange.embAll F k (Algebra.IsQuadraticExtension.finrank_eq_two _ _)
  obtain ⟨a, a0, ha⟩ := ArtinSoluble.X.A12.Norm.exists_chi_eq (g.Z 1)
  have eχ (r) : ArtinSoluble.X.A12.Norm.chi (g.Z r) = _root_.CMBaseChange.χa (Units.mk0 a a0) := AddChar.ext _ _ fun x => by
    refine Eq.trans ?_ (ha x)
    obtain ⟨x, rfl⟩ := RamanujanSelberg.AdelicModelIsomorphism.psi.surjective x
    simp only [ArtinSoluble.X.A12.Norm.chi_psi, g.hψ.1]
  obtain ⟨E', h⟩ := exists_emb_of E (Units.mk0 a a0) fun x => by
    obtain ⟨y, hy⟩ := RamanujanSelberg.AdelicModelIsomorphism.psi.surjective (E.A x)
    rw [← eχ 1, ← hy, ArtinSoluble.X.A12.Norm.chi_psi, g.hψ.1, g.hψ.2 y (((ConjugationFixedPoints.fixed g E).2 y).2 ⟨x, hy.symm⟩)]; rfl
  exact ⟨E', h ▸ eχ⟩

theorem exists_emb (H : Hyps) (g : GlobalChoices k) : ∃ E : _root_.CMBaseChange.Emb F k, ∀ (n : ℕ) (φ : RankinSelbergTheory.G k (n + 1) → ℂ), RankinSelbergTheory.Au φ → ∀ x,
    (g.Z (n + 1)).WhittakerCoefficientAt (fun y => φ (RamanujanSelberg.AdelicModelIsomorphism.e y)) x = RankinSelbergTheory.PartialWhittakerCoefficient (_root_.CMBaseChange.χa E.δ) 1 φ (RamanujanSelberg.AdelicModelIsomorphism.e x) := by
  obtain ⟨E, eχ⟩ := exists_emb_chi H g
  exact ⟨E, fun n φ au x => by rw [← eχ (n + 1)]; exact ArtinSoluble.X.A12.Norm.whittakerCoefficient_eq _ au.inv x⟩

theorem slabPeriod_eq_normOne_period (H : Hyps) {g : GlobalChoices k} (E : _root_.CMBaseChange.Emb F k) {n : ℕ} {d : UnfoldingMeasureData g (n + 1)} (hd : d.IsAdmissibleMeasureData) :
    ∃ (μ : Measure (AutomorphicRepresentationsGL.G1 F (Fin (n + 1)))) (D : Set _) (c : ℂ), μ.IsHaarMeasure ∧ SymplecticTransfer.IsSubgroupFundamentalDomain (AutomorphicRepresentationsGL.Γ1 F (Fin (n + 1))) D μ ∧
      ∀ φ : RankinSelbergTheory.G k (n + 1) → ℂ, RamanujanSelberg.Cb φ → (∀ (t : ℝ) x, φ (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t) * x) = φ x) →
        globalPeriod d (fun y => φ (RamanujanSelberg.AdelicModelIsomorphism.e y)) = c * ∫ x in D, φ (E.ι x.1) ∂μ := by
  obtain ⟨D, -, hD⟩ := RankinSelbergTheory.L2.exists_fd (AutomorphicRepresentationsGL.Γ1 F (Fin (n + 1)))
  obtain ⟨c, -, h⟩ := ConjugationFixedPoints.slabPeriod_eq_const_mul_integral g E hd Measure.haar (hD _)
  exact ⟨Measure.haar, D, c, inferInstance, hD _, fun φ cb => h φ cb.inv⟩

end ArtinSoluble.X.A12.Per
