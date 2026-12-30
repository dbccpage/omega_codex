import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.OrbitSum
import Gln.ArtinConjecture.GaloisFields.Statements.Slices.UniformOrderCentralCharacter
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.OneCut
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces
variable {k : Fld} [NumberField k] [IsCMField k]
def ConjFixedRationalUnipotent (g : GlobalChoices k) (N : ℕ) : Subgroup (RamanujanSelberg.G k N) :=
  AdelicUpperUnipotent k N ⊓ RationalGeneralLinear k N ⊓ (Matrix.GeneralLinearGroup.map g.c.toRingHom).eqLocus (MonoidHom.id _)
def IsConjInvolutive (g : GlobalChoices k) : Prop := ∀ a, g.c (g.c a) = a
def CInvAll : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k), IsConjInvolutive g
def IsNormOneCentreInvariant (g : GlobalChoices k) {N : ℕ} (Φ : RamanujanSelberg.G k N → ℂ) : Prop := ∀ (s : RamanujanSelberg.G k N) (z : kˣ), g.InAdelicSymmetricSpace s →
  z.val * IsCMField.complexConj k z.val = 1 → Φ (RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) * s) = Φ s
def fOne (g : GlobalChoices k) {N : ℕ} (Φ : RamanujanSelberg.G k N → ℂ) (u : AdelicUpperUnipotent k N) : ℂ := Φ (g.act 1 u.1) * ((g.Z N).χ u.1)⁻¹
def IdentityOrbitUnfolding : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (N : ℕ) (Φ : RamanujanSelberg.G k N → ℂ), IsConjInvolutive g → IsNormOneCentreInvariant g Φ → OrbitSumAbsolutelyConverges g Φ →
  ∀ DF, IsFundamentalDomain ((ConjFixedRationalUnipotent g N).subgroupOf (AdelicUpperUnipotent k N)) DF (g.Z N).μU →
    IntegrableOn (fOne g Φ) DF (g.Z N).μU ∧ partI g Φ (part0 g N) = ∫ u in DF, fOne g Φ u ∂(g.Z N).μU
def IdentityOrbitProductDecomposition : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (N : ℕ),
  ∃ DF, IsFundamentalDomain ((ConjFixedRationalUnipotent g N).subgroupOf (AdelicUpperUnipotent k N)) DF (g.Z N).μU ∧ ∀ Φ : RamanujanSelberg.G k N → ℂ,
    IntegrableOn (fOne g Φ) DF (g.Z N).μU → ∫ u in DF, fOne g Φ u ∂(g.Z N).μU = g.H N 0 Φ ab 1
def Reps (g : GlobalChoices k) (N : ℕ) {ι' : Type} (ρ : ι' → AdelicUpperUnipotent k N) : Prop := (∀ i, (ρ i).1 ∈ RationalGeneralLinear k N) ∧
  ∀ γ : AdelicUpperUnipotent k N, γ.1 ∈ RationalGeneralLinear k N → ∃! p : ι' × AdelicUpperUnipotent k N, p.2.1 ∈ ConjFixedRationalUnipotent g N ∧ γ = p.2 * ρ p.1
def IdentityOrbitParametrisation : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (N : ℕ) (Φ : RamanujanSelberg.G k N → ℂ), IsConjInvolutive g → IsNormOneCentreInvariant g Φ →
  ∃ ρ : part0 g N → AdelicUpperUnipotent k N, Reps g N ρ ∧ ∀ s u, Φ (g.act s.1.out.1.1 u.1) * ((g.Z N).χ u.1)⁻¹ = fOne g Φ (ρ s * u)
def UnipotentCosetSumUnfolding : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (N : ℕ) {ι' : Type} (ρ : ι' → AdelicUpperUnipotent k N)
  (f : AdelicUpperUnipotent k N → ℂ), Reps g N ρ → (∀ φ : AdelicUpperUnipotent k N, φ.1 ∈ ConjFixedRationalUnipotent g N → ∀ x, f (φ * x) = f x) →
  (∀ i, AEStronglyMeasurable (fun u => f (ρ i * u)) ((g.Z N).μU.restrict (g.Z N).DU)) →
  (∀ u ∈ (g.Z N).DU, Summable fun i => ‖f (ρ i * u)‖) →
  (∃ h : AdelicUpperUnipotent k N → ℝ, IntegrableOn h (g.Z N).DU (g.Z N).μU ∧ ∀ u ∈ (g.Z N).DU, ∑' i, ‖f (ρ i * u)‖ ≤ h u) →
  ∀ DF, IsFundamentalDomain ((ConjFixedRationalUnipotent g N).subgroupOf (AdelicUpperUnipotent k N)) DF (g.Z N).μU →
    IntegrableOn f DF (g.Z N).μU ∧ ∫ u in (g.Z N).DU, ∑' i, f (ρ i * u) ∂(g.Z N).μU = ∫ u in DF, f u ∂(g.Z N).μU
end ArtinGalois.AutomorphicHeckeAnalysis.OneCut
namespace ArtinGaloisProofs.OrbitalDecomposition
open ArtinGalois.SliceCentralCharacter ArtinGalois.AsaiFamilyMasses ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.AutomorphicHeckeAnalysis.OneCut
theorem one_of (hZ : SysCen) (hCI : CInvAll) (hC : Conv) (hA : IdentityOrbitUnfolding) (hB : IdentityOrbitProductDecomposition) : ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces.One := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces.One ForallGlobalChoices ForallTwistData
  intro k _ _ k' L K _ _ hS T gc hb g n O hn
  obtain ⟨κ1, c1⟩ := hZ k k' L K hS T gc hb g n O hn
  obtain ⟨κ2, c2⟩ := hC k k' L K hS T gc hb g n O hn
  refine ⟨max κ1 κ2, fun κ hκ Tw hN S i μ hμ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hκ
  obtain ⟨DF, hDF, hE⟩ := hB k g (2 * n + 1)
  have hz : IsNormOneCentreInvariant g (S.Φ i μ) := fun s z hs hzz => (c1 κ hκ.1 Tw hN S i).2 μ s z hμ hs hzz
  obtain ⟨hI, hP⟩ := hA k g _ _ (hCI k g) hz (c2 κ hκ.2 Tw hN S i μ hμ) DF hDF
  rw [hP, hE _ hI]
end ArtinGaloisProofs.OrbitalDecomposition
