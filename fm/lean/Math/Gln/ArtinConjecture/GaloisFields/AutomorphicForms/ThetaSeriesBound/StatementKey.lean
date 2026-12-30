import Gln.ArtinConjecture.GaloisFields.Statements.ConditionalForms.Part24
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.SpectralBoundRegularity
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter
open ArtinGalois.AutomorphicHeckeAnalysis.CuspidalModerateGrowthBound (HasTrivialInfiniteComponents IsAlgebraicallyAutomorphic IsSmoothUniformModerateGrowth CuspBd)

section defs
variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ}
structure IsLeftFixedCentreInvariant (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (F : RamanujanSelberg.G k N → ℂ) : Prop where
  linv : ∀ (γ : GL (Fin N) k) g, F (Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) γ * g) = F g
  cen : ∀ z : (RamanujanSelberg.Ad k)ˣ, c z.val = z.val → ∀ g, F (g * RamanujanSelberg.blockScalarDiagonal N z) = F g
def HasFiniteLevel₂ (F : RamanujanSelberg.G k N → ℂ) : Prop :=
  ∃ U : Set (RamanujanSelberg.G k N), IsOpen U ∧ (1 : RamanujanSelberg.G k N) ∈ U ∧ ∀ u ∈ U, HasTrivialInfiniteComponents u → ∀ g, F (g * u) = F g
end defs

def ThetaTranslateInvariance : Prop := ArtinGalois.SliceCentralCharacter.SysCen → ArtinGalois.BaseChangeLemmaOfInputs.ConjStd →
  ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
    ∀ (S : Sys T Tw n gc g κ O) t, ArtinGalois.AutomorphicHeckeAnalysis.Sp.TOk S t → ∀ i, IsLeftFixedCentreInvariant g.c fun z => g.θ (S.Φ i 0) (z * t⁻¹)

def ThF : Prop := ArtinGalois.SliceCentralCharacter.SysCen → ArtinGalois.BaseChangeLemmaOfInputs.ConjStd →
  ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
    ∀ (S : Sys T Tw n gc g κ O) t, ArtinGalois.AutomorphicHeckeAnalysis.Sp.TOk S t → ∀ i, HasFiniteLevel₂ fun z => g.θ (S.Φ i 0) (z * t⁻¹)

def ThG : Prop := ArtinGalois.AutomorphicHeckeAnalysis.Th.ArchReg → ArtinGalois.AutomorphicHeckeAnalysis.Th.RepCnt → ArtinGalois.AutomorphicHeckeAnalysis.Th.CptBd → ArtinGalois.AutomorphicHeckeAnalysis.Sq.ThU → ArtinGalois.SliceCentralCharacter.SysCen →
  ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → ArtinGalois.BaseChangeLemmaOfInputs.In → Tree → SatakeG → ArtinGalois.BaseChangeLemmaOfInputs.FamCount →
  ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
    ∀ (S : Sys T Tw n gc g κ O) t, ArtinGalois.AutomorphicHeckeAnalysis.Sp.TOk S t → ∀ i, IsSmoothUniformModerateGrowth fun z => g.θ (S.Φ i 0) (z * t⁻¹)

theorem spectralBoundOfCompactBound_of_theta_properties (h1 : CuspBd) (h2 : ThetaTranslateInvariance) (h4 : ThF) (h3 : ThG) : ArtinGalois.ConditionalImplications.SpectralBoundOfCompactBound := by
  intro hAR hRC hCB
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Sq.XBd ArtinGalois.AutomorphicHeckeAnalysis.Sq.Bd
  intro hSC hCS hU hCc hIn hTr hSat hFC k _ _ k' L K _ _ hS T gc hB g n O hn
  obtain ⟨κ₁, h₁⟩ := h2 hSC hCS k k' L K hS T gc hB g n O hn
  obtain ⟨κ₂, h₂⟩ := h3 hAR hRC hCB hU hSC hCS hIn hTr hSat hFC k k' L K hS T gc hB g n O hn
  obtain ⟨κ₃, h₃⟩ := hCc hIn hTr hSat hFC k k' L K hS T gc hB g n O hn
  obtain ⟨κ₄, h₄⟩ := h4 hSC hCS k k' L K hS T gc hB g n O hn
  refine ⟨max (max κ₁ κ₄) (max κ₂ κ₃), fun κ hκ Tw hN S t ht i => ?_⟩
  have a1 := h₁ κ (le_of_max_le_left (le_of_max_le_left hκ)) Tw hN S t ht i
  have a4 := h₄ κ (le_of_max_le_right (le_of_max_le_left hκ)) Tw hN S t ht i
  have a2 := h₂ κ (le_of_max_le_left (le_of_max_le_right hκ)) Tw hN S t ht i
  have a3 := h₃ κ (le_of_max_le_right (le_of_max_le_right hκ)) Tw hN S t ht i
  exact h1 k (2 * n + 1) g.c _ (by omega) g.hc ⟨a1.linv, a1.cen, a4⟩ a2 fun r h0 hr μ _ D hD y => a3 r h0 hr μ D hD y
end ArtinGalois.AutomorphicHeckeAnalysis.SpectralBoundRegularity
