import Mathlib
import Gln.AnabelianGeometry.Foundations.NumberFields.UnramifiedCharacters.CharacteristicTwoClosure

noncomputable section

namespace PadicSections
namespace G
namespace CharactersAndValuations

open Classical Finset

def InertPlaceCochainProperty : Prop := ∀ (W : Type) [Group W] (π z : W → Z2) (ι : W) (b e : W → Z2),
  (∀ g h, π (g * h) = π g + π h) → (∀ g h, z (g * h) = z g + z h) → π ι = 1 → z ι = 0 →
  (∀ g h, π g = 0 → π h = 0 → dd b g h = 0) → (∀ g h, π g = 0 → π h = 0 → dd e g h = cup z b g h) →
  let sh : (W → Z2) → W → W → Z2 := fun f t g => f ((ι ^ (π (g * t)).val)⁻¹ * g * t)
  let β : W → Z2 := fun g => sh b 1 g + sh b ι g
  ∀ (Dd : Subgroup W) (x : Z2), (∀ g ∈ Dd, z g = 0) → (∃ d ∈ Dd, π d = 1) →
    (∀ g, π g = 0 → g ∈ Dd → e g = x * b g) →
    ∃ ε : Z2, ∀ g ∈ Dd, sh e 1 g + sh e ι g = x * β g ∧ sh e ι g = x * sh b ι g + ε * π g

def SumOfInvariants : Prop := ∀ (W : Subgroup (HE.GK ℚ)) (T : Finset AlgebraicClosurePlace), TwoAdicTraceWeights.IsOpenContainingConjugations W → IsOrbitRepresentativeSet W T →
  ∀ β' z β π : W → Z2, β' ∈ H1 W T → z ∈ H1 W T → β ∈ H1 W T → π ∈ H1 W T →
  ∀ η' η α θ ω : W → Z2, IsLocallyConstant η' → IsLocallyConstant η → IsLocallyConstant α →
    IsLocallyConstant θ → IsLocallyConstant ω → FactorsThroughUnramifiedOff W T η' → FactorsThroughUnramifiedOff W T η → FactorsThroughUnramifiedOff W T α → FactorsThroughUnramifiedOff W T θ →
    FactorsThroughUnramifiedOff W T ω → ∀ x ε : AlgebraicClosurePlace → Z2,
  dd η' = cup β' z → dd η = cup z β → dd α = cup β π → dd θ = cup z α + cup η π →
  dd ω = cup β' η + cup η' β →
  (∀ c ∈ RealPlacesOf T, evL W c π = 0 ∧ evL W c α = 0) →
  (∀ v ∈ T, v.Fn → ¬ v.T2 → ∀ g : D W v, β' g = 0 ∧ η' g = 0) →
  (∀ w ∈ PS T, (∀ g : D W w, η' g = x w * β' g ∧ θ g = x w * α g + ε w * π g) ∧
    iv W w (rs W w (cup β' π)) = 0) →
  ∑ c ∈ RealPlacesOf T, evL W c β' * evL W c θ = ∑ v ∈ T.filter (fun v => v.Fn), iv W v (rs W v (cup ω π))

def Tm : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (RealQuadraticModularity.Fx W)]
  (u : {u : ValuationSubring (HE.Cl ℚ) // u ≠ ⊤}) (g : D W (Sum.inl u)) (ω π : D W (Sum.inl u) → Z2),
  ω ∈ ModTwoCharacters (D W (Sum.inl u)) → π ∈ ModTwoCharacters (D W (Sum.inl u)) → TwoAdicTraceWeights.IsOpenContainingConjugations W → TwoAdicTowerPoints.IsOddPlace u.1 → RealQuadraticModularity.IsFrobeniusAtValuationSubring W g.1.1 u.1 →
  (∀ h ∈ InertiaSet₂ W (Sum.inl u), ω h = 0) →
  iv W (Sum.inl u) (cup ω π) = if ∀ h ∈ InertiaSet₂ W (Sum.inl u), π h = 0 then 0 else ω g

def CharacterMapWordProperty : Prop := ∀ (W : Subgroup (HE.GK ℚ)) (U : Type) [AddCommGroup U] [Module Z2 U] [Module.Finite Z2 U]
  (ch : U →ₗ[Z2] ModTwoCharacters W) (N : ℕ) (Dm : Fin N → Fin N → Module.Dual Z2 U) (e : Module.Dual Z2 U)
  (f : Fin N → Fin N → Module.Dual Z2 U),
  (∀ i j, ∀ z ∈ LinearMap.ker ch, Dm i j z = e z) →
  (∀ i j, ∃ ε : Z2, ∀ z ∈ LinearMap.ker ch, f i j z = ε * e z) →
  ∀ i j, ∃ L : List W, ∀ z, (L.map fun h => Dm i j z + (ch z : W → Z2) h).sum = f i j z

def ModTwoSubspaceMapProperty : Prop := ∀ (N : ℕ) (X X' : Submodule Z2 (Fin N → Z2)) (Y : Type) [AddCommGroup Y] [Module Z2 Y]
  [Module.Finite Z2 Y] (f : X' →ₗ[Z2] X →ₗ[Z2] Y),
  ∃ M : Matrix (Fin N) (Fin N) Y, ∀ b' : X', ∀ b : X, f b' b = ∑ i, ∑ j, (b'.1 j * b.1 i) • M j i

def InertPlaceFirstReduction : Prop := N3 → SumOfInvariants

def InertPlaceAuxiliaryReduction : Prop := N3 → UnramifiedTowerFamily.Q1 → Tm

def InertPlaceSecondReduction : Prop := N3 → UnramifiedTowerFamily.Q1 → HermiteFrobeniusOpenSubgroup → SymmetricFormModTwoProperty → SubspacePairRankProperty → IndexTwoKernelCochainProperty → Tm → EnlargedPlaceSetProperty

def OnOf2 : Prop := N3 → UnramifiedTowerFamily.Q1 → K0 → Bd → DiagonalShiftExists → MatrixPencilClosedFieldProperty → O0 → EnlargedPlaceSetProperty → Up → IndexTwoKernelCochainProperty → InertPlaceCochainProperty → ModTwoCochainProperty → LargeDegreeMatrixProperty → SumOfInvariants → Tm → CharacterMapWordProperty → ModTwoSubspaceMapProperty → AuxiliaryQuadraticStepExists

def FreeProTwoPresentations : Prop :=
  (∀ (ι : Type) [Fintype ι], ∃ (Φ : Type) (_ : Group Φ) (_ : TopologicalSpace Φ) (x : ι → Φ),
    IsPresented 2 Φ x ∅) ∧
  (∀ (ι : Type) [Fintype ι] (Φ : Type) [Group Φ] [TopologicalSpace Φ] (x : ι → Φ), IsPresented 2 Φ x ∅ →
    ∀ (H : Type) [Group H] [TopologicalSpace H], IsProP 2 H → ∀ y : ι → H,
      ∃ π : Φ →* H, Continuous π ∧ ⇑π ∘ x = y) ∧
  ∀ (W : Subgroup (HE.GK ℚ)) (S : Finset AlgebraicClosurePlace), IsOpen (W : Set (HE.GK ℚ)) → IsProP 2 (W ⧸ UnramifiedOffOrbitsKernel W S)

def InertPlaceFinalReduction : Prop := N3 → UnramifiedTowerFamily.Q1 → K0 → MatrixPencilUniformBound → MarkedProTwoPresentation.MarkingAndUniversalMatrices → UniformSubgroupFamilyExists → ReindexedMatrixBound → Tm → FreeProTwoPresentations → RealQuadraticModularity.LA

end CharactersAndValuations
end G
end PadicSections
