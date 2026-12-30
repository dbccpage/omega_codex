import Mathlib
import Gln.AnabelianGeometry.Foundations.NumberFields.UnramifiedCharacters.CharacterRank

noncomputable section

namespace PadicSections
namespace G
namespace CharactersAndValuations

open Classical Finset
open scoped TensorProduct commutatorElement

abbrev kb : Type := AlgebraicClosure Z2

def BaseChangedMatrix {M : Type} [AddCommGroup M] [Module Z2 M] {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : M →ₗ[Z2] Matrix ι ι Z2) (μ : kb ⊗[Z2] M) : Matrix ι ι kb :=
  (matrixEquivTensor ι Z2 kb).symm (LinearMap.baseChange kb A μ)

def CharacterMatrixMapProperty (W : Subgroup (HE.GK ℚ)) (S : Finset AlgebraicClosurePlace) (w₀ : AlgebraicClosurePlace) (C : ℕ)
    (A : HHp W S w₀ →ₗ[Z2] Matrix (RealPlacesOf S) (RealPlacesOf S) Z2) : Prop :=
  ∃ (S' : Finset AlgebraicClosurePlace) (B₁ : Submodule Z2 (W → Z2)) (η : HHp W S w₀ →ₗ[Z2] B₁ →ₗ[Z2] (W → Z2)),
    S ⊆ S' ∧ B₁ ≤ H1 W S ∧ IsOrbitRepresentativeSet W S' ∧ #S' ≤ #S + C ∧
    Module.finrank Z2 (H1 W S) ≤ Module.finrank Z2 B₁ + C ∧
    ∀ (z : HHp W S w₀) (β : B₁), (∀ v ∈ S', v.Fn → ¬ v.T2 → ∀ g : D W v, (β : W → Z2) g = 0) ∧
      IsLocallyConstant (η z β) ∧ FactorsThroughUnramifiedOff W S' (η z β) ∧
      dd (η z β) = cup (z : (W → Z2) × (AlgebraicClosurePlace → Z2)).1 β ∧
      (∀ w ∈ PS S, ∀ g : D W w, η z β g = (z : (W → Z2) × (AlgebraicClosurePlace → Z2)).2 w * (β : W → Z2) g) ∧
      sg W S (η z β) = (A z).mulVec (sg W S β)

def ForallBoundedRankSetting (B₀ : ℕ) (X : Subgroup (HE.GK ℚ) → Finset AlgebraicClosurePlace → AlgebraicClosurePlace → Prop) : Prop :=
  ∀ W S w₀, TwoAdicTraceWeights.IsOpenContainingConjugations W → IsOrbitRepresentativeSet W S → w₀ ∈ PS S → BB W S ≤ B₀ → X W S w₀

def O0 : Prop := (∀ B₀, ∃ C, ForallBoundedRankSetting B₀ fun W S w₀ => ∃ A, CharacterMatrixMapProperty W S w₀ C A) ∧
  ∀ B₀ C, ∃ C', ForallBoundedRankSetting B₀ fun W S w₀ => ∀ A A', CharacterMatrixMapProperty W S w₀ C A → CharacterMatrixMapProperty W S w₀ C A' →
    ∀ μ, (BaseChangedMatrix A μ - BaseChangedMatrix A' μ).rank ≤ C'

def CharacterKernelSubgroup₃ (W : Subgroup (HE.GK ℚ)) (π : W → Z2) : Subgroup (HE.GK ℚ) :=
  Subgroup.closure {g | ∃ h : g ∈ W, π ⟨g, h⟩ = 0}

def IsAuxiliaryQuadraticStep (W : Subgroup (HE.GK ℚ)) (S : Finset AlgebraicClosurePlace) (π : W → Z2) (Λ : Finset AlgebraicClosurePlace) (ι : W) : Prop :=
  π ∈ ModTwoCharacters W ∧ (∀ v ∈ Λ, v.Fn ∧ ¬ v.T2) ∧ IsOrbitRepresentativeSet W (S ∪ Λ) ∧ Disjoint S Λ ∧ π ∈ H1 W (S ∪ Λ) ∧
    sg W S π = 0 ∧ (∀ v ∈ S, v.Fn → (∀ g ∈ InertiaSet₂ W v, π g = 0) ∧ ∃ g : D W v, π g ≠ 0) ∧
    (∀ v ∈ Λ, ∃ g ∈ InertiaSet₂ W v, π g ≠ 0) ∧ (∃ v ∈ Λ, ∃ g ∈ InertiaSet₂ W v, (g : W) = ι) ∧ π ι = 1 ∧
    rho (CharacterKernelSubgroup₃ W π) ≤ rho W

def SU (S : Finset AlgebraicClosurePlace) (ι : HE.GK ℚ) (S₁ : Finset AlgebraicClosurePlace) : Prop :=
  ∀ v, v ∈ S₁ ↔ v ∈ S ∨ ∃ c c' : {c : HE.GK ℚ // TwoAdicTraceWeights.IsComplexConjugation₇ c}, (Sum.inr c : AlgebraicClosurePlace) ∈ S ∧
    v = (Sum.inr c' : AlgebraicClosurePlace) ∧ c'.1 = ι⁻¹ * c.1 * ι

def dg (W : Subgroup (HE.GK ℚ)) : AlgebraicClosurePlace → ℕ
  | .inl u => ((D W (Sum.inl u)).map W.subtype).relIndex (ValuationStabilizer u.1)
  | .inr _ => 1

def RestrictFirstCoordinate (W W' : Subgroup (HE.GK ℚ)) : ((W → Z2) × (AlgebraicClosurePlace → Z2)) →ₗ[Z2] ((W' → Z2) × (AlgebraicClosurePlace → Z2)) :=
  (LinearMap.funLeft Z2 Z2 fun g : W' => if h : g.1 ∈ W then (⟨g.1, h⟩ : W) else 1).prodMap LinearMap.id

def EnlargedPlaceSetProperty : Prop := ∀ B₀, ForallBoundedRankSetting B₀ fun W S _ => ∀ [NumberField (RealQuadraticModularity.Fx W)] (S₂ : Finset AlgebraicClosurePlace), S ⊆ S₂ → IsOrbitRepresentativeSet W S₂ →
  ∃ (π₀ : W → Z2) (Λ₁ : Finset AlgebraicClosurePlace) (φ₀ : W), #Λ₁ ≤ B₀ ∧ (∀ v ∈ Λ₁, v.Fn ∧ ¬ v.T2 ∧ OffOrbits W S₂ v) ∧
    ∀ U : Subgroup W, U.Normal → IsOpen (U : Set W) → UnramifiedOffOrbitsKernel W (S₂ ∪ Λ₁) ≤ U → ∀ δ ∈ commutator W,
      ∃ (u : {u : ValuationSubring (HE.Cl ℚ) // u ≠ ⊤}) (g : W) (π : W → Z2) (ι : W),
        RealQuadraticModularity.IsFrobeniusAtValuationSubring W g.1 u.1 ∧ OffOrbits W (S₂ ∪ Λ₁) (Sum.inl u) ∧ (∃ m, Odd m ∧ g⁻¹ * (φ₀ * δ) ^ m ∈ U) ∧
        IsAuxiliaryQuadraticStep W S π (insert (Sum.inl u) Λ₁) ι ∧ ∀ v ∈ S₂, ∀ x : D W v, π x = π₀ x

def Up : Prop := ∀ B₀ C, ∃ C', ForallBoundedRankSetting B₀ fun W S w₀ => ∀ π Λ ι, IsAuxiliaryQuadraticStep W S π Λ ι → ∀ S₁, SU S ι.1 S₁ →
  TwoAdicTraceWeights.IsOpenContainingConjugations (CharacterKernelSubgroup₃ W π) ∧ IsOrbitRepresentativeSet (CharacterKernelSubgroup₃ W π) S₁ ∧ (∀ w ∈ PS S, dg (CharacterKernelSubgroup₃ W π) w = 2 * dg W w) ∧
  ∃ (h : ∀ z ∈ VanishingClassPairs W S w₀, RestrictFirstCoordinate W (CharacterKernelSubgroup₃ W π) z ∈ VanishingClassPairs (CharacterKernelSubgroup₃ W π) S₁ w₀)
    (h' : ∀ z ∈ HHp W S w₀, RestrictFirstCoordinate W (CharacterKernelSubgroup₃ W π) z ∈ HHp (CharacterKernelSubgroup₃ W π) S₁ w₀),
    Function.Injective ((RestrictFirstCoordinate W (CharacterKernelSubgroup₃ W π)).restrict h) ∧
    ∀ A A', CharacterMatrixMapProperty W S w₀ C A → CharacterMatrixMapProperty (CharacterKernelSubgroup₃ W π) S₁ w₀ C A' →
      ∀ μ, o (BaseChangedMatrix A μ) ≤ o (BaseChangedMatrix A' (LinearMap.baseChange kb ((RestrictFirstCoordinate W (CharacterKernelSubgroup₃ W π)).restrict h') μ)) + C'

def IndexTwoKernelCochainProperty : Prop := ∀ (W : Type) [Group W] (π z : W → Z2) (ι : W) (b e : W → Z2),
  (∀ g h, π (g * h) = π g + π h) → (∀ g h, z (g * h) = z g + z h) → π ι = 1 → z ι = 0 →
  (∀ g h, π g = 0 → π h = 0 → dd b g h = 0) → (∀ g h, π g = 0 → π h = 0 → dd e g h = cup z b g h) →
  let sh : (W → Z2) → W → W → Z2 := fun f t g => f ((ι ^ (π (g * t)).val)⁻¹ * g * t)
  let β : W → Z2 := fun g => sh b 1 g + sh b ι g
  dd β = 0 ∧ dd (sh b ι) = cup β π ∧ dd (fun g => sh e 1 g + sh e ι g) = cup z β ∧
    dd (sh e ι) = cup z (sh b ι) + cup (fun g => sh e 1 g + sh e ι g) π

def ModTwoCochainProperty : Prop := ∀ (W : Type) [Group W] (β' z β η' η ω : W → Z2),
  (∀ g h, β' (g * h) = β' g + β' h) → (∀ g h, z (g * h) = z g + z h) → (∀ g h, β (g * h) = β g + β h) →
  dd η' = cup β' z → dd η = cup z β → dd ω = cup β' η + cup η' β →
  ∀ (c c' h : W) (D D' : Z2), c ^ 2 = 1 → z c = 0 → η c = D * β c → η' c = D * β' c →
    c' ^ 2 = 1 → z c' = 0 → η c' = D' * β c' → η' c' = D' * β' c' →
    let δ := ⁅h * c * h⁻¹, c'⁆
    η δ = 0 ∧ η' δ = 0 ∧ ω δ = (D + D' + z h) * (β' c * β c' + β' c' * β c)

def LargeDegreeMatrixProperty : Prop := ∀ B₀ C C₁ N, ∃ m, ForallBoundedRankSetting B₀ fun W S w₀ => (∀ w ∈ PS S, m ≤ dg W w) →
  ∀ (A : HHp W S w₀ →ₗ[Z2] Matrix (RealPlacesOf S) (RealPlacesOf S) Z2) (U : Submodule Z2 (HHp W S w₀))
    (Dd : U →ₗ[Z2] (RealPlacesOf S → Z2)), CharacterMatrixMapProperty W S w₀ C A → (∀ z : U, (A z - Matrix.diagonal (Dd z)).rank ≤ C₁) →
  ∃ (t : ℕ) (l : Module.Basis (Fin t) Z2 (Module.Dual Z2 U)) (I J : Fin t → Fin N ↪ RealPlacesOf S),
    (∀ j j', Disjoint (Set.range (I j)) (Set.range (J j')) ∧
      (j ≠ j' → Disjoint (Set.range (I j)) (Set.range (I j')) ∧ Disjoint (Set.range (J j)) (Set.range (J j')))) ∧
    ∀ j, ∃ (e : Module.Dual Z2 U) (ε : Z2), ∀ z : U,
      ((z : HHp W S w₀) : (W → Z2) × (AlgebraicClosurePlace → Z2)).1 = 0 →
        l j z = ε * e z ∧ ∀ i i', Dd z (I j i) = Dd z (I j i') ∧ Dd z (I j i) + Dd z (J j i') = e z

def AuxiliaryQuadraticStepExists : Prop := ∀ B₀ C, ∃ C', ∀ n, ∃ m, ForallBoundedRankSetting B₀ fun W S w₀ => (∀ w ∈ PS S, m ≤ dg W w) →
  ∃ π Λ ι, IsAuxiliaryQuadraticStep W S π Λ ι ∧ ∀ S₁, SU S ι.1 S₁ →
    ∃ h' : ∀ z ∈ HHp W S w₀, RestrictFirstCoordinate W (CharacterKernelSubgroup₃ W π) z ∈ HHp (CharacterKernelSubgroup₃ W π) S₁ w₀,
      ∀ A', CharacterMatrixMapProperty (CharacterKernelSubgroup₃ W π) S₁ w₀ C A' → ∀ μ, μ ≠ 0 →
        n ≤ o (BaseChangedMatrix A' (LinearMap.baseChange kb ((RestrictFirstCoordinate W (CharacterKernelSubgroup₃ W π)).restrict h') μ)) + C'

def UniformSubgroupFamilyExists : Prop := ∀ (W : Subgroup (HE.GK ℚ)) (S : Finset AlgebraicClosurePlace), TwoAdicTraceWeights.IsOpenContainingConjugations W → IsOrbitRepresentativeSet W S → ∃ C, ∀ n,
  ∃ (W' : Subgroup (HE.GK ℚ)) (S' : Finset AlgebraicClosurePlace) (w₀ : AlgebraicClosurePlace)
    (A : HHp W' S' w₀ →ₗ[Z2] Matrix (RealPlacesOf S') (RealPlacesOf S') Z2) (p : RealPlacesOf S' → ℕ),
    RealQuadraticModularity.RealQuadraticChain W W' ∧ IsOrbitRepresentativeSet W' S' ∧ (∀ v : AlgebraicClosurePlace, v.Fn → (v ∈ S' ↔ v ∈ S)) ∧ BB W' S' ≤ BB W S ∧ w₀ ∈ PS S' ∧
    CharacterMatrixMapProperty W' S' w₀ C A ∧ (∀ μ, μ ≠ 0 → n ≤ o (BaseChangedMatrix A μ)) ∧ (∀ i, n ≤ #{j | p j = p i}) ∧
    ∀ z ∈ VanishingClassPairs W' S' w₀, ∃ f : ℕ → Z2, sg W' S' z.1 = f ∘ p

instance Subgroup_normal_instance (W : Subgroup (HE.GK ℚ)) (S : Finset AlgebraicClosurePlace) : (UnramifiedOffOrbitsKernel W S).Normal :=
  Subgroup.normal_iInf_normal fun _ => Subgroup.normal_iInf_normal fun h => h.1

def ReindexedMatrixBound : Prop := ∀ B₀ C, ∃ C', ForallBoundedRankSetting B₀ fun W S w₀ =>
  ∀ (A : HHp W S w₀ →ₗ[Z2] Matrix (RealPlacesOf S) (RealPlacesOf S) Z2) (a d s : ℕ) (eR : Fin d ≃ RealPlacesOf S) (eS : Fin s ≃ OddFinitePlacesOf S)
    (Φ : Type) [Group Φ] [TopologicalSpace Φ] (x : MarkedProTwoPresentation.MarkedGeneratorIndex a d s → Φ) (e : Φ → MarkedProTwoPresentation.MarkedGeneratorIndex a d s → Z2)
    (q : Φ → MarkedProTwoPresentation.MarkedGeneratorIndex a d s → MarkedProTwoPresentation.MarkedGeneratorIndex a d s → Z2) (π : Φ →* W ⧸ UnramifiedOffOrbitsKernel W S) (g : MarkedProTwoPresentation.MarkedGeneratorIndex a d s → W)
    (I : Finset (Fin d)),
    CharacterMatrixMapProperty W S w₀ C A → a ≤ B₀ → IsPresented 2 Φ x ∅ → MarkedProTwoPresentation.IsModTwoMarking x e q → Continuous π → Function.Surjective π →
    (∀ i, π (x i) = (g i : W ⧸ UnramifiedOffOrbitsKernel W S)) →
    (∀ i, ∃ c : {c : HE.GK ℚ // TwoAdicTraceWeights.IsComplexConjugation₇ c}, ((eR i : RealPlacesOf S) : AlgebraicClosurePlace) = Sum.inr c ∧ c.1 = (g (MarkedProTwoPresentation.ci i)).1) →
    (∀ v, ∃ (h₁ : g (MarkedProTwoPresentation.ph v) ∈ D W (eS v : OddFinitePlacesOf S)) (h₂ : g (MarkedProTwoPresentation.ta v) ∈ D W (eS v : OddFinitePlacesOf S)),
      ∀ α ∈ ModTwoCharacters (D W (eS v : OddFinitePlacesOf S)), α ⟨_, h₁⟩ = 0 → α ⟨_, h₂⟩ = 0 → α = 0) →
    ∃ r : VanishingClassPairs W S w₀ → Φ,
      (∀ z, π (r z) = 1 ∧ (∀ i, e (r z) (MarkedProTwoPresentation.fa i) = 0) ∧
        ∀ i, e (r z) (MarkedProTwoPresentation.ci i) = ((z : (W → Z2) × (AlgebraicClosurePlace → Z2)).1 (g (MarkedProTwoPresentation.ci i)))) ∧
      ∃ (X' : Submodule Z2 (I → Z2)) (X : Submodule Z2 ((Iᶜ : Finset (Fin d)) → Z2)),
        Module.finrank Z2 (I → Z2) ≤ Module.finrank Z2 X' + C' ∧
        Module.finrank Z2 ((Iᶜ : Finset (Fin d)) → Z2) ≤ Module.finrank Z2 X + C' ∧
        ∀ z : HHp W S w₀, ∀ b' ∈ X', ∀ b ∈ X,
          ∑ m : I, ∑ i : (Iᶜ : Finset (Fin d)), b' m *
            (q (r ⟨z, (Submodule.mem_inf.mp z.2).1⟩) (MarkedProTwoPresentation.ci m.1) (MarkedProTwoPresentation.ci i.1) + A z (eR m.1) (eR i.1)) * b i = 0

def TameInertiaQuotientCyclic : Prop := ∀ (W : Subgroup (HE.GK ℚ)) (u : {u : ValuationSubring (HE.Cl ℚ) // u ≠ ⊤}),
  IsOpen (W : Set (HE.GK ℚ)) → TwoAdicTowerPoints.IsOddPlace u.1 → ∀ α β : D W (Sum.inl u) → Z2,
  IsLocallyConstant α → IsLocallyConstant β →
  (∀ g ∈ InertiaSet₂ W (Sum.inl u), ∀ h ∈ InertiaSet₂ W (Sum.inl u), α (g * h) = α g + α h) →
  (∀ g ∈ InertiaSet₂ W (Sum.inl u), ∀ h ∈ InertiaSet₂ W (Sum.inl u), β (g * h) = β g + β h) →
  (∀ g ∈ InertiaSet₂ W (Sum.inl u), α g = 0) ∨ (∀ g ∈ InertiaSet₂ W (Sum.inl u), β g = 0) ∨
    ∀ g ∈ InertiaSet₂ W (Sum.inl u), α g = β g

def BdOf2 : Prop := N3 → SymmetricFormModTwoProperty → TameInertiaQuotientCyclic → Bd

def CharTwoClosureFirstReduction : Prop := N3 → K0 → Bd → O0

def SymmetryReduction : Prop := N3 → HermiteFrobeniusOpenSubgroup → SymmetricFormModTwoProperty → SubspacePairRankProperty → EnlargedPlaceSetProperty

def UpOf : Prop := N3 → K0 → O0 → Up

def CharTwoClosureThirdReduction : Prop := N3 → UnramifiedTowerFamily.Q1 → K0 → LargeDegreeMatrixProperty

def OnOf : Prop := N3 → K0 → Bd → DiagonalShiftExists → MatrixPencilClosedFieldProperty → O0 → EnlargedPlaceSetProperty → Up → IndexTwoKernelCochainProperty → ModTwoCochainProperty → LargeDegreeMatrixProperty → AuxiliaryQuadraticStepExists

def UniformSubgroupFamilyReduction : Prop := N3 → UnramifiedTowerFamily.Q1 → K0 → O0 → EnlargedPlaceSetProperty → Up → AuxiliaryQuadraticStepExists → UniformSubgroupFamilyExists

def ReindexedMatrixBoundReduction : Prop := N3 → K0 → ReindexedMatrixBound

def CharacteristicTwoMainReduction : Prop := N3 → UnramifiedTowerFamily.Q1 → K0 → MatrixPencilUniformBound → MarkedProTwoPresentation.MarkingAndUniversalMatrices → UniformSubgroupFamilyExists → ReindexedMatrixBound → RealQuadraticModularity.LA

end CharactersAndValuations
end G
end PadicSections
