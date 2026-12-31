import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.EigenrowBasis

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] (A : Cu X Q) {h r : ℕ} (x : Ix h → Q) (i : Ix h) (e : Fin r → Ix h) (S : Set X.Ω)
def Cu.Tq (ψ ψ' : Q → ℂ_[p]) : Prop := ∀ N, N = Subgroup.closure {κ ∈ A.GaloisInducedAutomorphisms S | IsTrivialOnHoms p ⊤ κ} → ∀ κ ∈ ⁅N, N⁆, (my ⊤ x i e κ ψ).trace * (ψ' (x i) - 1) ^ 2 = (my ⊤ x i e κ ψ').trace * (ψ (x i) - 1) ^ 2
def Cu.TracesAgreeAlongWeightOneLines (ζ ξ : Q → ℂ_[p]) : Prop := ∀ l (z : ℂ_[p]), IsBoundedHom ⊤ l → A.HasWeight₂ ⊤ 1 l → ‖z‖ < (p : ℝ)⁻¹ → A.Tq x i e S (ζ * fun a => exp (z * l a)) (ξ * fun a => exp (z * l a))
def Cu.TracesAgreeAlongMappedLines (u : (Q → ℂ_[p]) → Q → ℂ_[p]) : Prop := ∀ l (z : ℂ_[p]), IsBoundedHom ⊤ l → IsBoundedHom ⊤ (u l) → ‖z‖ < (p : ℝ)⁻¹ → A.Tq x i e S (fun a => exp (z * l a)) fun a => exp (z * u l a)
end
def T7 : Prop := A1' fun _ _ X _ A h x => ∀ u r i (e : Fin r → Ix h), EnumeratesComplementOfPair₂ i e → IsInjectiveLinearOnHoms A A u → LiftsToCocyclesOverFiniteSet A A u → ∃ S : Set X.Ω, S.Finite ∧ A.TracesAgreeAlongMappedLines x i e S u
def T8 : Prop := A1' fun p _ X _ A h x => ∀ u r i (e : Fin r → Ix h) (S : Set X.Ω), EnumeratesComplementOfPair₂ i e → IsInjectiveLinearOnHoms A A u → A.TracesAgreeAlongMappedLines x i e S u → (∀ l, A.HasWeight₂ ⊤ 1 l → u l = l) → (∃ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l ∧ u l ≠ l) → ∀ R : CharacterSpace₂ p ⊤ → Prop, HoldsOffThinTorsionSet R →
  ∃ ζ ξ ζ' ξ', ζ ≠ ξ ∧ Tr ζ ∧ Tr ξ ∧ ζ'.1 = ζ.1⁻¹ ∧ ξ'.1 = ξ.1⁻¹ ∧ R ζ ∧ R ξ ∧ R ζ' ∧ R ξ' ∧ A.TracesAgreeAlongWeightOneLines x i e S ζ.1 ξ.1 ∧ A.TracesAgreeAlongWeightOneLines x i e S ζ'.1 ξ'.1
def T9 : Prop := A1' fun p _ X _ A h x => CurveLayerCondition A ⊤ → ∀ r i (e : Fin r → Ix h) (S : Set X.Ω) (ζ ξ : CharacterSpace₂ p ⊤), EnumeratesComplementOfPair₂ i e → 3 ≤ r → S.Finite → Tr ζ → Tr ξ → HasBigImageAt ⊤ x i e (A.GaloisInducedAutomorphisms S) ζ → HasBigImageAt ⊤ x i e (A.GaloisInducedAutomorphisms S) ξ → A.TracesAgreeAlongWeightOneLines x i e S ζ.1 ξ.1 →
  ∃ f : A.P → ℂ_[p], ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ζ.1 c → ∃ c', NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ξ.1 c' ∧ ∀ᶠ V in A.𝓩, A.bz ζ.1 c V = f V * A.bz ξ.1 c' V
def U1c : Prop := A1' fun _ _ _ _ A h _ => A.NonhyperellipticSeparation → 6 ≤ h → ∀ u, IsInjectiveLinearOnHoms A A u → LiftsToCocyclesOverFiniteSet A A u → ¬ ScalarActionNearOne A A → (∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → A.bz 1 (u l - l) = 0) → ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → u l = l
def IsomorphismOnHomologyOfScalar : Prop := ForAllMapsToUnipotentCompletion fun _ i o _ g w => ScalarOnFormsGeneral ∨ ScalarOnFormsFullDisc ∧ w → i → o → g
def ULc : Prop := ForAllMapsToUnipotentCompletion fun _ i o _ g w => w → i → o → g
def InvariantIsomorphismExample : Prop := ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ ForAllMapsToUnipotentCompletion fun p i o _ _ w => p = q → i → o → ¬ w
def CommutatorTraceImplications : Prop := (NonhyperellipticGenusSixCondition → NonscalarActionConsequence → TwistedCanonicalSystemsSameRatios → T7 → T8 → T9 → U1c) ∧ (NS' → SurjectionOnFormsOfEigenrows → U1c → IsomorphismOnHomologyOfScalar) ∧ (IsomorphismOnHomologyOfScalar → (ScalarOnFormsGeneral → IsomorphismGeometricOnHomology) ∧ (ScalarOnFormsFullDisc → ULc))
end ProPGrothendieck.HyperbolicCurves
