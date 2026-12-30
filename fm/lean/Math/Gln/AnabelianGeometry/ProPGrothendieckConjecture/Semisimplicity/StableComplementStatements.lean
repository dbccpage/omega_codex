import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Semisimplicity.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.OrthogonalPairStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmStatements

noncomputable section
namespace ProPGrothendieck.StableComplement
open PowerSeries ProPGrothendieck.SO
open ProPGrothendieck.VirtuallySolubleAction (HoldsForPowersOnAllLayers FiniteOrderCharacters₂ Pt HomologyTrivialStabilizer IsVirtuallySolubleOn S3 ix br rs)
open ProPGrothendieck.IR (ContinuousTwistedCocycles TwistedCoboundaries IsActionOnCohomology cs)
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lw)
open scoped Classical
def HasStableComplements₄ {C V Γ : Type} [Field C] [AddCommGroup V] [Module C V] (ρ : Γ → Module.End C V) : Prop := ∀ W : Submodule C V, (∀ g, ∀ v ∈ W, ρ g v ∈ W) → ∃ W', (∀ g, ∀ v ∈ W', ρ g v ∈ W') ∧ IsCompl W W'
def ForAllCharZeroRepresentations (T : ∀ (C V Γ : Type) [Field C] [AddCommGroup V] [Module C V] [Group Γ], (Γ →* Module.End C V) → Prop) : Prop :=
  ∀ (C V Γ : Type) [Field C] [CharZero C] [AddCommGroup V] [Module C V] [FiniteDimensional C V] [Group Γ] (ρ : Γ →* Module.End C V), HasStableComplements₄ ρ → T C V Γ ρ
def StableComplementsOnSubgroups : Prop := ForAllCharZeroRepresentations fun _ _ Γ _ _ _ _ ρ => ∀ N : Subgroup Γ, N.Normal ∨ N.index ≠ 0 → HasStableComplements₄ fun n : N => ρ n
def TracesDetermineModule : Prop := ForAllCharZeroRepresentations fun C V Γ _ _ _ _ ρ => ∀ (W : Type) [AddCommGroup W] [Module C W] [FiniteDimensional C W] (σ : Γ →* Module.End C W), HasStableComplements₄ σ → (∀ g, (ρ g).trace _ _ = (σ g).trace _ _) → ∃ e : V ≃ₗ[C] W, ∀ g v, e (ρ g v) = σ g (e v)
def SemisimplicityBaseChange₂ : Prop := ForallSurfaceGroups fun p _ Y => ∀ (G : Subgroup (MulAut Y.Q)) O, IsOpenCharacteristicSubgroup O → (∀ k ∈ G, Continuous k) → IsSemisimpleOnAdditiveMaps ℚ_[p] (cs G) O → IsSemisimpleOnAdditiveMaps ℂ_[p] (cs G) O
def ForAllFixingAutomorphismData (T : ∀ (p : ℕ) [Fact p.Prime] (U : Type) [Group U] [TopologicalSpace U], (U → U) → U → (U →* Multiplicative ℤ_[p]) → Pt p U → Prop) : Prop := ForallSurfaceGroups fun p _ Y => ∀ (U : Subgroup Y.Q) (k : MulAut Y.Q) (k' : U ≃* U) (y : U) τ (ψ : Pt p U),
  HasMultiplier₂ k 1 → (∀ z, (k' z : Y.Q) = k z) → k' y = y → SO.U.IsPairingDual U y τ → Continuous ψ → (∀ z, ψ (k' z) = ψ z) → T p U k' y τ ψ
def TwistTraceConstant : Prop := ForAllFixingAutomorphismData fun p _ U _ _ k y τ ψ => ψ y ≠ 1 → ∀ (θ : U →* DualNumber ℂ_[p]) A, (∀ z, θ z = ⟨ψ z, ψ z * zC p (τ z).toAdd⟩) → IsActionOnCohomology θ k A → (LinearMap.trace _ _ A).snd = 0
def InvariantHomForcesFiniteOrder : Prop := ForAllFixingAutomorphismData fun p _ U _ _ k y τ ψ => ∀ l : U →* Multiplicative ℤ_[p], Continuous l → (∀ z, l (k z) = l z) → l y ≠ 1 → ψ ∈ FiniteOrderCharacters₂ p U → ∀ s ∈ FiniteOrderCharacters₂ p U, τ.ker ≤ s.ker → ∀ (A : Module.End ℂ_[p] (ContinuousTwistedCocycles ψ)) (B : Module.End ℂ_[p] (ContinuousTwistedCocycles (ψ * s))),
  (∀ c, (A c).1 = c.1 ∘ k) → (∀ c, (B c).1 = c.1 ∘ k) → A.trace _ _ - (if ψ = 1 then 1 else 0) = B.trace _ _ - if ψ * s = 1 then 1 else 0
def dw {C : Type} [Field C] {r : ℕ} (j : ℕ) (H a : Matrix (Fin r) (Fin r) C⟦X⟧) : Matrix (Fin r) (Fin r) C⟦X⟧ := H * a - a * H - ((j : C⟦X⟧) * X) • a.map (CompatibilityTheory.PowerSeries.derivative C) - 2 • a
abbrev c0 {C : Type} [Field C] {r : ℕ} (a : Matrix (Fin r) (Fin r) C⟦X⟧) : Matrix (Fin r) (Fin r) C := a.map constantCoeff
def KernelLiftsToPowerSeries : Prop := ∀ (C : Type) [Field C] [CharZero C] (r j : ℕ) (H E : Matrix (Fin r) (Fin r) C⟦X⟧) (f : Matrix (Fin r) (Fin r) C) (v : Fin r → C), dw j H E = 0 → c0 H = c0 E * f - f * c0 E → c0 H * f - f * c0 H = -(2 • f) →
  (c0 E).mulVec v = 0 → ∃ w, E.mulVec w = 0 ∧ constantCoeff ∘ w = v
def TwoFamiliesAtTwoGerms : Prop := ∀ (C Ω Γ : Type) [Field C] [CharZero C] [IsAlgClosed C] [Field Ω] (ι : Fin 2 → C⟦X⟧ →+* Ω) (r j : ℕ) (ρ : Fin 2 → Γ → Fin 2 → Matrix (Fin r) (Fin r) C⟦X⟧) (E H : Fin 2 → Fin 2 → Matrix (Fin r) (Fin r) C⟦X⟧)
  (f : Fin 2 → Matrix (Fin r) (Fin r) C) (f' φ : Matrix (Fin r) (Fin r) C) (w : Fin 2 → Fin r → ℤ) A₀, (∀ a, Function.Injective (ι a)) → (∀ b, (E 0 b).map (ι 0) = (E 1 b).map (ι 1) ∧ ∀ g, (ρ 0 g b).map (ι 0) = (ρ 1 g b).map (ι 1)) →
  (∀ a A, A = Submodule.span C⟦X⟧ (Set.range (ρ a)) → (fun b => dw j (H a b) (E a b)) ∈ A ∧ ∀ g, E a * ρ a g - ρ a g * E a ∈ A ∧ (fun b => dw j (H a b) (ρ a g b)) ∈ A) →
  (∀ u, (∀ g, c0 (ρ 0 g 0) * u = u * c0 (ρ 0 g 1)) → ∃ v, (∀ g, ρ 0 g 0 * v = v * ρ 0 g 1) ∧ c0 v = u) → A₀ = Submodule.span C (Set.range fun g => c0 ∘ ρ 0 g) → c0 ∘ H 0 = c0 ∘ E 0 * f - f * c0 ∘ E 0 →
  c0 ∘ H 0 * f - f * c0 ∘ H 0 + 2 • f ∈ A₀ → (∀ g, f * c0 ∘ ρ 0 g - c0 ∘ ρ 0 g * f ∈ A₀) → IsUnit φ → c0 (E 0 0) * φ = φ * c0 (E 0 1) → (∀ g, c0 (ρ 0 g 0) * φ = φ * c0 (ρ 0 g 1)) → (∀ g, c0 (ρ 1 g 1) = 1) →
  c0 (H 1 1) = c0 (E 1 1) * f' - f' * c0 (E 1 1) → c0 (H 1 1) * f' - f' * c0 (H 1 1) = -(2 • f') → c0 (dw j (H 1 1) (E 1 1)) = 0 → (∀ b, (c0 (H 1 b)).charpoly = ∏ i, (Polynomial.X - Polynomial.C (w b i : C))) → ∑ i, (w 1 i ^ 2 + w 1 i) ≤ ∑ i, (w 0 i ^ 2 + w 0 i)
def PointsShareModule {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] (G : Subgroup (MulAut Q)) {U : Subgroup Q} (t t' : Pt p U) : Prop := ∃ G' ≤ G, HomologyTrivialStabilizer p G U ≤ G' ∧ G'.relIndex G ≠ 0 ∧ ∃ φ : IR.TwistedFirstCohomology t ≃ₗ[ℂ_[p]] IR.TwistedFirstCohomology t',
  ∀ k ∈ rs G' U, ∃ A B, IsActionOnCohomology t k A ∧ IsActionOnCohomology t' k B ∧ ∀ v, φ (A v) = B (φ v)
def JumpAtTrivialCharacter : Prop := VirtuallySolubleAction.ForAllGroupRingPairs fun p _ _ _ _ _ G e f U => IsOpenCharacteristicSubgroup U → S3 (HomologyTrivialStabilizer p G U) e f → ∀ x (j : ℕ), IsZeroExtendedHom U x → x ≠ 0 → lw e x = 0 → br (lw e) (lw f) x = j • x → ∀ ζ ∈ FiniteOrderCharacters₂ p U, ζ ≠ 1 → (∀ k ∈ rs (HomologyTrivialStabilizer p G U) U, ∀ c ∈ ContinuousTwistedCocycles ζ, c ∘ k - c ∈ TwistedCoboundaries ζ) →
  (∀ t ∈ FiniteOrderCharacters₂ p U, t ≠ 1 → t * ζ ≠ 1 → PointsShareModule G t (t * ζ)) → ∃ a b : ℤ, ix e f ζ = a ∧ ix e f (1 : Pt p U) = b ∧ a + 2 * (j : ℤ) ^ 2 ≤ b
def S0 : Prop := ForallSurfaceGroups fun p _ Y => ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] (κ : E →* MulAut Y.Q) (x : Y.Q), (Continuous fun z : E × Y.Q => κ z.1 z.2) → x ≠ 1 →
  (∀ g, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (κ g) ∧ HasMultiplier₂ (κ g) 1 ∧ κ g x = x) → (∀ O, IsOpenCharacteristicSubgroup O → IsSemisimpleOnAdditiveMaps ℂ_[p] (cs κ.range) O) → ∀ O, IsOpenCharacteristicSubgroup O → IsVirtuallySolubleOn κ.range {l : Y.Q → ℂ_[p] | IsZeroExtendedHom O l}
def SemisimpleNotSolubleNoNode : Prop := ForallSurfaceGroups fun p _ Y => ∀ G : Subgroup (MulAut Y.Q), IsCompactOverInner G → (∀ k ∈ G, ∀ u, HasMultiplier₂ k u → IsOfFinOrder u) → (∀ O, IsOpenCharacteristicSubgroup O → IsSemisimpleOnAdditiveMaps ℂ_[p] (cs G) O) → ∀ x, HoldsForPowersOnAllLayers p G x → IsVirtuallySolubleOnLayers G
def FV : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharZero K], p ≠ 2 → IR.SingleIrreducibleLayer.IsFiniteOverPurelyTranscendental₂ K → MarkedSurfaceGroups.ForallProfiniteExtension K fun _ _ E _ _ F _ _ _ _ _ _ j π => ∀ (P : OpenNormalSubgroup E) (f : E → ℂ_[p]) D, D = (Ge F).comap π ⊓ P.toSubgroup → ContinuousOn f D →
  (∀ d ∈ D, (∀ d' ∈ D, f (d * d') = f d + f d') ∧ (∀ e ∈ P, f (e * d * e⁻¹) = f d) ∧ (d ∈ j.range ⊔ Subgroup.centralizer (j.range : Set E) → f d = 0)) → ∀ d ∈ D, f d = 0
def SemisimpleInfiniteImageCase : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharZero K], p ≠ 2 → IR.SingleIrreducibleLayer.IsFiniteOverPurelyTranscendental₂ K → ForAllClosedSurfaceGroupActions p K fun _ s n i _ => s → i → n
def SemisimplicityImplications : Prop := (TwistTraceConstant → InvariantHomForcesFiniteOrder) ∧ (KernelLiftsToPowerSeries → TwoFamiliesAtTwoGerms) ∧ (TwoFamiliesAtTwoGerms → JumpAtTrivialCharacter) ∧ (StableComplementsOnSubgroups → TracesDetermineModule → InvariantHomForcesFiniteOrder → JumpAtTrivialCharacter → S0) ∧ (StableComplementsOnSubgroups → VirtuallySolubleAction.FiniteOrbitOfAllLayers → U.ExponentFiniteWithMultiplier → S0 → SemisimpleNotSolubleNoNode) ∧ (IR.SingleIrreducibleLayer.WeightedBaseAllDimensions → FV) ∧ (StableComplementsOnSubgroups → SemisimplicityBaseChange₂ → SO.LF → F.InnerOverFieldAtAllDepths → FV → SemisimpleInfiniteImageCase) ∧ (SemisimplicityBaseChange₂ → SemisimpleNotSolubleNoNode → VirtuallySolubleAction.SubPadicCurveCriterion → SemisimpleCaseSubPadicFields) ∧ (SemisimplicityBaseChange₂ → SemisimpleNotSolubleNoNode → FV → SemisimpleInfiniteImageCase → M0 → IR.SingleIrreducibleLayer.FiniteOverTranscendentalClosure → SemisimpleCaseFinitelyGeneratedFields)
end ProPGrothendieck.StableComplement
