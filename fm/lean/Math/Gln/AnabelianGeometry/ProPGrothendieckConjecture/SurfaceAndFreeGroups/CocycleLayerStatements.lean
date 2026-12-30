import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.IsolatedRows

noncomputable section
namespace ProPGrothendieck.SurfaceGroupCocycleLayers
open Filter PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.HyperbolicCurves AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] (A : Cu X Q) (Λ : Set (Q → ℂ_[p])) {h r : ℕ} (x : Ix h → Q) (i : Ix h) (e : Fin r → Ix h)
abbrev D1 (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] : Type := CharacterSpace₂ p (⊤ : Subgroup Q)
abbrev L1 (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] : Type := AnalyticFunctionAlgebra₂ p (⊤ : Subgroup Q)
def IsInSubdisc (ψ : D1 p Q) : Prop := ∀ a ∈ CommonHomKernel ⊤ Λ, ψ.1 a = 1
def HasKernelOfSubdisc (l : Q → ℂ_[p]) : Prop := IsBoundedHom ⊤ l ∧ ∀ a, l a = 0 ↔ a ∈ CommonHomKernel ⊤ Λ
def VanishesOnSubdisc (φ : D1 p Q → ℂ_[p]) : Prop := ∀ ψ, IsInSubdisc Λ ψ → φ ψ = 0
def IsFormOfWeightOneClass (l : Q → ℂ_[p]) (G : X.Ω) : Prop := A.HasWeight₂ ⊤ 1 l ∧ A.Lw ⊤ G ∧ ∀ V, A.bz 1 l V = X.ev V G
def FormsIndependentAndGenerating {n : ℕ} (l : Fin n → Q → ℂ_[p]) (G : Fin n → X.Ω) : Prop := 6 ≤ n ∧ LinearIndependent (Qb p) G ∧ (∀ k, IsFormOfWeightOneClass A (l k) (G k)) ∧ ∀ θ ∈ X.PointwiseFixingSubgroup X.ConstantField₃, (∀ j k, θ (G j / G k) = G j / G k) → θ ∈ A.J
def IsRegularGeneratingFormSystem : Prop := ∃ (n : ℕ) (l : Fin n → Q → ℂ_[p]) (G : Fin n → X.Ω), Λ = Set.range l ∧ FormsIndependentAndGenerating A l G ∧ ∀ W, ∃ k, A.IsRegularAtPlace ⊤ (G k) W
def IsSubdiscLineWithRegularForm (l : Q → ℂ_[p]) (G : X.Ω) : Prop := HasKernelOfSubdisc Λ l ∧ IsFormOfWeightOneClass A l G ∧ G ≠ 0 ∧ ∀ W, A.IsRegularAtPlace ⊤ G W
def IsRelationFreeSimpleZero (l : Q → ℂ_[p]) (G : X.Ω) (U : A.P) : Prop := U.1.valuation G = U.1.valuation (A.t - X.c (X.ev U A.t)) ∧
  ∀ V : Fin 4 → A.P, V 0 = U → (∀ k, X.ev (V k) G = 0) → ∀ c ∈ Set.range l, A.IsBoundaryOfFourPointClass ⊤ l V c → A.AreConjugatePlaces₂ ⊤ U (V 1) ∨ A.AreConjugatePlaces₂ ⊤ U (V 2)
def cy (v : Fin r → L1 p Q) (ψ : D1 p Q) : Q → ℂ_[p] := ∑ k, (v k).1 ψ • kc ⊤ x i ψ.1 (e k)
def IsGaloisTwistedCharacter (σ : padicAbsGaloisGroup p) (κ : MulAut Q) (ψ ψ' : D1 p Q) : Prop := ∀ u, ψ'.1 (κ u) = σ • ψ.1 u
def IsSaturatedStableSubmodule (M : Submodule (L1 p Q) (Fin r → L1 p Q)) : Prop := (∀ (δ : L1 p Q) v, ∀ w ∈ M, ¬ VanishesOnSubdisc Λ δ.1 → (∀ k, VanishesOnSubdisc Λ (δ * v k - w k).1) → v ∈ M) ∧
  HyperbolicCurves.HoldsNearIdentity₃ X fun s => ∀ κ, A.IsCompatibleAutomorphismPair s κ → ∀ v ∈ M, ∃ w ∈ M, ∀ ψ ψ', IsGaloisTwistedCharacter (X.res s) κ ψ ψ' → (fun k => (w k).1 ψ') = my ⊤ x i e κ ψ'.1 *ᵥ fun k => X.res s • (v k).1 ψ
def GermsAtOne (l : Q → ℂ_[p]) (M : Set (Fin r → L1 p Q)) : Set (Fin r → ℂ_[p]⟦X⟧) := {g | ∃ v ∈ M, ∀ (o : D1 p Q) k, o.1 = 1 → IsGermAt l o (v k).1 (g k)}
def VanishesAtTorsionCharacters (M : Set (Fin r → L1 p Q)) (U : A.P) : Prop := ∀ v ∈ M, ∀ ζ, HyperbolicCurves.Tr ζ → IsInSubdisc Λ ζ → A.bz ζ.1 (cy x i e v ζ) U = 0
def AreRowsAtFormZeros (l : Q → ℂ_[p]) (G : X.Ω) (V : Fin r → A.P) (T : Set (Fin r)) (R : Matrix (Fin r) (Fin r) ℂ_[p]⟦X⟧) (f : Fin r → ℂ_[p]⟦X⟧) : Prop :=
  (∀ j, X.ev (V j) G = 0 ∧ (j ∈ T ↔ (V j).1.valuation G = (V j).1.valuation (A.t - X.c (X.ev (V j) A.t))) ∧ (j ∈ T → f j = 1 ∧ A.IsRowAtPoint x i e l (V j) (R j))) ∧ A.HasIsolatedRows x i e l V T R f
def ConjugatePlaceModuleCondition (l : Q → ℂ_[p]) (V : Fin r → A.P) (R : Matrix (Fin r) (Fin r) ℂ_[p]⟦X⟧) (M : Set (Fin r → L1 p Q)) (U : A.P) : Prop :=
  ∃ j, (∀ k, A.AreConjugatePlaces₂ ⊤ U (V k) ↔ k = j) ∧ ∃ c ≠ (0 : ℂ_[p]⟦X⟧), Pi.single j c ∈ Submodule.span ℂ_[p]⟦X⟧ ((R *ᵥ ·) '' GermsAtOne l M)
def IsProjectivelyNaturalPairing (N : Matrix (Fin r) (Fin r) (L1 p Q)) : Prop := ¬ VanishesOnSubdisc Λ N.det.1 ∧ ∀ (σ : padicAbsGaloisGroup p) (κ : MulAut Q) ψ ψ', Continuous κ → IsGaloisTwistedCharacter σ κ ψ ψ' → ψ.1 (x i) ≠ 1 → N.det.1 ψ ≠ 0 →
  ∃ a : ℂ_[p], (my ⊤ x i e κ ψ'.1⁻¹)ᵀ * N.map (·.1 ψ') * my ⊤ x i e κ ψ'.1 = a • N.map (σ • ·.1 ψ)
def Og (N : Matrix (Fin r) (Fin r) (L1 p Q)) (M M' : Set (Fin r → L1 p Q)) : Prop := ∀ v ∈ M, ∀ w ∈ M', ∀ ψ ξ : D1 p Q, IsInSubdisc Λ ψ → ξ.1 = ψ.1⁻¹ → (fun k => (w k).1 ξ) ⬝ᵥ N.map (·.1 ψ) *ᵥ (fun k => (v k).1 ψ) = 0
end
def ForAllSubdiscs (T : ∀ (p : ℕ) [Fact p.Prime] (X : ClosedCurveField p) (Y : ClosedProPSurfaceGroup p) (_ : Cu X Y.Q) (_ : Set (Y.Q → ℂ_[p])) (h r : ℕ), (Ix h → Y.Q) → Ix h → (Fin r → Ix h) → Prop) : Prop :=
  A1' fun p _ X Y A h x => ∀ Λ r i (e : Fin r → Ix h), EnumeratesComplementOfPair₂ i e → (∀ l ∈ Λ, A.HasWeight₂ ⊤ 1 l) → x i ∉ CommonHomKernel ⊤ Λ → T p X Y A Λ h r x i e
def DK : Prop := ForAllSubdiscs fun p _ X Y A Λ _ _ x i _ => (∀ φ φ' : L1 p Y.Q, VanishesOnSubdisc Λ (φ * φ').1 → VanishesOnSubdisc Λ φ.1 ∨ VanishesOnSubdisc Λ φ'.1) ∧ (¬ VanishesOnSubdisc Λ fun ψ => ψ.1 (x i) - 1) ∧ (∀ φ : L1 p Y.Q, (∀ ζ, HyperbolicCurves.Tr ζ → IsInSubdisc Λ ζ → φ.1 ζ = 0) → VanishesOnSubdisc Λ φ.1) ∧
  (∀ l θ φ (o ζ : D1 p Y.Q), HasKernelOfSubdisc Λ l → IsAnalyticAlongLineWithGrowth l θ φ → o.1 = 1 → IsGermAt l o φ 0 → HyperbolicCurves.Tr ζ → IsInSubdisc Λ ζ → φ ζ = 0) ∧ (∀ l φ (o : D1 p Y.Q), HasKernelOfSubdisc Λ l → VanishesOnSubdisc Λ φ → o.1 = 1 → IsGermAt l o φ 0) ∧
  HyperbolicCurves.HoldsNearIdentity₃ X fun s => ∀ κ ψ ψ', A.IsCompatibleAutomorphismPair s κ → IsGaloisTwistedCharacter (X.res s) κ ψ ψ' → (IsInSubdisc Λ ψ ↔ IsInSubdisc Λ ψ')
def DivisionByParameter : Prop := AZ' fun p _ _ O _ _ => ∀ Λ l θ (φ : CharacterSpace₂ p O → ℂ_[p]) (n : ℕ) (M : ℝ), IsBoundedHom O l → IsAnalyticAlongLineWithGrowth l θ φ → (∀ u ∈ CommonHomKernel (p := p) O Λ, l u = 0) → (∀ ζ, HyperbolicCurves.Tr ζ → (∀ u ∈ CommonHomKernel O Λ, ζ.1 u = 1) → φ ζ = 0) →
  (∀ z ψ, IsExponentialOnLine l n z ψ → ‖φ ψ‖ ≤ M) → ∀ z ψ, IsExponentialOnLine l n z ψ → (∀ u ∈ CommonHomKernel O Λ, ψ.1 u = 1) → ‖φ ψ‖ * p ^ n ≤ M * ‖z‖
def CornerAnalyticOfFormSize : Prop := A1' fun p _ X Y A _ x => ∀ l G (W : A.P), IsBoundedHom ⊤ l → A.Lw ⊤ G → (∀ V, A.bz 1 l V = X.ev V G) → (∀ i j, IsAnalyticAlongLineWithGrowth l 1 fun ψ : D1 p Y.Q => A.bz ψ.1 (kc ⊤ x i ψ.1 j) W) ∧
  (∀ ε > ‖X.ev W G‖, ∀ᶠ n : ℕ in atTop, ∀ z (ψ : D1 p Y.Q) c (M : ℝ), IsExponentialOnLine l n z ψ → NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ.1 c → (∀ u, ‖c u‖ ≤ M) → ‖A.bz ψ.1 c W‖ ≤ p ^ (n + 26) * M * ε)
def BoundedFamilyWithoutFormsVanishes : Prop := ForAllSubdiscs fun p _ _ Y A Λ _ r x i e => ∀ l G (M : Set (Fin r → L1 p Y.Q)), IsSubdiscLineWithRegularForm A Λ l G → (∃ᶠ U in A.𝓩, VanishesAtTorsionCharacters A Λ x i e M U) → ∀ v ∈ M, ∀ k, VanishesOnSubdisc Λ (v k).1
def ExistsLineWithTwoSimpleZeros : Prop := A1' fun _ _ _ _ A _ _ => ∀ Λ, IsRegularGeneratingFormSystem A Λ → ∀ S ∈ A.𝓩, ∃ l G, ∃ U ∈ S, ∃ U' ∈ S, IsSubdiscLineWithRegularForm A Λ l G ∧ IsRelationFreeSimpleZero A l G U ∧ IsRelationFreeSimpleZero A l G U' ∧ ¬ A.AreConjugatePlaces₂ ⊤ U U'
def TriangularActionEigenvectorSplitting : Prop := ∀ (K E : Type) [Field K] (n : ℕ) (𝓔 : Filter E) (σ : E → K ≃+* K) (v : E → Matrix (Fin n) (Fin n) K), (∀ᶠ g in 𝓔, ∀ a b, v g a a ≠ 0 ∧ (a < b → v g a b = 0)) →
  (∀ (u : E → K) (y : Fin n → K), y ≠ 0 → (∀ᶠ g in 𝓔, y ᵥ* v g = u g • (σ g ∘ y)) → ∃ a, y a ≠ 0 ∧ ∀ᶠ g in 𝓔, y a * v g a a = u g * σ g (y a)) ∧
  ∀ (W : Submodule K (Fin n → K)) a, (∀ᶠ g in 𝓔, (∀ w ∈ W, v g *ᵥ (σ g ∘ w) ∈ W) ∧ ∀ b ≠ a, v g a b = 0 ∧ v g b a = 0) →
    (∀ b ≠ a, ∀ c : K, (∀ᶠ g in 𝓔, v g a a * σ g c = v g b b * c) → c = 0) → ∀ w ∈ W, Pi.single a (w a) ∈ W
def SaturatedSubmoduleAtSimpleZero : Prop := ForAllSubdiscs fun _ _ _ _ A Λ _ _ x i e => ∀ M l G V T R f U, IsSaturatedStableSubmodule A Λ x i e M → IsSubdiscLineWithRegularForm A Λ l G → AreRowsAtFormZeros A x i e l G V T R f → IsRelationFreeSimpleZero A l G U → VanishesAtTorsionCharacters A Λ x i e M U ∨ ConjugatePlaceModuleCondition A l V R M U
def ExistsNaturalPairing : Prop := ForAllSubdiscs fun _ _ _ _ _ Λ _ _ x i e => ∃ N, IsProjectivelyNaturalPairing Λ x i e N
def SaturatedStableSubmoduleComplement : Prop := ForAllSubdiscs fun _ _ _ _ A Λ _ _ x i e => ∀ N M, IsProjectivelyNaturalPairing Λ x i e N → IsSaturatedStableSubmodule A Λ x i e M → M ≠ ⊤ → ∃ M', IsSaturatedStableSubmodule A Λ x i e M' ∧ Og Λ N M M' ∧ ∃ w ∈ M', ∃ k, ¬ VanishesOnSubdisc Λ (w k).1
def DualVectorsNotOrthogonal : Prop := ForAllSubdiscs fun _ _ _ _ A Λ _ _ x i e => ∀ N M M' l G V T R f V' T' R' f' U U', IsProjectivelyNaturalPairing Λ x i e N → Og Λ N M M' → IsSubdiscLineWithRegularForm A Λ l G → AreRowsAtFormZeros A x i e l G V T R f → AreRowsAtFormZeros A x i e (-l) (-G) V' T' R' f' →
  IsRelationFreeSimpleZero A l G U → IsRelationFreeSimpleZero A l G U' → ConjugatePlaceModuleCondition A l V R M U → ConjugatePlaceModuleCondition A l V R M U' → ConjugatePlaceModuleCondition A (-l) V' R' M' U → ConjugatePlaceModuleCondition A (-l) V' R' M' U' → A.AreConjugatePlaces₂ ⊤ U U'
def I2 : Prop := ForAllSubdiscs fun _ _ _ _ A Λ _ _ x i e => IsRegularGeneratingFormSystem A Λ → ∀ M, IsSaturatedStableSubmodule A Λ x i e M → M = ⊤ ∨ ∀ v ∈ M, ∀ k, VanishesOnSubdisc Λ (v k).1
def ChangeOfParameter : Prop := A1' fun p _ X Y A _ _ => ∀ n (l : Fin n → Y.Q → ℂ_[p]) G, FormsIndependentAndGenerating A l G → ∃ A' : Cu X Y.Q, A'.J = A.J ∧ A'.π = A.π ∧ IsRegularGeneratingFormSystem A' (Set.range l)
def LowestTermOfCocycles : Prop := ForAllSubdiscs fun p _ _ _ A Λ _ _ x i e => IsRegularGeneratingFormSystem A Λ → ∀ u ∈ CommonHomKernel ⊤ Λ, (∀ k, VanishesOnSubdisc Λ fun ψ => kc ⊤ x i ψ.1 (e k) u) → ∀ m, NodalCurveWithGroup.IsCharacterCocyclePair (p := p) ⊤ 1 m → m u = 0
def StableSetKilledByHomomorphisms : Prop := A1' fun p _ X Y A _ _ => ∀ n (l : Fin n → Y.Q → ℂ_[p]) G (K : Set Y.Q), FormsIndependentAndGenerating A l G → (∀ k, ∀ u ∈ K, l k u = 0) → (HyperbolicCurves.HoldsNearIdentity₃ X fun s => ∀ κ, A.IsCompatibleAutomorphismPair s κ → ∀ u, κ u ∈ K ↔ u ∈ K) →
  (∀ ζ : D1 p Y.Q, HyperbolicCurves.Tr ζ → (∀ u ∈ K, ζ.1 u = 1) → ∃ c, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ζ.1 c ∧ (∀ u ∈ K, c u = 0) ∧ ¬ CharacterCochainCondition ⊤ ζ.1 c) → ∀ u ∈ K, ∀ m, NodalCurveWithGroup.IsCharacterCocyclePair (p := p) ⊤ 1 m → m u = 0
def OfA : Prop := (DK → DivisionByParameter → CornerAnalyticOfFormSize → BoundedFamilyWithoutFormsVanishes) ∧ (DK → TriangularActionEigenvectorSplitting → SaturatedSubmoduleAtSimpleZero) ∧ (DK → ExistsNaturalPairing ∧ SaturatedStableSubmoduleComplement ∧ LowestTermOfCocycles) ∧ (DK → TriangularActionEigenvectorSplitting → DualVectorsNotOrthogonal) ∧ (BoundedFamilyWithoutFormsVanishes → ExistsLineWithTwoSimpleZeros → SaturatedSubmoduleAtSimpleZero → ExistsNaturalPairing → SaturatedStableSubmoduleComplement → DualVectorsNotOrthogonal → I2) ∧ (DK → I2 → ChangeOfParameter → LowestTermOfCocycles → StableSetKilledByHomomorphisms)
end ProPGrothendieck.SurfaceGroupCocycleLayers
