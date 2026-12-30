import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.FrattiniTrivialAction

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix NormedSpace
section
variable {p : ℕ} [Fact p.Prime] (T : Subgroup (padicInertiaSubgroup p))
def Tm : Prop := p ≠ 2 ∧ IsOpen (T : Set (padicInertiaSubgroup p)) ∧ ¬ p ∣ T.index ∧ ∀ s : T, (p : ℤ_[p]) ∣ (cH s : ℤ_[p]) - 1
def CyclotomicLevelInvariants (m : ℕ) : Set ℂ_[p] := {x | ∀ s : T, (p : ℤ_[p]) ^ m ∣ (cH s : ℤ_[p]) - 1 → s.1 • x = x}
def Lw : Set ℂ_[p] := {x | ∀ s : T, cH s = 1 → s.1 • x = x}
def Up {Γ ι : Type} [Fintype ι] [DecidableEq ι] (ρ : Γ → Matrix ι ι ℚ_[p]) (N : ℕ) : Prop :=
  (∀ s i j, ‖ρ s i j‖ ≤ 1) ∧ ∀ l : List Γ, l.length = N → ∀ i j, ‖(l.map fun s => ρ s - 1).prod i j‖ < 1
def IsZeroExtendedHom {Q A : Type} [Group Q] [TopologicalSpace Q] [AddGroup A] [TopologicalSpace A] (O : Subgroup Q) (f : Q → A) : Prop :=
  Continuous f ∧ (∀ x ∉ O, f x = 0) ∧ ∀ x ∈ O, ∀ y ∈ O, f (x * y) = f x + f y
variable {X : Fr p}
def IsOpenActionStableSubgroup (O : Subgroup X.Q) : Prop := IsOpen (O : Set X.Q) ∧ ∀ e, ∀ q ∈ O, X.κ e q ∈ O
def IsDifferenceNilpotentLayer (N : Subgroup X.Q) (L : ℕ) : Prop := ∀ f : X.Q → ZMod p, (∀ y, ∀ q ∈ N, f (y * q) = f y) → ∀ l, l.length = L → IteratedDifference₂ l f = 0
variable {T} in
def sa (s : T →* X.E) (t : T) (f : X.F) : X.F := fun q => t.1 • f (X.κ (s t)⁻¹ q)
def IsPolynomialInFunctions₂ (V : Subgroup X.Q) {m : ℕ} (φ : Fin m → X.F) (f : X.F) : Prop := (fun v : V => f v) ∈ UniformWeights.PolynomialFunctionAlgebra p fun i (v : V) => φ i v
def EventuallyMatrixRelation {Γ n : Type} [Group Γ] [TopologicalSpace Γ] [Fintype n] [DecidableEq n] (B : Set Γ) (r : Γ → padicAbsGaloisGroup p) (ρ : Γ → Matrix n n ℚ_[p])
    (R : ℂ_[p] → Matrix n n ℂ_[p] → Matrix n n ℂ_[p] → Prop) : Prop :=
  ∃ P : GL n ℂ_[p], ∀ᶠ s in nhds 1, s ∈ B → R (zC p (padicCyclotomicChar (r s))) P (bc (ρ s) * P.1.map (r s • ·))
def SenExponentialRelation {n : Type} [Fintype n] [DecidableEq n] (Θ : Matrix n n ℂ_[p]) (c : ℂ_[p]) (P P' : Matrix n n ℂ_[p]) : Prop := ∀ l : ℤ_[p], ‖l‖ < 1 → exp (zC p l) = c → P' = exp (zC p l • Θ) * P
end
def L1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (T : Subgroup (padicInertiaSubgroup p)), Tm T → ∃ (γ : T) (B : ℝ), (cH γ : ℤ_[p]) = 1 + p ∧ ∀ᶠ m : ℕ in atTop,
  (∀ x ∈ CyclotomicLevelInvariants T m, ‖γ.1 • x - x‖ ≤ (p : ℝ) ^ (-1 / (p : ℝ) ^ m) * ‖x‖) ∧ ∀ f ∈ Lw T, ∃ a ∈ CyclotomicLevelInvariants T m, ∃ y ∈ Lw T, f = a + (γ.1 • y - y) ∧
    ‖a‖ ≤ (p : ℝ) ^ (B / (p : ℝ) ^ m) * ‖f‖ ∧ ‖y‖ ≤ (p : ℝ) ^ (B / (p : ℝ) ^ m) * ‖f‖
def LC : Prop := ∀ (p : ℕ) [Fact p.Prime] (T : Subgroup (padicInertiaSubgroup p)), Tm T → ∃ (C : ℝ) (A : ℕ), ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
  (ρ : T →* Matrix ι ι ℚ_[p]) (N : ℕ) (k : ι → Fin N), Continuous ρ → (∀ s i j, ‖ρ s i j‖ ≤ 1 ∧ (¬ k i < k j → ‖(ρ s - 1) i j‖ < 1)) → ∃ Θ, IsSenOperator ρ Θ ∧ ∀ i j, ‖Θ i j‖ ≤ C * N ^ A
def AdaptedBasisExists₃ : Prop := ∀ (p : ℕ) [Fact p.Prime] (Γ ι : Type) [Fintype ι] [DecidableEq ι] (ρ : Γ → Matrix ι ι ℚ_[p]) (N : ℕ), Up ρ N → ∃ (P : GL ι ℚ_[p]) (k : ι → Fin N),
  (∀ i j, ‖P.1 i j‖ ≤ 1 ∧ ‖P⁻¹.1 i j‖ ≤ 1) ∧ ∀ s i j, ¬ k i < k j → ‖(P⁻¹.1 * ρ s * P.1 - 1) i j‖ < 1
def BasisFreeInertiaBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (H : Subgroup (padicInertiaSubgroup p)), p ≠ 2 → IsOpen (H : Set (padicInertiaSubgroup p)) → ∃ (C : ℝ) (A : ℕ), ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
  (ρ : H →* Matrix ι ι ℚ_[p]) (N : ℕ) Θ, Continuous ρ → Up ρ N → IsSenOperator ρ Θ → ∀ i j, ‖Θ i j‖ ≤ C * N ^ A
def O1 : Prop := ForAllFrattiniTrivialActions fun p _ X => (∀ O : OpenNormalSubgroup X.Q, ∀ᶠ c in atTop, ∀ m ≥ 1, PolynomialFunctionStabilizer X c m ⊆ O) ∧
  ∀ c, ∀ᶠ c' in atTop, ∀ m ≥ 1, ∃ N : OpenNormalSubgroup X.Q, N = PolynomialFunctionStabilizer X c m ∧ IsDifferenceNilpotentLayer N.toSubgroup (c' * p ^ m)
def O2 : Prop := ForAllFrattiniTrivialActions fun p _ X => ∀ (O : OpenNormalSubgroup X.Q) j, ∀ᶠ c in atTop, ∀ᶠ c' in atTop, ∀ m ≥ 1, ∀ N : OpenNormalSubgroup X.Q, N = PolynomialFunctionStabilizer X c m →
  ∀ q ∉ O, ∀ S : Subgroup X.G, (∀ u, u ∈ S ↔ ∃ y, (y * q * y⁻¹)⁻¹ * X.κ u q ∈ N) → p ^ (j * m) ∣ p ^ c' * S.index
def HS : Prop := ∀ (p : ℕ) [Fact p.Prime] (F I ι : Type) [Group F] [Fintype F] [Fintype I] [Fintype ι] [DecidableEq ι] (u v : I → F) (r : F → Matrix ι ι ℂ_[p]) (θ : Matrix ι ι ℂ_[p])
  (i : (ι → ℂ_[p]) →ₗ[ℂ_[p]] F × I → ℂ_[p]) (B : ℝ), Subgroup.closure (Set.range fun k => u k * (v k)⁻¹) = ⊤ → Function.Injective i →
  (∀ c, c ∈ i.range ↔ ∀ x, ∑ k, (c (x * u k, k) - c (x * v k, k)) = 0) → (∀ q w x k, i (r q *ᵥ w) (x, k) = i w (q⁻¹ * x, k)) → (∀ q, Commute (r q) θ) → 0 ≤ B →
  (∀ w, ‖i (θ *ᵥ w)‖ ≤ B * ‖i w‖) → ∃ ε : ℂ_[p], ∀ q (j : ℕ), ‖(r q * θ ^ j).trace - ε ^ j‖ ≤ ‖(Nat.card (Subgroup.centralizer {q}) : ℂ_[p])‖ * B ^ j
def BasisDualToPoints : Prop := ForAllFrattiniTrivialActions fun p _ X => ∀ W : Submodule ℚ_[p] (X.Q → ℚ_[p]), FiniteDimensional ℚ_[p] W → (∀ f ∈ W, Continuous f ∧ ∀ e, f ∘ X.κ e ∈ W) →
  ∃ (d : ℕ) (ρ : _) (φ : Fin d → _) (x : Fin d → X.Q), TransformsBy ρ φ ∧ Submodule.span ℚ_[p] (Set.range φ) = W ∧ (∀ i j, φ i (x j) = if i = j then 1 else 0) ∧ ∀ i q, ‖φ i q‖ ≤ 1
def InvariantHomomorphismsExtend : Prop := ∀ (Q A : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [NormedField A] [CharZero A] (N O : Subgroup Q) (f : Q → A),
  IsOpen (N : Set Q) → N.Normal → N ≤ O → IsZeroExtendedHom N f → (∀ y ∈ O, ∀ x, f (y * x * y⁻¹) = f x) → ∃! h, IsZeroExtendedHom O h ∧ ∀ x ∈ N, h x = f x
def ForAllLayerCohomologies (R : ∀ (p : ℕ) [Fact p.Prime] (X : Fr p) (ι : Type) [Fintype ι] [DecidableEq ι], (X.E →* Matrix ι ι ℚ_[p]) → (ι → X.Q → ℚ_[p]) → Subgroup X.Q → Prop) : Prop :=
  ForAllFrattiniTrivialActions fun p _ X => ∀ (ι : Type) [Fintype ι] [DecidableEq ι] ρ φ O, TransformsBy ρ φ → IsHomBasisExtendedByZero O φ → R p X ι ρ φ O
def LayerCohomology : Prop := (ForAllFrattiniTrivialActions fun _ _ X => ∀ V : Subgroup X.Q, (IsOpen (V : Set X.Q) → ∃ O ≤ V, IsOpenActionStableSubgroup O ∧ O ≠ ⊤) ∧ (IsOpenActionStableSubgroup V → V.Normal ∧ ∃ (d : ℕ) (ρ : _) (φ : Fin d → _), TransformsBy ρ φ ∧ IsHomBasisExtendedByZero V φ)) ∧
  ForAllLayerCohomologies fun _ _ X ι _ _ ρ φ O => IsOpenActionStableSubgroup O ∧ IsOuterRepresentation ρ ∧ (∀ q ∈ O, ρ (X.j q) = 1) ∧ Fintype.card ι + 2 * O.index = 2 + O.index * (2 * X.g) ∧ (∀ q ∉ O, (ρ (X.j q)).trace = 2) ∧
    Function.Injective (cb φ) ∧ (∀ f, (∃ c, f = cb φ c) ↔ IsZeroExtendedHom O f) ∧ ∀ w Θ, IsNaturalTensorDerivation X.χ w Θ → ∀ q, Commute (bc (ρ (X.j q))) (Θ ι ρ)
def AV : Prop := ForAllLayerCohomologies fun p _ X ι _ _ ρ _ N => ∀ (κ : Type) [Fintype κ] [DecidableEq κ] ρ' φ' O w Θ, TransformsBy ρ' φ' → IsHomBasisExtendedByZero O φ' → N ≤ O → IsNaturalTensorDerivation X.χ w Θ → ∀ q (j : ℕ),
  (N.relIndex O : ℂ_[p]) * (bc (ρ' (X.j q)) * Θ κ ρ' ^ j).trace = ∑ᶠ x : O ⧸ N.subgroupOf O, (bc (ρ (X.j (q * x.out))) * Θ ι ρ ^ j).trace
def SenTraceDuality : Prop := ForAllLayerCohomologies fun _ _ X ι _ _ ρ _ _ => ∀ w Θ, IsNaturalTensorDerivation X.χ w Θ → 2 * (Θ ι ρ).trace = -w * Fintype.card ι
def LayerTraceBound : Prop := ForAllInertiaSections fun p _ X _ _ Θ => ∃ (C : ℝ) (A : ℕ), ∀ (ι : Type) [Fintype ι] [DecidableEq ι] ρ φ (N : Subgroup X.Q) [N.Normal] L, TransformsBy ρ φ → IsHomBasisExtendedByZero N φ → IsDifferenceNilpotentLayer N L → ∃ ε : ℂ_[p], ∀ q, ∀ j ≥ 1,
  ‖(bc (ρ (X.j q)) * Θ ι ρ ^ j).trace - ε ^ j‖ ≤ ‖(Nat.card (Subgroup.centralizer {(q : X.Q ⧸ N)}) : ℂ_[p])‖ * (C * (L + 1) ^ A) ^ j
def SenEigenvectors : Prop := ∀ (p : ℕ) [Fact p.Prime] (H : Subgroup (padicInertiaSubgroup p)) (ι : Type) [Fintype ι] [DecidableEq ι] (ρ : H →* Matrix ι ι ℚ_[p]) Θ (k : ℤ) (u : ι → ℂ_[p]), p ≠ 2 →
  IsOpen (H : Set (padicInertiaSubgroup p)) → Continuous ρ → IsSenOperator ρ Θ → (∀ᶠ s : H in nhds 1, bc (ρ s) *ᵥ (fun i => s.1 • u i) = zC p (cH s) ^ k • u) → Θ *ᵥ u = (k : ℂ_[p]) • u
def StableFunctionSpaceDescent₂ : Prop := ForAllInertiaSections fun p _ X H s Θ => ∀ T (O : Subgroup X.Q) c, IsInducedOperator Θ T → IsOpen (O : Set X.Q) →
  (∀ f (k : ℤ), IsKilledByAugmentationPower O c f → (∀ᶠ t in nhds 1, sa s t f = zC p (cH t) ^ k • f) → T f = (k : ℂ_[p]) • f) ∧ ∀ ν T' (W : Submodule ℂ_[p] X.F), IsNilpotentPart Θ ν → IsInducedOperator ν T' → (∀ f ∈ W, IsKilledByAugmentationPower O c f ∧ T f ∈ W) →
    (∀ᶠ t in nhds 1, ∀ f ∈ W, sa s t f ∈ W) → (∀ f ∈ W, f ≠ 0 → ∀ z : ℂ_[p], T f = z • f → ∃ k : ℤ, z = k) →
    ∃ U : OpenSubgroup H, W ≤ Submodule.span ℂ_[p] {f | f ∈ W ∧ ∃ k : ℤ, ∀ t ∈ U, ∃ h ∈ W, sa s t f - zC p (cH t) ^ k • f = T' h}
def InducedOperatorGroupLaw : Prop := ForAllFrattiniTrivialActions fun _ _ X => ∀ w ν T (O : Subgroup X.Q) c f, IsNaturalTensorDerivation X.χ w ν → IsInducedOperator ν T → IsOpen (O : Set X.Q) → IsKilledByAugmentationPower O c f →
  T f 1 = 0 ∧ ∀ x y, T f (x * y) = T (fun v => f (v * y)) x + T (fun v => f (x * v)) y
def IntegralWeightsOnJets₂ : Prop := ForAllFrattiniTrivialActions fun p _ X => ∀ Θ T (V : Subgroup X.Q) c f (z : ℂ_[p]), IsNaturalTensorDerivation X.χ 1 Θ → HasIntegralEigenvalues₂ Θ → IsInducedOperator Θ T → IsOpen (V : Set X.Q) → IsKilledByAugmentationPower V c f → (∀ x ∉ V, f x = 0) → f ≠ 0 →
  T f = z • f → ∃ k : ℤ, z = k
def LeftMulVanishesOnNonzeroWeights : Prop := ForAllFrattiniTrivialActions fun p _ X => ∀ Θ ν T T' (V : Subgroup X.Q) (m : ℕ) (φ : Fin m → X.F) c f, IsNaturalTensorDerivation X.χ 1 Θ → IsNaturalTensorDerivation X.χ 0 ν → IsNilpotentPart Θ ν → IsInducedOperator Θ T → IsInducedOperator ν T' → IsMultiplicationOnMetabelianJets T' → IsOpen (V : Set X.Q) →
  (∀ i, IsZeroExtendedHom V (φ i) ∧ ∃ z : ℂ_[p], z ≠ 0 ∧ T (φ i) = z • φ i) → IsKilledByAugmentationPower V c f → (∀ x ∉ V, f x = 0) → (∀ y ∈ V, IsPolynomialInFunctions₂ V φ fun v => f (v * y) - f v) → IsPolynomialInFunctions₂ V φ (T' f)
def BasePointGroupDescription : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (F : IntermediateField K Ω) D,
  p ≠ 2 → Cv F D → IsGalois F Ω ∧ ∃ (r : (Ω ≃ₐ[F] Ω) →* padicAbsGaloisGroup p) (ι : algebraicClosure K Ω →+* ℂ_[p]) (V : ValuationSubring Ω) (B : Subgroup (Ω ≃ₐ[F] Ω)), Continuous r ∧ r.ker = Ge F ∧
    (∀ s, cyclotomicCharacter Ω p s.toRingEquiv = padicCyclotomicChar (r s)) ∧ (∀ c, ‖ι c‖ = spectralNorm K _ c) ∧
    (∀ s (σ : ℂ_[p] ≃+* ℂ_[p]), Isometry σ → (∀ x y : algebraicClosure K Ω, (y : Ω) = s x → ι y = σ (ι x)) → ∀ z, σ z = r s • z) ∧
    SurfaceActionLimitTower.LiesOverPointOutsideDivisor D V ∧ (∀ s, s ∈ B ↔ ∀ y, s y ∈ V ↔ y ∈ V) ∧ IsClosed (B : Set (Ω ≃ₐ[F] Ω)) ∧ (∀ s ∈ B, r s = 1 → ∀ y ∈ V, V.valuation (s y - y) < 1) ∧
    (∀ U ∈ nhds (1 : Ω ≃ₐ[F] Ω), ∀ᶠ t in nhds 1, ∃ s ∈ U, s ∈ B ∧ r s = t) ∧
    ∀ (E n : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [Fintype n] [DecidableEq n] (π : E →* (Ω ≃ₐ[F] Ω)) (ρ : E →* Matrix n n ℚ_[p]),
      Continuous π → IsOpen (π.range : Set (Ω ≃ₐ[F] Ω)) → Continuous ρ → (∀ e i j, ‖ρ e i j‖ ≤ 1) → (∀ W, SurfaceActionLimitTower.LiesOverPointOutsideDivisor D W → ∀ e, (∀ y ∈ W, W.valuation (π e y - y) < 1) → ρ e = 1) →
      ∃ Θ, EventuallyMatrixRelation (π ⁻¹' B) (r ∘ π) ρ (SenExponentialRelation Θ) ∧ (∀ (w : n → ℤ) (P : GL n ℂ_[p]), Θ * P.1 = P.1 * diagonal (fun i => (w i : ℂ_[p])) →
        EventuallyMatrixRelation (π ⁻¹' B) (r ∘ π) ρ fun c P P' => P' = P * diagonal fun i => c ^ w i) ∧ ∀ g Ξ, EventuallyMatrixRelation {e | g⁻¹ * π e * g ∈ B} (r ∘ π) ρ (SenExponentialRelation Ξ) →
        ∀ Φ, IsHiggsFieldIndependent {A | ∀ e, Commute A (ρ e)} Θ Φ → Φ.eval (fun x => Ξ x.1 x.2) = Φ.eval fun x => Θ x.1 x.2
def SenTheoryImplications : Prop := (L1 → LC) ∧ (SenTheoryOnInertia → AdaptedBasisExists₃ → LC → BasisFreeInertiaBound ∧ InertiaRepresentationBound) ∧ (LogarithmConvergenceBounds → UnboundedOrbitRank → O2) ∧ (O1 → O2 → LargeOrbitsLoewyLength) ∧ (BasisDualToPoints → LayerCohomology) ∧ (LayerCohomology → InvariantHomomorphismsExtend → AV ∧ SenTraceDuality) ∧ (BasisFreeInertiaBound → HS → BasisDualToPoints → LayerCohomology → LayerTraceBound) ∧
  (LargeOrbitsLoewyLength → LayerCohomology → AV → SenTraceDuality → LayerTraceBound → PowerTraceOfRigid) ∧ (LayerCohomology → AV → IntegralEigenvaluesOfRigid) ∧ (SenTheoryOnInertia → SenEigenvectors) ∧ (LogarithmConvergenceBounds → SenTheoryOnInertia → SenEigenvectors → StableFunctionSpaceDescent₂) ∧ (LogarithmConvergenceBounds → LayerCohomology → InducedOperatorGroupLaw) ∧ (LogarithmConvergenceBounds → InducedOperatorExists → LayerCohomology → InducedOperatorGroupLaw → IntegralWeightsOnJets₂ ∧ LeftMulVanishesOnNonzeroWeights) ∧ (LogarithmConvergenceBounds → InducedOperatorExists → StableFunctionSpaceDescent₂ → InducedOperatorGroupLaw → IntegralWeightsOnJets₂ → G1) ∧
  (LogarithmConvergenceBounds → InducedOperatorExists → StableFunctionSpaceDescent₂ → InducedOperatorGroupLaw → IntegralWeightsOnJets₂ → LeftMulVanishesOnNonzeroWeights → UniformWeightsOfMetabelian) ∧ (LayerCohomology → InvariantHomomorphismsExtend → AV → SenEigenvectors → UniformSenWeights) ∧ (RelativeSenInput → BasePointGroupDescription) ∧ (BasePointGroupDescription → LayerCohomology → InvariantHomomorphismsExtend → SenEigenvectors → SenTheoryOnInertia → WW → NoFixedCyclicClass → SurfaceActionLimitTower.OpenImageImpliesWeights)
end ProPGrothendieck.SurfaceGroupOuterActions.C
