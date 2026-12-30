import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.GaussPoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SharpCountStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Reduction.Transport

noncomputable section
namespace ProPGrothendieck.CurveFamilyReduction
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion
open ProPGrothendieck.NodalCurveReduction (CoordinatisedFunctionField IsResidueMap₂ Fa DiscTree₂ IsTreeOfFinset NodalCurve IsElementaryAbelianQuotient LiesOverFixingCoordinate MapsPlace MapsVertex MapsDirection)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord gen)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open scoped Pointwise Classical
section
variable {K L : Type} [Field K] [Field L]
def Ine (θ : L → L) (R : ValuationSubring L) : Prop := ∀ f ∈ R, R.valuation (θ f - f) < 1
def HasFiniteOrbits₂ (θ : RingAut L) : Prop := ∀ z, ∃ n ≠ 0, (θ ^ n) z = z
structure IsInertiaGenerator (O : ValuationSubring K) (σ : RingAut K) (ν : K → ℚ) : Prop where
  mul : ∀ a ≠ 0, ∀ b ≠ 0, ν (a * b) = ν a + ν b
  pos : ∀ a ≠ 0, O.valuation a < 1 ↔ 0 < ν a
  ine : Ine σ O ∧ ∀ a, O.valuation (σ a) = O.valuation a
  int : ∀ a ≠ 0, O.valuation (σ a / a - 1) < 1 → ∃ m : ℤ, ν a = m
  one : ∃ u ≠ 0, σ u = u ∧ ν u = 1
variable [Algebra K L] (O : ValuationSubring K) (𝒯 : DiscTree₂ K) (x : L)
def LiesOverDiscGaussPoint (j : 𝒯.I) (R : ValuationSubring L) : Prop := LiesOverGaussPoint O ((x - algebraMap K L (𝒯.c j)) / algebraMap K L (𝒯.ρ j)) R
def IsDirectionAt (R W : ValuationSubring L) : Prop := W < R ∧ ∀ a ∈ O, algebraMap K L a ∈ W
def Fr {Q : Type} [Group Q] (af : Q →* RingAut L) : Prop := ∀ j R W d, LiesOverDiscGaussPoint O 𝒯 x j R → IsDirectionAt O R W → PreservesValuationSubring₃ (af d) W → d = 1
variable {O 𝒯} in
def LiesOverDirection {k : Type} [Field k] {π : K → k} {M : CoordinatisedFunctionField K} (Φ : Fa O π M 𝒯.c 𝒯.ρ) (i : M.F → L) (R W : ValuationSubring L) (δ : Φ.GaussFamilyDirection) : Prop :=
  ∀ f, (i f ∈ R ↔ f ∈ Φ.R δ.1) ∧ (i f ∈ W ↔ f ∈ Φ.R δ.1 ∧ Φ.r δ.1 f ∈ δ.2.1)
end
def D1 (p : ℕ) (Γ : Type) [Group Γ] (r : ℤ) : Prop := p.Prime ∧ p ≠ 2 ∧ Finite Γ ∧ IsPGroup p Γ ∧ 0 < r ∧ ∃ m n : ℕ, IsElementaryAbelianQuotient p ⊥ (frattini Γ) ∧ IsElementaryAbelianQuotient p (frattini Γ) ⊤ ∧
  Nat.card (frattini Γ) = p ^ m ∧ Nat.card Γ = p ^ (m + n) ∧ r = p ^ m * (m - 2) ∧ (m : ℤ) - 2 = p ^ n * (n - 2)
def HarmonicModulo : Prop := ∀ (V E : Type) [Fintype V] [Fintype E] (s t : E → V) (l : E → ℚ), (∀ e, 0 < l e) → ∃ c : ℤ, c ≠ 0 ∧ ∀ (q : ℤ) (a : E → ℤ) (ψ : V → ℚ),
  (∀ v, q ∣ ∑ e with t e = v, a e - ∑ e with s e = v, a e) → (∀ e, ∃ m : ℤ, ψ (t e) - ψ (s e) - a e * l e = q * m) → ∀ e, q ∣ c * a e
def InertiaGeneratorPowers : Prop := NodalCurveReduction.ForAllValuationResidueMaps fun K _ _ _ O _ => ∀ σ ν, IsInertiaGenerator O σ ν → (∀ c : ℕ, c ≠ 0 → IsInertiaGenerator O (σ ^ c) fun a => c * ν a) ∧ ∀ n ≠ 0, (∀ ζ : K, ζ ^ n = 1 → σ ζ = ζ) ∧ ∃ w ≠ 0, IsPrimitiveRoot (σ w / w) n
def DirectionRestriction : Prop := NodalCurveReduction.ForAllGaussValuationFamilies fun K _ _ _ O π T _ N Ψ => ∀ (M : CoordinatisedFunctionField K) (Φ : Fa O π M T.c T.ρ) (i : M.F →ₐ[RatFunc K] N.F), ∃ (d : Ψ.GaussFamilyDirection → Φ.GaussFamilyDirection) (m : Ψ.GaussFamilyDirection → ℤ), d.Surjective ∧ ∀ ε, Φ.en (d ε) = Ψ.en ε ∧
  (∀ f, i f ∈ Ψ.R ε.1 ↔ f ∈ Φ.R (d ε).1) ∧ CoordinatisedFunctionField.e ε.2 = m ε * CoordinatisedFunctionField.e (d ε).2 ∧ (∀ f ∈ Φ.R (d ε).1, ord ε.2 (Ψ.r ε.1 (i f)) = m ε * ord (d ε).2 (Φ.r (d ε).1 f)) ∧ ∀ ε', Ψ.AreEdgeDirections ε ε' → Φ.AreEdgeDirections (d ε) (d ε')
def KummerTwoRoots : Prop := NodalCurveReduction.ForAllBaseFields fun K _ => ∀ (M : CoordinatisedFunctionField K) B (θ : RingAut M.F) (f : Fin 2 → M.F) (n : Fin 2 → ℕ), M.IsEtaleOutside B → HasFiniteOrbits₂ θ → (∀ a, f a ≠ 0 ∧ n a ≠ 0 ∧ θ (f a) = f a ∧ ∀ P : M.FunctionFieldPlace, CoordinatisedFunctionField.LiesOutside P B → (n a : ℤ) ∣ ord P (f a)) →
  ∃ (N : CoordinatisedFunctionField K) (i : M.F →ₐ[RatFunc K] N.F) (r : Fin 2 → N.F), N.IsEtaleOutside B ∧ (∀ a, r a ^ n a = i (f a)) ∧ ∀ R : ValuationSubring N.F, Ine θ (R.comap (i : M.F →+* N.F)) → ∃ τ : RingAut N.F, Ine τ R ∧ ∀ z, τ (i z) = i (θ z)
def ForAllInertiaLifts (S : ∀ (K k : Type) [Field K] [Field k] (O : ValuationSubring K) (π : K → k) (T : DiscTree₂ K) (M : CoordinatisedFunctionField K), Fa O π M T.c T.ρ → RingAut K → (K → ℚ) → RingAut M.F → Prop) : Prop :=
  NodalCurveReduction.ForAllGaussValuationFamilies fun K k _ _ O π T _ M Φ => ∀ σ ν θ, IsInertiaGenerator O σ ν → LiesOverFixingCoordinate σ θ → S K k O π T M Φ σ ν θ
def FixesCentresAndRadii {K : Type} [Field K] (T : DiscTree₂ K) (σ : RingAut K) : Prop := ∀ j, σ (T.c j) = T.c j ∧ σ (T.ρ j) = T.ρ j
def ExistsPowInertial : Prop := ForAllInertiaLifts fun _ _ _ _ _ _ T _ Φ σ _ θ => HasFiniteOrbits₂ θ → ∃ c : ℕ, c ≠ 0 ∧ FixesCentresAndRadii T (σ ^ c) ∧ ∀ v, Ine (θ ^ c) (Φ.R v)
def OppositeTangentCharacter : Prop := ForAllInertiaLifts fun K k _ _ _ π T M Φ σ _ θ => ∀ δ ε, FixesCentresAndRadii T σ → Ine θ (Φ.R δ.1) → Φ.AreEdgeDirections δ ε → ∃ y : k, y ≠ 0 ∧ ∀ f (c s s' : K), θ f = M.κ c * f → (Φ.R δ.1).valuation (M.κ s * f) = 1 →
  (Φ.R ε.1).valuation (M.κ s' * f) = 1 → π (σ (s' / s) / (s' / s)) = y ^ ord ε.2 (Φ.r ε.1 (M.κ s' * f))
def EdgeLaw : Prop := ForAllInertiaLifts fun K _ _ _ _ _ T M Φ σ ν θ => ∀ δ ε (q : ℕ) f (s s' : K), HasFiniteOrbits₂ θ → FixesCentresAndRadii T σ → Ine θ (Φ.R δ.1) → Φ.AreEdgeDirections δ ε → CoordinatisedFunctionField.xp ε.2 = none → q ≠ 0 → θ f = f → (∀ P : M.FunctionFieldPlace, (q : ℤ) ∣ ord P f) →
  (Φ.R δ.1).valuation (M.κ s * f) = 1 → (Φ.R ε.1).valuation (M.κ s' * f) = 1 →
  ∃ m : ℤ, ν s' - ν s - ord ε.2 (Φ.r ε.1 (M.κ s' * f)) * ((ν (T.ρ (Φ.i ε.1)) - ν (T.ρ (Φ.i δ.1))) / CoordinatisedFunctionField.e ε.2) = q * m
def InertiaEigenfunctionBound : Prop := ForAllInertiaLifts fun K _ _ _ _ _ T M Φ σ _ θ => HasFiniteOrbits₂ θ → FixesCentresAndRadii T σ → (∀ v, Ine θ (Φ.R v)) → ∃ c : ℤ, c ≠ 0 ∧ ∀ (q : ℕ) f (s : K) (δ : Φ.GaussFamilyDirection), q ≠ 0 → θ f = f → (∀ P : M.FunctionFieldPlace, (q : ℤ) ∣ ord P f) →
  (Φ.R δ.1).valuation (M.κ s * f) = 1 → (q : ℤ) ∣ c * ord δ.2 (Φ.r δ.1 (M.κ s * f))
def FreeEdgeActionFixesVertex : Prop := NodalCurveReduction.ForAllBaseFields fun k _ => ∀ p (X : NodalCurve k) (Γ : Type) [Group Γ] (A : X.Ac Γ), X.G.IsConnectedGraph → D1 p Γ X.G.eu → (∀ γ η, A.H γ η = η → γ = 1) →
  ∃ v, (∀ w, (∀ γ, A.V γ w = w) ↔ w = v) ∧ 2 * (X.G.g v : ℤ) - 2 = X.G.eu
def LevelFixedVertex : Prop := NodalCurveReduction.ForAllGaussValuationFamilies fun K k _ _ _ _ _ _ M Φ => ∀ p (Γ : Type) [Group Γ] (ρ : Γ →* (M.F ≃ₐ[RatFunc K] M.F)), D1 p Γ (2 * gen K M.F - 2) → (∀ γ P, MapsPlace (ρ γ).toRingEquiv P P → γ = 1) →
  (∀ γ (δ : Φ.GaussFamilyDirection), MapsDirection (ρ γ).toRingEquiv δ δ → γ = 1) → ∃ v : Φ.V, (∀ w : Φ.V, (∀ γ, MapsVertex (ρ γ).toRingEquiv w w) ↔ w = v) ∧ gen k (Φ.F v).F = gen K M.F
def SurfaceGroupQuotientExists : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p), (∃ N : OpenNormalSubgroup Y.Q, D1 p (Y.Q ⧸ N.toSubgroup) (N.toSubgroup.index * (2 * Y.g - 2)) ∧
    ∀ D : Subgroup Y.Q, IsClosed (D : Set Y.Q) → D ⊔ N.toSubgroup = ⊤ → D = ⊤) ∧ ∀ d ≠ (1 : Y.Q), ∃ (N : OpenSubgroup Y.Q) (h : d ∈ N) (l : N →* Multiplicative ℤ_[p]), Continuous l ∧ l ⟨d, h⟩ ≠ 1
def TowerLevelUnramified : Prop := SurfaceActionWeightCriterion.ForAllSurfaceTowers fun _ _ Y k _ _ _ T => ∀ (N : OpenSubgroup Y.Q) (M : CoordinatisedFunctionField k) (i : M.F →ₐ[k] T.KK), i.fieldRange = fx k T.af N → ∀ P : M.FunctionFieldPlace, (∀ (q : ℕ) r f, r ^ q = i f → (q : ℤ) ∣ ord P f) ∧
  ∀ d (θ : M.F ≃+* M.F), (∀ f, i (θ f) = T.af d (i f)) → MapsPlace θ P P → d ∈ N
def FixedResolvent : Prop := SurfaceActionWeightCriterion.ForAllTowersWithValuation fun _ _ Y k _ _ _ _ _ _ _ T O _ _ => ∀ σ ν τ (N : OpenSubgroup Y.Q) (χ : N →* kˣ), IsInertiaGenerator O σ ν → T.LiesOverWithActionFixing σ τ 1 ∅ → HasFiniteOrbits₂ τ → IsLocallyConstant χ →
  ∃ r ≠ 0, τ r = r ∧ ∀ d : N, T.af d r = algebraMap k _ (χ d) * r
def ForAllTowersWithDiscTree (S : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (k k₀ : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field k₀] [CharZero k₀] [IsAlgClosed k₀] (T : BranchedGaloisCover k Y.Q), ValuationSubring k → (k → k₀) → T.KK → DiscTree₂ k → Prop) : Prop :=
  SurfaceActionWeightCriterion.ForAllTowersWithValuation fun p _ Y k k₀ _ _ _ _ _ _ T O π x => ∀ 𝒯 B, IsTreeOfFinset O π 𝒯 B → IsUnramifiedOutside₄ x B → S p Y k k₀ T O π x 𝒯
def TowerLevelDirections : Prop := ForAllTowersWithDiscTree fun _ _ Y k _ _ _ _ _ _ _ T O π x 𝒯 => ∀ (N : OpenSubgroup Y.Q) (M : CoordinatisedFunctionField k) (i : M.F →ₐ[k] T.KK) (Φ : Fa O π M 𝒯.c 𝒯.ρ), i.fieldRange = fx k T.af N → i M.x = x →
  (∀ δ, ∃ R W, LiesOverDiscGaussPoint O 𝒯 x (Φ.i δ.1) R ∧ IsDirectionAt O R W ∧ LiesOverDirection Φ i R W δ) ∧ ∀ j R W, LiesOverDiscGaussPoint O 𝒯 x j R → IsDirectionAt O R W → (∃ δ, Φ.i δ.1 = j ∧ LiesOverDirection Φ i R W δ) ∧ (∀ z ∈ W, ∃ a ∈ O, W.valuation (z - algebraMap k _ a) < 1) ∧
    ∀ W' : ValuationSubring T.KK, (∀ f, i f ∈ W' ↔ i f ∈ W) → ∃ d ∈ N, ∀ z, T.af d z ∈ W' ↔ z ∈ W
def CommutingBaseInertia : Prop := ForAllTowersWithDiscTree fun _ _ _ _ _ _ _ _ _ _ _ T O _ x 𝒯 => ∀ σ ν τ, IsInertiaGenerator O σ ν → T.LiesOverWithActionFixing σ τ 1 ∅ → HasFiniteOrbits₂ τ → Fr O 𝒯 x T.af
def NoFiniteOrbitClass : Prop := ForAllTowersWithDiscTree fun _ _ Y k _ _ _ _ _ _ _ T O _ x 𝒯 => ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (σ : E →* RingAut k) (τ : E →* RingAut T.KK) (κ : E → MulAut Y.Q),
  (∀ e, PreservesValuationSubring₃ (σ e) O ∧ T.LiesOverWithActionFixing (σ e) (τ e) (κ e) ∅) → (∀ z, IsOpen {e | τ e z = z}) → (∀ y ≠ (1 : Y.Q), ∀ U : OpenSubgroup E, ∃ e ∈ U, ∀ q, κ e y ∉ Cyc (q * y * q⁻¹)) → Fr O 𝒯 x T.af
def HasLevelResidueMap {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {k k₀ : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field k₀] (T : BranchedGaloisCover k Y.Q) (O : ValuationSubring k) (π : k → k₀) (R : ValuationSubring T.KK) : Prop :=
  ∃ (N : OpenNormalSubgroup Y.Q) (M : CoordinatisedFunctionField k₀) (r : fx k T.af N.toSubgroup → M.F), IsResidueMap₂ (R.comap (algebraMap _ T.KK)) r ∧ (∀ a ∈ O, r (algebraMap k _ a) = M.κ (π a)) ∧ gen k₀ M.F = N.toSubgroup.index * (Y.g - 1) + 1
def HasReducedTower {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {k k₀ : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field k₀] [CharZero k₀] [IsAlgClosed k₀] (T : BranchedGaloisCover k Y.Q) (O : ValuationSubring k) (π : k → k₀) (R : ValuationSubring T.KK) : Prop :=
  ∃ (T₀ : BranchedGaloisCover k₀ Y.Q) (r : T.KK → T₀.KK), IsResidueMap₂ R r ∧ (∀ a ∈ O, r (algebraMap k _ a) = algebraMap k₀ _ (π a)) ∧ T₀.IsFreeOnPlacesWithGenus Y.g ∧ (∀ d, ∀ z ∈ R, r (T.af d z) = T₀.af d (r z)) ∧
    ∀ σ τ κ (σ₀ : k₀ → k₀), T.LiesOverWithActionFixing σ τ κ ∅ → PreservesValuationSubring₃ τ R → (∀ a ∈ O, π (σ a) = σ₀ (π a)) → ∃ τ₀, T₀.LiesOverWithActionFixing σ₀ τ₀ κ ∅ ∧ ∀ z ∈ R, τ₀ (r z) = r (τ z)
def FixedGaussPointExists : Prop := ForAllTowersWithDiscTree fun _ _ _ _ _ _ _ _ _ _ _ T O π x 𝒯 => Fr O 𝒯 x T.af → ∃ j R, LiesOverDiscGaussPoint O 𝒯 x j R ∧ (∀ R', LiesOverDiscGaussPoint O 𝒯 x j R' → ((∀ d, PreservesValuationSubring₃ (T.af d) R') ↔ R' = R)) ∧ HasLevelResidueMap T O π R
def StableValuationDirectionStatement : Prop := SurfaceActionWeightCriterion.ForAllTowersWithValuation fun _ _ _ _ _ _ _ _ _ _ _ T O π x => ∀ R, LiesOverGaussPoint O x R → (∀ d, PreservesValuationSubring₃ (T.af d) R) → (∀ W d, IsDirectionAt O R W → PreservesValuationSubring₃ (T.af d) W → d = 1) → HasLevelResidueMap T O π R → HasReducedTower T O π R
def ReducesToFullTower : Prop := ForAllTowersWithDiscTree fun _ _ _ _ _ _ _ _ _ _ _ T O π x 𝒯 => Fr O 𝒯 x T.af → ∃ j R, LiesOverDiscGaussPoint O 𝒯 x j R ∧ (∀ R', LiesOverDiscGaussPoint O 𝒯 x j R' → ((∀ d, PreservesValuationSubring₃ (T.af d) R') ↔ R' = R)) ∧ HasReducedTower T O π R
def InertiaGeneratorExists : Prop := SurfaceActionWeightCriterion.ForAllUnramifiedBaseExtensions fun _ _ _ Z W => ∀ V ∈ W.P, ∃ e ν, Z.κ e = 1 ∧ IsInertiaGenerator V (W.π e).toRingEquiv ν
def CurveFibresOfTowerAction : Prop := SurfaceActionWeightCriterion.ForAllUnramifiedBaseExtensions fun _ _ _ Z W => ∀ T Φ, Z.ActsOnTowerOverBase W.π T Φ → ∀ V ∈ W.P, Z.ExistsTowerActedOn (W.De V)
def FamilyHasCurveFibres : Prop := SurfaceActionWeightCriterion.ForAllSurfaceGroupSettings fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ c a => c → a
def OfX : Prop := (G0 → DirectionRestriction ∧ ExistsPowInertial ∧ OppositeTangentCharacter ∧ TowerLevelDirections) ∧ (G0 → SenTheoryCharts.InertiaLifting → KummerTwoRoots) ∧ (G0 → InertiaGeneratorPowers → DirectionRestriction → KummerTwoRoots → OppositeTangentCharacter → EdgeLaw) ∧ (G0 → NodalCurveReduction.LocalDegreeStatement → HarmonicModulo → EdgeLaw → InertiaEigenfunctionBound) ∧ (NodalCurveReduction.FlowExistence → NodalCurveReduction.CoveringStatement₂ → NodalCurveReduction.QuotientStatement → SurfaceActionLimitTower.J.SharpCount₂ → FreeEdgeActionFixesVertex) ∧
  (G0 → NodalCurveReduction.ReductionGraphStatement → NodalCurveReduction.ReductionNodesStatement → FreeEdgeActionFixesVertex → LevelFixedVertex) ∧ (SurfaceActionWeightCriterion.SystemsCocyclesSecondHomology → SurfaceGroupQuotientExists) ∧ (G0 → SurfaceActionWeightCriterion.TowerLevelFields → TowerLevelUnramified ∧ StableValuationDirectionStatement) ∧ (InertiaGeneratorPowers → FixedResolvent) ∧ (G0 → SurfaceActionWeightCriterion.TowerLevelFields → InertiaGeneratorPowers → ExistsPowInertial → InertiaEigenfunctionBound → SurfaceGroupQuotientExists → TowerLevelUnramified → FixedResolvent → TowerLevelDirections → CommutingBaseInertia) ∧ (G0 → SurfaceActionWeightCriterion.TowerLevelFields → SurfaceActionWeightCriterion.GaussPointExtension → TowerLevelUnramified → TowerLevelDirections → NoFiniteOrbitClass) ∧
  (G0 → SurfaceActionWeightCriterion.TowerLevelFields → SurfaceActionWeightCriterion.GaussPointExtension → LevelFixedVertex → SurfaceGroupQuotientExists → TowerLevelUnramified → TowerLevelDirections → FixedGaussPointExists) ∧ (FixedGaussPointExists → StableValuationDirectionStatement → ReducesToFullTower) ∧ (SenTheoryCharts.PlaceValuesAndConjugacy → InertiaGeneratorExists) ∧ (SenTheoryCharts.PlaceValuesAndConjugacy → NodalCurveReduction.DiscTreeStatement → SurfaceActionWeightCriterion.SmallDegreeCoordinate → SurfaceActionWeightCriterion.TowerUnramifiedOutside₂ → CommutingBaseInertia → ReducesToFullTower → InertiaGeneratorExists → CurveFibresOfTowerAction) ∧ (SurfaceActionWeightCriterion.N0 → SurfaceActionWeightCriterion.TowerActionOfCurve → SurfaceActionWeightCriterion.PropertyOfTowerActionAtPlace → CurveFibresOfTowerAction → FamilyHasCurveFibres)
end ProPGrothendieck.CurveFamilyReduction
