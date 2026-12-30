import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.ConverseDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.OuterCentraliserDefs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Defs

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Topology ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.SurfaceGroupOuterActions.K (HasWeightsZeroOneAlong)
open ProPGrothendieck.SenTheoryCharts (Qb)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (MarkSys Cusp)
open AbsoluteGrothendieck.LevelTreeComparison (Op cj)
section
variable (p : ℕ) [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group E] [TopologicalSpace E] (κ : E →* MulAut Q) (r : E → padicAbsGaloisGroup p) (S : Set E)
def W1 : Prop := ∃ ψ : Q → ℂ_[p], IsZeroExtendedHom ⊤ ψ ∧ ψ ≠ 0 ∧ ∀ᶠ e in 𝓝 (1 : E), e ∈ S → ∀ u, ψ (κ e u) = zC p (padicCyclotomicChar (r e) : ℤ_[p]ˣ) * r e • ψ u
def HasFiniteOrbitUnder (z : Q) : Prop := ∃ U : OpenSubgroup E, ∀ e ∈ U, e ∈ S → ∃ q, κ e z ∈ Cyc (q * z * q⁻¹)
def IsOpenCharacteristicSubgroup (N : Subgroup Q) : Prop := IsOpen (N : Set Q) ∧ ∀ k : MulAut Q, Continuous k → ∀ u ∈ N, k u ∈ N
def CyclicTraceOnLevel (N : Subgroup Q) (f c : Q) : Subgroup Q := (cj f (Cyc c) ⊓ N) ⊔ Op p N
def Mx (N C : Subgroup Q) : Prop := ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G) (_ : T2Space G) (q : N →* G) (z : G), ProfiniteSurfaceGroupLocal.Up p N q ∧ MaxCyc z ∧ C = ((Cyc z).comap q).map N.subtype
def ClassFixedByOpenPart (N C : Subgroup Q) : Prop := ∃ U : OpenSubgroup E, ∀ e ∈ U, e ∈ S → ∃ w ∈ N, cj w C = C.map (κ e).toMonoidHom
def ActsAsOnCurve (P : Set ℕ) (𝓘 : Set (Set Q)) : Prop := ∃ k : IntermediateField ℚ_[p] (Qb p), FiniteDimensional ℚ_[p] k ∧ SurfaceActionLimitTower.IsHyperbolicCurveOuterAction p P 𝓘 fun (σ : Qb p ≃ₐ[k] Qb p) c => ∃ e ∈ S, ⇑σ = r e ∧ c = κ e
def MarksRaisedToCyclotomicPower {n : ℕ} (x : Fin n → Q) : Prop := ∀ e c, ∃ t w, MarkedGraphOfGroups.IsPadicPower₄ p (x c) (padicCyclotomicChar (r e) : ℤ_[p]ˣ) w ∧ κ e (x c) = t * w * t⁻¹
def IsHyperbolicProfinitePresentation {g n : ℕ} (a b : Fin g → Q) (x : Fin n → Q) : Prop := 3 ≤ 2 * g + n ∧ ProfiniteSurfaceGroupLocal.PreAll a b x
def IsHyperbolicProPPresentation {g n : ℕ} (a b : Fin g → Q) (x : Fin n → Q) : Prop := ProP p Q ∧ (n = 0 ∧ IsProPSurfaceGroup p a b ∨ MarkSys p a b x)
end
section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} (W : HigherBaseExtension Z) {Q E : Type} [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] (π : E →* (W.Ω ≃ₐ[W.F] W.Ω))
def DecompositionPreimage (x : RationalPoints₂ (Qb p) W.t) : Set E := π ⁻¹' (W.π '' W.De x)
def IsUnramifiedOverBaseCovering (ρ : (W.Ω ≃ₐ[W.F] W.Ω) →* padicAbsGaloisGroup p) (j : Q →* E) (κ : E →* MulAut Q) : Prop := ρ.comp W.π = Z.pr ∧ Continuous j ∧ Function.Injective j ∧ Continuous π ∧ IsOpen (π.range : Set (W.Ω ≃ₐ[W.F] W.Ω)) ∧
  π.ker = j.range ∧ (∀ e q, j (κ e q) = e * j q * e⁻¹) ∧ ∀ x, ∀ e ∈ DecompositionPreimage W π x, ρ (π e) = 1 → ∃ q, κ (j q * e) = 1
end
def ForallUnramifiedExtension (T : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (Z : Ac Y) (W : HigherBaseExtension Z) (Q E : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group E] [TopologicalSpace E],
    (Q →* E) → (E →* (W.Ω ≃ₐ[W.F] W.Ω)) → (E →* MulAut Q) → (E → padicAbsGaloisGroup p) → Prop) : Prop := SurfaceActionLimitTower.M.ForAllHigherBases fun p _ Y Z W => ∀ (Q E : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
  [TotallyDisconnectedSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] j π κ ρ, IsUnramifiedOverBaseCovering W π ρ j κ → T p Y Z W Q E j π κ (ρ ∘ π)
def AA (T : ∀ (p : ℕ) [Fact p.Prime] (Q E : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group E] [TopologicalSpace E], (Q →* E) → (E →* MulAut Q) → (E → padicAbsGaloisGroup p) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Q E : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (j : Q →* E) κ (r : E →* padicAbsGaloisGroup p), p ≠ 2 → Continuous j → Function.Injective j → Continuous r → IsOpen (r.range : Set (padicAbsGaloisGroup p)) → r.comp j = 1 →
    (∀ e q, j (κ e q) = e * j q * e⁻¹) → (∀ e, r e = 1 → ∃ q, κ e = MulAut.conj q) → T p Q E j κ r
def H1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (Z : Ac Y) A, Z.Lo A → Z.HasWeightsZeroOne₂ A → (W1 p Z.κ Z.pr A ↔ Z.HoldsNearOne A Z.H2) ∧ ((Z.HoldsNearOne A fun e => Z.pr e ∈ padicInertiaSubgroup p → Z.H2 e) → Z.HoldsNearOne A Z.H2)
def S0 : Prop := SurfaceActionLimitTower.M.ForAllHigherBases fun _ _ _ Z W => (∀ x, Z.HasWeightsZeroOne₂ (W.De x) ∧ Z.HoldsNearOne (W.De x) Z.H2) → HoldsOffSmallSet fun x => ∀ z, MaxCyc z → NodalFibres.PreservesCyclicConjugacyNearOne Z (W.De x) z → NodalFibres.PreservesCyclicConjugacyNearOne Z ⊤ z
def UnramifiedProPWeightStatement : Prop := ForallUnramifiedExtension fun p _ _ _ W Q _ _ _ _ _ _ _ π κ r => ∀ g n (a b : Fin g → Q) (y : Fin n → Q), IsHyperbolicProPPresentation p a b y → MarksRaisedToCyclotomicPower p κ r y → (∃ x, HasWeightsZeroOneAlong p (κ ·) r (DecompositionPreimage W π x) ∧ W1 p κ r (DecompositionPreimage W π x)) →
  (∀ x, HasWeightsZeroOneAlong p (κ ·) r (DecompositionPreimage W π x) ∧ (n = 0 → W1 p κ r (DecompositionPreimage W π x))) ∧ HoldsOffSmallSet fun x => ∀ z, MaxCyc z → HasFiniteOrbitUnder κ (DecompositionPreimage W π x) z → HasFiniteOrbitUnder κ Set.univ z
def GroupOfLevel : Prop := ∀ (p : ℕ) [Fact p.Prime] (Q E : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] (j : Q →* E) (κ : E →* MulAut Q) (r : E →* padicAbsGaloisGroup p) g n (a b : Fin g → Q) (x : Fin n → Q) N, p ≠ 2 → Continuous j → Function.Injective j → (∀ e q, j (κ e q) = e * j q * e⁻¹) →
  IsHyperbolicProfinitePresentation a b x → ActsOnMarksAsRootsOfUnity x j (r ·) → IsOpenCharacteristicSubgroup N → ∃ (G E₁ : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G) (_ : CompactSpace G) (_ : T2Space G) (_ : TotallyDisconnectedSpace G) (_ : Group E₁)
    (_ : TopologicalSpace E₁) (_ : IsTopologicalGroup E₁) (_ : CompactSpace E₁) (_ : T2Space E₁) (q : N →* G) (R : OpenSubgroup E) (j₁ : G →* E₁) (κ₁ : E₁ →* MulAut G) (m : R →* E₁) (g₁ n₁ : ℕ) (a₁ b₁ : Fin g₁ → G)
    (y : Fin n₁ → G), ProfiniteSurfaceGroupLocal.Up p N q ∧ IsHyperbolicProPPresentation p a₁ b₁ y ∧ (n₁ = 0 ↔ n = 0) ∧ Cusp y = q '' (N.subtype ⁻¹' Cusp x) ∧ MarksRaisedToCyclotomicPower p (κ₁.comp m) (r ·) y ∧ Continuous j₁ ∧ Function.Injective j₁ ∧ (∀ e u, j₁ (κ₁ e u) = e * j₁ u * e⁻¹) ∧
      Continuous m ∧ Function.Surjective m ∧ κ.ker ≤ R ∧ (∀ d, j d ∈ R ↔ d ∈ N) ∧ ∀ e : R, (m e = 1 → e.1 ∈ j.range) ∧ ∀ u : N, e = j u → m e = j₁ (q u)
def WeightsReadOnLevels : Prop := AA fun p _ Q _ _ _ _ _ _ _ κ r => ∀ g n (a b : Fin g → Q) (x : Fin n → Q), IsHyperbolicProfinitePresentation a b x → (∀ N, IsOpenCharacteristicSubgroup N → ∀ F : Q → ℂ_[p], IsZeroExtendedHom N F → F ∈ Submodule.span ℂ_[p]
  {ψ | IsZeroExtendedHom N ψ ∧ ∃ m ≤ 1, ∀ᶠ e in 𝓝 1, ∀ y, ψ (κ e y) = zC p (padicCyclotomicChar (r e) : ℤ_[p]ˣ) ^ m * r e • ψ y}) → HasWeightsZeroOneAlong p (κ ·) r Set.univ
def SL : Prop := ForallUnramifiedExtension fun p _ _ _ W Q _ _ _ _ _ _ j π κ r => ∀ g n (a b : Fin g → Q) (y : Fin n → Q), IsHyperbolicProfinitePresentation a b y → ActsOnMarksAsRootsOfUnity y j (r ·) → (∃ x, HasWeightsZeroOneAlong p (κ ·) r (DecompositionPreimage W π x) ∧ W1 p κ r (DecompositionPreimage W π x)) →
  ∃ x, HasWeightsZeroOneAlong p (κ ·) r (DecompositionPreimage W π x) ∧ (n = 0 → W1 p κ r (DecompositionPreimage W π x)) ∧ ∀ N C, IsOpenCharacteristicSubgroup N → Mx p N C → ClassFixedByOpenPart κ (DecompositionPreimage W π x) N C → ClassFixedByOpenPart κ Set.univ N C
def CurveOrEdgesDichotomy : Prop := AA fun p _ Q _ _ _ _ _ _ j κ r => ∀ g n (a b : Fin g → Q) (x : Fin n → Q), IsHyperbolicProfinitePresentation a b x → ActsOnMarksAsRootsOfUnity x j (r ·) → HasWeightsZeroOneAlong p (κ ·) r Set.univ → (n = 0 → W1 p κ r Set.univ) → ActsAsOnCurve p κ r Set.univ Set.univ (MarkInertiaGroups x) ∨
  ∃ (k : ℕ) (c : Fin (k + 1) → Q), ∀ N C, IsOpenCharacteristicSubgroup N → ((Mx p N C ∧ (∀ i f, C ≠ CyclicTraceOnLevel p N f (x i)) ∧ ClassFixedByOpenPart κ Set.univ N C) ↔ ∃ i f, C = CyclicTraceOnLevel p N f (c i))
def ProPElementInTraceAtAllLevels : Prop := ∀ (p : ℕ) [Fact p.Prime] (Q I : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] [Finite I] g n (a b : Fin g → Q) (x : Fin n → Q) (c : I → Q) y,
  p ≠ 2 → IsHyperbolicProfinitePresentation a b x → (∀ N i f, IsOpenCharacteristicSubgroup N → Mx p N (CyclicTraceOnLevel p N f (x i))) ∧ ((∀ N i f, IsOpenCharacteristicSubgroup N → Mx p N (CyclicTraceOnLevel p N f (c i))) → Tendsto (fun k : ℕ => y ^ p ^ k) atTop (𝓝 1) →
    (y ≠ 1 → ∃ N₀, IsOpenCharacteristicSubgroup N₀ ∧ ∀ N ≤ N₀, IsOpenCharacteristicSubgroup N → ¬ Cyc y ⊓ N ≤ Op p N) ∧ ((∀ N, IsOpenCharacteristicSubgroup N → ∃ i f, Cyc y ⊓ N ≤ CyclicTraceOnLevel p N f (c i)) → ∃ i f, y ∈ cj f (Cyc (c i))))
def UnramifiedProfiniteWeightStatement : Prop := ForallUnramifiedExtension fun p _ _ _ W Q _ _ _ _ _ _ j π κ r => ∀ g n (a b : Fin g → Q) (y : Fin n → Q), IsHyperbolicProfinitePresentation a b y → ActsOnMarksAsRootsOfUnity y j (r ·) → (∃ x, HasWeightsZeroOneAlong p (κ ·) r (DecompositionPreimage W π x) ∧ W1 p κ r (DecompositionPreimage W π x)) → NoFiniteProPOrbitOffMarks p y j →
  ∃ x, ActsAsOnCurve p κ r (DecompositionPreimage W π x) Set.univ (MarkInertiaGroups y)
def L0 : Prop := AA fun p _ Q _ _ _ _ _ _ _ κ r => ∀ g (a b : Fin g → Q), ProP p Q → IsProPSurfaceGroup p a b → HasWeightsZeroOneAlong p (κ ·) r Set.univ → W1 p κ r Set.univ → (∀ y, MaxCyc y → ¬ HasFiniteOrbitUnder κ Set.univ y) → ActsAsOnCurve p κ r Set.univ {p} {{1}}
def LocalConverseWeights : Prop := AA fun p _ _ _ _ _ _ _ _ _ κ r => ∀ 𝓘, ActsAsOnCurve p κ r Set.univ {p} 𝓘 → HasWeightsZeroOneAlong p (κ ·) r Set.univ ∧ W1 p κ r Set.univ ∧ ∀ y, MaxCyc y → y ∉ ⋃₀ 𝓘 → ¬ HasFiniteOrbitUnder κ Set.univ y
def ProfiniteCurveActionConsequence : Prop := AA fun p _ Q _ _ _ _ _ _ j κ r => ∀ g n (a b : Fin g → Q) (x : Fin n → Q), IsHyperbolicProfinitePresentation a b x → ActsOnMarksAsRootsOfUnity x j (r ·) → ActsAsOnCurve p κ r Set.univ Set.univ (MarkInertiaGroups x) → HasWeightsZeroOneAlong p (κ ·) r Set.univ ∧ W1 p κ r Set.univ ∧ NoFiniteProPOrbitOffMarks p x j
def BaseNormalForm : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K], p ≠ 2 → ForallProfiniteExtension K fun Ω Q E _ _ F _ _ _ _ _ R j π => ∃ (Y : ClosedProPSurfaceGroup p) (Z : Ac Y) (W : HigherBaseExtension Z)
  (φ : (Ω ≃ₐ[F] Ω) ≃* (W.Ω ≃ₐ[W.F] W.Ω)) (κ : E →* MulAut Q) (ρ : _) (ι : Qb p →+* Ω) (D : Ideal (integralClosure R Ω) → RationalPoints₂ (Qb p) W.t → Prop), IsUnramifiedOverBaseCovering W (φ.toMonoidHom.comp π) ρ j κ ∧ (∀ s c, s (ι c) = ι (ρ (φ s) c)) ∧
    (∀ m, m.IsMaximal → ∃ x, D m x) ∧ (∀ x, ∃ m, m.IsMaximal ∧ D m x) ∧ ∀ m x S r, D m x → S = DecompositionPreimage W (φ.toMonoidHom.comp π) x → r = ρ ∘ φ ∘ π →
      (SurfaceActionLimitTower.HasHodgeTateWeightsZeroOne p j π m ↔ HasWeightsZeroOneAlong p (κ ·) r S) ∧ (WeightOneOccursAt p j π m ↔ W1 p κ r S) ∧ ∀ P 𝓘, p ∈ P → (FibreIsCurveWithInertia p j π m P 𝓘 ↔ ActsAsOnCurve p κ r S P 𝓘)
def CyclotomicOfOpenImageAndInertia : Prop := SurfaceActionLimitTower.M.ForAllHigherBases fun p _ _ Z W => Z.HasOpenImage₂ → (∃ x, Z.HoldsNearOne (W.De x) fun e => Z.pr e ∈ padicInertiaSubgroup p → Z.H2 e) → ∀ e, Z.H2 e
def OfQ : Prop := (H1 → S0 → UnramifiedProPWeightStatement) ∧ (GroupOfLevel → WeightsReadOnLevels → UnramifiedProPWeightStatement → SL) ∧ (SL → CurveOrEdgesDichotomy → ProPElementInTraceAtAllLevels → UnramifiedProfiniteWeightStatement) ∧ (GroupOfLevel → WeightsReadOnLevels → ProPElementInTraceAtAllLevels → LocalConverseWeights → ProfiniteCurveActionConsequence) ∧ (BaseNormalForm → UnramifiedProfiniteWeightStatement → ProfiniteCurveActionConsequence → ClosedFibresAreCurves → ProfiniteGroupCurveLaw) ∧ (BaseNormalForm → LocalConverseWeights → ClosedFibresAreCurves → WeightsNoFiniteOrbitOfCurve) ∧ (H1 → L0) ∧ (BaseNormalForm → UnramifiedProPWeightStatement → L0 → LocalConverseWeights → ClosedFibresAreCurves → ClosedProPCriterion) ∧ (H1 → CyclotomicOfOpenImageAndInertia) ∧ (CyclotomicOfOpenImageAndInertia → CurveOfOpenImageAndInertia)
end ProPGrothendieck.MarkedSurfaceGroups
