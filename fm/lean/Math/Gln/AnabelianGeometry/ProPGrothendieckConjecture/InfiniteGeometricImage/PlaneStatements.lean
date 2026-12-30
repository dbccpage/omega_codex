import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SolubleCaseStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LeafStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.PolynomialLayers

noncomputable section
namespace ProPGrothendieck.SO.P
open PowerSeries Matrix ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology Classical
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] (K : Subgroup (MulAut Q)) (θ d : MulAut Q →₀ ℂ_[p]) (α β : ℂ_[p]) {U : Subgroup Q} (x : Q → ℂ_[p]) (a : Q → Polynomial ℂ_[p])
variable (U) in
def IsWeightPlane : Prop := IsZeroExtendedHom U x ∧ x ≠ 0 ∧ lw θ x = α • x ∧ lw d x = 0 ∧ (∃ N, ∀ y, (a y).natDegree ≤ N) ∧ ∀ n f, (f = fun y => (a y).coeff n) → IsZeroExtendedHom U f ∧ lw d f = (if n = 0 then x else 0) ∧ lw θ f = β • f + fun y => (a y).derivative.coeff n
def ad (j : ℕ) : (Q → ℂ_[p]) → Q → ℂ_[p] := (fun A => br (lw θ) A + (β - α) • A)^[j] (lw d)
def IsOneWeightModulo (m : ℕ) : Prop := ∀ S : Finset (Q → ℂ_[p]), (∀ φ ∈ S, IsPolynomialAlongLayer φ) → ∃ b : MulAut Q →₀ ℂ_[p], (∀ k ∈ b.support, k ∈ K) ∧ ∀ φ ∈ S, ad θ d α β m φ = lw b φ
def AdjointWordsNilpotent : Prop := ∀ φ, IsPolynomialAlongLayer φ → ∃ N, ∀ l : List ℕ, l.length = N → l.foldr (ad θ d α β) φ = 0
def tj (e : ℂ_[p]) (j : ℕ) (ψ : U →* ℂ_[p]) : ℂ_[p] := LinearMap.trace _ _ ((Classical.epsilon fun A : Module.End ℂ_[p] (ContinuousTwistedCocycles ψ) => ∀ c y, (A c).1 y = lw θ (Function.extend (↑) c.1 0) y.1) ^ j) - if ψ = 1 then e ^ j else 0
variable (t : U →* ℂ_[p]) (E : U → PolynomialPowerSeries ℂ_[p]⟦X⟧)
def PlaneCharacter (y : U) : PolynomialPowerSeries ℂ_[p]⟦X⟧ := mk fun j => (t y / j.factorial) • (.C (rescale (x y) (exp _)) * (a y ^ j).map C)
def PlaneCocycles : Submodule (PolynomialPowerSeries ℂ_[p]⟦X⟧) (U → PolynomialPowerSeries ℂ_[p]⟦X⟧) := .span _ {c | (∀ i n j, Continuous (cf i n j ∘ c)) ∧ ∀ y z, c (y * z) = c y + E y * c z}
def WordKilledCocycles (n : ℕ) : Submodule (PolynomialPowerSeries ℂ_[p]⟦X⟧) (U → PolynomialPowerSeries ℂ_[p]⟦X⟧) := .span _ {c | c ∈ PlaneCocycles E ∧ ∀ l : List (U → U), l.length = n → (∀ k' ∈ l, ∃ k ∈ K, ∀ y, (k' y : Q) = k y) → l.foldr (fun k b => b ∘ k - b) c = 0}
def ActsOnCoefficients (L : (Q → ℂ_[p]) → Q → ℂ_[p]) (c c' : U → PolynomialPowerSeries ℂ_[p]⟦X⟧) : Prop := ∀ i n j y, cf i n j (c' y) = L (Function.extend (↑) (cf i n j ∘ c) 0) y
def WordFlagComplemented : Prop := ∀ n, ∃ S, WordKilledCocycles K E n ⊓ S = ⊥ ∧ WordKilledCocycles K E n ⊔ S = PlaneCocycles E
def Lw (m : ℕ) (z : ℕ → PolynomialPowerSeries (Polynomial ℂ_[p])) : Prop := ∀ n z', z' = mp Polynomial.coeToPowerSeries.ringHom (z n) → HasOrderAtLeast 1 z' ∧ ∀ c ∈ WordKilledCocycles K E (n + 1), ∀ c', ActsOnCoefficients (ad θ d α β m) c c' → c' - z' • c ∈ WordKilledCocycles K E n
def Ba {r : ℕ} (b : Fin r → U → PolynomialPowerSeries ℂ_[p]⟦X⟧) (μ : Fin r → ℂ_[p]) (B : Matrix (Fin r) (Fin r) (PolynomialPowerSeries ℂ_[p]⟦X⟧)) : Prop := LinearIndependent (PolynomialPowerSeries ℂ_[p]⟦X⟧) b ∧ Submodule.span _ (Set.range b) = PlaneCocycles E ∧
  ∀ i, ActsOnCoefficients (lw θ) (b i) (D0 α β ∘ b i - μ i • b i) ∧ ActsOnCoefficients (lw d) (b i) ((fun y => X * dw (b i y)) - ∑ j, B j i • b j)
variable (p U) in
def K3 : Subgroup (MulAut Q) := HomologyTrivialStabilizer p K U ⊓ Subgroup.closure {k | ∀ φ : Q → ℂ_[p], Continuous φ → (∀ l : List Q, l.length = 3 → (∀ y ∈ l, y ∈ U) → SurfaceGroupOuterActions.IteratedDifference₂ l φ = 0) → ∀ y ∈ U, φ (k y) = φ y}
end
def ForallWeightPlanes (T : ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] (_ : Subgroup (MulAut Q)) (_ _ : MulAut Q →₀ ℂ_[p]) (_ _ : ℂ_[p]) (_ : Subgroup Q), (Q → ℂ_[p]) → (Q → Polynomial ℂ_[p]) → Prop) : Prop :=
  ForAllGroupRingPairs fun p _ Q _ _ _ G θ d U => ∀ α β x a, α ≠ 0 → IsWeightPlane θ d α β U x a → T p Q G θ d α β U x a
def ForallUnipotentAtTorsion (T : ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] (_ : Subgroup (MulAut Q)) (_ _ : MulAut Q →₀ ℂ_[p]) (_ _ : ℂ_[p]) (_ : Subgroup Q), (Q → ℂ_[p]) → (Q → Polynomial ℂ_[p]) → Prop) : Prop :=
  ForallWeightPlanes fun p _ Q _ _ G θ d α β U x a => ∀ K ≤ HomologyTrivialStabilizer p G U, (∃ G' ≤ G, G'.relIndex G ≠ 0 ∧ G' ≤ Subgroup.normalizer (K : Set _)) → (∀ ψ ∈ FiniteOrderCharacters₂ p U, IsUnipotentOnCocycles K ψ) → T p Q K θ d α β U x a
def CocyclesFromFoxValues : Prop := ForallWeightPlanes fun p _ _ _ _ G _ _ _ _ U x a => ∀ h (z : _ → U) (χ : _ →* SurfacePowerSeriesRing p h), IsUniversalSurfaceCharacter z χ → ∀ t ∈ FiniteOrderCharacters₂ p U, ∀ E, E = PlaneCharacter x a t → (∃ ev : SurfacePowerSeriesRing p h →+* _, (∀ y, ev (χ y) = E y) ∧ (∀ i n j, Continuous (cf i n j ∘ ev)) ∧ ∀ c ∈ ContinuousTwistedCocycles χ, ev ∘ c ∈ PlaneCocycles E) ∧
  (∀ w, SurfaceGroupOuterActions.mu (E ∘ z - 1) w = 0 ↔ ∃ c ∈ PlaneCocycles E, c ∘ z = w) ∧ (∀ c ∈ PlaneCocycles E, (c ∘ z = 0 → c = 0) ∧ ∀ i n j, IsPolynomialAlongLayer (Function.extend Subtype.val (cf i n j ∘ c) 0)) ∧ ∀ k ∈ G, ∀ y : U, ∃ A : _ → PolynomialPowerSeries ℂ_[p]⟦X⟧, (∀ e i n, cf i (n + 1) 0 (A e) = 0) ∧
    (∀ c ∈ ContinuousTwistedCocycles t, lg k (Function.extend (↑) c 0) y = ∑ e, cf 0 0 0 (A e) * c (z e)) ∧ ∀ c ∈ PlaneCocycles E, ∀ i n j, lg k (Function.extend (↑) (cf i n j ∘ c) 0) y = cf i n j (∑ e, A e * c (z e))
def GradedBasesMoments : Prop := ForallWeightPlanes fun p _ _ _ _ _ θ d α β U x a => ∃ r, ∀ t ∈ FiniteOrderCharacters₂ p U, ∃ (b : Fin r → _) (μ B e : _) (m : ℕ), Ba θ d α β (PlaneCharacter x a t) b μ B ∧ (m = 0 ↔ t ≠ 1) ∧ tj θ e 1 t = -∑ i, μ i ∧ tj θ e 2 t + 2 * α * β * m = ∑ i, μ i ^ 2
def FlagInBasis : Prop := ForallUnipotentAtTorsion fun p _ _ _ _ K θ d α β U x a => ∃ N, ∀ t ∈ FiniteOrderCharacters₂ p U, ∀ m, (IsOneWeightModulo K θ d α β m → Lw K θ d α β (PlaneCharacter x a t) m 0) ∧ ∀ r (b : Fin r → _) μ B z, Ba θ d α β (PlaneCharacter x a t) b μ B → Lw K θ d α β (PlaneCharacter x a t) (m + 1) z →
  (α = β → m = 0 ∨ AdjointWordsNilpotent θ d α β) → IsErrorLoweredFlag α β μ B m N ((-1 : ℤ) ^ m • z) fun n => (WordKilledCocycles K (PlaneCharacter x a t) n).comap (Fintype.linearCombination _ b)
def L2 : Prop := ForallUnipotentAtTorsion fun p _ _ _ _ K θ d α β U x a => ∀ t ∈ FiniteOrderCharacters₂ p U, ∀ s ∈ FiniteOrderCharacters₂ p U, (∀ y : U, x y = 0 → s y = 1) → ∀ r (b b' : Fin r → _) μ μ' B B', Ba θ d α β (PlaneCharacter x a t) b μ B → Ba θ d α β (PlaneCharacter x a (t * s)) b' μ' B' →
  ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ℂ_[p] Ω) (j j' : ℂ_[p]⟦X⟧ →ₐ[ℂ_[p]] Ω) (u : _), j X ≠ 0 ∧ j' X = j X ∧ IntertwinesResidues β μ μ' (j (C α * X) • B.map (mp j.toRingHom)) (j (C α * X) • B'.map (mp j'.toRingHom)) u ∧ ∀ n,
    (Submodule.span (PolynomialPowerSeries Ω) ((mp j.toRingHom ∘ ·) '' ((WordKilledCocycles K (PlaneCharacter x a t) n).comap (Fintype.linearCombination _ b) : Set _))).map u.mulVecLin = Submodule.span _ ((mp j'.toRingHom ∘ ·) '' ((WordKilledCocycles K (PlaneCharacter x a (t * s)) n).comap (Fintype.linearCombination _ b') : Set _))
def JumpAlongLeaf : Prop := ForallUnipotentAtTorsion fun p _ _ _ _ K θ d α β U x a => ∀ m z, HasWeightSigns α β → (α = β → m = 0 ∨ AdjointWordsNilpotent θ d α β) → (∀ t ∈ FiniteOrderCharacters₂ p U, Lw K θ d α β (PlaneCharacter x a t) (m + 1) z) → ∀ t ∈ FiniteOrderCharacters₂ p U, ∀ s ∈ FiniteOrderCharacters₂ p U, (∀ y : U, x y = 0 → s y = 1) → t ≠ 1 →
  WordFlagComplemented K (PlaneCharacter x a t) → ∃ (e : _) (c : ℕ), (t * s = 1 → c ≠ 0) ∧ tj θ e 1 (t * s) = tj θ e 1 t ∧ tj θ e 2 (t * s) + 2 * α * β * c = tj θ e 2 t
def ExistsComplementedPoint : Prop := ForallUnipotentAtTorsion fun p _ _ _ _ K _ _ _ _ U x a => ∃ t ∈ FiniteOrderCharacters₂ p U, t ≠ 1 ∧ (∀ y : U, x y = 0 → t y = 1) ∧ WordFlagComplemented K (PlaneCharacter x a t)
def MomentDifferencesInfiniteSupport : Prop := ForAllGroupRingPairs fun p _ _ _ _ _ _ θ _ U => ∃ e, ∀ j ≤ 2, ∀ s ∈ FiniteOrderCharacters₂ p U, {t | t ∈ FiniteOrderCharacters₂ p U ∧ tj θ e j (t * s) ≠ tj θ e j t}.Finite → tj θ e j s = tj θ e j (1 : U →* _)
def NoPlaneInnerError : Prop := ForallWeightPlanes fun _ _ _ _ _ G θ d α β U _ _ => ∀ m, MulAut.conj.range ≤ G → IsOneWeightModulo (U.map MulAut.conj) θ d α β (m + 1) → (α = β → m = 0 ∨ AdjointWordsNilpotent θ d α β) → ¬ HasWeightSigns α β
def NoPlaneConstantMoments : Prop := ForallUnipotentAtTorsion fun p _ _ _ _ K θ d α β U _ _ => ∀ m e, IsOneWeightModulo K θ d α β (m + 1) → (α = β → AdjointWordsNilpotent θ d α β) → (∀ j ≤ 2, ∀ t ∈ FiniteOrderCharacters₂ p U, tj θ e j t = tj θ e j (1 : U →* _)) → ¬ HasWeightSigns α β
def R3 : Prop := ForallSurfaceGroups fun p _ Y => ∀ D (U : Subgroup Y.Q), IsCompactOverInner D → IsVirtuallyUnipotentOnLayers D → IsOpenCharacteristicSubgroup U → ∀ ψ ∈ FiniteOrderCharacters₂ p U, IsUnipotentOnCocycles (K3 p D U) ψ
def SingleWeightLifts : Prop := ForallSurfaceGroups fun p _ Y => ∀ D (s : MulAut Y.Q) O, IsCompactOverInner D → IsVirtuallyUnipotentOnLayers D → HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ s → s ∈ Subgroup.normalizer (D : Set _) → IsOpenCharacteristicSubgroup O → ∀ U ≤ O, IsOpenCharacteristicSubgroup U → ∀ N ∈ uu O D, ∀ κ, (∀ l, IsZeroExtendedHom O l → lg s (N l) + κ • N l = N (lg s l)) →
  ∃ (d : _ →₀ ℂ_[p]) (m : ℕ), (∀ k ∈ d.support, k ∈ D ∧ HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k) ∧ (∀ l, IsZeroExtendedHom O l → lw d l = N l) ∧ IsOneWeightModulo (K3 p (D ⊓ Subgroup.closure {k | HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k}) U) (.single s 1) d 0 κ (m + 1) ∧ AdjointWordsNilpotent (.single s 1) d 0 κ
def ConstantMomentsOrInnerKernel : Prop := ForallSurfaceGroups fun p _ Y => ∀ G (s : MulAut Y.Q), IsInfiniteNodeFree G → PowerKeptOnFlags G s → HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ s → ∀ O, IsOpenCharacteristicSubgroup O → ∃ U ≤ O, IsOpenCharacteristicSubgroup U ∧ ((∃ e : ℂ_[p], ∀ j ≤ 2, ∀ t ∈ FiniteOrderCharacters₂ p U, tj (.single s 1) e j t = tj (.single s 1) e j (1 : U →* _)) ∨ K3 p G U ≤ U.map MulAut.conj)
def BilinearFormBlocks : Prop := ∀ (k V : Type) [Field k] [CharZero k] [IsAlgClosed k] [AddCommGroup V] [Module k V] [FiniteDimensional k V] (ω : LinearMap.BilinForm k V) (T N : Module.End k V) (e κ : k), ω.Nondegenerate → e ≠ 0 → N ≠ 0 → IsNilpotent N →
  (∀ u v, ω (T u) v + ω u (T v) = e * ω u v ∧ ω (N u) v + ω u (N v) = 0) → T * N + κ • N = N * T → (∀ (β : k) u (m : ℕ), ((T - β • 1) ^ m) u = 0 → N u ≠ 0 → N (N u) = 0 → T (N u) = (β - κ) • N u → β = 0 ∨ ∃ q : ℚ, 0 ≤ q ∧ β - κ = q * κ) →
  (∃ w : ℚ, w ≠ 0 ∧ κ = w * e) ∧ (κ = e → ∀ (β : k) u (m : ℕ), ((T - β • 1) ^ m) u = 0 → N u ≠ 0 → β = 0 ∨ β = e ∨ β = 2 * e)
def PlaneImplications : Prop := LogarithmsOnPolynomialFunctions → CocyclesFromFoxValues ∧ MomentDifferencesInfiniteSupport ∧ SingleWeightLifts ∧ (CocyclesFromFoxValues → (ExistsEigenbasis → GradedSequenceCount → ST → GradedBasesMoments) ∧ FlagInBasis ∧ (LeafTranslationRingHom → LA → (ST → GradedBasesMoments → L2) ∧ (GenusZeroExample → ST → GradedBasesMoments → FlagInBasis → ExistsComplementedPoint)) ∧ (TwoLeafPointsFirstGood → GradedBasesMoments → FlagInBasis → L2 → JumpAlongLeaf) ∧ (JumpAlongLeaf → (MomentDifferencesInfiniteSupport → NoPlaneInnerError) ∧ (FlagInBasis → ExistsComplementedPoint → NoPlaneConstantMoments))) ∧ (WeightSignsExist → NoPlaneInnerError → NoPlaneConstantMoments → R3 → SingleWeightLifts → ConstantMomentsOrInnerKernel → BilinearFormBlocks → UnipotentSubgroupWeights)
end ProPGrothendieck.SO.P
