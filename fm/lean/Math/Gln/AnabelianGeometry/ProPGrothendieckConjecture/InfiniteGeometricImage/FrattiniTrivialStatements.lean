import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SolubleCaseStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.DegreeTwoStatements

noncomputable section
namespace ProPGrothendieck.SO.C
open Filter MvPowerSeries Polynomial ProPGrothendieck.IR
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open MulAut (conj)
open scoped MvPowerSeries.WithPiTopology
section
variable (p : ℕ) [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] (k s t : MulAut Q) (H U O : Subgroup Q)
def IsFrattiniTrivial : Prop := Continuous k ∧ ∀ f : Q → ZMod p, IsZeroExtendedHom ⊤ f → f ∘ k = f
def IsOpenInvariant : Prop := IsOpen (U : Set Q) ∧ ∀ y, k y ∈ U ↔ y ∈ U
def IsNormalIn : Prop := O ≤ U ∧ U ≤ Subgroup.normalizer (O : Set Q)
def tr : ℂ_[p] := LinearMap.trace _ _ (Classical.epsilon fun A : Module.End ℂ_[p] (Submodule.span ℂ_[p] {l : Q → ℂ_[p] | IsZeroExtendedHom U l}) => ∀ l, (A l).1 = l.1 ∘ k)
def PowerFixedForms : Set (Q → ℤ_[p]) := {l | IsZeroExtendedHom U l ∧ ∃ n ≠ 0, l ∘ ⇑(k ^ (n : ℕ)) = l}
def fx : ℕ := Module.finrank ℤ_[p] (Submodule.span ℤ_[p] (PowerFixedForms p k U))
def nx : Subgroup Q := Subgroup.closure {y ∈ U | ∀ l ∈ PowerFixedForms p t U, ∀ n ≠ 0, ∀ P : ℤ_[p][X], aeval (LinearMap.funLeft ℤ_[p] ℤ_[p] (s ^ (n : ℕ)) : Module.End _ _) P l = 0 →
  (∀ z : ℂ_[p], IsOfFinOrder z → P.eval₂ (zC p) z ≠ 0) → (p : ℤ_[p]) ∣ l y}
def hh : Subgroup Q := ⨅ i, (nx p s t)^[i] U
def HasUniformTraces : Prop := ∀ V : Subgroup Q, IsOpen (V : Set Q) → ∀ᶠ j in atTop, ∀ n : ℕ, 2 - tr p (k ^ (p ^ j * n)) V = V.index * (2 - tr p (k ^ (p ^ j * n)) ⊤)
variable {p}
def IsNormOfForm (l l' : Q → ℤ_[p]) : Prop := IsZeroExtendedHom U l ∧ IsZeroExtendedHom O l' ∧ ∀ z, (∀ y ∈ U, y⁻¹ * z * y ∈ O) → l z = AbsoluteGrothendieck.SurfaceGroupFreeCover.cor U O l' z
def IsUniversalNormForm (l : Q → ℤ_[p]) : Prop := ∀ O ≤ U, IsOpen (O : Set Q) → H ≤ O → ∃ l', IsNormOfForm U O l l' ∧ ∀ y ∈ H, l' y = 0
def MoveIndependently (x : Q) : Prop := ∃ C : ℝ, (∀ a b : ℕ, ∃ l : Q → ℤ_[p], IsZeroExtendedHom U l ∧ max ‖(a : ℤ_[p])‖ ‖(b : ℤ_[p])‖ ≤ C * ‖l ((s ^ a * t ^ b) x) - l x‖) ∨
  ∃ l : Q → ℤ_[p], IsZeroExtendedHom U l ∧ l ∘ t = l ∧ ∀ a : ℕ, ‖(a : ℤ_[p])‖ ≤ C * ‖l ((s ^ a) x) - l x‖
variable {U} in
def NearOnCocycleJets {h : ℕ} (χ : U →* SurfacePowerSeriesRing p h) (c : ℕ) (ε : ℝ) (y z : U) : Prop := ∀ d ∈ ContinuousTwistedCocycles χ, ∀ I : _ →₀ ℕ, I.degree < c → ‖coeff I (d y - d z)‖ ≤ ε
end
def ForallCommutingPairs (T : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p), MulAut Y.Q → MulAut Y.Q → Prop) : Prop := ForallSurfaceGroups fun p _ Y => ∀ s t q, HasMultiplier₂ s q → ¬ IsOfFinOrder q → HasMultiplier₂ t 1 → Commute s t → IsFrattiniTrivial p s → IsFrattiniTrivial p t → T p Y s t
def IntersectionNumbers : Prop := ForallSurfaceGroups fun p _ Y => ∃ I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p], ∀ U : Subgroup Y.Q, IsOpen (U : Set Y.Q) → (∀ l, IsZeroExtendedHom U l ↔ ∃ y ∈ U, I U y = l) ∧ (∀ y z, I U y z = -I U z y) ∧ (∀ k q, HasMultiplier₂ k q → IsOpenInvariant k U → ∀ y z, I U (k y) (k z) = q * I U y z) ∧
  (∀ O ≤ U, IsOpen (O : Set Y.Q) → ∀ y ∈ O, IsNormOfForm U O (I U y) (I O y)) ∧ ∀ h (a b : Fin h → U), IsProPSurfaceGroup p a b → ∃ e : ℤ_[p]ˣ, ∀ y z, I U y z = e * ∑ i, (I U y (a i) * I U z (b i) - I U y (b i) * I U z (a i))
def LefschetzNumbersIntegralSum : Prop := ForallSurfaceGroups fun p _ Y => ∀ (k : MulAut Y.Q) (U N : Subgroup Y.Q), HasMultiplier₂ k 1 → IsOpenInvariant k U → IsOpen (N : Set Y.Q) → ∃ a : U →₀ ℤ_[p], ∀ O ≥ N, IsNormalIn U O → IsOpenInvariant k O → ∀ x ∈ U,
  2 - tr p (conj x * k) O = a.sum fun h c => zC p c * Nat.card {y : U ⧸ O.subgroupOf U // y.out.1⁻¹ * x * k y.out * h ∈ O}
def LongOrbits : Prop := ForallSurfaceGroups fun p _ Y => ∀ (u s : MulAut Y.Q) (U O : Subgroup Y.Q), ∀ z ∈ O, ∀ x ∈ U, ∀ M : ℕ, HasMultiplier₂ u 1 → IsFrattiniTrivial p s → IsOpen (O : Set Y.Q) → IsNormalIn U O → (∀ y ∈ U, y⁻¹ * u y ∈ O ∧ y⁻¹ * s y ∈ O) → s * u = conj z * u * s →
  (∀ o ∈ O, ∀ y ∈ U, ¬ Commute (conj (x * o) * u) (conj y * s ^ p ^ M)) → ‖2 - tr p (conj x * u) O‖ * p ^ M ≤ 1
def ForallJetCharacterData (T : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (U : Subgroup Y.Q) (h : ℕ), (U →* SurfacePowerSeriesRing p h) → ℕ → ℝ → Prop) : Prop := ForallSurfaceGroups fun p _ Y => ∀ (U : Subgroup Y.Q) h (x : _ → U) χ c, IsUniversalSurfaceCharacter x χ → ∃ C, T p Y U h χ c C
def PrimitiveBracketLosesDegree : Prop := ForallJetCharacterData fun p _ Y U _ χ c C => ∀ (f : Y.Q → ℤ_[p]) (x y : U) ε, IsZeroExtendedHom U f → IsUnit (f x) → ‖f y‖ ≤ ε → NearOnCocycleJets χ (c + 3) ε (x * y) (y * x) → NearOnCocycleJets χ (c + 2) (C * ε) y 1
def IterateSizeBound : Prop := ForallJetCharacterData fun p _ _ U _ χ c C => ∀ k (n : ℕ) (y z : U) ε, IsFrattiniTrivial p k → IsOpenInvariant k U → z = (k ^ n) y → NearOnCocycleJets χ c ε y 1 → NearOnCocycleJets χ c (C * ‖(n : ℤ_[p])‖ * ε) z y
def IndependentMotionEstimate : Prop := ForallCommutingPairs fun p _ Y s t => ∀ U (f : Y.Q → ℤ_[p]) x, IsOpenInvariant s U → IsOpenInvariant t U → IsZeroExtendedHom U f → IsUnit (f x) → MoveIndependently (p := p) s t U x → ∃ O : OpenSubgroup Y.Q, ∀ j, ∀ᶠ k in atTop, ∀ o ∈ O, ∀ y ∈ U,
  ¬ Commute (conj (x * o) * t ^ p ^ k) (conj y * s ^ p ^ (j * k))
def S1 : Prop := ForallCommutingPairs fun p _ _ _ t => ∀ O, IsOpenCharacteristicSubgroup O → ∃ P : ℂ_[p][X], P.Separable ∧ EqOnHomology O (aeval (pb t) P) 0
def K2 : Prop := ForallCommutingPairs fun p _ Y s t => ∀ x ≠ 1, ∃ (U : _) (f : Y.Q → ℤ_[p]) (N : ℕ), IsOpenInvariant (s ^ p ^ N) U ∧ IsOpenInvariant (t ^ p ^ N) U ∧ IsZeroExtendedHom U f ∧ IsUnit (f x) ∧ MoveIndependently (p := p) (s ^ p ^ N) (t ^ p ^ N) U x
def CommutingPairUniform : Prop := ForallCommutingPairs fun p _ _ _ t => HasUniformTraces p t
def FixedRankIndexFormula : Prop := ForallCommutingPairs fun p _ Y _ t => ∃ m, ∀ V : Subgroup Y.Q, IsOpen (V : Set Y.Q) → fx p t V = 2 * (1 + V.index * m)
def ProfiniteDepthStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] (U : Subgroup Q), AbsoluteGrothendieck.SecondMomentDistributions.ProP p Q → Finite {f : Q → ZMod p // IsZeroExtendedHom ⊤ f} → IsOpenCharacteristicSubgroup U → ∃ c, ∀ k, IsFrattiniTrivial p k → ∀ (n : ℕ) (O : Subgroup Q),
  (∀ y, y ∈ O ↔ y ∈ U ∧ ∀ l : Q → ℤ_[p], IsZeroExtendedHom U l → (p : ℤ_[p]) ^ n ∣ l y) → (∀ y, y⁻¹ * (k ^ p ^ (n + c)) y ∈ O) ∧ ∀ f : Q → ZMod p, IsZeroExtendedHom O f → f ∘ ⇑(k ^ p ^ (n + c)) = f
def M0 : Prop := ForallCommutingPairs fun p _ _ _ t => fx p t ⊤ ≠ 2
def T1 : Prop := ForallCommutingPairs fun p _ Y s t => ∀ V : Subgroup Y.Q, IsOpen (V : Set Y.Q) → IsOpen (nx p s t V : Set Y.Q) ∧ nx p s t V < V ∧ (∀ W ≤ V, IsOpen (W : Set Y.Q) → nx p s t W ≤ nx p s t V) ∧
  (∀ k ∈ Subgroup.closure {s, t} ⊔ In Y, IsOpenInvariant k V → IsOpenInvariant k (nx p s t V)) ∧ ∀ A B : Subgroup Y.Q, AbsoluteGrothendieck.SurfaceGroupFreeCover.IndexPCharacterChain p (nx p s t V) A V → B = nx p s t (nx p s t V) → AbsoluteGrothendieck.SurfaceGroupFreeCover.IndexPCharacterChain p B A (nx p s t V)
def T2 : Prop := ForallCommutingPairs fun p _ Y s t => ∀ V : Subgroup Y.Q, IsOpen (V : Set Y.Q) → ∃ (n : ℕ) (P : ℤ_[p][X]), n ≠ 0 ∧ P.eval 1 ≠ 0 ∧ (∀ y ∈ V, y⁻¹ * (t ^ n) y ∈ hh p s t V) ∧
  ∀ i, EqOnHomology ((nx p s t)^[i] V) (aeval (pb (t ^ n)) (((Polynomial.X - 1) * P).map (zC p))) 0
def CanonicalFreeQuotient : Prop := ForallSurfaceGroups fun p _ Y => ∀ (H V : Subgroup Y.Q), IsClosed (H : Set Y.Q) → IsOpen (V : Set Y.Q) → IsNormalIn V H → ∃ K : Subgroup Y.Q → Subgroup Y.Q, ∀ O ≤ V, IsOpen (O : Set Y.Q) → H ≤ O → H ≤ K O ∧
  (∃ (F : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : IsTopologicalGroup F) (_ : T2Space F) (_ : TotallyDisconnectedSpace F) (π : O →* F), AbsoluteGrothendieck.UniformWeights.Quo O (K O) π ∧ K O ≤ O ∧ AbsoluteGrothendieck.SecondMomentDistributions.IsFreeProP p (⊤ : Subgroup F)) ∧ (∀ k : MulAut Y.Q, Continuous k → IsOpenInvariant k O → (∀ y, k y ∈ H ↔ y ∈ H) → ∀ y ∈ K O, k y ∈ K O) ∧
  (∀ O' ≤ O, IsOpen (O' : Set Y.Q) → H ≤ O' → K O' ≤ K O) ∧ ∀ l : Y.Q → ℤ_[p], IsZeroExtendedHom O l → ((∃ O' ≤ O, IsOpen (O' : Set Y.Q) ∧ H ≤ O' ∧ ∀ y ∈ K O', l y = 0) ∨ ¬ IsUniversalNormForm H O l) ∧ ((∀ y ∈ K O, l y = 0) → IsUniversalNormForm H O l)
def W1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [TotallyDisconnectedSpace F] (s : MulAut F) (q : ℤ_[p]ˣ), p ≠ 2 → AbsoluteGrothendieck.SecondMomentDistributions.ProP p F → AbsoluteGrothendieck.SecondMomentDistributions.IsFreeProP p (⊤ : Subgroup F) → Continuous s → ¬ IsOfFinOrder q →
  (∀ O, IsOpenCharacteristicSubgroup O → ∀ (l : F → ℂ_[p]) β, IsZeroExtendedHom O l → l ≠ 0 → l ∘ s = β • l → IsOfFinOrder (β / zC p q)) → ∀ l m : F → ℤ_[p], IsZeroExtendedHom ⊤ l → IsZeroExtendedHom ⊤ m → ∀ y z, l y * m z = l z * m y
def FixedFormsVanish : Prop := ForallCommutingPairs fun p _ Y s t => ∀ V : Subgroup Y.Q, IsOpen (V : Set Y.Q) → ∀ l ∈ PowerFixedForms p t V, ∀ y ∈ hh p s t V, l y = 0
def FixedRankEqTwiceGenus : Prop := ForallCommutingPairs fun p _ Y _ t => fx p t ⊤ = 2 * Y.g
def OfC : Prop := (IntersectionNumbers → LefschetzNumbersIntegralSum) ∧ (LefschetzNumbersIntegralSum → LongOrbits) ∧ (PrimitiveBracketLosesDegree → IterateSizeBound → IndependentMotionEstimate) ∧ (VirtuallySolubleAction.FiniteOrbitOfAllLayers → S1 → K2) ∧ (LefschetzNumbersIntegralSum → LongOrbits → IndependentMotionEstimate → S1 → K2 → CommutingPairUniform) ∧ (IntersectionNumbers → S1 → CommutingPairUniform → FixedRankIndexFormula ∧ (FixedRankIndexFormula → T1 ∧ (ProfiniteDepthStatement → M0))) ∧ (LefschetzNumbersIntegralSum → LongOrbits → S1 → T1 → T2) ∧ (ProfiniteDepthStatement → W1) ∧
  (IntersectionNumbers → FixedRankIndexFormula → M0 → T1 → T2 → (CanonicalFreeQuotient → W1 → FixedFormsVanish) ∧ (FixedFormsVanish → FixedRankEqTwiceGenus)) ∧ (LF → LongOrbits → FixedRankIndexFormula → FixedRankEqTwiceGenus → OuterCentraliserStatement)
end ProPGrothendieck.SO.C
