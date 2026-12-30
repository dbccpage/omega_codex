import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.MainStatements.BoundedLocalDegrees
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.MainStatements.GeometricIsomorphisms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.RankOneValuationStatements

noncomputable section
namespace ProPGrothendieck.TowerLocalElements
open ProPGrothendieck.Birational₂ Filter Topology
open ProPGrothendieck.CurvesOverTowers (HyperbolicCurve GeometricIsomorphismTheorem HasBoundedLocalDegreesAtPlace IsomorphismsOverBoundedDegreeTowers NumberFieldTowerExamples)
section
variable {p : ℕ} [Fact p.Prime]
def IsLocalAtPlace₂ {k : Type} [Field k] (j : k →+* PadicAlgCl p) (g : k → k) : Prop := ∃ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, ∀ x, j (g x) = σ (j x)
def IsLocalElement (X : HyperbolicCurve) (j : X.kb →+* PadicAlgCl p) (g : X.P) : Prop := ∃ h, IsLocalAtPlace₂ j h ∧ ∀ (a : X.kb) (z : X.T), (z : X.Ω) = a → (g z : X.Ω) = h a
structure IsLocalPart (X Y : HyperbolicCurve) (j : X.kb →+* PadicAlgCl p) (i : X.T →+* Y.T) (r : Y.P →* X.P) : Prop where
  c : Continuous r ∧ Function.Injective r
  e : ∀ g z, i (r g z) = g (i z)
  g : ∀ g, g ∈ r.range ↔ IsLocalElement X j g
  f : ∀ g, X.FixesConstants₄ (r g) ↔ Y.FixesConstants₄ g
end
def ForallPadicEmbeddedCurves (T : ∀ (p _ : ℕ) [Fact p.Prime] (X : HyperbolicCurve), (X.kb →+* PadicAlgCl p) → Prop) : Prop := ∀ (p n : ℕ) [Fact p.Prime] (X : HyperbolicCurve) j, p ≠ 2 → Birational₂.IsGaloisOrFiniteTower ℚ n X.L → T p n X j
def BoundedDegreePlacePreserved : Prop := ∀ (p l n N : ℕ) [Fact p.Prime] (k k' : Type) [Field k] [CharZero k] [IsAlgClosure ℚ k] [Field k'] [CharZero k'] [IsAlgClosure ℚ k'] (B : Subgroup (k ≃ₐ[ℚ] k)) (B' : Subgroup (k' ≃ₐ[ℚ] k')) (β : B ≃ₜ* B') (j : k →+* PadicAlgCl p),
  p ≠ 2 → l.Prime → l ≠ 2 → l ≠ p → IsSubnormalUpToFiniteIndex n B → IsSubnormalUpToFiniteIndex n B' → (∀ a, (∀ g ∈ B, g a = a) → ¬ l ^ N ∣ (minpoly ℚ_[p] (j a)).natDegree) → (∃ g ∈ B, g ≠ 1 ∧ IsLocalAtPlace₂ j g) ∧ ∃ j' : k' →+* PadicAlgCl p, ∀ g : B, IsLocalAtPlace₂ j g.1 ↔ IsLocalAtPlace₂ j' (β g).1
def IsTamePair (l : ℕ) {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (x y : G) : Prop := IsProLElement₂ l x ∧ IsProLElement₂ l y ∧ x * y * x⁻¹ * y⁻¹ ∈ (Subgroup.zpowers (y ^ l ^ 2)).topologicalClosure ∧
  ∀ m > 0, x ^ m ∉ (Subgroup.zpowers y).topologicalClosure ∧ ¬ Commute x (y ^ m)
def ProfiniteSylow : Prop := ∀ (p l : ℕ) (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] (N : Subgroup G) (y z : G), p.Prime → l.Prime → l ≠ p → IsClosed (N : Set G) →
  (∀ n ∈ N, IsProLElement₂ p n ∧ y * n * y⁻¹ ∈ N) → IsProLElement₂ l y → IsProLElement₂ l z → z * y⁻¹ ∈ N → ∃ n ∈ N, n * y * n⁻¹ = z
def N1 : Prop := ∀ (p l N : ℕ) [Fact p.Prime] (D : Subgroup (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)), p ≠ 2 → l.Prime → l ≠ p → IsClosed (D : Set (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)) →
  (∀ U : OpenSubgroup (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p), D ≤ U → ¬ l ^ N ∣ U.toSubgroup.index) → ∃ x ∈ D, ∃ y ∈ D, IsTamePair l x y
def SteinbergSymbolOfTamePair : Prop := ForAllPrimesAndFieldExtensions fun l _ F Ω _ _ _ => ∀ (x y : Ω ≃ₐ[F] Ω) (ζ a b : Ω) (i j i' j' : ℕ), IsTamePair l x y → IsPrimitiveRoot ζ l → a ≠ 0 → b ≠ 0 → a ^ l + b ^ l = 1 → x a = ζ ^ i * a → x b = ζ ^ j * b → y a = ζ ^ i' * a → y b = ζ ^ j' * b →
  (i * j' : ZMod l) = i' * j
def LooseElementsDependent : Prop := ∀ (l : ℕ) [Fact l.Prime] (M : Type) [Field M] (f : M → ZMod l × ZMod l) (a b : M), (∀ u v, u ≠ 0 → v ≠ 0 → f (u * v) = f u + f v) → f (-1) = 0 → (∀ u, u ≠ 0 → u ≠ 1 → (f u).1 * (f (1 - u)).2 = (f u).2 * (f (1 - u)).1) →
  (∀ u ∈ ({a, b} : Set M), u ≠ 0 ∧ u ≠ 1 ∧ f (1 - u) ≠ 0 ∧ f (1 - u) ≠ f u) → (f a).1 * (f b).2 = (f a).2 * (f b).1
def ForallAlgClosuresOfRat (T : ∀ (l : ℕ) [Fact l.Prime] (k : Type) [Field k] [CharZero k], Prop) : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosure ℚ k], l ≠ 2 → T l k
def ValuationApproximation₂ : Prop := ∀ (M : Type) [Field M] [CharZero M] [Algebra.IsAlgebraic ℚ M] (V W : ValuationSubring M) (a b : M), V ≠ ⊤ → W ≠ ⊤ → V ≠ W → a ≠ 0 → b ≠ 0 → ∃ u, V.valuation u < V.valuation a ∧ W.valuation (u - 1) < W.valuation b
def TamePairValuationExists : Prop := ForallAlgClosuresOfRat fun l _ k _ _ => ∀ x y : k ≃ₐ[ℚ] k, IsTamePair l x y → ∃ W ≠ ⊤, PreservesValuationSubring₂ W x ∧ PreservesValuationSubring₂ W y
def FixedValuationUnique : Prop := ForallAlgClosuresOfRat fun l _ k _ _ => ∀ (y : k ≃ₐ[ℚ] k) V W, y ≠ 1 → IsProLElement₂ l y → FixesPowerRootsOfUnity l y → V ≠ ⊤ → W ≠ ⊤ → PreservesValuationSubring₂ V y → PreservesValuationSubring₂ W y → V = W
def TameValuationClosedSubgroups : Prop := ForallAlgClosuresOfRat fun l _ k _ _ => ∀ (A : Subgroup (k ≃ₐ[ℚ] k)) W, W ≠ ⊤ → W.valuation (l : k) = 1 → IsClosed (A : Set (k ≃ₐ[ℚ] k)) → (∀ g ∈ A, IsProLElement₂ l g ∧ PreservesValuationSubring₂ W g) → ∀ g ∈ ⁅A, A⁆, ∀ h ∈ ⁅A, A⁆, Commute g h
def PlacesAndEmbeddings₂ : Prop := ForallAlgClosuresOfRat fun p _ k _ _ => (∀ W : ValuationSubring k, W.valuation (p : k) < 1 → ∃ j : k →+* PadicAlgCl p, ∀ x, x ∈ W ↔ ‖j x‖ ≤ 1) ∧ ∀ j : k →+* PadicAlgCl p, (∀ g : k ≃ₐ[ℚ] k, IsLocalAtPlace₂ j g ↔ ∀ x, ‖j (g x)‖ ≤ 1 ↔ ‖j x‖ ≤ 1) ∧
  ∃ ρ : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) →* k ≃ₐ[ℚ] k, Continuous ρ ∧ Function.Injective ρ ∧ ∀ σ x, j (ρ σ x) = σ (j x)
def LocalPartCompletionExists : Prop := ForallPadicEmbeddedCurves fun p n _ X j => ∃ Y i r, IsLocalPart X Y j i r ∧ Birational₂.IsGaloisOrFiniteTower ℚ_[p] (n + 2) Y.L
def SurjectiveAlgebraicLocalPart : Prop := ForallPadicEmbeddedCurves fun p n _ X j => ∃ Y i r, IsLocalPart X Y j i r ∧ Function.Surjective i ∧ Algebra.IsAlgebraic ℚ Y.L ∧ ((∃ g : Y.P, ¬ Y.FixesConstants₄ g) → HyperbolicCurves.IsGaloisTowerOverSubPadic p (n + 2) Y.L)
def GeometricCentralizerTrivial₂ : Prop := ∀ (X : HyperbolicCurve) (c : X.T ≃+* X.T), Algebra.IsAlgebraic ℚ X.L → (∀ᶠ g : X.P in 𝓝 1, X.FixesConstants₄ g → ∀ z, c (g z) = g (c z)) → ∀ z, c z = z
def PlacesMatched : Prop := ∀ (p l n : ℕ) [Fact p.Prime] (X Y : HyperbolicCurve) (α : X.P ≃ₜ* Y.P), p ≠ 2 → l.Prime → l ≠ 2 → l ≠ p → Birational₂.IsGaloisOrFiniteTower ℚ n X.L → Birational₂.IsGaloisOrFiniteTower ℚ n Y.L → ¬ IsAlgClosed Y.L → HasBoundedLocalDegreesAtPlace p l X.L →
  (∀ g, Y.FixesConstants₄ (α g) ↔ X.FixesConstants₄ g) ∧ ∃ (j : X.kb →+* PadicAlgCl p) (j' : Y.kb →+* PadicAlgCl p), (∃ g, IsLocalElement X j g ∧ ¬ X.FixesConstants₄ g) ∧ ∀ g, IsLocalElement X j g ↔ IsLocalElement Y j' (α g)
def OfN : Prop := ProfiniteSylow ∧ (ProfiniteSylow → N1) ∧ SteinbergSymbolOfTamePair ∧ LooseElementsDependent ∧ ValuationApproximation₂ ∧ (ValuationApproximation₂ → (SteinbergSymbolOfTamePair → LooseElementsDependent → TamePairValuationExists) ∧ FixedValuationUnique) ∧ TameValuationClosedSubgroups ∧ PlacesAndEmbeddings₂ ∧ (PlacesAndEmbeddings₂ → (ProfiniteSylow → N1 → TamePairValuationExists → FixedValuationUnique → TameValuationClosedSubgroups → BoundedDegreePlacePreserved) ∧ LocalPartCompletionExists ∧ SurjectiveAlgebraicLocalPart) ∧ GeometricCentralizerTrivial₂ ∧ NumberFieldTowerExamples ∧ (BoundedDegreePlacePreserved → PlacesMatched) ∧ (GeometricIsomorphismTheorem → PlacesMatched → LocalPartCompletionExists → SurjectiveAlgebraicLocalPart → GeometricCentralizerTrivial₂ → IsomorphismsOverBoundedDegreeTowers)
end ProPGrothendieck.TowerLocalElements
