import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.TameDefs

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix NormedSpace
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
attribute [local instance 100] LieRing.ofAssociativeRing
structure Fr (p : ℕ) [Fact p.Prime] where
  (Q E J I : Type)
  [q1 : Group Q] [q2 : TopologicalSpace Q] [q3 : IsTopologicalGroup Q] [q4 : CompactSpace Q] [q5 : T2Space Q] [q6 : TotallyDisconnectedSpace Q]
  [e1 : Group E] [e2 : TopologicalSpace E] [e3 : IsTopologicalGroup E] [e4 : CompactSpace E] [e5 : T2Space E] [e6 : TotallyDisconnectedSpace E]
  [j1 : Group J] [j2 : TopologicalSpace J] [j3 : IsTopologicalGroup J] [j4 : CompactSpace J] [i1 : Fintype I] [i2 : DecidableEq I] [i3 : Nontrivial I]
  z : I → Q
  j : J →* E
  κ : E →* MulAut Q
  G : Subgroup E
  χ : E →* ℤ_[p]ˣ
  odd : p ≠ 2
  pro : ProP p Q
  fr : ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ α : I → P, ∃! t : Q →* P, IsLocallyConstant t ∧ t ∘ z = α
  con : Continuous j ∧ Continuous χ ∧ Continuous fun x : E × Q => κ x.1 x.2
  inn : j.range.Normal ∧ j.range ≤ G
  geo : G.Normal ∧ IsClosed (G : Set E) ∧ G ≤ χ.ker ∧ Infinite χ.range
  sm : ∀ (e : E) (l : Q →* Multiplicative ℤ_[p]), Continuous l → ∀ q, (p : ℤ_[p]) ∣ (l (κ e q / q)).toAdd
attribute [instance] Fr.q1 Fr.q2 Fr.q3 Fr.q4 Fr.q5 Fr.q6 Fr.e1 Fr.e2 Fr.e3 Fr.e4 Fr.e5 Fr.e6 Fr.j1 Fr.j2 Fr.j3 Fr.j4 Fr.i1 Fr.i2 Fr.i3
abbrev Fr.F {p : ℕ} [Fact p.Prime] (X : Fr p) : Type := X.Q → ℂ_[p]
section
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {σ τ n : Type} [Fintype n] [DecidableEq n]
def IsKilledByIteratedDifferences (O : Subgroup X.Q) (c : ℕ) (f : X.F) : Prop := Continuous f ∧ ∀ l : List X.Q, l.length = c → (∀ x ∈ l, x ∈ O) → IteratedDifference₂ l f = 0
def HasAugmentationDecay (M δ : ℝ) (f : X.F) : Prop := Continuous f ∧ ∀ l y, ‖IteratedDifference₂ l f y‖ ≤ M * δ ^ l.length
def ActionLogarithm₂ (e : X.E) (f : X.F) : X.F := fun q => limUnder atTop fun k : ℕ => ((p : ℂ_[p]) ^ k)⁻¹ * (f (X.κ (e ^ p ^ k) q) - f q)
def wd : FreeMagma X.E → X.F → X.F
  | .of e => ActionLogarithm₂ e
  | .mul u v => fun f => wd v (wd u f) - wd u (wd v f)
def HasGeometricLetter₂ : FreeMagma X.E → Prop
  | .of e => e ∈ X.G
  | .mul u v => HasGeometricLetter₂ u ∨ HasGeometricLetter₂ v
def HasTwoGeometricLetters : FreeMagma X.E → Prop
  | .of _ => False
  | .mul u v => HasGeometricLetter₂ u ∧ HasGeometricLetter₂ v ∨ HasTwoGeometricLetters u ∨ HasTwoGeometricLetters v
abbrev WordCombination (X : Fr p) : Type := {w : FreeMagma X.E // HasTwoGeometricLetters w} →₀ ℚ_[p]
def ev (w : WordCombination X) (f : X.F) : X.F := w.sum fun u c => c • wd u.1 f
abbrev GeneratorFreeAlgebra₂ (X : Fr p) : Type := FreeAlgebra ℚ_[p] X.I
def HasOrderWithLeadingTerm (w : WordCombination X) (m : ℕ) (δ : X.I → GeneratorFreeAlgebra₂ X) : Prop := ∀ f, IsKilledByIteratedDifferences ⊤ (m + 2) f → ∀ i, ev w f (X.z i) =
  (FreeAlgebra.lift ℚ_[p] (fun k => (MonoidAlgebra.of ℚ_[p] X.Q (X.z k) - 1)) (δ i)).coeff.sum fun q c => c • f q
def cw (T : X.F → X.F) (D : X.Q → Matrix n n (PS p σ)) (q : X.Q) : Matrix n n (PS p σ) := .of fun k l I => T (fun y => D y k l I) q
section
variable (ρ : X.Q →* Matrix n n (PS p σ))
def IsIntegralFamily₂ : Prop := ∀ k l I, (Continuous fun q => ρ q k l I) ∧ ∀ q, ‖ρ q k l I‖ ≤ 1 ∧ ‖(ρ q - 1) k l 0‖ < 1
def IsFamilyDerivation (D : X.Q → Matrix n n (PS p σ)) : Prop := (∀ k l I, Continuous fun q => D q k l I) ∧ ∀ x y, D (x * y) = D x * ρ y + ρ x * D y
def IsInnerUpToScalar₂ (D : X.Q → Matrix n n (PS p σ)) : Prop := ∃ (s : PS p σ) (Z : Matrix n n (PS p σ)), s ≠ 0 ∧ ∀ q, s • D q = Z * ρ q - ρ q * Z
def HasScalarCommutant₃ : Prop := ∀ Z, (∀ q, Z * ρ q = ρ q * Z) → ∃ s, Z = scalar n s
def IsSpecialisationAt (t : σ → ℂ_[p]) (ρ' : X.Q →* Matrix n n (PS p Empty)) : Prop := (∀ i, ‖t i‖ < 1) ∧
  ∀ q k l, HasSum (fun I : σ →₀ ℕ => ρ q k l I * I.prod fun i m => t i ^ m) (ρ' q k l 0)
end
def IsRestrictionToZero₂ (ρ : X.Q → Matrix n n (PS p (σ ⊕ τ))) (ρ0 : X.Q → Matrix n n (PS p σ)) : Prop := ∀ q k l I, ρ0 q k l I = ρ q k l (I.mapDomain .inl)
def HasFiniteImageAtOrigin₂ (ρ : X.Q →* Matrix n n (PS p σ)) : Prop := ∀ k l, IsLocallyConstant fun q => ρ q k l 0
def IsHomogeneousLeadingTerm₂ (m : ℕ) (δ : X.I → GeneratorFreeAlgebra₂ X) : Prop := (∃ w, HasOrderWithLeadingTerm w m δ) ∧ ∀ i, δ i ∈ Submodule.span ℚ_[p] (Set.range (FreeAlgebra.ι ℚ_[p] : X.I → GeneratorFreeAlgebra₂ X)) ^ (m + 1)
def IsVirtuallyOuterRep (ρ : X.E →* Matrix n n ℚ_[p]) : Prop := Continuous ρ ∧ X.κ.ker ≤ ρ.ker ∧ ∀ᶠ q in nhds 1, ρ (X.j q) = 1
def TransformsBy₂ (ρ : X.E →* Matrix n n ℚ_[p]) (φ : n → X.Q → ℚ_[p]) : Prop := Continuous ρ ∧ ∀ i, Continuous (φ i) ∧ ∀ e q, φ i (X.κ e⁻¹ q) = ∑ k, ρ e k i * φ k q
def cb (φ : n → X.Q → ℚ_[p]) (c : n → ℂ_[p]) : X.F := fun q => ∑ i, φ i q • c i
def IsOperatorOfFamily (ν : Fam p X.E) (T : X.F → X.F) : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] ρ φ, TransformsBy₂ ρ φ → ∀ c, T (cb φ c) = cb φ (ν ι ρ *ᵥ c)
def CommutesWithGeometric (ν : Fam p X.E) : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] ρ, IsVirtuallyOuterRep ρ → ∀ e ∈ X.G, Commute (bc (ρ e)) (ν ι ρ)
def IsRigidFamily₃ (Θ : Fam p X.E) : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] ρ Φ, IsVirtuallyOuterRep ρ → IsHiggsFieldIndependent (Set.range (ρ ∘ X.j)) (Θ ι ρ) Φ → ∀ e ∈ X.G,
  Φ.eval (fun x => (bc (ρ e) * Θ ι ρ * bc (ρ e⁻¹)) x.1 x.2) = Φ.eval fun x => Θ ι ρ x.1 x.2
def IsHomomorphismBasis (O : Subgroup X.Q) (φ : n → X.Q → ℚ_[p]) : Prop := IsOpen (O : Set X.Q) ∧ LinearIndependent ℚ_[p] φ ∧ ∀ f, f ∈ Submodule.span ℚ_[p] (Set.range φ) ↔
  Continuous f ∧ (∀ x ∉ O, f x = 0) ∧ ∀ x ∈ O, ∀ y ∈ O, f (x * y) = f x + f y
def IsPolynomialInHoms₂ (V : Subgroup X.Q) (f : X.F) : Prop := (fun v : V => f v) ∈ Algebra.adjoin ℂ_[p] {φ : V → ℂ_[p] | FreeProPHodgeTateWeights.isContinuousHomToCp p V φ}
def IsMetabelianMultiplication (T : X.F → X.F) : Prop := ∀ (V : Subgroup X.Q) (c : ℕ), IsOpen (V : Set X.Q) → ∃ l w : V →₀ ℂ_[p], (w.sum fun _ x => x) = 0 ∧
  (∀ f h, IsPolynomialInHoms₂ V f → IsPolynomialInHoms₂ V h → IsKilledByIteratedDifferences V c f → IsKilledByIteratedDifferences V c h → (l.sum fun y x => x * (f y * h y)) = (l.sum fun y x => x * f y) * h 1 + f 1 * l.sum fun y x => x * h y) ∧
  ∀ f, IsKilledByIteratedDifferences V c f → (∀ x ∉ V, f x = 0) → (IsPolynomialInHoms₂ V f → ∀ v ∈ V, T f v = 0) ∧ ((∀ y ∈ V, IsPolynomialInHoms₂ V fun v => f (v * y) - f v) → ∀ v ∈ V,
    T f v = (l.sum fun y x => x * (f (y * v) - f y)) + w.sum fun y x => x * (f (v * y) - f y))
def HasOrbitRank₂ (x : X.Q) (c j : ℕ) : Prop := ∃ (u : Fin j → X.G) (f : Fin j → X.F), (∀ i, IsKilledByIteratedDifferences ⊤ c (f i) ∧ ∀ y z, f i (y * z) = f i (z * y)) ∧ (of fun i k => ActionLogarithm₂ (u i).1 (f k) x).det ≠ 0
variable (X) in
def PolynomialFunctionStabiliser (c m : ℕ) : Set X.Q := {q | ∀ f : X.Q → ZMod (p ^ m), IsLocallyConstant f → (∀ l, l.length = c → IteratedDifference₂ l f = 0) → ∀ y, f (y * q) = f y}
variable {H : Subgroup (padicInertiaSubgroup p)}
def IsInertiaSectionWithSenOperators₂ (s : H →* X.E) (Θ : Fam p X.E) : Prop := IsOpen (H : Set (padicInertiaSubgroup p)) ∧ Continuous s ∧ (∀ t, X.χ (s t) = cH t) ∧ IsNaturalTensorDerivation X.χ 1 Θ ∧
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ : X.E →* Matrix ι ι ℚ_[p]), Continuous ρ → IsSenOperator (ρ.comp s) (Θ ι ρ)
def IsNilpotentPart₂ (Θ ν : Fam p X.E) : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] ρ, IsNilpotent (ν ι ρ) ∧ Commute (Θ ι ρ) (ν ι ρ) ∧ Module.End.IsSemisimple (toLin' (Θ ι ρ - ν ι ρ))
def HasIntegralWeights₂ (Θ : Fam p X.E) : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] ρ φ O, TransformsBy₂ ρ φ → IsHomomorphismBasis O φ → ∀ z, (Θ ι ρ).charpoly.IsRoot z → ∃ k : ℤ, z = k
def HasGeometricDecay (f : X.F) : Prop := ∃ M, ∃ δ < 1, HasAugmentationDecay M δ f
def eu (e : X.E →₀ ℚ_[p]) (f : X.F) : X.F := e.sum fun u r => r • ActionLogarithm₂ u f
def IsBoundedBiderivation (T : X.F → X.F) : Prop := (∀ δ < 1, ∃ δ' < 1, ∃ C, ∀ M f, HasAugmentationDecay M δ f → HasAugmentationDecay (C * M) δ' (T f)) ∧
  (∀ f h, HasGeometricDecay f → HasGeometricDecay h → T (f + h) = T f + T h ∧ T (f * h) = T f * h + f * T h) ∧
  (∀ f, HasGeometricDecay f → (∀ c : ℂ_[p], T (c • f) = c • T f) ∧ T f 1 = 0 ∧ (IsLocallyConstant f → T f = 0) ∧
    ((∀ q, f q ∈ Set.range (algebraMap ℚ_[p] ℂ_[p])) → ∀ q, T f q ∈ Set.range (algebraMap ℚ_[p] ℂ_[p]))) ∧
  (∀ (O : Subgroup X.Q) c f, IsOpen (O : Set X.Q) → IsKilledByIteratedDifferences O c f → IsKilledByIteratedDifferences O c (T f)) ∧
  ∀ (κ : Type) (s : Finset κ) (u v : κ → X.F) f, HasGeometricDecay f → (∀ k ∈ s, HasGeometricDecay (u k) ∧ HasGeometricDecay (v k)) → (∀ x y, f (x * y) = ∑ k ∈ s, u k x * v k y) →
    ∀ x y, T f (x * y) = ∑ k ∈ s, (T (u k) x * v k y + u k x * T (v k) y)
def IsOpenStableSubgroup₂ (O : Subgroup X.Q) : Prop := IsOpen (O : Set X.Q) ∧ ∀ e, ∀ q ∈ O, X.κ e q ∈ O
def DifferencesVanishAtLength (N : Subgroup X.Q) (L : ℕ) : Prop := ∀ f : X.Q → ZMod p, (∀ y, ∀ q ∈ N, f (y * q) = f y) → ∀ l, l.length = L → IteratedDifference₂ l f = 0
def sa (s : H →* X.E) (t : H) (f : X.F) : X.F := fun q => t.1 • f (X.κ (s t)⁻¹ q)
def IsPolynomialInFunctions (V : Subgroup X.Q) {m : ℕ} (φ : Fin m → X.F) (f : X.F) : Prop := (fun v : V => f v) ∈ UniformWeights.PolynomialFunctionAlgebra p fun i (v : V) => φ i v
def IsFibreMap (X : Fr p) (i : X.Q →* X.J) : Prop := Continuous i ∧ Function.Surjective i ∧ ∀ e q, X.j (i (X.κ e q)) = e * X.j (i q) * e⁻¹ ∧ X.κ (X.j (i q)) = MulAut.conj q
def AvoidsConjugacyClasses (S : Set X.Q) (O : Subgroup X.Q) (q : X.Q) : Prop := ∀ y, ∀ c ∈ S, c⁻¹ * (y * q * y⁻¹) ∉ O
def TracesVanishOutsideClasses (i : X.Q →* X.J) (S : Set X.Q) (Θ : Fam p X.E) : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] ρ φ O, TransformsBy₂ ρ φ → IsHomomorphismBasis O φ → ∀ q, AvoidsConjugacyClasses S O q → ∀ j ≥ 1, (bc (ρ (X.j (i q))) * Θ ι ρ ^ j).trace = 0
def Go' (S : Set X.Q) : Prop := ∀ (O : OpenNormalSubgroup X.Q) q, AvoidsConjugacyClasses S O.toSubgroup q → ∀ j, ∃ c, HasOrbitRank₂ q c j
end
def ForAllFreeProPFrames (T : ∀ (p : ℕ) [Fact p.Prime], Fr p → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] X, T p X
def ForAllMatrixFamilies (T : ∀ (p : ℕ) [Fact p.Prime] (X : Fr p) (σ n : Type) [Fintype n] [DecidableEq n], (X.Q →* Matrix n n (PS p σ)) → Prop) : Prop :=
  ForAllFreeProPFrames fun p _ X => ∀ (σ n : Type) [Finite σ] [Fintype n] [DecidableEq n] [Nonempty n] ρ, IsIntegralFamily₂ ρ → T p X σ n ρ
def ForAllInertiaHomomorphisms (T : ∀ (p : ℕ) [Fact p.Prime] (X : Fr p) (H : Subgroup (padicInertiaSubgroup p)), (H →* X.E) → Fam p X.E → Prop) : Prop := ForAllFreeProPFrames fun p _ X => ∀ H s Θ, IsInertiaSectionWithSenOperators₂ s Θ → T p X H s Θ
def LogarithmConvergenceBounds₂ : Prop := ForAllFreeProPFrames fun p _ X => (∀ δ < 1, ∃ δ' < 1, ∃ C, ∀ e M f, HasAugmentationDecay M δ f → HasAugmentationDecay (C * M) δ' (ActionLogarithm₂ e f) ∧ TendstoUniformly
    (fun (k : ℕ) q => ((p : ℂ_[p]) ^ k)⁻¹ * (f (X.κ (e ^ p ^ k) q) - f q)) (ActionLogarithm₂ e f) atTop) ∧ ∀ (O : Subgroup X.Q) c, IsOpen (O : Set X.Q) → (∀ f, IsKilledByIteratedDifferences O c f → ∃ M, ∃ δ < 1, HasAugmentationDecay M δ f) ∧
  (∀ f e, IsKilledByIteratedDifferences O c f → IsKilledByIteratedDifferences O c (ActionLogarithm₂ e f)) ∧ ∃ (d : ℕ) (ρ : _) (φ : Fin d → _), TransformsBy₂ ρ φ ∧ LinearIndependent ℚ_[p] φ ∧ (∀ f, IsKilledByIteratedDifferences O c f → ∃ x, f = cb φ x) ∧
    ((∀ e, ∀ q ∈ O, X.κ e q ∈ O) → ∀ x, IsKilledByIteratedDifferences O c (cb φ x))
def WordsAreLogarithmCombinations₂ : Prop := ForAllFreeProPFrames fun p _ X => ∀ (O : Subgroup X.Q) c w, IsOpen (O : Set X.Q) → HasGeometricLetter₂ w → ∃ x : X.G →₀ ℚ_[p], ∀ f, IsKilledByIteratedDifferences O c f → wd w f = x.sum fun u r => r • ActionLogarithm₂ u.1 f
def K0 : Prop := ForAllFreeProPFrames fun p _ X => (∀ (f h : X.F) (c : ℂ_[p]), HasGeometricDecay f → HasGeometricDecay h → HasGeometricDecay (f + h) ∧ HasGeometricDecay (c • f) ∧ HasGeometricDecay (f * h) ∧ (∀ e, HasGeometricDecay (f ∘ X.κ e)) ∧ ∀ x y : X.Q, HasGeometricDecay fun q : X.Q => f (x * q * y)) ∧
  (∀ u : FreeMagma X.E, IsBoundedBiderivation (wd u)) ∧ (∀ w : WordCombination X, IsBoundedBiderivation (ev w)) ∧ (∀ e : X.E →₀ ℚ_[p], IsBoundedBiderivation (eu e)) ∧ (∀ w w' : WordCombination X, ∃ v, ∀ f, HasGeometricDecay f → ev v f = ev w (ev w' f) - ev w' (ev w f)) ∧
  (∀ (w : WordCombination X) e, ∃ v, ∀ f, HasGeometricDecay f → ev v f = ev w (eu e f) - eu e (ev w f)) ∧
  (∀ e e' : X.E →₀ ℚ_[p], (∀ u ∈ e.support, u ∈ X.G) → (∀ u ∈ e'.support, u ∈ X.G) → ∃ v, ∀ f, HasGeometricDecay f → ev v f = eu e (eu e' f) - eu e' (eu e f)) ∧
  (∀ (w : WordCombination X) e, ∃ v, ∀ f, ev v (f ∘ X.κ e) = ev w f ∘ X.κ e) ∧ ∀ (w w' : WordCombination X) (c : ℚ_[p]) f, ev (w + c • w') f = ev w f + c • ev w' f
def WordDecomposition₂ : Prop := ForAllFreeProPFrames fun p _ X => ∀ e : X.E →₀ ℚ_[p], (∀ f, IsKilledByIteratedDifferences ⊤ 2 f → f 1 = 0 → eu e f = f) → ∀ (w : WordCombination X) c, ∃ v : Fin c → WordCombination X,
  (∀ f, IsKilledByIteratedDifferences ⊤ c f → ev w f = ∑ m, ev (v m) f ∧ ∀ m, ev (v m) (eu e f) - eu e (ev (v m) f) = (m : ℂ_[p]) • ev (v m) f) ∧ ∀ m : Fin c, m + 2 ≤ c → ∃ δ, HasOrderWithLeadingTerm (v m) m δ ∧ IsHomogeneousLeadingTerm₂ m δ
def LeadingTermLieRepresentative : Prop := ForAllFreeProPFrames fun p _ X => ∀ m δ, IsHomogeneousLeadingTerm₂ m δ → ∃ δ' : X.I → GeneratorFreeAlgebra₂ X, IsHomogeneousLeadingTerm₂ m δ' ∧ HasOrderWithLeadingTerm 0 m (δ - δ') ∧ ∀ i, δ' i ∈ LieSubalgebra.lieSpan ℚ_[p] (GeneratorFreeAlgebra₂ X) (Set.range (FreeAlgebra.ι ℚ_[p]))
def FamilyOperatorExists : Prop := ForAllFreeProPFrames fun p _ X => ∀ w ν, IsNaturalTensorDerivation X.χ w ν → ∃ T : X.F →ₗ[ℂ_[p]] X.F, IsOperatorOfFamily ν T ∧ (∀ (O : Subgroup X.Q) c f h, IsOpen (O : Set X.Q) → IsKilledByIteratedDifferences O c f → IsKilledByIteratedDifferences O c h →
    IsKilledByIteratedDifferences O c (T f) ∧ T (f * h) = T f * h + f * T h ∧ (IsLocallyConstant f → T f = 0)) ∧
  ∀ (σ n : Type) [Finite σ] [Fintype n] [DecidableEq n] (ρ : X.Q →* Matrix n n (PS p σ)), IsIntegralFamily₂ ρ → HasFiniteImageAtOrigin₂ ρ → IsFamilyDerivation ρ (cw T ρ)
def JordanDecomposition₂ : Prop := ForAllFreeProPFrames fun _ _ X => ∀ Θ, IsNaturalTensorDerivation X.χ 1 Θ → ∃ ν, IsNilpotentPart₂ Θ ν ∧ IsNaturalTensorDerivation X.χ 0 ν ∧ (IsRigidFamily₃ Θ → CommutesWithGeometric ν)
def FamilyMinorsStatement : Prop := ForAllMatrixFamilies fun p _ X σ n _ _ ρ0 => ∀ (τ : Type) [Finite τ] (ρ : X.Q →* Matrix n n (PS p (σ ⊕ τ))) D D0, IsIntegralFamily₂ ρ → IsRestrictionToZero₂ ρ ρ0 → IsRestrictionToZero₂ D D0 → IsFamilyDerivation ρ D → HasScalarCommutant₃ ρ0 → IsInnerUpToScalar₂ ρ D → IsInnerUpToScalar₂ ρ0 D0
def G1 : Prop := ForAllInertiaHomomorphisms fun p _ X H s Θ => ∀ ν T, IsNilpotentPart₂ Θ ν → IsNaturalTensorDerivation X.χ 0 ν → IsOperatorOfFamily ν T → IsMetabelianMultiplication T → HasIntegralWeights₂ Θ → FreeProPHodgeTateWeights.openSubgroupHomologyHodgeTate p H X.Q (X.κ.comp s)
def UniformWeightsOfMetabelian₂ : Prop := ForAllInertiaHomomorphisms fun p _ X _ s Θ => ∀ ν T, IsNilpotentPart₂ Θ ν → IsNaturalTensorDerivation X.χ 0 ν → IsOperatorOfFamily ν T → IsMetabelianMultiplication T → HasIntegralWeights₂ Θ → UniformWeights.J1 p (X.κ.comp s)
def O1 : Prop := ForAllFreeProPFrames fun p _ X => (∀ O : OpenNormalSubgroup X.Q, ∀ᶠ c in atTop, ∀ m ≥ 1, PolynomialFunctionStabiliser X c m ⊆ O) ∧
  ∀ c, ∀ᶠ c' in atTop, ∀ m ≥ 1, ∃ N : OpenNormalSubgroup X.Q, N = PolynomialFunctionStabiliser X c m ∧ DifferencesVanishAtLength N.toSubgroup (c' * p ^ m)
def PointDualBasis : Prop := ForAllFreeProPFrames fun p _ X => ∀ W : Submodule ℚ_[p] (X.Q → ℚ_[p]), FiniteDimensional ℚ_[p] W → (∀ f ∈ W, Continuous f ∧ ∀ e, f ∘ X.κ e ∈ W) →
  ∃ (d : ℕ) (ρ : _) (φ : Fin d → _) (x : Fin d → X.Q), TransformsBy₂ ρ φ ∧ Submodule.span ℚ_[p] (Set.range φ) = W ∧ (∀ i j, φ i (x j) = if i = j then 1 else 0) ∧ ∀ i q, ‖φ i q‖ ≤ 1
def StableFunctionSpaceDescent : Prop := ForAllInertiaHomomorphisms fun p _ X H s Θ => ∀ T (O : Subgroup X.Q) c, IsOperatorOfFamily Θ T → IsOpen (O : Set X.Q) →
  (∀ f (k : ℤ), IsKilledByIteratedDifferences O c f → (∀ᶠ t in nhds 1, sa s t f = zC p (cH t) ^ k • f) → T f = (k : ℂ_[p]) • f) ∧ ∀ ν T' (W : Submodule ℂ_[p] X.F), IsNilpotentPart₂ Θ ν → IsOperatorOfFamily ν T' → (∀ f ∈ W, IsKilledByIteratedDifferences O c f ∧ T f ∈ W) →
    (∀ᶠ t in nhds 1, ∀ f ∈ W, sa s t f ∈ W) → (∀ f ∈ W, f ≠ 0 → ∀ z : ℂ_[p], T f = z • f → ∃ k : ℤ, z = k) →
    ∃ U : OpenSubgroup H, W ≤ Submodule.span ℂ_[p] {f | f ∈ W ∧ ∃ k : ℤ, ∀ t ∈ U, ∃ h ∈ W, sa s t f - zC p (cH t) ^ k • f = T' h}
def OperatorGroupLawCompatibility : Prop := ForAllFreeProPFrames fun _ _ X => ∀ w ν T (O : Subgroup X.Q) c f, IsNaturalTensorDerivation X.χ w ν → IsOperatorOfFamily ν T → IsOpen (O : Set X.Q) → IsKilledByIteratedDifferences O c f →
  T f 1 = 0 ∧ ∀ x y, T f (x * y) = T (fun v => f (v * y)) x + T (fun v => f (x * v)) y
def IntegralWeightsOnJets : Prop := ForAllFreeProPFrames fun p _ X => ∀ Θ T (V : Subgroup X.Q) c f (z : ℂ_[p]), IsNaturalTensorDerivation X.χ 1 Θ → HasIntegralWeights₂ Θ → IsOperatorOfFamily Θ T → IsOpen (V : Set X.Q) → IsKilledByIteratedDifferences V c f → (∀ x ∉ V, f x = 0) → f ≠ 0 →
  T f = z • f → ∃ k : ℤ, z = k
def LeftMultiplicationVanishes : Prop := ForAllFreeProPFrames fun p _ X => ∀ Θ ν T T' (V : Subgroup X.Q) (m : ℕ) (φ : Fin m → X.F) c f, IsNaturalTensorDerivation X.χ 1 Θ → IsNaturalTensorDerivation X.χ 0 ν → IsNilpotentPart₂ Θ ν → IsOperatorOfFamily Θ T → IsOperatorOfFamily ν T' → IsMetabelianMultiplication T' → IsOpen (V : Set X.Q) →
  (∀ i, IsZeroExtendedHom V (φ i) ∧ ∃ z : ℂ_[p], z ≠ 0 ∧ T (φ i) = z • φ i) → IsKilledByIteratedDifferences V c f → (∀ x ∉ V, f x = 0) → (∀ y ∈ V, IsPolynomialInFunctions V φ fun v => f (v * y) - f v) → IsPolynomialInFunctions V φ (T' f)
def StableNormalLevels : Prop := ForAllFreeProPFrames fun _ _ X => ∀ O : Subgroup X.Q, IsOpen (O : Set X.Q) → ∃ N ≤ O, IsOpen (N : Set X.Q) ∧ N.Normal ∧ (∀ e, ∀ q ∈ N, X.κ e q ∈ N) ∧ (O = ⊤ → N = ⊤) ∧
  ∀ c f, IsKilledByIteratedDifferences N c f → (∀ q, (IsKilledByIteratedDifferences N c fun y => f (q * y)) ∧ IsKilledByIteratedDifferences N c fun y => f (y * q)) ∧ (IsKilledByIteratedDifferences N c fun y => f y⁻¹) ∧
    ∃ (d : ℕ) (u v : Fin d → X.F), (∀ k, IsKilledByIteratedDifferences N c (u k) ∧ IsKilledByIteratedDifferences N c (v k)) ∧ ∀ x y, f (x * y) = ∑ k, u k x * v k y
def FamiliesFromGenerators₂ : Prop := (ForAllFreeProPFrames fun p _ X => ∀ (σ n : Type) [Finite σ] [Fintype n] [DecidableEq n] (α : X.I → Matrix n n (PS p σ)), (∀ i k l I, ‖α i k l I‖ ≤ 1 ∧ ‖(α i - 1) k l 0‖ < 1) → ∃! ρ, IsIntegralFamily₂ ρ ∧ ρ ∘ X.z = α) ∧
  ForAllMatrixFamilies fun p _ X σ n _ _ ρ => (∀ r < 1, 0 < r → ∃ δ < 1, ∀ k l (I : σ →₀ ℕ), HasAugmentationDecay (r⁻¹ ^ I.degree) δ fun q => ρ q k l I) ∧ (∀ w, IsFamilyDerivation ρ (cw (ev w) ρ)) ∧
    (∀ D, IsFamilyDerivation ρ D → ∀ k l I, ∃ M, ∃ δ < 1, HasAugmentationDecay M δ fun q => D q k l I) ∧ (HasFiniteImageAtOrigin₂ ρ → ∃ O : OpenNormalSubgroup X.Q, ∀ k l (I : σ →₀ ℕ), IsKilledByIteratedDifferences O.toSubgroup (I.degree + 1) fun q => ρ q k l I) ∧
    (∀ ξ : X.I → Matrix n n (PS p σ), ∃! D, IsFamilyDerivation ρ D ∧ D ∘ X.z = ξ) ∧ ∀ t : σ → ℂ_[p], (∀ i, ‖t i‖ < 1) → ∃ ρ', IsSpecialisationAt ρ t ρ' ∧ IsIntegralFamily₂ ρ'
def OperatorCommutesWithWords : Prop := ForAllFreeProPFrames fun _ _ X => ∀ ν T (O : Subgroup X.Q) c (w : WordCombination X), (∀ q, ∀ e ∈ X.G, Commute (X.j q) e) → IsNaturalTensorDerivation X.χ 0 ν → CommutesWithGeometric ν → IsOperatorOfFamily ν T → IsOpen (O : Set X.Q) → ∀ f, IsKilledByIteratedDifferences O c f → ev w (T f) = T (ev w f)
def KX : Prop := ForAllFreeProPFrames fun p _ X => ∀ ν T (u : Multiplicative ℤ_[p] →* X.Q) (O : Subgroup X.Q) c f t, Continuous u → (∀ e s, X.κ e (u (.ofAdd s)) = u (.ofAdd (X.χ e * s))) → IsNaturalTensorDerivation X.χ 0 ν → IsOperatorOfFamily ν T →
  IsOpen (O : Set X.Q) → IsKilledByIteratedDifferences O c f → T f (u t) = 0
def FiniteImageFamilyCondition (p : ℕ) [Fact p.Prime] {X : Fr p} (T : X.F → X.F) : Prop := ∀ (σ n : Type) [Finite σ] [Fintype n] [DecidableEq n] [Nonempty n] (ρ : X.Q →* Matrix n n (PS p σ)), IsIntegralFamily₂ ρ → HasFiniteImageAtOrigin₂ ρ → IsInnerUpToScalar₂ ρ (cw T ρ)
def TriangularFamilyScalarCentraliser : Prop := ForAllMatrixFamilies fun p _ X σ n _ _ si => ∃ ρ : X.Q →* Matrix (n ⊕ Option n) (n ⊕ Option n) (PS p (σ ⊕ Unit)), IsIntegralFamily₂ ρ ∧ HasScalarCommutant₃ ρ ∧ (∀ q k l, ρ q k l 0 = fromBlocks (si q) 0 0 1 k l 0) ∧
  ∀ T : X.F →ₗ[ℂ_[p]] X.F, IsInnerUpToScalar₂ ρ (cw T ρ) → IsInnerUpToScalar₂ si (cw T si)
def MetabelianMultiplicationProperty : Prop := ForAllFreeProPFrames fun p _ X => ∀ ν T, IsNaturalTensorDerivation X.χ 0 ν → IsOperatorOfFamily ν T → FiniteImageFamilyCondition p T → IsMetabelianMultiplication T
def ForAllFibreMaps (T : ∀ (p : ℕ) [Fact p.Prime] (X : Fr p), (X.Q →* X.J) → Prop) : Prop := ForAllFreeProPFrames fun p _ X => ∀ i, IsFibreMap X i → T p X i
def LayerCohomologyBasis : Prop := (ForAllFreeProPFrames fun _ _ X => ∀ V : Subgroup X.Q, IsOpenStableSubgroup₂ V → ∃ (d : ℕ) (ρ : _) (φ : Fin d → _), TransformsBy₂ ρ φ ∧ IsHomomorphismBasis V φ) ∧ ForAllFreeProPFrames fun _ _ X => ∀ (ι : Type) [Fintype ι] [DecidableEq ι] ρ φ O, TransformsBy₂ ρ φ → IsHomomorphismBasis O φ →
  IsOpenStableSubgroup₂ O ∧ Function.Injective (cb φ) ∧ (∀ f, (∃ c, f = cb φ c) ↔ IsZeroExtendedHom O f) ∧ ∀ i, IsFibreMap X i → O.Normal ∧ IsVirtuallyOuterRep ρ ∧ (∀ q ∈ O, ρ (X.j (i q)) = 1) ∧ ∀ w Θ, IsNaturalTensorDerivation X.χ w Θ → ∀ q, Commute (bc (ρ (X.j q))) (Θ ι ρ)
def AV : Prop := ForAllFibreMaps fun p _ X i => ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] ρ φ N ρ' φ' O w Θ, TransformsBy₂ ρ φ → IsHomomorphismBasis N φ → TransformsBy₂ ρ' φ' → IsHomomorphismBasis O φ' → N ≤ O → IsNaturalTensorDerivation X.χ w Θ → ∀ q (j : ℕ),
  (N.relIndex O : ℂ_[p]) * (bc (ρ' (X.j (i q))) * Θ κ ρ' ^ j).trace = ∑ᶠ x : O ⧸ N.subgroupOf O, (bc (ρ (X.j (i (q * x.out)))) * Θ ι ρ ^ j).trace
def O2 : Prop := ForAllFreeProPFrames fun p _ X => ∀ S, Go' S → ∀ (O : OpenNormalSubgroup X.Q) j, ∀ᶠ c in atTop, ∀ᶠ c' in atTop, ∀ m ≥ 1, ∀ N : OpenNormalSubgroup X.Q, N = PolynomialFunctionStabiliser X c m →
  ∀ q, AvoidsConjugacyClasses S O.toSubgroup q → ∀ R : Subgroup X.G, (∀ u, u ∈ R ↔ ∃ y, (y * q * y⁻¹)⁻¹ * X.κ u q ∈ N) → p ^ (j * m) ∣ p ^ c' * R.index
def FreeLayerTraceBound : Prop := ForAllInertiaHomomorphisms fun p _ X _ _ Θ => ∀ i, IsFibreMap X i → ∃ (C : ℝ) (A : ℕ), ∀ (ι : Type) [Fintype ι] [DecidableEq ι] ρ φ (N : Subgroup X.Q) [N.Normal] L, TransformsBy₂ ρ φ → IsHomomorphismBasis N φ → DifferencesVanishAtLength N L → ∀ q, ∀ j ≥ 1,
  ‖(bc (ρ (X.j (i q))) * Θ ι ρ ^ j).trace‖ ≤ ‖(Nat.card (Subgroup.centralizer {(q : X.Q ⧸ N)}) : ℂ_[p])‖ * (C * (L + 1) ^ A) ^ j
def TraceVanishingOfRigid : Prop := ForAllInertiaHomomorphisms fun _ _ X _ _ Θ => ∀ i S, IsFibreMap X i → IsRigidFamily₃ Θ → Go' S → TracesVanishOutsideClasses i S Θ
def OfU : Prop := (LogarithmConvergenceBounds₂ → WordsAreLogarithmCombinations₂ ∧ FamiliesFromGenerators₂ ∧ K0 ∧ StableNormalLevels ∧ KX) ∧ (LogarithmConvergenceBounds₂ → WordsAreLogarithmCombinations₂ → K0 → WordDecomposition₂ ∧ LeadingTermLieRepresentative) ∧ (LogarithmConvergenceBounds₂ → FamiliesFromGenerators₂ → FamilyOperatorExists) ∧ (FamiliesFromGenerators₂ → FamilyMinorsStatement ∧ TriangularFamilyScalarCentraliser) ∧ (LogarithmConvergenceBounds₂ → WordsAreLogarithmCombinations₂ → StableNormalLevels → OperatorCommutesWithWords) ∧ (LogarithmConvergenceBounds₂ → FamiliesFromGenerators₂ → FamilyOperatorExists → MetabelianMultiplicationProperty) ∧ (PointDualBasis → LayerCohomologyBasis) ∧ (LayerCohomologyBasis → AV) ∧ (LogarithmConvergenceBounds₂ → O2) ∧
  (PointDualBasis → LayerCohomologyBasis → FreeLayerTraceBound) ∧ (O1 → O2 → LayerCohomologyBasis → AV → FreeLayerTraceBound → TraceVanishingOfRigid) ∧ (LogarithmConvergenceBounds₂ → StableFunctionSpaceDescent) ∧ (LogarithmConvergenceBounds₂ → StableNormalLevels → OperatorGroupLawCompatibility) ∧ (LogarithmConvergenceBounds₂ → FamilyOperatorExists → StableNormalLevels → LayerCohomologyBasis → OperatorGroupLawCompatibility → IntegralWeightsOnJets ∧ LeftMultiplicationVanishes) ∧ (LogarithmConvergenceBounds₂ → FamilyOperatorExists → StableFunctionSpaceDescent → OperatorGroupLawCompatibility → IntegralWeightsOnJets → G1 ∧ (LeftMultiplicationVanishes → UniformWeightsOfMetabelian₂))
end ProPGrothendieck.SurfaceGroupOuterActions.K
