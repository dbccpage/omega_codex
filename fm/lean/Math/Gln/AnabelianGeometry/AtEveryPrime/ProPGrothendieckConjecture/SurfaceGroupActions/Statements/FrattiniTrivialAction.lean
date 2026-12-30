import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.FrattiniTrivialAction
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.SenWeights


noncomputable section

namespace ProPGrothendieck.SurfaceGroupOuterActions
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix NormedSpace
open scoped Kronecker
attribute [local instance 100] LieRing.ofAssociativeRing

structure FrAtEveryPrime (p : ℕ) [Fact p.Prime] where
  (Q E : Type)
  [q1 : Group Q] [q2 : TopologicalSpace Q] [q3 : IsTopologicalGroup Q] [q4 : CompactSpace Q] [q5 : T2Space Q] [q6 : TotallyDisconnectedSpace Q]
  [e1 : Group E] [e2 : TopologicalSpace E] [e3 : IsTopologicalGroup E] [e4 : CompactSpace E] [e5 : T2Space E] [e6 : TotallyDisconnectedSpace E]
  g : ℕ
  (a b : Fin g → Q)
  j : Q →* E
  κ : E →* MulAut Q
  G : Subgroup E
  χ : E →* ℤ_[p]ˣ
  odd : 2 ≤ p
  pro : ProP p Q
  sf : IsProPSurfaceGroup p a b
  con : Continuous j ∧ Continuous χ ∧ Continuous fun x : E × Q => κ x.1 x.2
  inn : ∀ e q, j (κ e q) = e * j q * e⁻¹ ∧ κ (j q) = MulAut.conj q ∧ j q ∈ G
  geo : G.Normal ∧ IsClosed (G : Set E) ∧ G ≤ χ.ker ∧ Infinite χ.range
  h2 : ∀ (e : E) (l m : Q →* Multiplicative ℤ_[p]), Continuous l → Continuous m → om p (κ e ∘ a) (κ e ∘ b) l m = χ e * om p a b l m
  sm : ∀ (e : E) (l : Q →* Multiplicative ℤ_[p]), Continuous l → ∀ q, (p : ℤ_[p]) ∣ (l (κ e q / q)).toAdd
  op : ∃ N : ℕ, ∀ u v : Fin g → Q, (∀ l m : Q →* Multiplicative ℤ_[p], Continuous l → Continuous m → om p u v l m = om p a b l m) →
    (∀ l : Q →* Multiplicative ℤ_[p], Continuous l → ∀ i, (p : ℤ_[p]) ^ N ∣ (l (u i / a i)).toAdd ∧ (p : ℤ_[p]) ^ N ∣ (l (v i / b i)).toAdd) →
    ∃ e ∈ G, ∀ l : Q →* Multiplicative ℤ_[p], Continuous l → ∀ i, l (κ e (a i)) = l (u i) ∧ l (κ e (b i)) = l (v i)
attribute [instance] FrAtEveryPrime.q1 FrAtEveryPrime.q2 FrAtEveryPrime.q3 FrAtEveryPrime.q4 FrAtEveryPrime.q5 FrAtEveryPrime.q6 FrAtEveryPrime.e1 FrAtEveryPrime.e2 FrAtEveryPrime.e3 FrAtEveryPrime.e4 FrAtEveryPrime.e5 FrAtEveryPrime.e6

section
variable {p : ℕ} [Fact p.Prime] (X : FrAtEveryPrime p)

abbrev FrAtEveryPrime.I : Type := Fin X.g ⊕ Fin X.g

def FrAtEveryPrime.z : X.I → X.Q := Sum.elim X.a X.b

abbrev FrAtEveryPrime.F : Type := X.Q → ℂ_[p]
variable {X}

def IsKilledByAugmentationPowerAtEveryPrime (O : Subgroup X.Q) (c : ℕ) (f : X.F) : Prop := Continuous f ∧ ∀ l : List X.Q, l.length = c → (∀ x ∈ l, x ∈ O) → IteratedDifference₂ l f = 0

def HasGeometricDifferenceBoundAtEveryPrime (M δ : ℝ) (f : X.F) : Prop := Continuous f ∧ ∀ l y, ‖IteratedDifference₂ l f y‖ ≤ M * δ ^ l.length

def ActionLogarithmAtEveryPrime (e : X.E) (f : X.F) : X.F := fun q => limUnder atTop fun k : ℕ => ((p : ℂ_[p]) ^ k)⁻¹ * (f (X.κ (e ^ p ^ k) q) - f q)

def wdAtEveryPrime : FreeMagma X.E → X.F → X.F
  | .of e => ActionLogarithmAtEveryPrime e
  | .mul u v => fun f => wdAtEveryPrime v (wdAtEveryPrime u f) - wdAtEveryPrime u (wdAtEveryPrime v f)

def HasGeometricLetterAtEveryPrime : FreeMagma X.E → Prop
  | .of e => e ∈ X.G
  | .mul u v => HasGeometricLetterAtEveryPrime u ∨ HasGeometricLetterAtEveryPrime v

def HasGeometricBracketAtEveryPrime : FreeMagma X.E → Prop
  | .of _ => False
  | .mul u v => HasGeometricLetterAtEveryPrime u ∧ HasGeometricLetterAtEveryPrime v ∨ HasGeometricBracketAtEveryPrime u ∨ HasGeometricBracketAtEveryPrime v

abbrev GeometricWordSpaceAtEveryPrime (X : FrAtEveryPrime p) : Type := {w : FreeMagma X.E // HasGeometricBracketAtEveryPrime w} →₀ ℚ_[p]

def evAtEveryPrime (w : GeometricWordSpaceAtEveryPrime X) (f : X.F) : X.F := w.sum fun u c => c • wdAtEveryPrime u.1 f
variable {σ n : Type} [Fintype n] [DecidableEq n]

def cwAtEveryPrime (T : X.F → X.F) (D : X.Q → Matrix n n (PS p σ)) (q : X.Q) : Matrix n n (PS p σ) := .of fun k l I => T (fun y => D y k l I) q
variable (ρ : X.Q →* Matrix n n (PS p σ))

def IsIntegralResiduallyTrivialAtEveryPrime : Prop := ∀ k l I, (Continuous fun q => ρ q k l I) ∧ ∀ q, ‖ρ q k l I‖ ≤ 1 ∧ ‖(ρ q - 1) k l 0‖ < 1

def DeAtEveryPrime (D : X.Q → Matrix n n (PS p σ)) : Prop := (∀ k l I, Continuous fun q => D q k l I) ∧ ∀ x y, D (x * y) = D x * ρ y + ρ x * D y

end

section
variable {p : ℕ} [Fact p.Prime] {X : FrAtEveryPrime p} {σ τ n : Type} [Fintype n] [DecidableEq n]

def HasFiniteImageAtOriginAtEveryPrime (ρ : X.Q →* Matrix n n (PS p σ)) : Prop := ∀ k l, IsLocallyConstant fun q => ρ q k l 0

def IsOuterRepresentationAtEveryPrime (ρ : X.E →* Matrix n n ℚ_[p]) : Prop := Continuous ρ ∧ X.κ.ker ≤ ρ.ker ∧ ∀ᶠ q in nhds 1, ρ (X.j q) = 1

def TransformsByAtEveryPrime (ρ : X.E →* Matrix n n ℚ_[p]) (φ : n → X.Q → ℚ_[p]) : Prop := Continuous ρ ∧ ∀ i, Continuous (φ i) ∧ ∀ e q, φ i (X.κ e⁻¹ q) = ∑ k, ρ e k i * φ k q

def cbAtEveryPrime (φ : n → X.Q → ℚ_[p]) (c : n → ℂ_[p]) : X.F := fun q => ∑ i, φ i q • c i

def IsInducedOperatorAtEveryPrime (ν : Fam p X.E) (T : X.F → X.F) : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] ρ φ, TransformsByAtEveryPrime ρ φ → ∀ c, T (cbAtEveryPrime φ c) = cbAtEveryPrime φ (ν ι ρ *ᵥ c)

def IsHomBasisExtendedByZeroAtEveryPrime (O : Subgroup X.Q) (φ : n → X.Q → ℚ_[p]) : Prop := IsOpen (O : Set X.Q) ∧ LinearIndependent ℚ_[p] φ ∧ ∀ f, f ∈ Submodule.span ℚ_[p] (Set.range φ) ↔
  Continuous f ∧ (∀ x ∉ O, f x = 0) ∧ ∀ x ∈ O, ∀ y ∈ O, f (x * y) = f x + f y

def IsPolynomialInHomsOnAtEveryPrime (V : Subgroup X.Q) (f : X.F) : Prop := (fun v : V => f v) ∈ Algebra.adjoin ℂ_[p] {φ : V → ℂ_[p] | FreeProPHodgeTateWeights.isContinuousHomToCp p V φ}

def IsMultiplicationOnMetabelianJetsAtEveryPrime (T : X.F → X.F) : Prop := ∀ (V : Subgroup X.Q) (c : ℕ), IsOpen (V : Set X.Q) → ∃ l w : V →₀ ℂ_[p], (w.sum fun _ x => x) = 0 ∧
  (∀ f h, IsPolynomialInHomsOnAtEveryPrime V f → IsPolynomialInHomsOnAtEveryPrime V h → IsKilledByAugmentationPowerAtEveryPrime V c f → IsKilledByAugmentationPowerAtEveryPrime V c h → (l.sum fun y x => x * (f y * h y)) = (l.sum fun y x => x * f y) * h 1 + f 1 * l.sum fun y x => x * h y) ∧
  ∀ f, IsKilledByAugmentationPowerAtEveryPrime V c f → (∀ x ∉ V, f x = 0) → (IsPolynomialInHomsOnAtEveryPrime V f → ∀ v ∈ V, T f v = 0) ∧ ((∀ y ∈ V, IsPolynomialInHomsOnAtEveryPrime V fun v => f (v * y) - f v) → ∀ v ∈ V,
    T f v = (l.sum fun y x => x * (f (y * v) - f y)) + w.sum fun y x => x * (f (v * y) - f y))
variable {H : Subgroup (padicInertiaSubgroup p)}

def IsSenOperatorAtEveryPrime (ρ : H →* Matrix n n ℚ_[p]) (Θ : Matrix n n ℂ_[p]) : Prop := ∃ P : GL n ℂ_[p], ∀ᶠ s : H in nhds 1, ∀ l : ℤ_[p], ‖l‖ < (p : ℝ)⁻¹ →
  exp (zC p l) = zC p (cH s) → bc (ρ s) * P.1.map (s.1 • ·) = exp (zC p l • Θ) * P

def IsInertiaSectionWithSenOperatorsAtEveryPrime (s : H →* X.E) (Θ : Fam p X.E) : Prop := IsOpen (H : Set (padicInertiaSubgroup p)) ∧ Continuous s ∧ (∀ t, X.χ (s t) = cH t) ∧ IsNaturalTensorDerivation X.χ 1 Θ ∧
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ : X.E →* Matrix ι ι ℚ_[p]), Continuous ρ → IsSenOperatorAtEveryPrime (ρ.comp s) (Θ ι ρ)

def IsNilpotentPartAtEveryPrime (Θ ν : Fam p X.E) : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] ρ, IsNilpotent (ν ι ρ) ∧ Commute (Θ ι ρ) (ν ι ρ) ∧ Module.End.IsSemisimple (toLin' (Θ ι ρ - ν ι ρ))

def PowerTraceConditionOutsideAtEveryPrime (Θ : Fam p X.E) : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] ρ φ O, TransformsByAtEveryPrime ρ φ → IsHomBasisExtendedByZeroAtEveryPrime O φ → ∀ q ∉ O, ∀ j ≥ 1, (bc (ρ (X.j q)) * Θ ι ρ ^ j).trace = (-1) ^ j

def HasIntegralEigenvalues₂AtEveryPrime (Θ : Fam p X.E) : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] ρ φ O, TransformsByAtEveryPrime ρ φ → IsHomBasisExtendedByZeroAtEveryPrime O φ → ∀ z, (Θ ι ρ).charpoly.IsRoot z → ∃ k : ℤ, z = k

end

def ForAllFrattiniTrivialActionsAtEveryPrime (T : ∀ (p : ℕ) [Fact p.Prime], FrAtEveryPrime p → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] X, T p X

def ForAllIntegralFamiliesAtEveryPrime (T : ∀ (p : ℕ) [Fact p.Prime] (X : FrAtEveryPrime p) (σ n : Type) [Fintype n] [DecidableEq n], (X.Q →* Matrix n n (PS p σ)) → Prop) : Prop :=
  ForAllFrattiniTrivialActionsAtEveryPrime fun p _ X => ∀ (σ n : Type) [Finite σ] [Fintype n] [DecidableEq n] [Nonempty n] ρ, IsIntegralResiduallyTrivialAtEveryPrime ρ → T p X σ n ρ

def LogarithmConvergenceBoundsAtEveryPrime : Prop := ForAllFrattiniTrivialActionsAtEveryPrime fun p _ X => (∀ δ < 1, ∃ δ' < 1, ∃ C, ∀ e M f, HasGeometricDifferenceBoundAtEveryPrime M δ f → HasGeometricDifferenceBoundAtEveryPrime (C * M) δ' (ActionLogarithmAtEveryPrime e f) ∧ TendstoUniformly
    (fun (k : ℕ) q => ((p : ℂ_[p]) ^ k)⁻¹ * (f (X.κ (e ^ p ^ k) q) - f q)) (ActionLogarithmAtEveryPrime e f) atTop) ∧ ∀ (O : Subgroup X.Q) c, IsOpen (O : Set X.Q) → (∀ f, IsKilledByAugmentationPowerAtEveryPrime O c f → ∃ M, ∃ δ < 1, HasGeometricDifferenceBoundAtEveryPrime M δ f) ∧
  (∀ f e, IsKilledByAugmentationPowerAtEveryPrime O c f → IsKilledByAugmentationPowerAtEveryPrime O c (ActionLogarithmAtEveryPrime e f)) ∧ ∃ (d : ℕ) (ρ : _) (φ : Fin d → _), TransformsByAtEveryPrime ρ φ ∧ LinearIndependent ℚ_[p] φ ∧ (∀ f, IsKilledByAugmentationPowerAtEveryPrime O c f → ∃ x, f = cbAtEveryPrime φ x) ∧
    ((∀ e, ∀ q ∈ O, X.κ e q ∈ O) → ∀ x, IsKilledByAugmentationPowerAtEveryPrime O c (cbAtEveryPrime φ x))

def FamiliesDerivationsFromGeneratorsAtEveryPrime : Prop := (ForAllFrattiniTrivialActionsAtEveryPrime fun p _ X => ∀ (σ n : Type) [Finite σ] [Fintype n] [DecidableEq n] (α β : Fin X.g → GL n (PS p σ)), rel α β = 1 →
    (∀ i k l I, ‖(Sum.elim α β i).1 k l I‖ ≤ 1 ∧ ‖((Sum.elim α β i).1 - 1) k l 0‖ < 1) → ∃! ρ, IsIntegralResiduallyTrivialAtEveryPrime ρ ∧ ∀ i, ρ (X.z i) = (Sum.elim α β i).1) ∧
  ForAllIntegralFamiliesAtEveryPrime fun p _ X σ n _ _ ρ => (∀ r < 1, 0 < r → ∃ δ < 1, ∀ k l (I : σ →₀ ℕ), HasGeometricDifferenceBoundAtEveryPrime (r⁻¹ ^ I.degree) δ fun q => ρ q k l I) ∧ (∀ w, DeAtEveryPrime ρ (cwAtEveryPrime (evAtEveryPrime w) ρ)) ∧
    (∀ D, DeAtEveryPrime ρ D → ∀ k l I, ∃ M, ∃ δ < 1, HasGeometricDifferenceBoundAtEveryPrime M δ fun q => D q k l I) ∧ (HasFiniteImageAtOriginAtEveryPrime ρ → ∃ O : OpenNormalSubgroup X.Q, ∀ k l (I : σ →₀ ℕ), IsKilledByAugmentationPowerAtEveryPrime O.toSubgroup (I.degree + 1) fun q => ρ q k l I) ∧
    ∀ ξ : X.I → Matrix n n (PS p σ), (∃! D, DeAtEveryPrime ρ D ∧ D ∘ X.z = ξ) ↔ ∀ α β : Fin X.g → GL n (DualNumber (PS p σ)), (∀ i, (Sum.elim α β i).1 = du (ρ ∘ X.z) ξ i) → rel α β = 1

def InducedOperatorExistsAtEveryPrime : Prop := ForAllFrattiniTrivialActionsAtEveryPrime fun p _ X => ∀ w ν, IsNaturalTensorDerivation X.χ w ν → ∃ T : X.F →ₗ[ℂ_[p]] X.F, IsInducedOperatorAtEveryPrime ν T ∧ (∀ (O : Subgroup X.Q) c f h, IsOpen (O : Set X.Q) → IsKilledByAugmentationPowerAtEveryPrime O c f → IsKilledByAugmentationPowerAtEveryPrime O c h →
    IsKilledByAugmentationPowerAtEveryPrime O c (T f) ∧ T (f * h) = T f * h + f * T h ∧ (IsLocallyConstant f → T f = 0)) ∧
  ∀ (σ n : Type) [Finite σ] [Fintype n] [DecidableEq n] (ρ : X.Q →* Matrix n n (PS p σ)), IsIntegralResiduallyTrivialAtEveryPrime ρ → HasFiniteImageAtOriginAtEveryPrime ρ → DeAtEveryPrime ρ (cwAtEveryPrime T ρ)

def SenTheoryOnInertiaAtEveryPrime : Prop := ∀ (p : ℕ) [Fact p.Prime] (H : Subgroup (padicInertiaSubgroup p)), 2 ≤ p → IsOpen (H : Set (padicInertiaSubgroup p)) → ∃ Θ : Fam p H, IsNaturalTensorDerivation cH 1 Θ ∧
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ : H →* Matrix ι ι ℚ_[p]), Continuous ρ → (∀ T, IsSenOperatorAtEveryPrime ρ T ↔ T = Θ ι ρ) ∧ ∃ U : OpenSubgroup H, ∀ (k : ℤ) v, Θ ι ρ *ᵥ v = (k : ℂ_[p]) • v →
    v ∈ Submodule.span ℂ_[p] {u | ∀ s ∈ U, bc (ρ s) *ᵥ (fun i => s.1 • u i) = zC p (cH s) ^ k • u}

def InertiaRepresentationBoundAtEveryPrime : Prop := ∀ (p : ℕ) [Fact p.Prime] (H : Subgroup (padicInertiaSubgroup p)), 2 ≤ p → IsOpen (H : Set (padicInertiaSubgroup p)) → ∃ (C : ℝ) (A : ℕ), ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
  (ρ : H →* Matrix ι ι ℚ_[p]) (N : ℕ) (k : ι → Fin N) Θ, Continuous ρ → (∀ s i j, ‖ρ s i j‖ ≤ 1 ∧ (¬ k i < k j → ‖(ρ s - 1) i j‖ < 1)) → IsSenOperatorAtEveryPrime ρ Θ → ∀ i j, ‖Θ i j‖ ≤ C * N ^ A

def RelativeSenInputAtEveryPrime : Prop := ForAllCurveRepresentationsUnramifiedOutsideAtEveryPrime fun p _ _ _ _ _ _ _ d ρ O => ∀ V ∈ O, ∃ Θ, SenAtEveryPrime p ρ V Θ ∧ (∀ (w : _ → ℤ) (P : GL (Fin d) ℂ_[p]), Θ * P.1 = P.1 * diagonal (fun i => (w i : ℂ_[p])) → IsHodgeTateWithWeights p ρ V w) ∧
  ∀ W ∈ O, ∀ Ξ, SenAtEveryPrime p ρ W Ξ → ∀ Φ, IsHiggsFieldIndependent {A | ∀ s, Commute A ((ρ s).1.map (↑))} Θ Φ → Φ.eval (fun x => Ξ x.1 x.2) = Φ.eval fun x => Θ x.1 x.2

end ProPGrothendieck.SurfaceGroupOuterActions
