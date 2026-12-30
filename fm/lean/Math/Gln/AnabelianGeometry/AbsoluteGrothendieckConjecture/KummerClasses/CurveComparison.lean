import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.DecompositionGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DivisorClasses.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GoodReduction.KummerFormulaStatement

namespace AbsoluteGrothendieck.KummerClassesFrobenius
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences Polynomial Filter Topology
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord formOrder₂ deg Dv IsRiemannGenus WW dm)
noncomputable section
variable (q : ℕ) [Fact q.Prime]
def FixedSimpleRootsPolynomial : Prop := ∀ (f f' : ℤ[X]) (Q : ℝ) (φ : RingAut ℂ_[q]), 1 < Q → f.Monic → f'.Monic →
  (f.map (Int.castRingHom ℚ)).Separable → (f'.map (Int.castRingHom ℚ)).Separable →
  (∀ z : ℂ, aeval z f = 0 → ‖z‖ ^ 2 = Q) → (∀ z : ℂ, aeval z f' = 0 → ‖z‖ ^ 2 = Q) →
  ∃ (r : ℕ) (p : ℤ[X]) (U : Finset ℂ_[q]) (c : ℂ_[q]), 0 < r ∧ c ≠ 0 ∧
    p.map (Int.castRingHom ℂ_[q]) = C c * ∏ u ∈ U, (X - C u) ∧ f ∣ p.comp (X ^ r) ∧ f' ∣ p.comp (X ^ r) ∧
    (∀ u ∈ U, (φ ^ r) u = u) ∧ HasWellDefinedMonomialDegree U
def EigenvectorStatement : Prop := ∀ (Ω M : Type) [Field Ω] [AddCommGroup M] [Module Ω M] (φ : Ω →+* Ω) (T : M →+ M) (p : ℤ[X])
    (U : Finset Ω) (c : Ω) (x : M), (∀ (a : Ω) (y : M), T (a • y) = φ a • T y) → (∀ u ∈ U, φ u = u) → c ≠ 0 →
  p.map (Int.castRingHom Ω) = C c * ∏ u ∈ U, (X - C u) → aeval (show AddMonoid.End M from T) p x = 0 → EigSum U T x
def GenericPointsDense : Prop := ∀ (k : Type) [Field k] [Countable k] [Algebra k ℂ_[q]] (V : Type) [NormedAddCommGroup V]
    [NormedSpace ℚ_[q] V] [FiniteDimensional ℚ_[q] V] (n n' : ℕ) (x : V →ₗ[ℚ_[q]] Fin n → ℂ_[q])
    (x' : V →ₗ[ℚ_[q]] Fin n' → ℂ_[q]) (S : Set ((Fin n' → ℂ_[q]) →ₗ[ℂ_[q]] ℂ_[q])) (W : Set V),
  Submodule.span ℂ_[q] (Set.range x) = ⊤ → Submodule.span ℂ_[q] (Set.range x') = ⊤ → S.Countable → 0 ∉ S →
  IsOpen W → W.Nonempty →
  ∃ e ∈ W, AlgebraicIndependent k (x e) ∧ AlgebraicIndependent k (x' e) ∧ ∀ l ∈ S, l (x' e) ≠ 0
def AnalyticPadicToComplexPadicPoints : Prop := ∀ (n : ℕ) (F : (Fin n → ℂ_[q]) → ℂ_[q]) (x : Fin n → ℚ_[q]),
  AnalyticAt ℂ_[q] F (fun i : Fin n => algebraMap ℚ_[q] ℂ_[q] (x i)) →
  (∀ᶠ y : Fin n → ℚ_[q] in 𝓝 x, F (fun i : Fin n => algebraMap ℚ_[q] ℂ_[q] (y i)) = 0) →
  ∀ᶠ y : Fin n → ℂ_[q] in 𝓝 (fun i : Fin n => algebraMap ℚ_[q] ℂ_[q] (x i)), F y = 0
def SubAuxiliaryStatement : Prop := ∀ (n : ℕ) (z w : (Fin n → ℂ_[q]) → ℂ_[q]) (x : Fin n → ℂ_[q]) (N : Set (Fin n → ℂ_[q])),
  AnalyticAt ℂ_[q] z x → AnalyticAt ℂ_[q] w x → LinearIndependent ℂ_[q] ![fderiv ℂ_[q] z x, fderiv ℂ_[q] w x] →
  N ∈ 𝓝 x → (∀ᶠ y in 𝓝 x, LinearIndependent ℂ_[q] ![fderiv ℂ_[q] z y, fderiv ℂ_[q] w y]) ∧
    ∃ r : ℝ, 0 < r ∧ ∀ a b : ℂ_[q], ‖a - z x‖ < r → ‖b - w x‖ < r → ∃ y ∈ N, z y = a ∧ w y = b
def RankTwoFormRadicals : Prop := ∀ (k V : Type) [Field k] [AddCommGroup V] [Module k V] (e₁ e₂ f₁ f₂ : V →ₗ[k] k)
    (c₁ c₂ d₁ d₂ : k), LinearIndependent k ![e₁, e₂] → c₁ ≠ 0 → c₂ ≠ 0 →
  (∃ a b : V, c₁ * (e₁ a * e₁ b) + c₂ * (e₂ a * e₂ b) ≠ 0) ∧
  ((∀ a b : V, c₁ * (e₁ a * e₁ b) + c₂ * (e₂ a * e₂ b) = d₁ * (f₁ a * f₁ b) + d₂ * (f₂ a * f₂ b)) →
    ∀ a : V, (e₁ a = 0 ∧ e₂ a = 0) ↔ (f₁ a = 0 ∧ f₂ a = 0))
def FixedElementsStatement : Prop := GoodReductionLogForms.AxDescentStatement q → ∀ (D : Type) [Group D] [MulSemiringAction D ℂ_[q]] (I : Subgroup D)
    (K : Subfield ℂ_[q]) (L : IntermediateField K ℂ_[q]) [FiniteDimensional K L], Base I K →
  (∀ x : ℂ_[q], (∀ g : D, FixesIntermediateField I K L g → g • x = x) → x ∈ L) ∧
  (∀ x : ℂ_[q], {y : ℂ_[q] | ∃ g : D, FixesIntermediateField I K L g ∧ g • x = y}.Finite → IsAlgebraic K x) ∧
  (q ≠ 2 → (∀ g ∈ I, ∀ x : ℂ_[q], ‖x‖ ≤ 1 → ‖g • x - x‖ < 1) → ∃ L' : IntermediateField K ℂ_[q],
    FiniteDimensional K L' ∧ L ≤ L' ∧ ∀ (g : D) (y : ℂ_[q]), FixesIntermediateField I K L' g → y ^ 2 ∈ L → g • y = y)

section Ext
variable {k k' : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k'] [Algebra k k']
  (X : Cv k) (X' : Cv k') (ι : X.F →+* X'.F)
def TorsionUnderConstantExtension : Prop := Dim → CurvePicardCorrespondences.PullbackProperties → CurvePicardCorrespondences.ClassStatement → IsConstExt k k' ι →
  Adm ι ∧ Function.Injective (pull ι) ∧ (∀ g : ℕ, IsRiemannGenus k X.F g → IsRiemannGenus k' X'.F g ∧ FunctionFieldAdelesRiemannRoch.gen k' X'.F = g) ∧
  (∀ (n : ℕ) (y : J X'), 1 ≤ n → n • y = 0 → ∃ x : J X, pull ι x = y) ∧
  ∀ (l : ℕ) [Fact l.Prime], Function.Bijective (RationalTateModuleMap l (pull ι)) ∧
    ∀ φ : RationalTateModule l (J X), RationalTateModuleMap l (pull ι) φ ∈ IntegralTateLattice l (J X') ↔ φ ∈ IntegralTateLattice l (J X)
def NewFormsUnderConstantExtension : Prop := IsConstExt k k' ι → ∀ (G : Type) [Group G] [Fintype G] (a : G →* RingAut X.F)
    (a' : G →* RingAut X'.F) (u : G → ℤ) (N : ℕ), (∀ s : G, CurvePicardCorrespondences.Semi (X := X) (Y := X) id (a s)) →
  (∀ s : G, CurvePicardCorrespondences.Semi (X := X') (Y := X') id (a' s)) → (∀ (s : G) (f : X.F), a' s (ι f) = ι (a s f)) →
  Bir X (NewRegularForms a u N) → ∃ f : Fin (dm k (NewRegularForms a u N)) → X.F, (∀ i : Fin (dm k (NewRegularForms a u N)), f i ∈ NewRegularForms a u N) ∧
    LinearIndependent k' (fun i : Fin (dm k (NewRegularForms a u N)) => ι (f i)) ∧
    (Submodule.span k' (Set.range fun i : Fin (dm k (NewRegularForms a u N)) => ι (f i)) : Set X'.F) = NewRegularForms a' u N ∧
    (∀ Q : Place k' X'.F, ∃ i : Fin (dm k (NewRegularForms a u N)), ¬ Van Q (ι (f i))) ∧
    ∀ θ : Fin (dm k (NewRegularForms a u N)) → k', AlgebraicIndependent k θ → ∀ ω : X'.F,
      ω = ∑ i : Fin (dm k (NewRegularForms a u N)), θ i • ι (f i) → ω ≠ 0 ∧ (∀ Q : Place k' X'.F, formOrder₂ Q ω ≤ 1) ∧
      ∀ Q Q' : Place k' X'.F, formOrder₂ Q ω = 1 → formOrder₂ Q' ω = 1 → Q ≠ Q' → ∃ g ∈ NewRegularForms a' u N, Van Q g ∧ ¬ Van Q' g
end Ext

end
end AbsoluteGrothendieck.KummerClassesFrobenius
