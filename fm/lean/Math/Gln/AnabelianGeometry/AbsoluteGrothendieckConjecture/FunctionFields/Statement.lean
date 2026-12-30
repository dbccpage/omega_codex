import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.ResidueTheorem
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.ConstantExtensionStatement

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
open Classical in
def ord (V : Place k F) (f : F) : ℤ :=
  if h : ∃ n : ℤ, ∃ t : F, IsUnif V t ∧ V.1.valuation f = V.1.valuation t ^ n then h.choose else 0
open Classical in
def formOrder₂ (V : Place k F) (f : F) : ℤ := if h : ∃ t : F, IsUnif V t then ord V (f / dx k F h.choose) else 0
abbrev Dv (k F : Type) [Field k] [Field F] [Algebra k F] : Type := Place k F →₀ ℤ
def deg (D : Dv k F) : ℤ := D.sum fun (_ : Place k F) (n : ℤ) => n
def LL (D : Dv k F) : Set F := {f | f = 0 ∨ ∀ V : Place k F, -D V ≤ ord V f}
def WW (D : Dv k F) : Set F := {f | f = 0 ∨ ∀ V : Place k F, D V ≤ formOrder₂ V f}
def dm (k : Type) [Field k] {F : Type} [Field F] [Algebra k F] (S : Set F) : ℕ :=
  Module.finrank k (Submodule.span k S)
def sysDeg {n : ℕ} (k : Type) [Field k] {F : Type} [Field F] [Algebra k F] (f : Fin n → F) : ℤ :=
  -∑ᶠ V : Place k F, ⨅ i : Fin n, ord V (f i)
variable (k F)
def gen : ℕ := dm k (WW (0 : Dv k F))
def OrderStatement : Prop :=
  (∀ (V : Place k F) (t f : F), IsUnif V t → f ≠ 0 →
    V.1.valuation f = V.1.valuation t ^ ord V f ∧ formOrder₂ V f = ord V (f / dx k F t)) ∧
  (∀ f : F, (Function.support fun V : Place k F => ord V f).Finite ∧
    (Function.support fun V : Place k F => formOrder₂ V f).Finite) ∧
  ∀ D : Dv k F, (Submodule.span k (LL D) : Set F) = LL D ∧ (Submodule.span k (WW D) : Set F) = WW D
def PoleDivisorDegree : Prop := ∀ f : F, Transcendental k f → FiniteDimensional k⟮f⟯ F ∧
  (Module.finrank k⟮f⟯ F : ℤ) = ∑ᶠ V : Place k F, max 0 (-ord V f)
def RiemannRochTheorem : Prop := ∀ D : Dv k F, FiniteDimensional k (Submodule.span k (LL D)) ∧
  FiniteDimensional k (Submodule.span k (WW D)) ∧
  (dm k (LL D) : ℤ) - dm k (WW D) = deg D + 1 - gen k F ∧
  ∀ f : F, f ≠ 0 → ∑ᶠ V : Place k F, ord V f = 0 ∧ ∑ᶠ V : Place k F, formOrder₂ V f = 2 * (gen k F : ℤ) - 2
def CliffordInequality : Prop := ∀ D : Dv k F, 0 < dm k (LL D) → 0 < dm k (WW D) → 2 * ((dm k (LL D) : ℤ) - 1) ≤ deg D
def IsHyperelliptic₂ : Prop := ∃ u : F, Module.finrank k⟮u⟯ F = 2
def CliffordEqualityCase : Prop := ∀ D : Dv k F, 0 < dm k (LL D) → 0 < dm k (WW D) → 2 * ((dm k (LL D) : ℤ) - 1) = deg D →
  (∃ f : F, f ≠ 0 ∧ ∀ V : Place k F, ord V f = -D V) ∨ (∃ f : F, f ≠ 0 ∧ ∀ V : Place k F, formOrder₂ V f = D V) ∨ IsHyperelliptic₂ k F
def CanonicalSeparatesUnlessHyperelliptic : Prop := 1 ≤ gen k F → (∀ P : Place k F, dm k (WW (Finsupp.single P 1)) + 1 = gen k F) ∧
  (¬ IsHyperelliptic₂ k F → ∀ P Q : Place k F, dm k (WW (Finsupp.single P 1 + Finsupp.single Q 1)) + 2 = gen k F)
def rat : Set F := {z | ∃ f ∈ WW (0 : Dv k F), ∃ g ∈ WW (0 : Dv k F), z = f / g}
def can : IntermediateField k F := IntermediateField.adjoin k (rat k F)
def CanonicalMapDegree : Prop := 2 ≤ gen k F →
  (can k F = ⊤ ∨ (Module.finrank (can k F) F = 2 ∧ ∃ u : F, can k F = k⟮u⟯)) ∧ (can k F = ⊤ ↔ ¬ IsHyperelliptic₂ k F)
def CanonicalRatiosGenerate : Prop := 2 ≤ gen k F →
  IntermediateField.adjoin k (rat k F ∪ {z | ∃ f ∈ WW (0 : Dv k F), ∃ v ∈ rat k F, z = f / dx k F v}) = ⊤
def GenusZeroStatement : Prop := gen k F = 0 ↔ ∃ u : F, k⟮u⟯ = ⊤
def DegreeLowerBound : Prop := ∀ (r : ℕ) (f : Fin (r + 1) → F) (E : IntermediateField k F), 1 ≤ r → LinearIndependent k f →
  E = IntermediateField.adjoin k {z | ∃ i j : Fin (r + 1), z = f i / f j} →
  FiniteDimensional E F ∧ (Module.finrank E F : ℤ) ∣ sysDeg k f ∧ (Module.finrank E F : ℤ) * r ≤ sysDeg k f ∧
    ((Module.finrank E F : ℤ) * r = sysDeg k f → ∃ u : F, E = k⟮u⟯)
def FundamentalEquality : Prop := ∀ (F' : Type) [Field F'] [Algebra F F'] [FiniteDimensional F F'] [Algebra (RatFunc k) F']
    [FiniteDimensional (RatFunc k) F'] [Algebra k F'] [IsScalarTower k (RatFunc k) F'] [IsScalarTower k F F'],
  (∀ V' : Place k F', ∃ V : Place k F, V'.1.comap (algebraMap F F') = V.1) ∧
  ∀ (V : Place k F) (t : F), IsUnif V t → {V' : Place k F' | V'.1.comap (algebraMap F F') = V.1}.Finite ∧
    (∀ V' : Place k F', V'.1.comap (algebraMap F F') = V.1 → 1 ≤ ord V' (algebraMap F F' t)) ∧
    ∑ᶠ V' ∈ {V' : Place k F' | V'.1.comap (algebraMap F F') = V.1}, ord V' (algebraMap F F' t) = Module.finrank F F'
def RiemannHurwitzFormula : Prop := ∀ (F' : Type) [Field F'] [Algebra F F'] [FiniteDimensional F F'] [Algebra (RatFunc k) F']
    [FiniteDimensional (RatFunc k) F'] [Algebra k F'] [IsScalarTower k (RatFunc k) F'] [IsScalarTower k F F']
    (e : Place k F' → ℤ), (∀ (V' : Place k F') (V : Place k F) (t : F), V'.1.comap (algebraMap F F') = V.1 →
      IsUnif V t → e V' = ord V' (algebraMap F F' t)) →
  (Function.support fun V' : Place k F' => e V' - 1).Finite ∧
  2 * (gen k F' : ℤ) - 2 = Module.finrank F F' * (2 * (gen k F : ℤ) - 2) + ∑ᶠ V' : Place k F', (e V' - 1)
def ExtensionStatement : Prop := ∀ (k' : Type) [Field k'] [CharZero k'] [IsAlgClosed k'] [Algebra k k'] (F' : Type) [Field F']
    [Algebra (RatFunc k') F'] [FiniteDimensional (RatFunc k') F'] [Algebra k' F'] [IsScalarTower k' (RatFunc k') F']
    (ι : F →+* F'), IsConstExt k k' ι →
  gen k' F' = gen k F ∧ ∀ (D : Dv k F) (D' : Dv k' F'),
    (∀ (V' : Place k' F') (V : Place k F), Over ι V' V → D' V' = D V) →
    (∀ V' : Place k' F', (∀ V : Place k F, ¬ Over ι V' V) → D' V' = 0) →
    deg D' = deg D ∧ dm k' (LL D') = dm k (LL D) ∧ dm k' (WW D') = dm k (WW D) ∧
      (Submodule.span k' (ι '' LL D) : Set F') = LL D' ∧ (Submodule.span k' (ι '' WW D) : Set F') = WW D'
variable {k F}
def IsVal {k' F' : Type} [Field k'] [Algebra k k'] [Field F'] [Algebra k' F'] (ι : F →+* F') (V' : Place k' F')
    (φ : F →ₐ[k] k') : Prop := ∀ a : F, V'.1.valuation (ι a - algebraMap k' F' (φ a)) < 1
variable (k F)
def ClassPointsExist : Prop := ∀ (k' : Type) [Field k'] [CharZero k'] [IsAlgClosed k'] [Algebra k k'] (F' : Type) [Field F']
    [Algebra (RatFunc k') F'] [FiniteDimensional (RatFunc k') F'] [Algebra k' F'] [IsScalarTower k' (RatFunc k') F']
    (ι : F →+* F'), IsConstExt k k' ι →
  (∀ φ : F →ₐ[k] k', ∃! V' : Place k' F', IsVal ι V' φ) ∧
  ∀ V' : Place k' F', ((∀ V : Place k F, ¬ Over ι V' V) ↔ ∃ φ : F →ₐ[k] k', IsVal ι V' φ) ∧
    (∀ φ φ' : F →ₐ[k] k', IsVal ι V' φ → IsVal ι V' φ' → φ = φ') ∧
    ((∀ V : Place k F, ¬ Over ι V' V) → formOrder₂ V' (1 : F') = 0)
def GeneralMemberSimpleZeros : Prop := ∀ (k' : Type) [Field k'] [CharZero k'] [IsAlgClosed k'] [Algebra k k'] (F' : Type) [Field F']
    [Algebra (RatFunc k') F'] [FiniteDimensional (RatFunc k') F'] [Algebra k' F'] [IsScalarTower k' (RatFunc k') F']
    (ι : F →+* F'), IsConstExt k k' ι →
  ∀ (r m : ℕ) (f : Fin (r + 2) → F) (θ : Fin (r + 2) → k') (τ : Fin m → k') (s : F') (Z : Set (F →ₐ[k] k')),
    LinearIndependent k f → θ 0 = 1 → AlgebraicIndependent k (Sum.elim (fun i : Fin (r + 1) => θ i.succ) τ) →
    s = ∑ i : Fin (r + 2), algebraMap k' F' (θ i) * ι (f i) → Z = {φ | ∑ i : Fin (r + 2), θ i * φ (f i) = 0} →
    s ≠ 0 ∧ (∀ (V' : Place k' F') (V : Place k F), Over ι V' V → ord V' s = ⨅ i : Fin (r + 2), ord V (f i)) ∧
    (∀ (V' : Place k' F') (φ : F →ₐ[k] k'), IsVal ι V' φ → (φ ∈ Z → ord V' s = 1) ∧ (φ ∉ Z → ord V' s = 0)) ∧
    Z.Finite ∧ (Z.ncard : ℤ) = sysDeg k f ∧
    (∀ φ ∈ Z, ∀ φ' ∈ Z, ∃ σ : k' ≃ₐ[k] k', (∀ i : Fin (r + 2), σ (θ i) = θ i) ∧ (∀ j : Fin m, σ (τ j) = τ j) ∧
      ∀ a : F, σ (φ a) = φ' a) ∧
    ∀ w : Fin (r + 2) → k', (∀ φ ∈ Z, ∑ i : Fin (r + 2), w i * φ (f i) = 0) → ∃ c : k', ∀ i : Fin (r + 2), w i = c * θ i
end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
