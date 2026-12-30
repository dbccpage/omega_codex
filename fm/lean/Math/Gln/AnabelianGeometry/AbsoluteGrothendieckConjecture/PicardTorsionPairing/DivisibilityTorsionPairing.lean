import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PicardGroupTheorems.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DivisorClasses.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.FiniteFieldRank.ActionOnPlaces

namespace AbsoluteGrothendieck.PicTorsionPairing
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv IsRiemannGenus LL dm gen)
open AbsoluteGrothendieck.ClassGroupPTorsion (Fb Ind Inv dg InvariantDegreeZeroClasses Cnt)
open AbsoluteGrothendieck.CurvePicardCorrespondences (Cv J Tor RationalTateModule IntegralTateLattice RationalTateModuleMap Semi aJ Rep IsDiv Pull Push)
noncomputable section

section
variable {k : Type} [Field k] {F : Type} [Field F] [Algebra k F]
open Classical in
def val (V : Place k F) (f : F) : k :=
  if h : ∃ c : k, V.1.valuation (f - algebraMap k F c) < 1 then h.choose else 0
def ev (f : F) (D : Dv k F) : k := D.prod fun (V : Place k F) (n : ℤ) => val V f ^ n
def DisjointSupports (D E : Dv k F) : Prop := ∀ V : Place k F, D V = 0 ∨ E V = 0
end
def IsWeilPairingValue {k : Type} [Field k] {X : Cv k} (n : ℕ) (x y : J X) (ζ : k) : Prop :=
  ∃ (D E : Dv k X.F) (f g : X.F), Rep x D ∧ Rep y E ∧ IsDiv X f (n • D) ∧ IsDiv X g (n • E) ∧ DisjointSupports D E ∧
    ζ = ev f E / ev g D
structure Pair {k : Type} [Field k] {A : Type} [AddCommGroup A] (e : ℕ → A → A → k) : Prop where
  add : ∀ (n : ℕ) (x x' y : A), 1 ≤ n → n • x = 0 → n • x' = 0 → n • y = 0 → e n (x + x') y = e n x y * e n x' y
  skew : ∀ (n : ℕ) (x y : A), 1 ≤ n → n • x = 0 → n • y = 0 → e n x y * e n y x = 1
  lev : ∀ (m n : ℕ) (x y : A), 1 ≤ m → 1 ≤ n → (m * n) • x = 0 → n • y = 0 → e (m * n) x y = e n (m • x) y

def Nrm_Cut : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (X Y : Cv k) (a : X.F →ₐ[k] Y.F) (u : Y.F), u ≠ 0 →
  ∃ g : X.F, g ≠ 0 ∧ (∀ (U : Dv k Y.F) (E : Dv k X.F), IsDiv Y u U → Push a.toRingHom U E → IsDiv X g E) ∧
    ∀ (D : Dv k X.F) (D' : Dv k Y.F), Pull a.toRingHom D D' →
      (∀ (W : Place k Y.F) (V : Place k X.F), W.1.comap a.toRingHom = V.1 → D V ≠ 0 → ord W u = 0) → ev g D = ev u D'
def WeilReciprocity₃ : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (X : Cv k) (f g : X.F) (D E : Dv k X.F),
  IsDiv X f D → IsDiv X g E → DisjointSupports D E → ev f E = ev g D
def Wd_Cut : Prop := WeilReciprocity₃ → ∀ (k : Type) [Field k] [IsAlgClosed k] (X : Cv k), ∃ e : ℕ → J X → J X → k, Pair e ∧
  (∀ (n : ℕ) (x y : J X) (ζ : k), 1 ≤ n → IsWeilPairingValue n x y ζ → e n x y = ζ) ∧
  ∀ (τ : k ≃+* k) (σ : RingAut X.F), Semi (X := X) (Y := X) τ σ → ∀ (n : ℕ) (x y : J X), 1 ≤ n → n • x = 0 → n • y = 0 →
    e n (aJ σ x) (aJ σ y) = τ (e n x y)
def TorsionPairingNondegenerate : Prop := Nrm_Cut → WeilReciprocity₃ → ∀ (k : Type) [Field k] [IsAlgClosed k] (l : ℕ), l.Prime → (l : k) ≠ 0 →
  (∀ (Y : Cv k) (z : J Y), ∃ w : J Y, l • w = z) → ∀ (X : Cv k) (x : J X), x ≠ 0 → l • x = 0 →
  ∃ (y : J X) (ζ : k), l • y = 0 ∧ IsWeilPairingValue l x y ζ ∧ ζ ≠ 1
def Alg_Cut : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (l : ℕ) [Fact l.Prime] (A : Type) [AddCommGroup A]
    (e : ℕ → A → A → k), (l : k) ≠ 0 → Pair e → (∀ x : A, ∃ y : A, l • y = x) →
  (∀ x : A, x ≠ 0 → l • x = 0 → ∃ y : A, l • y = 0 ∧ e l x y ≠ 1) →
  ∃ B : RationalTateModule l A →ₗ[ℚ_[l]] RationalTateModule l A →ₗ[ℚ_[l]] ℚ_[l],
    (∀ u : RationalTateModule l A, B u u = 0 ∧ (u ∈ IntegralTateLattice l A ↔ ∀ w ∈ IntegralTateLattice l A, ‖B u w‖ ≤ 1)) ∧
    ∀ (τ : k ≃+* k) (α : A →+ A), (∀ (n : ℕ) (x y : A), 1 ≤ n → n • x = 0 → n • y = 0 → e n (α x) (α y) = τ (e n x y)) →
      ∀ u w : RationalTateModule l A,
        B (RationalTateModuleMap l α u) (RationalTateModuleMap l α w) = (((cyclotomicCharacter k l τ : ℤ_[l]ˣ) : ℤ_[l]) : ℚ_[l]) * B u w

def Dic_Cut : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (X : Cv k) (l : ℕ) [Fact l.Prime] (d : ℕ),
  ((∀ (r : ℕ) (f : Fin r → X.F), Ind l f → (∀ (i : Fin r) (V : Place k X.F), (l : ℤ) ∣ ord V (f i)) → r ≤ d) →
    (Tor X l).Finite ∧ (Tor X l).ncard ≤ l ^ d) ∧
  ∀ f : Fin d → X.F, Ind l f → (∀ (i : Fin d) (V : Place k X.F), (l : ℤ) ∣ ord V (f i)) →
    ∃ S : Finset (J X), (S : Set (J X)) ⊆ Tor X l ∧ S.card = l ^ d
def Tors_Cut : Prop := ∀ (A : Type) [AddCommGroup A] (d n : ℕ), 1 ≤ n →
  (∀ l : ℕ, l.Prime → l ∣ n → {x : A | l • x = 0}.ncard = l ^ d ∧
    ∀ (m : ℕ) (x : A), l ^ m • x = 0 → ∃ y : A, l • y = x) → {x : A | n • x = 0}.ncard = n ^ d
def Low_Cut : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (X : Cv k),
  Cardinal.mk k ≤ Cardinal.continuum → ∃ f : Fin (2 * gen k X.F) → X.F, Ind l f ∧
    ∀ (i : Fin (2 * gen k X.F)) (V : Place k X.F), (l : ℤ) ∣ ord V (f i)
def TorsionCountCharZeroOfDivisible : Prop := Low_Cut → Dic_Cut → Tors_Cut → PicZeroTheorems.PicZeroDivisibleCharZero → PicZeroTheorems.PicZeroTorsionCountCharZero₂
def RiemannRochFunctionField : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (F : Type) [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] (g : ℤ), IsRiemannGenus k F g →
  ∃ K : Dv k F, ∀ D : Dv k F, (dm k (LL D) : ℤ) - dm k (LL (K - D)) = deg D + 1 - g
def ClassNumbersFromZetaFunction : Prop := ∀ (X : Type) (σ : Equiv.Perm X) (P0 : X) (Pr : AddSubgroup (X →₀ ℤ)) (q g : ℕ) (K : X →₀ ℤ)
    (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω], 2 ≤ q → σ P0 = P0 → (∀ E ∈ Pr, dg E = 0) →
  (∀ m : ℕ, 1 ≤ m → {x : X | (σ ^ m) x = x}.Finite) → (∀ r : ℕ, 1 ≤ r → Cnt (σ ^ r) Pr (q ^ r) g) →
  Inv σ K → dg K = 2 * (g : ℤ) - 2 →
  (∀ E : X →₀ ℤ, 1 ≤ g → Inv σ E → dg E = 2 * (g : ℤ) - 2 →
    (E - K ∈ Pr → (Set.ncard {E' : X →₀ ℤ | 0 ≤ E' ∧ Inv σ E' ∧ E' - E ∈ Pr} : ℤ) * ((q : ℤ) - 1) = (q : ℤ) ^ g - 1) ∧
    (E - K ∉ Pr →
      (Set.ncard {E' : X →₀ ℤ | 0 ≤ E' ∧ Inv σ E' ∧ E' - E ∈ Pr} : ℤ) * ((q : ℤ) - 1) = (q : ℤ) ^ (g - 1) - 1)) →
  ∃ s : Multiset Ω, s.card = 2 * g ∧ s.prod = (q : Ω) ^ g ∧ (∀ b ∈ s, IsIntegral ℤ b) ∧ ∀ r : ℕ, 1 ≤ r →
    Finite (InvariantDegreeZeroClasses (σ ^ r) Pr) ∧ (Nat.card (InvariantDegreeZeroClasses (σ ^ r) Pr) : Ω) = (s.map fun b : Ω => 1 - b ^ r).prod
def FrobeniusFixedClassCount : Prop := RiemannRochFunctionField → ClassNumbersFromZetaFunction → ∀ (p : ℕ) [Fact p.Prime] (X : Cv (Fb p)) (g : ℕ)
    (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω], IsRiemannGenus (Fb p) X.F g →
  ∃ (n : ℕ) (φ : AddMonoid.End (J X)) (s : Multiset Ω), Function.Injective φ ∧ s.card = 2 * g ∧ s.prod = ((p ^ n : ℕ) : Ω) ∧
    (∀ b ∈ s, IsIntegral ℤ b) ∧ (∀ x : J X, ∃ r : ℕ, 1 ≤ r ∧ (φ ^ r) x = x) ∧ ∀ r : ℕ, 1 ≤ r →
    {x : J X | (φ ^ r) x = x}.Finite ∧ ({x : J X | (φ ^ r) x = x}.ncard : Ω) = (s.map fun b : Ω => 1 - b ^ r).prod
def Pad_Cut : Prop := ∀ (l : ℕ) [Fact l.Prime] (s : Multiset (PadicAlgCl l)) (N : ℕ) (h : ℕ → ℕ), ¬ l ∣ N →
  s.prod = (N : PadicAlgCl l) → (∀ b ∈ s, IsIntegral ℤ b) →
  (∀ r : ℕ, 1 ≤ r → (h r : PadicAlgCl l) = (s.map fun b : PadicAlgCl l => 1 - b ^ r).prod) →
  ∃ j₀ : ℕ, 1 ≤ j₀ ∧ ∀ j i : ℕ, 1 ≤ j → l ^ (s.card * i) ∣ h (j₀ * j * l ^ i)
def Grp_Cut : Prop := ∀ (A : Type) [AddCommGroup A] (l d j₀ : ℕ) (φ : AddMonoid.End A), Function.Injective φ → l.Prime → 1 ≤ j₀ →
  (∀ r : ℕ, 1 ≤ r → {x : A | (φ ^ r) x = x}.Finite) → {x : A | l • x = 0}.Finite →
  {x : A | l • x = 0}.ncard ≤ l ^ d →
  (∀ j i : ℕ, 1 ≤ j → l ^ (d * i) ∣ {x : A | (φ ^ (j₀ * j * l ^ i)) x = x}.ncard) →
  {x : A | l • x = 0}.ncard = l ^ d ∧ ∀ (m : ℕ) (x : A), l ^ m • x = 0 → ∃ y : A, l • y = x

def PicZeroDivisiblePrimeToP : Prop := ∀ (p : ℕ) [Fact p.Prime] (X : Cv (Fb p)) (n : ℕ), ¬ p ∣ n → ∀ x : J X, ∃ y : J X, n • y = x

end
end AbsoluteGrothendieck.PicTorsionPairing
