import Gln.AnabelianGeometry.SectionConjecture.Statement.FunctionFields

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂
open scoped IntermediateField Classical
open Filter Module

section divisors
variable (k F : Type) [Field k] [Field F] [Algebra k F]

abbrev Place := {w : ValuationSubring F // IsPlace k w}

variable {F} in
def ord (w : ValuationSubring F) (f : F) : ℤ :=
  if _h : IsDiscreteValuationRing w then -WithZero.log ((IsDiscreteValuationRing.maximalIdeal w).valuation F f) else 0

variable {k F} in
def LSpace (D : Place k F →₀ ℤ) : Submodule k F := .span k {f | ∀ w : Place k F, -D w ≤ ord w.1 f}

def ram {L : Type} [Field L] [Algebra F L] (w : ValuationSubring L) : ℕ :=
  sInf {n | 0 < n ∧ ∃ f : F, ord w (algebraMap F L f) = n}

variable {F} in
def V (t : F) (m : ℕ) : Submodule k F :=
  .span k {y | IsIntegral (Algebra.adjoin k {t}) y ∧ IsIntegral (Algebra.adjoin k {t⁻¹}) (y / t ^ m)}

def stab {L : Type} [Field L] [Algebra F L] (w : ValuationSubring L) : Subgroup (L ≃ₐ[F] L) where
  carrier := {σ | ∀ x, σ x ∈ w ↔ x ∈ w}
  one_mem' _ := Iff.rfl
  mul_mem' ha hb x := (ha _).trans (hb x)
  inv_mem' {σ} ha x := by simpa using (ha (σ⁻¹ x)).symm

structure RiemannRochForCurve : Prop where
  isDiscreteValuationRingPlace (w : Place k F) : IsDiscreteValuationRing w.1
  value (w : Place k F) (x : F) : x ∈ w.1 → ∃ a : k, x - algebraMap k F a ∈ w.1.nonunits
  poles (t : F) : Transcendental k t → FiniteDimensional k⟮t⟯ F ∧ ∃ D : Place k F →₀ ℤ,
    (∀ w, D w = max 0 (-ord w.1 t)) ∧ D.sum (fun _ n => n) = finrank k⟮t⟯ F
  riemannRoch : ∃ g : ℕ, genus k F = g ∧ ∀ D : Place k F →₀ ℤ, FiniteDimensional k (LSpace D) ∧
    (2 * (g : ℤ) - 1 ≤ D.sum (fun _ n => n) → (finrank k (LSpace D) : ℤ) = D.sum (fun _ n => n) + 1 - g)
  critical (f : F) (w : Place k F) : ord w.1 f = 1 → {v : Place k F | ∃ c : k, 2 ≤ ord v.1 (f - algebraMap k F c)}.Finite
end divisors

def RiemannRochStatement : Prop := ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F], IsCurve k F → RiemannRochForCurve k F

def Hurwitz : Prop := ∀ (k F L : Type) [Field k] [IsAlgClosed k] [Field F] [Field L] [Algebra k F] [Algebra F L] [Algebra k L]
  [IsScalarTower k F L] [FiniteDimensional F L] [Algebra.IsSeparable F L] (g h : ℕ), IsCurve k F → genus k F = g → genus k L = h →
    ∃ R : Place k L →₀ ℤ, (∀ w, R w = (ram F w.1 : ℤ) - 1) ∧ finrank F L * (2 * (g : ℤ) - 2) + R.sum (fun _ n => n) ≤ 2 * h - 2 ∧
      (CharZero k → finrank F L * (2 * (g : ℤ) - 2) + R.sum (fun _ n => n) = 2 * h - 2)

structure Basics : Prop where
  galois (k F L : Type) [Field k] [IsAlgClosed k] [Field F] [Field L] [Algebra k F] [Algebra F L] [Algebra k L]
    [IsScalarTower k F L] [FiniteDimensional F L] [IsGalois F L] : IsCurve k F → ∀ w : Place k L,
      Nat.card (stab F w.1) = ram F w.1 ∧ (∀ σ, σ ∈ stab F w.1 ↔ Inertial w.1 σ) ∧ (CharZero k → IsCyclic (stab F w.1))
  index (k F L : Type) [Field k] [IsAlgClosed k] [Field F] [Field L] [Algebra k F] [Algebra F L] [Algebra k L]
    [IsScalarTower k F L] [FiniteDimensional F L] : IsCurve k F → IsCurve k L ∧ ∀ w : Place k L, 0 < ram F w.1 ∧
      IsPlace k (w.1.comap (algebraMap F L)) ∧ ∀ f : F, ord w.1 (algebraMap F L f) = ram F w.1 * ord (w.1.comap (algebraMap F L)) f
  conj (F L : Type) [Field F] [Field L] [Algebra F L] [Normal F L] (w w' : ValuationSubring L) :
    w.comap (algebraMap F L) = w'.comap (algebraMap F L) → ∃ σ : L ≃ₐ[F] L, ∀ x, σ x ∈ w' ↔ x ∈ w
  dimV (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (t : F) (g : ℕ) : IsCurve k F → Transcendental k t → genus k F = g →
    (∀ m, FiniteDimensional k (V k t m)) ∧ (∀ᶠ m in atTop, finrank k (V k t m) + g = m * finrank k⟮t⟯ F + 1) ∧
    ∀ m y, y ∈ V k t m ↔ y = 0 ∨ ∀ w : Place k F, m * min 0 (ord w.1 t) ≤ ord w.1 y
  onePole (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] : IsCurve k F → Infinite (Place k F) ∧ ∀ w : Place k F,
    ∀ᶠ n : ℕ in atTop, ∃ f : F, ord w.1 f = -n ∧ ∀ v : Place k F, v ≠ w → f ∈ v.1

def Bertini : Prop := ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (t : F) (x y : Place k F),
  IsCurve k F → Transcendental k t → t ∈ x.1 → x ≠ y → ∀ᶠ m : ℕ in atTop, ∃ h : F, ord x.1 h = 1 ∧ ord y.1 h ≤ 0 ∧
    ∀ w : Place k F, (t ∈ w.1 → ord w.1 h = 0 ∨ ord w.1 h = 1) ∧ (t ∉ w.1 → ord w.1 h = m * ord w.1 t)

structure Red (L L' : Type) [Field L] [Field L'] where
  W : ValuationSubring L
  r : W →+* L'
  ker (x : W) : r x = 0 ↔ x.1 ∈ W.nonunits

namespace Red
variable {Ω κ L L' : Type} [Field Ω] [Field κ] [Field L] [Field L']
def Sends (R : Red L L') (x : L) (y : L') : Prop := ∃ h : x ∈ R.W, R.r ⟨x, h⟩ = y
def Over (R : Red L L') (ρ : Red Ω κ) (i : Ω →+* L) (j : κ →+* L') : Prop :=
  R.W.comap i = ρ.W ∧ ∀ a b, ρ.Sends a b → R.Sends (i a) (j b)
variable [Algebra Ω L] [Algebra κ L']
structure Const (R : Red L L') (ρ : Red Ω κ) (t : L) (t' : L') : Prop where
  onto₀ : Function.Surjective ρ.r
  onto : Function.Surjective R.r
  above : R.Over ρ (algebraMap Ω L) (algebraMap κ L')
  curve : IsCurve Ω L
  sends : R.Sends t t'
  transcendental : Transcendental κ t'
structure Good (R : Red L L') (ρ : Red Ω κ) (t : L) (t' : L') : Prop extends R.Const ρ t t' where
  degree : finrank κ⟮t'⟯ L' = finrank Ω⟮t⟯ L
  genus : genus κ L' = genus Ω L
def SpecialisesTo₃ (R : Red L L') (ρ : Red Ω κ) (t : L) (P : ValuationSubring L) (P' : ValuationSubring L') : Prop :=
  ∀ y y' a, IsIntegral (Algebra.adjoin Ω {t}) y → R.Sends y y' → y - algebraMap Ω L a ∈ P.nonunits →
    ∃ a', ρ.Sends a a' ∧ y' - algebraMap κ L' a' ∈ P'.nonunits
end Red

def Arch {Ω : Type} [Field Ω] (O : ValuationSubring Ω) : Prop := ∀ a ∈ O.nonunits, ∀ b ≠ 0, ∃ M : ℕ, a ^ M / b ∈ O

section lemmaI
variable (Ω κ L : Type) [Field Ω] [Field κ] [Field L] [Algebra Ω L] (ρ : Red Ω κ) (t : L)
  (r : ℕ) (L' : Fin r → Type) [∀ i, Field (L' i)] [∀ i, Algebra κ (L' i)] (R : ∀ i, Red L (L' i)) (t' : ∀ i, L' i)

structure GaussExtensionsValuationTheory : Prop where
  curve (i) : IsCurve κ (L' i) ∧ FiniteDimensional κ⟮t' i⟯ (L' i)
  scale (i) (y : L) : y ≠ 0 → ∃ (a : Ω) (y' : L' i), y' ≠ 0 ∧ (R i).Sends (algebraMap Ω L a * y) y'
  le : ∑ i, finrank κ⟮t' i⟯ (L' i) ≤ finrank Ω⟮t⟯ L
  gauss (i j) : (R i).W.comap (algebraMap Ω⟮t⟯ L) = (R j).W.comap (algebraMap Ω⟮t⟯ L)
  all : ∑ i, finrank κ⟮t' i⟯ (L' i) = finrank Ω⟮t⟯ L → ∀ (i) (W : ValuationSubring L),
    W.comap (algebraMap Ω⟮t⟯ L) = (R i).W.comap (algebraMap Ω⟮t⟯ L) → ∃ j, W = (R j).W
  integral : ∑ i, finrank κ⟮t' i⟯ (L' i) = finrank Ω⟮t⟯ L → ∀ y : L, IsIntegral (Algebra.adjoin Ω {t}) y → (∀ i, y ∈ (R i).W) →
    IsIntegral (Subring.closure (insert t (algebraMap Ω L '' ρ.W))) y
  basis : ∑ i, finrank κ⟮t' i⟯ (L' i) = finrank Ω⟮t⟯ L → ∀ (U : Submodule Ω L) [FiniteDimensional Ω U],
    ∃ (b : Fin (finrank Ω U) → U) (b' : Fin (finrank Ω U) → ∀ i, L' i), LinearIndependent κ b' ∧ ∀ j i, (R i).Sends (b j) (b' j i)

structure ConstantReductionGenusInequality (g : ℕ) (g' : Fin r → ℕ) : Prop where
  le : ∑ i, ((g' i : ℤ) - 1) ≤ g - 1
  onto : ∑ i, ((g' i : ℤ) - 1) = g - 1 → ∀ᶠ m in atTop, ∀ y' : ∀ i, L' i, (∀ i, y' i ∈ V κ (t' i) m) →
    ∃ y ∈ V Ω t m, ∀ i, (R i).Sends y (y' i)
  one : ∑ i, ((g' i : ℤ) - 1) = g - 1 → Arch ρ.W → r = 1
end lemmaI

def I0 : Prop := ∀ (Ω κ L : Type) [Field Ω] [IsAlgClosed Ω] [Field κ] [Field L] [Algebra Ω L] (ρ : Red Ω κ) (t : L)
  (r : ℕ) (L' : Fin r → Type) [∀ i, Field (L' i)] [∀ i, Algebra κ (L' i)] (R : ∀ i, Red L (L' i)) (t' : ∀ i, L' i),
  IsCurve Ω L → Transcendental Ω t → (∀ i, (R i).Const ρ t (t' i)) → Function.Injective (fun i => (R i).W) → GaussExtensionsValuationTheory Ω κ L ρ t r L' R t'

structure I1 : Prop where
  main (Ω κ L : Type) [Field Ω] [IsAlgClosed Ω] [Field κ] [IsAlgClosed κ] [Field L] [Algebra Ω L] (ρ : Red Ω κ) (t : L)
    (r : ℕ) (L' : Fin r → Type) [∀ i, Field (L' i)] [∀ i, Algebra κ (L' i)] (R : ∀ i, Red L (L' i)) (t' : ∀ i, L' i) (g : ℕ) (g' : Fin r → ℕ) :
    IsCurve Ω L → Transcendental Ω t → (∀ i, (R i).Const ρ t (t' i)) → Function.Injective (fun i => (R i).W) →
    ∑ i, finrank κ⟮t' i⟯ (L' i) = finrank Ω⟮t⟯ L → genus Ω L = g → (∀ i, genus κ (L' i) = g' i) → ConstantReductionGenusInequality Ω κ L ρ t r L' R t' g g'
  sp (Ω κ L L' : Type) [Field Ω] [IsAlgClosed Ω] [Field κ] [IsAlgClosed κ] [Field L] [Field L'] [Algebra Ω L] [Algebra κ L']
    (ρ : Red Ω κ) (R : Red L L') (t : L) (t' : L') (P : Place Ω L) : R.Good ρ t t' →
    (∃ a ∈ ρ.W, t - algebraMap Ω L a ∈ P.1.nonunits) → ∃! P' : Place κ L', R.SpecialisesTo₃ ρ t P.1 P'.1

section lemmaR
variable {Ω κ F F' : Type} [Field Ω] [Field κ] [Field F] [Field F'] [Algebra Ω F] [Algebra κ F']
  (R : Red F F') (L L' : Type) [Field L] [Field L'] [Algebra F L] [Algebra F' L'] (S : Red L L')

structure Lifts (e : (L ≃ₐ[F] L) ≃* (L' ≃ₐ[F'] L')) : Prop where
  onto : Function.Surjective S.r
  above : S.Over R (algebraMap F L) (algebraMap F' L')
  unique (W : ValuationSubring L) : W.comap (algebraMap F L) = R.W → W = S.W
  galois : IsGalois F' L'
  act (σ x y) : S.Sends x y → S.Sends (σ x) (e σ y)
  cont : Continuous e ∧ Continuous e.symm

variable {L} in
def cusps (η : Set (ValuationSubring F)) : Set (Subgroup (L ≃ₐ[F] L)) := {I | ∃ c, c.comap (algebraMap F L) ∈ η ∧ I = stab F c}
end lemmaR

def UnramifiedOff (k : Type) {F : Type} (L : Type) [Field k] [Field F] [Field L] [Algebra k F] [Algebra F L] (η : Set (ValuationSubring F)) : Prop :=
  ∀ w : ValuationSubring L, IsPlace k (w.comap (algebraMap F L)) → w.comap (algebraMap F L) ∉ η → stab F w = ⊥

def R1 : Prop := ∀ (Ω κ F F' L : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] [Field κ] [IsAlgClosed κ] [Field F] [Field F'] [Field L]
  [Algebra Ω F] [Algebra κ F'] [Algebra F L] [Algebra Ω L] [IsScalarTower Ω F L] [FiniteDimensional F L] [IsGalois F L]
  (ρ : Red Ω κ) (R : Red F F') (t : F) (t' : F'), Arch ρ.W → R.Good ρ t t' → (finrank F L : κ) ≠ 0 → UnramifiedOff Ω L (∅ : Set (ValuationSubring F)) →
    ∃ (L' : Type) (_ : Field L') (_ : Algebra F' L') (_ : Algebra κ L') (_ : IsScalarTower κ F' L') (S : Red L L') (e : _),
      Lifts R L L' S e ∧ S.Good ρ (algebraMap F L t) (algebraMap F' L' t') ∧ UnramifiedOff κ L' (∅ : Set (ValuationSubring F'))

def GrothendieckSpecialisationFor (fin : ∀ (F L : Type) [Field F] [Field L] [Algebra F L], Prop) : Prop :=
  ∀ (Ω κ F F' L : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] [Field κ] [IsAlgClosed κ] [Field F] [Field F'] [Field L]
  [Algebra Ω F] [Algebra κ F'] [Algebra F L] [IsGalois F L] (ρ : Red Ω κ) (R : Red F F') (t : F) (t' : F') (η : Place Ω F) (x : Place κ F'),
  fin F L → Arch ρ.W → R.Good ρ t t' → t ∈ η.1 → R.SpecialisesTo₃ ρ t η.1 x.1 →
  (∀ M : IntermediateField F L, FiniteDimensional F M → (finrank F M : κ) ≠ 0) → UnramifiedOff Ω L {η.1} →
    ∃ (L' : Type) (_ : Field L') (_ : Algebra F' L') (S : Red L L') (e : _),
      Lifts R L L' S e ∧ UnramifiedOff κ L' {x.1} ∧ Subgroup.map e.toMonoidHom '' cusps {η.1} = cusps {x.1}

def R2 : Prop := GrothendieckSpecialisationFor fun F L _ _ _ => FiniteDimensional F L
def R3 : Prop := GrothendieckSpecialisationFor fun _ _ _ _ _ => True

structure IsConstExt (k F k' F' : Type) [Field k] [Field F] [Field k'] [Field F'] [Algebra k F] [Algebra k k'] [Algebra k' F']
    (i : F →+* F') : Prop where
  comm (a : k) : i (algebraMap k F a) = algebraMap k' F' (algebraMap k k' a)
  free : ∃ t, Transcendental k' (i t)
  top : IntermediateField.adjoin k' (Set.range i) = ⊤

structure ConstExt : Prop where
  ex (k F k' : Type) [Field k] [CharZero k] [Field F] [Field k'] [Algebra k F] [Algebra k k'] : IsCurve k F →
    ∃ (F' : Type) (_ : Field F') (_ : Algebra k' F') (i : F →+* F'), IsConstExt k F k' F' i
  curve (k F k' F' : Type) [Field k] [CharZero k] [Field F] [Field k'] [Field F'] [Algebra k F] [Algebra k k'] [Algebra k' F'] (i : F →+* F') :
    IsCurve k F → IsConstExt k F k' F' i → IsCurve k' F' ∧ genus k F ≤ genus k' F' ∧
      ∀ t, Transcendental k t → Transcendental k' (i t) ∧ finrank k'⟮i t⟯ F' = finrank k⟮t⟯ F
  disjoint (k L k' L' : Type) [Field k] [CharZero k] [Field L] [Field k'] [Field L'] [Algebra k L] [Algebra k k'] [Algebra k' L'] (i : L →+* L') :
    Algebra.trdeg k L = 1 → (∀ a : L, IsAlgebraic k a → a ∈ (algebraMap k L).range) → IsConstExt k L k' L' i →
    (∀ (n : ℕ) (b : Fin n → L), LinearIndependent k b → LinearIndependent k' (i ∘ b)) ∧
    (∀ (T : Type) [Field T] (f : L →+* T) (h : k' →+* T), (∀ a : k, f (algebraMap k L a) = h (algebraMap k k' a)) →
      (∃ t, Transcendental h.fieldRange (f t)) → ∃! u : L' →+* T, u.comp i = f ∧ u.comp (algebraMap k' L') = h) ∧
    (∀ z : Red L k', IsAlgClosed k ∨ z.W = ⊤ → (∀ a : k, z.Sends (algebraMap k L a) (algebraMap k k' a)) →
      ∃! w : Place k' L', w.1.comap i = z.W ∧ ∀ a b, z.Sends a b → i a - algebraMap k' L' b ∈ w.1.nonunits)

def G : Prop := ∀ (k F : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F], IsCurve k F →
  ∃ (t y : F) (A : Finset k), 0 ∉ A ∧ ∀ (Ω κ F₁ : Type) [Field Ω] [IsAlgClosed Ω] [Field κ] [IsAlgClosed κ] [Field F₁] [Algebra k Ω] [Algebra Ω F₁]
    (i : F →+* F₁) (ρ : Red Ω κ), IsConstExt k F Ω F₁ i → Function.Surjective ρ.r →
    (∀ a ∈ A, ∃ b ≠ 0, ρ.Sends (algebraMap k Ω a) b) → genus Ω F₁ = genus k F ∧
      ∃ (F' : Type) (_ : Field F') (_ : Algebra κ F') (R : Red F₁ F') (t' y' : F'),
        R.Good ρ (i t) t' ∧ R.Sends (i y) y' ∧ κ⟮t', y'⟯ = ⊤

end SectionsAndComplements.FunctionField₂
