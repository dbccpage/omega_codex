module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.Cech.Defs
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Noetherian.Basic

@[expose] public section

noncomputable section

universe u

namespace AbcNumberFields.ThetaHeights.Cech

open MvPolynomial TensorProduct GradedFreeComplex

def CechDiffCechDiff : Prop :=
  ∀ (ι : Type u) [LinearOrder ι] (M : Type u) [AddCommGroup M] (c : Finset ι → M),
    cechDiff (cechDiff c) = 0

def CechDiffIsCechCochain : Prop :=
  ∀ (ι B κ : Type u) [Fintype ι] [LinearOrder ι] [CommRing B] (n : ℕ) (μ : κ → ℤ)
    (c : Finset ι → κ → MvLaurent ι B),
    (IsCechCochain n c → IsCechCochain (n + 1) (cechDiff c)) ∧
    (IsHomogeneousCochain μ c → IsHomogeneousCochain μ (cechDiff c))

def ActIsCechCochain : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [CommRing B] (C : GradedFreeComplex ι B)
    (j n : ℕ) (m : ℤ) (c : Finset ι → Fin (C.rank (j + 1)) → MvLaurent ι B),
    (IsCechCochain n c → IsCechCochain n (C.applyDiff j c)) ∧
    (IsHomogeneousCochain (C.degrees (j + 1) m) c →
      IsHomogeneousCochain (C.degrees j m) (C.applyDiff j c))

def ActCechDiff : Prop :=
  ∀ (ι B : Type u) [LinearOrder ι] [CommRing B] (C : GradedFreeComplex ι B) (j : ℕ),
    (∀ c : Finset ι → Fin (C.rank (j + 1)) → MvLaurent ι B,
      C.applyDiff j (cechDiff c) = cechDiff (C.applyDiff j c)) ∧
    (∀ c : Finset ι → Fin (C.rank (j + 2)) → MvLaurent ι B, C.applyDiff j (C.applyDiff (j + 1) c) = 0) ∧
    (∀ c c' : Finset ι → Fin (C.rank (j + 1)) → MvLaurent ι B,
      C.applyDiff j (c + c') = C.applyDiff j c + C.applyDiff j c')

def ConeIdentity : Prop :=
  ∀ (ι B κ : Type u) [Fintype ι] [LinearOrder ι] [CommRing B] (vertex : (ι → ℤ) → ι)
    (c : Finset ι → κ → MvLaurent ι B),
    cechDiff (coneHomotopy vertex c) + coneHomotopy vertex (cechDiff c) = c

def ConeIsCechCochain : Prop :=
  ∀ (ι B κ : Type u) [Fintype ι] [LinearOrder ι] [CommRing B] (i₀ : ι) (n : ℕ) (μ : κ → ℤ)
    (c : Finset ι → κ → MvLaurent ι B),
    IsCechCochain n c → IsHomogeneousCochain μ c →
    (∀ J l, ∀ a ∈ (c J l).coeff.support, ∃ i, 0 ≤ a i) →
    IsCechCochain (n - 1) (coneHomotopy (nonnegVertex i₀) c) ∧
      IsHomogeneousCochain μ (coneHomotopy (nonnegVertex i₀) c)

def FreeCechAcyclic : Prop :=
  ∀ (ι B κ : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B] (n : ℕ)
    (μ : κ → ℤ) (c : Finset ι → κ → MvLaurent ι B),
    IsCechCochain n c → IsHomogeneousCochain μ c → cechDiff c = 0 →
    (n = Fintype.card ι → ∀ l, -(Fintype.card ι : ℤ) < μ l) →
    ∃ b, IsCechCochain (n - 1) b ∧ IsHomogeneousCochain μ b ∧ cechDiff b = c

def FreeCechAcyclicOf : Prop :=
  ConeIdentity.{u} → ConeIsCechCochain.{u} → FreeCechAcyclic.{u}

def HomogeneousLiftVec : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] (C : GradedFreeComplex ι B) (j : ℕ)
    (J : Finset ι) (m : ℤ) (u : Fin (C.rank (j + 1)) → MvLaurent ι B),
    (∀ l, LivesOn J (u l)) →
    (∀ k, IsHomogeneousOf (C.degrees j m k) (((C.diff j).map (toMvLaurent ι B)).mulVec u k)) →
    ∃ u' : Fin (C.rank (j + 1)) → MvLaurent ι B, (∀ l, LivesOn J (u' l)) ∧
      (∀ l, IsHomogeneousOf (C.degrees (j + 1) m l) (u' l)) ∧
      ((C.diff j).map (toMvLaurent ι B)).mulVec u' = ((C.diff j).map (toMvLaurent ι B)).mulVec u

def LocalExactVec : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] (C : GradedFreeComplex ι B) (j : ℕ) (d₀ : ℤ),
    C.ExactFrom j d₀ → ∀ (J : Finset ι), J.Nonempty → ∀ (m : ℤ)
    (w : Fin (C.rank (j + 1)) → MvLaurent ι B), (∀ l, LivesOn J (w l)) →
    (∀ l, IsHomogeneousOf (C.degrees (j + 1) m l) (w l)) →
    ((C.diff j).map (toMvLaurent ι B)).mulVec w = 0 →
    ∃ u : Fin (C.rank (j + 2)) → MvLaurent ι B, (∀ l, LivesOn J (u l)) ∧
      ((C.diff (j + 1)).map (toMvLaurent ι B)).mulVec u = w

def HomogeneousLiftCochain : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [CommRing B] (C : GradedFreeComplex ι B)
    (j n : ℕ) (m : ℤ) (e : Finset ι → Fin (C.rank (j + 1)) → MvLaurent ι B),
    IsCechCochain n e → IsHomogeneousCochain (C.degrees j m) (C.applyDiff j e) →
    ∃ e', IsCechCochain n e' ∧ IsHomogeneousCochain (C.degrees (j + 1) m) e' ∧
      C.applyDiff j e' = C.applyDiff j e

def HomogeneousLiftCochainOf : Prop := HomogeneousLiftVec.{u} → HomogeneousLiftCochain.{u}

def LocalExactCochain : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [CommRing B] (C : GradedFreeComplex ι B)
    (j : ℕ) (d₀ : ℤ), C.ExactFrom j d₀ → ∀ (n : ℕ) (m : ℤ)
    (w : Finset ι → Fin (C.rank (j + 1)) → MvLaurent ι B), 1 ≤ n → IsCechCochain n w →
    IsHomogeneousCochain (C.degrees (j + 1) m) w → C.applyDiff j w = 0 →
    ∃ u, IsCechCochain n u ∧ IsHomogeneousCochain (C.degrees (j + 2) m) u ∧ C.applyDiff (j + 1) u = w

def LocalExactCochainOf : Prop :=
  LocalExactVec.{u} → HomogeneousLiftVec.{u} → LocalExactCochain.{u}

def ZigzagStep : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B]
    (C : GradedFreeComplex ι B) (q n : ℕ) (m d₀ : ℤ), n + 1 ≤ Fintype.card ι →
    (n + 2 ≤ Fintype.card ι → C.ExactFrom q d₀) →
    C.CechExactAt (q + 1) (n + 1) m → C.CechExactAt q n m

def ZigzagStepOf : Prop :=
  CechDiffCechDiff.{u} → CechDiffIsCechCochain.{u} → ActIsCechCochain.{u} → ActCechDiff.{u} →
    HomogeneousLiftCochain.{u} → LocalExactCochain.{u} → FreeCechAcyclic.{u} → ZigzagStep.{u}

def CechVanishing : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B]
    (C : GradedFreeComplex ι B) (n : ℕ) (m d₀ : ℤ), n ≤ Fintype.card ι →
    (∀ j, j + n + 2 ≤ Fintype.card ι → C.ExactFrom j d₀) →
    (∀ l, C.twist (Fintype.card ι - n) l < m + Fintype.card ι) →
    C.CechExactAt 0 n m

def CechVanishingLarge : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B]
    (C : GradedFreeComplex ι B) (d₀ : ℤ),
    (∀ j, j + 2 ≤ Fintype.card ι → C.ExactFrom j d₀) →
    ∃ n₀ : ℤ, ∀ m, n₀ ≤ m → ∀ n ≤ Fintype.card ι, C.CechExactAt 0 n m

def CechVanishingUniform : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B]
    (C : GradedFreeComplex ι B), ∃ n₀ : ℤ, ∀ (B' : Type u) [CommRing B'] (φ : B →+* B') (d₀ : ℤ),
    (∀ j, j + 2 ≤ Fintype.card ι → (C.baseChange φ).ExactFrom j d₀) →
    ∀ m, n₀ ≤ m → ∀ n ≤ Fintype.card ι, (C.baseChange φ).CechExactAt 0 n m

def PieceFree : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] (C : GradedFreeComplex ι B) (j : ℕ) (d : ℤ),
    Module.Free B (C.piece j d) ∧ Module.Finite B (C.piece j d)

def PieceBaseChange : Prop :=
  ∀ (ι B B' : Type u) [CommRing B] [CommRing B'] [Algebra B B'] (C : GradedFreeComplex ι B)
    (j : ℕ) (d : ℤ), ∃ e : B' ⊗[B] C.piece j d ≃ₗ[B'] (C.baseChange (algebraMap B B')).piece j d,
    ∀ (x : C.piece j d) (l : Fin (C.rank j)),
      (e (1 ⊗ₜ x)).1 l = MvPolynomial.map (algebraMap B B') (x.1 l)

def PieceMulVec : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] (C : GradedFreeComplex ι B) (j : ℕ),
    (∀ d, ∀ v ∈ C.piece (j + 1) d, (C.diff j).mulVec v ∈ C.piece j d) ∧
    ∀ d₀, C.ExactFrom j d₀ ↔ ∀ d, d₀ ≤ d → ∀ v ∈ C.piece (j + 1) d, (C.diff j).mulVec v = 0 →
      ∃ u ∈ C.piece (j + 2) d, (C.diff (j + 1)).mulVec u = v

def FlatExactStep : Prop :=
  ∀ (B P Q R : Type u) [CommRing B] [AddCommGroup P] [Module B P] [AddCommGroup Q] [Module B Q]
    [AddCommGroup R] [Module B R] (f : P →ₗ[B] Q) (g : Q →ₗ[B] R),
    LinearMap.range f = LinearMap.ker g → Module.Flat B Q → Module.Flat B R →
    Module.Flat B (R ⧸ LinearMap.range g) →
    Module.Flat B (Q ⧸ LinearMap.range f) ∧
      ∀ (B' : Type u) [CommRing B'] [Algebra B B'],
        LinearMap.range (f.baseChange B') = LinearMap.ker (g.baseChange B')

def FlatPiecesExact : Prop :=
  ∀ (ι B B' : Type u) [Fintype ι] [CommRing B] [CommRing B'] [Algebra B B']
    (C : GradedFreeComplex ι B) (d₀ : ℤ) (k : ℕ), (∀ j < k, C.ExactFrom j d₀) →
    (∀ d, d₀ ≤ d → Module.Flat B (C.graded d)) →
    ∀ j < k, (C.baseChange (algebraMap B B')).ExactFrom j d₀

def FlatPiecesExactOf : Prop :=
  PieceFree.{u} → PieceBaseChange.{u} → PieceMulVec.{u} → FlatExactStep.{u} →
    FlatPiecesExact.{u}

def FlatAlgebraExact : Prop :=
  ∀ (ι B B' : Type u) [Fintype ι] [CommRing B] [CommRing B'] [Algebra B B'] [Module.Flat B B']
    (C : GradedFreeComplex ι B) (j : ℕ) (d₀ : ℤ), C.ExactFrom j d₀ →
    (C.baseChange (algebraMap B B')).ExactFrom j d₀

def FlatAlgebraExactOf : Prop :=
  PieceBaseChange.{u} → PieceMulVec.{u} → FlatAlgebraExact.{u}

def QuotientExact : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] (C : GradedFreeComplex ι B) (x : B) (d₀ : ℤ) (k : ℕ),
    x ∈ nonZeroDivisors B → (∀ d, d₀ ≤ d → ∀ y : C.graded d, x • y = 0 → y = 0) →
    (∀ j < k, C.ExactFrom j d₀) →
    ∀ j < k, (C.baseChange (Ideal.Quotient.mk (Ideal.span {x}))).ExactFrom j d₀

def GradedBaseChange : Prop :=
  ∀ (ι B B' : Type u) [CommRing B] [CommRing B'] [Algebra B B'] (C : GradedFreeComplex ι B)
    (d : ℤ), Nonempty ((C.baseChange (algebraMap B B')).graded d ≃ₗ[B'] B' ⊗[B] C.graded d)

def GradedBaseChangeOf : Prop :=
  PieceBaseChange.{u} → PieceMulVec.{u} → GradedBaseChange.{u}

def GradedProjective : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] [IsNoetherianRing B] (C : GradedFreeComplex ι B)
    (d : ℤ), Module.Flat B (C.graded d) →
    Module.Projective B (C.graded d) ∧ Module.Finite B (C.graded d)

def GradedProjectiveOf : Prop := PieceFree.{u} → GradedProjective.{u}

def SyzygyGenerators : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] [IsNoetherianRing B] (a b : ℕ)
    (D : Matrix (Fin a) (Fin b) (MvPolynomial ι B)) (ta : Fin a → ℤ) (tb : Fin b → ℤ),
    (∀ k l, D k l ≠ 0 → ∃ n : ℕ, (n : ℤ) = tb l - ta k ∧ (D k l).IsHomogeneous n) →
    ∃ (c : ℕ) (tc : Fin c → ℤ) (D' : Matrix (Fin b) (Fin c) (MvPolynomial ι B)),
      (∀ k l, D' k l ≠ 0 → ∃ n : ℕ, (n : ℤ) = tc l - tb k ∧ (D' k l).IsHomogeneous n) ∧
      D * D' = 0 ∧ ∀ v, D.mulVec v = 0 → ∃ u, D'.mulVec u = v

def ResolutionExists : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] [IsNoetherianRing B] (a b : ℕ)
    (D : Matrix (Fin a) (Fin b) (MvPolynomial ι B)) (ta : Fin a → ℤ) (tb : Fin b → ℤ),
    (∀ k l, D k l ≠ 0 → ∃ n : ℕ, (n : ℤ) = tb l - ta k ∧ (D k l).IsHomogeneous n) →
    ∃ (C : GradedFreeComplex ι B) (h₀ : C.rank 0 = a) (h₁ : C.rank 1 = b),
      (∀ k, C.twist 0 k = ta (Fin.cast h₀ k)) ∧ (∀ l, C.twist 1 l = tb (Fin.cast h₁ l)) ∧
      (∀ k l, C.diff 0 k l = D (Fin.cast h₀ k) (Fin.cast h₁ l)) ∧ ∀ j d₀, C.ExactFrom j d₀

def ResolutionExistsOf : Prop := SyzygyGenerators.{u} → ResolutionExists.{u}

end AbcNumberFields.ThetaHeights.Cech
