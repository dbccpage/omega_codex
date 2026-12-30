import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.AdeleDefs

namespace AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg LL dm Dv IsRiemannGenus gen)
noncomputable section

section Count
variable {X : Type}
def dg (E : X →₀ ℤ) : ℤ := E.sum fun (_ : X) (n : ℤ) => n
def Inv (τ : Equiv.Perm X) (E : X →₀ ℤ) : Prop := ∀ x : X, E (τ x) = E x
def Eff (τ : Equiv.Perm X) (n : ℕ) : Set (X →₀ ℤ) := {E | 0 ≤ E ∧ Inv τ E ∧ dg E = n}
def nm (τ : Equiv.Perm X) (m : ℕ) (x : X) : X →₀ ℤ := ∑ i ∈ Finset.range m, Finsupp.single ((τ ^ i) x) 1
def InvariantDegreeZeroDivisors (τ : Equiv.Perm X) : AddSubgroup (X →₀ ℤ) where
  carrier := {E | Inv τ E ∧ dg E = 0}
  zero_mem' := ⟨fun _ => rfl, by simp [dg]⟩
  add_mem' := fun {a b} ha hb => ⟨fun x => by rw [Finsupp.add_apply, Finsupp.add_apply, ha.1 x, hb.1 x], by
    have h : dg (a + b) = dg a + dg b := Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl
    rw [h, ha.2, hb.2, add_zero]⟩
  neg_mem' := fun {a} ha => ⟨fun x => by rw [Finsupp.neg_apply, Finsupp.neg_apply, ha.1 x], by
    have h : dg (a + -a) = dg a + dg (-a) := Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl
    rw [add_neg_cancel, ha.2, zero_add] at h
    rw [← h]; simp [dg]⟩
def InvariantDegreeZeroClasses (τ : Equiv.Perm X) (Pr : AddSubgroup (X →₀ ℤ)) : AddSubgroup ((X →₀ ℤ) ⧸ Pr) :=
  (InvariantDegreeZeroDivisors τ).map (QuotientAddGroup.mk' Pr)
def Cnt (τ : Equiv.Perm X) (Pr : AddSubgroup (X →₀ ℤ)) (Q g : ℕ) : Prop :=
  ∀ E : X →₀ ℤ, Inv τ E → 2 * (g : ℤ) - 1 ≤ dg E →
    (Set.ncard {E' : X →₀ ℤ | 0 ≤ E' ∧ Inv τ E' ∧ E' - E ∈ Pr} : ℤ) * ((Q : ℤ) - 1) =
      (Q : ℤ) ^ (dg E + 1 - g).toNat - 1
end Count

def NewtonEulerProductLogDeriv : Prop := ∀ (X : Type) (τ : Equiv.Perm X) (K : Type) [Field K] (χ : (X →₀ ℤ) → K),
  (∀ m : ℕ, 1 ≤ m → {x : X | (τ ^ m) x = x}.Finite) →
  (∀ E E' : X →₀ ℤ, Inv τ E → Inv τ E' → χ (E + E') = χ E * χ E') → ∀ n : ℕ, (Eff τ n).Finite ∧
  (n : K) * ∑ᶠ E ∈ Eff τ n, χ E =
    ∑ m ∈ Finset.Icc 1 n, (∑ᶠ x ∈ {x : X | (τ ^ m) x = x}, χ (nm τ m x)) * ∑ᶠ E ∈ Eff τ (n - m), χ E
def ClassesStatement : Prop := ∀ (X : Type) (τ : Equiv.Perm X) (P0 : X) (Pr : AddSubgroup (X →₀ ℤ)) (Q g : ℕ),
  2 ≤ Q → τ P0 = P0 → (∀ E ∈ Pr, dg E = 0) → (∀ n : ℕ, (Eff τ n).Finite) → Cnt τ Pr Q g →
  Finite (InvariantDegreeZeroClasses τ Pr) ∧ ∀ n : ℕ, 2 * g ≤ n + 1 →
    ((Eff τ n).ncard : ℤ) * ((Q : ℤ) - 1) = Nat.card (InvariantDegreeZeroClasses τ Pr) * ((Q : ℤ) ^ (n + 1 - g) - 1) ∧
    ∀ (K : Type) [Field K] (ψ : AddChar (InvariantDegreeZeroClasses τ Pr) K) (χ : (X →₀ ℤ) → K), ψ ≠ 1 →
      (∀ (E : X →₀ ℤ) (c : InvariantDegreeZeroClasses τ Pr), Inv τ E →
        (c : (X →₀ ℤ) ⧸ Pr) = QuotientAddGroup.mk' Pr (E - dg E • Finsupp.single P0 1) → χ E = ψ c) →
      ∑ᶠ E ∈ Eff τ n, χ E = 0
def PRankBoundOfDivisorCount : Prop := ∀ (p : ℕ) [Fact p.Prime] (X : Type) (σ : Equiv.Perm X) (P0 : X) (Pr : AddSubgroup (X →₀ ℤ))
    (q g ρ : ℕ) (D : Fin ρ → X →₀ ℤ), 2 ≤ q → σ P0 = P0 → (∀ E ∈ Pr, dg E = 0) →
  (∀ E ∈ Pr, Finsupp.equivMapDomain σ E ∈ Pr) → (∀ m : ℕ, 1 ≤ m → {x : X | (σ ^ m) x = x}.Finite) →
  (∀ r : ℕ, 1 ≤ r → Cnt (σ ^ r) Pr (q ^ r) g) → (∀ i : Fin ρ, Inv σ (D i) ∧ p • D i ∈ Pr) →
  (∀ a : Fin ρ → ℕ, ∑ i : Fin ρ, a i • D i ∈ Pr → ∀ i : Fin ρ, p ∣ a i) → ρ ≤ 2 * g

def RiemannRochLargeDegreeAnyChar : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (F : Type) [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F],
  ∃ g : ℕ, IsRiemannGenus k F g ∧ ∀ D : Dv k F, 2 * (g : ℤ) - 1 ≤ deg D → (dm k (LL D) : ℤ) = deg D + 1 - g
abbrev Fb (l : ℕ) [Fact l.Prime] : Type := AlgebraicClosure (ZMod l)
def FrobeniusStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Field F] [Algebra (RatFunc (Fb l)) F]
    [FiniteDimensional (RatFunc (Fb l)) F] [Algebra (Fb l) F] [IsScalarTower (Fb l) (RatFunc (Fb l)) F]
    (T : Finset F), ∃ (n : ℕ) (σ : F ≃+* F), 1 ≤ n ∧
  (∀ c : Fb l, σ (algebraMap (Fb l) F c) = algebraMap (Fb l) F (c ^ l ^ n)) ∧
  σ (algebraMap (RatFunc (Fb l)) F RatFunc.X) = algebraMap (RatFunc (Fb l)) F RatFunc.X ∧
  (∀ t ∈ T, σ t = t) ∧ ∀ y : F, ∃ m : ℕ, 1 ≤ m ∧ (σ ^ m) y = y
def PicardPRankBoundFiniteFieldClosure : Prop := ∀ (p : ℕ) [Fact p.Prime] (l : ℕ) [Fact l.Prime] (F : Type) [Field F]
    [Algebra (RatFunc (Fb l)) F] [FiniteDimensional (RatFunc (Fb l)) F] [Algebra (Fb l) F]
    [IsScalarTower (Fb l) (RatFunc (Fb l)) F] (g r : ℕ) (f : Fin r → F), IsRiemannGenus (Fb l) F g → Ind p f →
  (∀ (i : Fin r) (V : Place (Fb l) F), (p : ℤ) ∣ ord V (f i)) → r ≤ 2 * g

def DegreePreservingSpecialization : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (Ω : Type) [Field Ω]
    [Algebra (RatFunc k) Ω] [Algebra.IsAlgebraic (RatFunc k) Ω] (T : Finset Ω),
  ∃ (l : ℕ) (_ : Fact l.Prime) (S : Subring Ω) (Φ : S →+* AlgebraicClosure (RatFunc (Fb l))),
    (∃ hu : algebraMap (RatFunc k) Ω RatFunc.X ∈ S,
      Φ ⟨_, hu⟩ = algebraMap (RatFunc (Fb l)) (AlgebraicClosure (RatFunc (Fb l))) RatFunc.X) ∧
    ∀ t ∈ T, ∃ ht : t ∈ S,
      (minpoly (RatFunc (Fb l)) (Φ ⟨t, ht⟩)).natDegree = (minpoly (RatFunc k) t).natDegree ∧
      ((∃ c : k, t = algebraMap (RatFunc k) Ω (RatFunc.C c)) → ∃ c : Fb l,
        Φ ⟨t, ht⟩ = algebraMap (RatFunc (Fb l)) (AlgebraicClosure (RatFunc (Fb l))) (RatFunc.C c))
def IsIntegralOverAdjoin₂ (k : Type) [Field k] {F : Type} [Field F] [Algebra k F] (w y : F) : Prop :=
  ∃ P : k[X][X], P.Monic ∧ P.eval₂ (aeval w : k[X] →ₐ[k] F).toRingHom y = 0

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M]
  [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
def AdaptedBasisExists₂ : Prop := ∃ (b : Fin (Module.finrank (RatFunc k) M) → M) (d : Fin (Module.finrank (RatFunc k) M) → ℕ),
  LinearIndependent (RatFunc k) b ∧
  ∑ i : Fin (Module.finrank (RatFunc k) M), d i + 1 ≤ gen k M + Module.finrank (RatFunc k) M ∧
  ∀ i : Fin (Module.finrank (RatFunc k) M), IsIntegralOverAdjoin₂ k (algebraMap (RatFunc k) M RatFunc.X) (b i) ∧
    IsIntegralOverAdjoin₂ k (algebraMap (RatFunc k) M RatFunc.X)⁻¹ (b i / algebraMap (RatFunc k) M RatFunc.X ^ d i)
def EigenbasisWeightCount : Prop := ∀ w f : M, Transcendental k w → f ≠ 0 → (∀ V : Place k M, (p : ℤ) ∣ ord V f) →
  ∃ (m : ℕ) (a c : Fin m → M), (∀ s : Fin m, IsIntegralOverAdjoin₂ k w (a s ^ p / f) ∧ IsIntegralOverAdjoin₂ k w (c s)) ∧
    ∑ s : Fin m, c s * (a s ^ p / f) = 1
end
end AbsoluteGrothendieck.ClassGroupPTorsion
