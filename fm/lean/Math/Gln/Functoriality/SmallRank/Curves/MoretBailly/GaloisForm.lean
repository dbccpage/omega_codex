import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.Defs
open Polynomial
noncomputable section
namespace MoretBaillyTheory
def ArithmeticGaloisGroup (F : Type) [Field F] (Fb : Type) [Field Fb] [Algebra F Fb] : Subgroup (RingAut (AlgClosureRatFunc Fb)) where
  carrier := {g | ∀ p : F[X], g (algebraMap Fb[X] (AlgClosureRatFunc Fb) (p.map (algebraMap F Fb))) =
    algebraMap Fb[X] (AlgClosureRatFunc Fb) (p.map (algebraMap F Fb))}
  one_mem' _ := rfl
  mul_mem' {a b} ha hb p := by
    show a (b _) = _
    rw [hb p, ha p]
  inv_mem' {a} ha p := by
    show a.symm _ = _
    rw [RingEquiv.symm_apply_eq, ha p]
def DecOn {K : Type} [Field K] {a : K} (p : PlaceOverPoint₂ a) (g : AlgClosureRatFunc K ≃+* AlgClosureRatFunc K) (s : Set K) (σ : K → K) : Prop :=
  (∀ z, g z ∈ p.O ↔ z ∈ p.O) ∧ ∀ c ∈ s, g (algebraMap K[X] (AlgClosureRatFunc K) (C c)) = algebraMap K[X] (AlgClosureRatFunc K) (C (σ c))
def MoretBaillyPopGalois : Prop := ∀ (F : Type) [Field F] [CharZero F] (Fb : Type) [Field Fb] [Algebra F Fb] [IsAlgClosure F Fb]
  (S : Type) [Finite S] [Nonempty S] (k : S → Type) [∀ v, NontriviallyNormedField (k v)] [∀ v, ProperSpace (k v)]
  [∀ v, Algebra F (k v)] (Ω : S → Type) [∀ v, Field (Ω v)] [∀ v, Algebra (k v) (Ω v)] (j : ∀ v, Fb →+* Ω v)
  (D : S → Set (Fb ≃ₐ[F] Fb)), DenseRange (fun (x : F) (v : S) => algebraMap F (k v) x) →
  (∀ v x, j v (algebraMap F Fb x) = algebraMap (k v) (Ω v) (algebraMap F (k v) x)) →
  (∀ v x, (∀ σ ∈ D v, σ x = x) → j v x ∈ Set.range (algebraMap (k v) (Ω v))) →
  ∀ (X : Type) [Finite X] (act : ArithmeticGaloisGroup F Fb →* Equiv.Perm X),
  (∃ T : Finset (AlgClosureRatFunc Fb), ∀ g : ArithmeticGaloisGroup F Fb, (∀ z ∈ T, g.1 z = z) → act g = 1) →
  (∀ x y, ∃ h : ArithmeticGaloisGroup F Fb, Geo h.1 ∧ act h x = y) →
  ∀ (τ : S → F) (U : ∀ v, Set (k v)), (∀ v, IsOpen (U v)) → (∀ v, algebraMap F _ (τ v) ∈ U v) →
  (∀ v, ∃ (p : PlaceOverPoint₂ (algebraMap F Fb (τ v))) (x : X), (∀ h : ArithmeticGaloisGroup F Fb, DecOn p h.1 Set.univ id → act h = 1) ∧
    ∀ σ ∈ D v, ∀ g : ArithmeticGaloisGroup F Fb, DecOn p g.1 Set.univ σ → act g x = x) →
  ∃ (N : IntermediateField F Fb) (a : Fb), FiniteDimensional F N ∧ Normal F N ∧ a ∈ N ∧
    (∀ v, ∀ x ∈ N, j v x ∈ Set.range (algebraMap (k v) (Ω v))) ∧
    (∀ v (σ : Fb ≃ₐ[F] Fb), ∃ u ∈ U v, j v (σ a) = algebraMap _ _ u) ∧
    ∀ p : PlaceOverPoint₂ a, ∃ x : X, ∀ g : ArithmeticGaloisGroup F Fb, DecOn p g.1 N id → act g x = x
end MoretBaillyTheory
