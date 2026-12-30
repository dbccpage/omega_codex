import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.KummerClasses.Gluing

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE

structure SUnitKummerData (ka K' : Type) [Field K'] where
  S : Set (ValuationSubring K')
  r : ℕ
  u : Fin r → K'
  cw : Fin 3 → K'
  e : Fin r → Fin 3 → (n : ℕ) → ZMod (Nat.card ka ^ n - 1)

section ZsK

variable {p : ℕ} {F : Type} [Field F] {ka K' : Type} [Field ka] [Field K'] [Algebra ka K']
  [Algebra F K'] {c : F}

def IsSUnitKummerData (th : GK K' →* (MaximalSolvablePrimeToPExtension₂ p c ≃ₐ[RatFunc F] MaximalSolvablePrimeToPExtension₂ p c)) (j : Cl (RatFunc F) → Cl K')
    (D : SUnitKummerData ka K') : Prop :=
  D.S.Finite ∧ D.S ⊆ PlacesOverSubfield (K := K') ka ∧
  (∀ w : ValuationSubring (Cl K'), w ≠ ⊤ → below w ∉ D.S → ∀ g, InertAt g w → th g = 1) ∧
  (∀ i, D.u i ≠ 0 ∧ ∀ v ∈ PlacesOverSubfield (K := K') ka, v ∉ D.S → v.valuation (D.u i) = 1) ∧
  (∀ w, ∃ m, 1 ≤ m ∧ D.cw w ^ m = 1) ∧
  (∀ i w m n, 1 ≤ n → m ∣ n → ZMod.cast (D.e i w n) = D.e i w m) ∧
  ∀ n, 1 ≤ n → ∀ (w : Fin 3) (y : MaximalSolvablePrimeToPExtension₂ p c), (y : Cl (RatFunc F)) ^ (Nat.card ka ^ n - 1) = fF c w →
    ∀ y' : Cl K', y' ^ (Nat.card ka ^ n - 1) =
      algebraMap K' (Cl K') (D.cw w * ∏ i, D.u i ^ (D.e i w n).val) →
    ∃ ze : Cl K', ze ^ (Nat.card ka ^ n - 1) = 1 ∧ ∀ g : GK K',
      j ((th g y : Cl (RatFunc F)) / y) = g (ze * y') / (ze * y')

end ZsK

structure AdaptedBasisData (q r : ℕ) where
  N' : ℕ
  J : ℕ
  t : ℕ
  la : Fin J → (n : ℕ) → ZMod n
  s : Fin t → Fin 3 → (n : ℕ) → ZMod (q ^ n - 1)
  C : Fin J → Fin 3 → Fin r → ℤ
  A : Fin t → Fin r → ℤ

def ExponentsPairwiseFar {J : ℕ} (la : Fin J → (n : ℕ) → ZMod n) : Prop :=
  ∀ j j', j ≠ j' → ¬ ∃ m : ℤ, ∀ n, 1 ≤ n → la j n - la j' n = (m : ZMod n)

def ExponentsIndependent (q : ℕ) {t : ℕ} (s : Fin t → Fin 3 → (n : ℕ) → ZMod (q ^ n - 1)) : Prop :=
  ∀ (kk : Fin t → ℤ), kk ≠ 0 → ∀ N₁ : ℕ, 1 ≤ N₁ → ∀ (M : ℕ) (cc : Fin M → Fin 3 → ℤ)
    (mu : Fin M → (n : ℕ) → ZMod n), (∀ m a b, 1 ≤ b → a ∣ b → ZMod.cast (mu m b) = mu m a) →
    ¬ ∀ n, 1 ≤ n → ∀ w,
      (N₁ : ZMod (q ^ n - 1)) * ∑ i, (kk i : ZMod (q ^ n - 1)) * s i w n =
        ∑ m, (cc m w : ZMod (q ^ n - 1)) * (q : ZMod (q ^ n - 1)) ^ (mu m n).val

def IsAdaptedBasis (p q : ℕ) {r : ℕ} (e : Fin r → Fin 3 → (n : ℕ) → ZMod (q ^ n - 1)) (A : AdaptedBasisData q r) : Prop :=
  1 ≤ A.N' ∧ ¬ p ∣ A.N' ∧
  (∀ j m n, 1 ≤ n → m ∣ n → ZMod.cast (A.la j n) = A.la j m) ∧
  (∀ i w m n, 1 ≤ n → m ∣ n → ZMod.cast (A.s i w n) = A.s i w m) ∧
  ExponentsPairwiseFar A.la ∧ ExponentsIndependent q A.s ∧
  ∀ n, 1 ≤ n → ∀ w i₀, (A.N' : ZMod (q ^ n - 1)) * e i₀ w n =
    ∑ jj, (A.C jj w i₀ : ZMod (q ^ n - 1)) * (q : ZMod (q ^ n - 1)) ^ (A.la jj n).val +
      ∑ i, (A.A i i₀ : ZMod (q ^ n - 1)) * A.s i w n

def KummerClassesOfSUnits : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (F : Type) [Field F] [Finite F] [CharP F p] (c : F),
    (∀ i, 1 ≤ i → i < p → c ^ (p ^ i) ≠ c) →
  ∀ (ka K' : Type) [Field ka] [Finite ka] [Field K'] [Algebra ka K'] [Algebra F K'],
    B.IsFunField ka K' → ∀ (th : GK K' →* (MaximalSolvablePrimeToPExtension₂ p c ≃ₐ[RatFunc F] MaximalSolvablePrimeToPExtension₂ p c)) j, KummerReductionHypotheses p c th j →
    ∃ D : SUnitKummerData ka K', IsSUnitKummerData th j D

def ExistsAdaptedBasis : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (k : Type) [Field k] [Finite k] [CharP k p] (r : ℕ)
    (e : Fin r → Fin 3 → (n : ℕ) → ZMod (Nat.card k ^ n - 1)),
    (∀ i w m n, 1 ≤ n → m ∣ n → ZMod.cast (e i w n) = e i w m) →
    ∃ A : AdaptedBasisData (Nat.card k) r, IsAdaptedBasis p (Nat.card k) e A

def RadicalCoverSource : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (F : Type) [Field F] [Finite F] [CharP F p] (c : F),
    (∀ i, 1 ≤ i → i < p → c ^ (p ^ i) ≠ c) →
  ∀ (ka K' : Type) [Field ka] [Finite ka] [Field K'] [Algebra ka K'] [Algebra F K'],
    B.IsFunField ka K' → ∀ (th : GK K' →* (MaximalSolvablePrimeToPExtension₂ p c ≃ₐ[RatFunc F] MaximalSolvablePrimeToPExtension₂ p c)) j, KummerReductionHypotheses p c th j →
    ∀ D : SUnitKummerData ka K', IsSUnitKummerData th j D → ∀ A : AdaptedBasisData (Nat.card ka) D.r, IsAdaptedBasis p (Nat.card ka) D.e A →
    ∃ (K'' : IntermediateField K' (Cl K')) (X : Src K''),
      SrcAx p X ∧ Far X ∧ Ind X ∧ KummerClassPullback th j K'' X

theorem existsKummerSourceFiniteExt_of (h1 : KummerClassesOfSUnits) (hA : ExistsAdaptedBasis) (hC : RadicalCoverSource) : ExistsKummerSourceFiniteExt := by
  intro p hp F _ _ _ c hc ka K' _ _ _ _ _ hK th j hI
  obtain ⟨D, hD⟩ := h1 p hp F c hc ka K' hK th j hI
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K' p := charP_of_injective_algebraMap (algebraMap F K').injective p
  have : CharP ka p := RingHom.charP (algebraMap ka K') (algebraMap ka K').injective p
  obtain ⟨A, hA'⟩ := hA p hp ka D.r D.e hD.2.2.2.2.2.1
  exact hC p hp F c hc ka K' hK th j hI D hD A hA'

end KummerReductionSourceData
end G
end PadicSections
