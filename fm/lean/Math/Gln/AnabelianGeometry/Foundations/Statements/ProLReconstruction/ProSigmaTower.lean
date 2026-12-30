import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGenera

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace ProSigmaTower

open B HR

variable (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]

def IsSigmaNumber (Si : Set ℕ) (m : ℕ) : Prop := ∀ q : ℕ, q.Prime → q ∣ m → q ∈ Si

def sgT (Si : Set ℕ) (S : Set (HPlace k L)) : IntermediateField L A :=
  ⨆ E : {E : IntermediateField L A // FiniteDimensional L E ∧ IsGalois L E ∧
      IsSigmaNumber Si (Module.finrank L E) ∧ twUnramOff k L A S E}, E.1

abbrev sigmaGaloisGroup (Si : Set ℕ) (S : Set (HPlace k L)) : Type := sgT k L A Si S ≃ₐ[L] sgT k L A Si S

def sigmaTowerPlace (Si : Set ℕ) (S : Set (HPlace k L)) : Type :=
  {W : ValuationSubring (sgT k L A Si S) // W ≠ ⊤ ∧
    ∀ c : k, algebraMap L (sgT k L A Si S) (algebraMap k L c) ∈ W}

variable {k L A}

def sigmaPlaceStabilizer {Si : Set ℕ} {S : Set (HPlace k L)} (W : sigmaTowerPlace k L A Si S) : Subgroup (sigmaGaloisGroup k L A Si S) where
  carrier := {σ | ∀ a, σ a ∈ W.1 ↔ a ∈ W.1}
  one_mem' := fun a => Iff.rfl
  mul_mem' := fun {σ τ} hσ hτ a => (hσ (τ a)).trans (hτ a)
  inv_mem' := fun {σ} hσ a => by
    have := hσ (σ⁻¹ a)
    rw [show σ (σ⁻¹ a) = a from AlgEquiv.apply_symm_apply σ a] at this
    exact this.symm

def isSigmaFrobenius {Si : Set ℕ} {S : Set (HPlace k L)} (Q : ℕ) (ph : sgT k L A Si S ≃+* sgT k L A Si S) : Prop :=
  (∃ d : ℕ, 1 ≤ d ∧ Q = ringChar k ^ d) ∧
  (∀ x : L, ∃ y : L, ph (algebraMap L _ x) = algebraMap L _ y) ∧
  (∀ x : L, ∃ y : L, ph.symm (algebraMap L _ x) = algebraMap L _ y) ∧
  (∀ c : k, ph (algebraMap L _ (algebraMap k L c)) = algebraMap L _ (algebraMap k L c) ^ Q) ∧
  (∀ x : L, {y | ∃ m : ℕ, (⇑ph)^[m] (algebraMap L _ x) = y}.Finite) ∧
  ∀ W : ValuationSubring (sgT k L A Si S),
    (twOverSet k L S _ W ↔ twOverSet k L S _ (W.comap ph.toRingHom))

def isSigmaConj {Si : Set ℕ} {S : Set (HPlace k L)} (ph : sgT k L A Si S ≃+* sgT k L A Si S)
    (g g' : sigmaGaloisGroup k L A Si S) : Prop :=
  ∀ x, g' x = ph (g (ph.symm x))

variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

def IsSigmaMarking {n : ℕ} (F : Subgroup E) (c : Fin n → F) (Si : Set ℕ) (S : Fin n → HPlace k L)
    (al : sigmaGaloisGroup k L A Si (Set.range S) ≃ₜ* F) : Prop :=
  ∀ i, ∃ W : sigmaTowerPlace k L A Si (Set.range S), twOverSet k L {S i} _ W.1 ∧
    ∃ f : F, (sigmaPlaceStabilizer W).map al.toMulEquiv.toMonoidHom = MulAut.conj f • (Subgroup.zpowers (c i)).topologicalClosure

def SigmaMarkingIntertwines {n : ℕ} (F : Subgroup E) (Si : Set ℕ) (S : Fin n → HPlace k L)
    (ph : sgT k L A Si (Set.range S) ≃+* sgT k L A Si (Set.range S)) (al : sigmaGaloisGroup k L A Si (Set.range S) ≃ₜ* F)
    (e : E) : Prop :=
  ∀ σ σ', isSigmaConj ph σ σ' → ((al σ' : F) : E) = e * (al σ : E) * e⁻¹

def IsTopologicallyFinitelyGenerated (F : Subgroup E) : Prop :=
  ∃ s : Finset E, (∀ x ∈ s, x ∈ F) ∧ (Subgroup.closure (s : Set E)).topologicalClosure = F

open B HR in
def ProSigmaCurveRealization : Prop :=
  ∀ (p l n g : ℕ) (Si : Set ℕ), p.Prime → l.Prime → p ≠ l → (∀ q ∈ Si, q.Prime) → l ∈ Si → p ∉ Si → 1 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K), Continuous π → Function.Surjective π → IsTopologicallyFinitelyGenerated π.ker →
  ∀ (c : Fin n → π.ker) (S₀ : Set (ValuationSubring K)), S₀.Finite → InertiaInnerOutside π S₀ →
  ∀ PL : Set (ValuationSubring (HE.Cl K)), (∀ u ∈ PL, HE.below u ∉ S₀) → IsDensePlaceSet p PL →
  (∀ u ∈ PL, ∃ d : ℕ, HE.DegIs p u d ∧
    ∃ (L A : Type) (_ : Field L) (_ : Field A) (_ : Algebra (kF (K := K) p) L) (_ : Algebra L A)
      (S : Fin n → HPlace (kF (K := K) p) L), IsHyperbolicCurveData (kF (K := K) p) L A g S ∧
    ∃ al : sigmaGaloisGroup (kF (K := K) p) L A Si (Set.range S) ≃ₜ* π.ker, IsSigmaMarking π.ker c Si S al ∧
    ∃ ph : sgT (kF (K := K) p) L A Si (Set.range S) ≃+* sgT (kF (K := K) p) L A Si (Set.range S),
      isSigmaFrobenius (p ^ d) ph ∧ ∃ e : E, HE.Fr p (π e) u d ∧ SigmaMarkingIntertwines π.ker Si S ph al e) →
  ∃ (L A : Type) (_ : Field L) (_ : Field A) (_ : Algebra (HE.Cl K) L) (_ : Algebra L A)
    (S : Fin n → HPlace (HE.Cl K) L), IsHyperbolicCurveData (HE.Cl K) L A g S ∧
  ∃ al : sigmaGaloisGroup (HE.Cl K) L A Si (Set.range S) ≃ₜ* π.ker, IsSigmaMarking π.ker c Si S al ∧
  ∃ mA : HE.GK K → L ≃+* L,
    (∀ g₁ g₂ x, mA (g₁ * g₂) x = mA g₁ (mA g₂ x)) ∧
    (∀ g₁ (x : HE.Cl K), mA g₁ (algebraMap _ L x) = algebraMap _ L (g₁ x)) ∧
    (∀ x : L, IsOpen {g₁ : HE.GK K | mA g₁ x = x}) ∧
    (∀ g₁ i, ∃ j, (S i).1.comap (mA g₁).symm.toRingHom = (S j).1) ∧
    ∀ (g₁ : HE.GK K) (gh : sgT (HE.Cl K) L A Si (Set.range S) ≃+* sgT (HE.Cl K) L A Si (Set.range S)),
      (∀ x : L, gh (algebraMap L _ x) = algebraMap L _ (mA g₁ x)) →
      ∃ e : E, π e = g₁ ∧ SigmaMarkingIntertwines π.ker Si S gh al e


end ProSigmaTower
end G
end PadicSections
