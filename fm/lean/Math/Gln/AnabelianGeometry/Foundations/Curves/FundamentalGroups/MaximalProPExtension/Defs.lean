import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Hyperelliptic.Defs
import Gln.AnabelianGeometry.Foundations.FilteredGroupCocycles.ProPPresentation

noncomputable section

open Polynomial

namespace PadicSections
namespace K

variable (Om F E : Type) [Field Om] [Field F] [Field E] [Algebra Om F] [Algebra F E]

def S3Over : Set (ValuationSubring E) :=
  {W | (∀ c : Om, algebraMap F E (algebraMap Om F c) ∈ W) ∧ ∃ a : F, algebraMap F E a ∉ W}

def S3Stab (W : ValuationSubring E) : Subgroup (E ≃ₐ[F] E) where
  carrier := {σ | ∀ a : E, σ a ∈ W ↔ a ∈ W}
  one_mem' := by
    simp only [Set.mem_ofPred_eq]
    intro a
    simp
  mul_mem' := by
    intro σ τ hσ hτ
    simp only [Set.mem_ofPred_eq] at *
    intro a
    rw [AlgEquiv.mul_apply, hσ, hτ]
  inv_mem' := by
    intro σ hσ
    simp only [Set.mem_ofPred_eq] at *
    intro a
    rw [← hσ (σ⁻¹ a), ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

variable {F E} in
def IsProPQuotient (p : ℕ) {G : Type} [Group G] [TopologicalSpace G] (H : Subgroup G) : Prop :=
  ∀ U : Subgroup G, U.Normal → IsOpen (U : Set G) → H ≤ U → ∃ n : ℕ, U.index = p ^ n

def S3N (p : ℕ) : Subgroup (E ≃ₐ[F] E) :=
  ⨅ (H : Subgroup (E ≃ₐ[F] E)) (_ : H.Normal ∧ IsClosed (H : Set (E ≃ₐ[F] E)) ∧
    (∀ W ∈ S3Over Om F E, S3Stab F E W ≤ H) ∧ IsProPQuotient p H), H

def S3M (p : ℕ) : IntermediateField F E := IntermediateField.fixedField (S3N Om F E p)

abbrev MaximalProPGaloisGroup (p : ℕ) : Type := S3M Om F E p ≃ₐ[F] S3M Om F E p

variable {Om F E}

def S3Above (p : ℕ) (V : B.HPlace Om F) : Set (ValuationSubring (S3M Om F E p)) :=
  {W | ∀ a : F, algebraMap F (S3M Om F E p) a ∈ W ↔ a ∈ V.1}

def S3Push {p : ℕ} (σ : MaximalProPGaloisGroup Om F E p) (W : ValuationSubring (S3M Om F E p)) :
    ValuationSubring (S3M Om F E p) :=
  W.comap σ.symm.toRingEquiv.toRingHom

def S3Lifts {f : Om[X]} (C : KCurve Om F f) (p : ℕ) (τ : Om ≃+* Om)
    (s : S3M Om F E p ≃+* S3M Om F E p) : Prop :=
  (∀ c : Om, s (algebraMap F (S3M Om F E p) (algebraMap Om F c)) =
      algebraMap F (S3M Om F E p) (algebraMap Om F (τ c))) ∧
    s (algebraMap F (S3M Om F E p) C.x) = algebraMap F (S3M Om F E p) C.x ∧
    s (algebraMap F (S3M Om F E p) C.y) = algebraMap F (S3M Om F E p) C.y

def S3Fixes {p : ℕ} (s : S3M Om F E p ≃+* S3M Om F E p) (W : ValuationSubring (S3M Om F E p)) :
    Prop :=
  ∀ a, s a ∈ W ↔ a ∈ W

def IsSectionThroughPlace {f : Om[X]} (C : KCurve Om F f) (p : ℕ) (L : Type) [Field L] [Algebra L Om]
    (s : (Om ≃ₐ[L] Om) →* (S3M Om F E p ≃+* S3M Om F E p)) (W : ValuationSubring (S3M Om F E p)) :
    Prop :=
  ∀ γ, S3Lifts C p γ.toRingEquiv (s γ) ∧ S3Fixes (s γ) W

def S3ActBy {p : ℕ} {Γ : Type} [Group Γ] (s₀ : Γ →* (S3M Om F E p ≃+* S3M Om F E p))
    (α : Γ →* MulAut (MaximalProPGaloisGroup Om F E p)) : Prop :=
  ∀ γ φ a, (α γ φ) a = s₀ γ (φ ((s₀ γ).symm a))

def IsSectionCocycle {p : ℕ} {Γ : Type} [Group Γ] (s₀ s : Γ →* (S3M Om F E p ≃+* S3M Om F E p))
    (c : Γ → MaximalProPGaloisGroup Om F E p) : Prop :=
  ∀ γ a, (c γ) a = s γ ((s₀ γ).symm a)

structure SmoothCurveCharZeroSetting (E : Type) [Field E] [Algebra F E] (p g : ℕ) {f : Om[X]} (C : KCurve Om F f) : Prop where
  prime : p.Prime
  closed : IsAlgClosed Om
  char0 : CharZero Om
  smooth : KSmooth f g
  closedE : IsAlgClosed E
  alg : Algebra.IsAlgebraic F E

end K
end PadicSections

end
