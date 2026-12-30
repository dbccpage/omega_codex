import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace GenusZeroPrimeToP

open B

variable (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]

def nrT (p : ℕ) (S : Set (HPlace k L)) : IntermediateField L A :=
  ⨆ E : {E : IntermediateField L A // FiniteDimensional L E ∧ IsGalois L E ∧
      Group.IsSolvable (E ≃ₐ[L] E) ∧ Nat.Coprime (Module.finrank L E) p ∧ twUnramOff k L A S E}, E.1

variable {k L A}
variable {k' : Type} [Field k']

abbrev PrimeToPTowerField (p : ℕ) {n : ℕ} (a : Fin n → Option k') :
    IntermediateField (RatFunc k') (AlgebraicClosure (RatFunc k')) :=
  nrT k' (RatFunc k') (AlgebraicClosure (RatFunc k')) p (HR.ptS a)

abbrev PrimeToPTowerGaloisGroup (p : ℕ) {n : ℕ} (a : Fin n → Option k') : Type := PrimeToPTowerField p a ≃ₐ[RatFunc k'] PrimeToPTowerField p a

def PlP (p : ℕ) {n : ℕ} (a : Fin n → Option k') : Type :=
  {W : ValuationSubring (PrimeToPTowerField p a) // W ≠ ⊤ ∧
    ∀ c : k', algebraMap (RatFunc k') (PrimeToPTowerField p a) (algebraMap k' (RatFunc k') c) ∈ W}

def primeToPPlaceStabilizer {p n : ℕ} {a : Fin n → Option k'} (W : PlP p a) : Subgroup (PrimeToPTowerGaloisGroup p a) where
  carrier := {σ | ∀ x, σ x ∈ W.1 ↔ x ∈ W.1}
  one_mem' := fun _ => Iff.rfl
  mul_mem' := fun {σ τ} hσ hτ x => (hσ (τ x)).trans (hτ x)
  inv_mem' := fun {σ} hσ x => by
    have := hσ (σ⁻¹ x)
    rw [show σ (σ⁻¹ x) = x from AlgEquiv.apply_symm_apply σ x] at this
    exact this.symm

def tP (p : ℕ) {n : ℕ} (a : Fin n → Option k') : PrimeToPTowerField p a := algebraMap (RatFunc k') _ RatFunc.X

def constInPrimeToPTower (p : ℕ) {n : ℕ} (a : Fin n → Option k') (c : k') : PrimeToPTowerField p a :=
  algebraMap (RatFunc k') _ (algebraMap k' (RatFunc k') c)

variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

def MarkP {n : ℕ} (F : Subgroup E) (c : Fin n → F) (p : ℕ) (a : Fin n → Option k')
    (al : PrimeToPTowerGaloisGroup p a ≃ₜ* F) : Prop :=
  ∀ i, ∃ W : PlP p a, twOverSet k' (RatFunc k') {V | HR.OverPt (a i) V} _ W.1 ∧
    ∃ f : F, (primeToPPlaceStabilizer W).map al.toMulEquiv.toMonoidHom =
      MulAut.conj f • (Subgroup.zpowers (c i)).topologicalClosure

def IntertwinesConjugationPrimeToP {n : ℕ} (F : Subgroup E) (p : ℕ) (a : Fin n → Option k') (ph : PrimeToPTowerField p a ≃+* PrimeToPTowerField p a)
    (al : PrimeToPTowerGaloisGroup p a ≃ₜ* F) (e : E) : Prop :=
  ∀ σ σ' : PrimeToPTowerGaloisGroup p a, (∀ x, σ' x = ph (σ (ph.symm x))) → ((al σ' : F) : E) = e * (al σ : E) * e⁻¹

def PrimeToCharFixesCoordinate (p : ℕ) {n : ℕ} (a : Fin n → Option k') (ph : PrimeToPTowerField p a ≃+* PrimeToPTowerField p a) : Prop :=
  ph (tP p a) = tP p a

def PrimeToCharPowerOnConstants (p : ℕ) {n : ℕ} (a : Fin n → Option k') (Q : ℕ) (ph : PrimeToPTowerField p a ≃+* PrimeToPTowerField p a) : Prop :=
  ∀ c : k', ph (constInPrimeToPTower p a c) = constInPrimeToPTower p a (c ^ Q)

end GenusZeroPrimeToP

end G
end PadicSections
