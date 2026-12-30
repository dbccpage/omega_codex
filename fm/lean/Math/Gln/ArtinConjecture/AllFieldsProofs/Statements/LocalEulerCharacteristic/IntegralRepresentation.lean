import Gln.ArtinConjecture.AllFieldsProofs.Statements.LocalEulerCharacteristic.LimitAndRestriction
set_option autoImplicit false

open ArtinSoluble.P PadicHodge
open scoped Classical

namespace ArtinGalois.TateEulerIntegralRep
noncomputable section
variable (p : ℕ) [Fact p.Prime]

structure IntRep (H : Subgroup (Γ p)) {m : ℕ} (R : Γ p → Matrix (Fin m) (Fin m) ℤ_[p]) : Prop where
  isOpen : IsOpen (H : Set (Γ p))
  one : R 1 = 1
  mul : ∀ a ∈ H, ∀ b ∈ H, R (a * b) = R a * R b
  cont : ContinuousOn R H

def modPrimePowAction (k : ℕ) (H : Subgroup (Γ p)) {m : ℕ} (R : Γ p → Matrix (Fin m) (Fin m) ℤ_[p]) (g : Γ p) :
    (Fin m → ZMod (p ^ k)) →+ (Fin m → ZMod (p ^ k)) :=
  if g ∈ H then (Matrix.toLin' ((R g).map (PadicInt.toZModPow k))).toAddMonoidHom else AddMonoidHom.id _

def h0 (k : ℕ) (H : Subgroup (Γ p)) {m : ℕ} (R : Γ p → Matrix (Fin m) (Fin m) ℤ_[p]) : ℕ :=
  Nat.card (ArtinSoluble.PoitouTate₃.H0 (modPrimePowAction p k H R) H)

def h1 (k : ℕ) (H : Subgroup (Γ p)) {m : ℕ} (R : Γ p → Matrix (Fin m) (Fin m) ℤ_[p]) : ℕ :=
  ArtinSoluble.PoitouTate₃.numClasses (modPrimePowAction p k H R) H {h | ArtinSoluble.PoitouTate₃.Z1 (modPrimePowAction p k H R) H h}

def tateDualMatrix {m : ℕ} (R : Γ p → Matrix (Fin m) (Fin m) ℤ_[p]) (g : Γ p) : Matrix (Fin m) (Fin m) ℤ_[p] :=
  ((ArtinGalois.TateEulerCharacteristic.cyclotomicCharPadicInt₄ p g : ℤ_[p]ˣ) : ℤ_[p]) • (R g⁻¹).transpose

def Grows (x : ℕ → ℕ) (d : ℕ) : Prop := ∃ C : ℕ, ∀ k, x k ≤ C * p ^ (k * d) ∧ p ^ (k * d) ≤ C * x k

def LevEq : Prop :=
  ArtinGalois.TateEulerCharacteristic.FinEuler p → ∀ (H : Subgroup (Γ p)) (m : ℕ) (R : Γ p → Matrix (Fin m) (Fin m) ℤ_[p]), IntRep p H R →
    ∀ k, h1 p k H R = h0 p k H R * h0 p k H (tateDualMatrix p R) * ((p ^ k) ^ m) ^ H.index

def DualInv : Prop :=
  ∀ (H : Subgroup (Γ p)) (m : ℕ) (R : Γ p → Matrix (Fin m) (Fin m) ℤ_[p]), IntRep p H R →
    IntRep p H (tateDualMatrix p R) ∧ Module.finrank ℚ_[p] (ArtinGalois.TateEulerLimit.galoisInvariantsSpan H (ArtinGalois.TateEulerLimit.twistedDualRepOverField (ArtinGalois.TateEulerLimit.cyclotomicCharPadic₂ p) (ArtinGalois.TateEulerLimit.integralMatrixRep p R))) =
      Module.finrank ℚ_[p] (ArtinGalois.TateEulerLimit.galoisInvariantsSpan H (ArtinGalois.TateEulerLimit.integralMatrixRep p (tateDualMatrix p R)))

def H0Grow : Prop :=
  ∀ (H : Subgroup (Γ p)) (m : ℕ) (R : Γ p → Matrix (Fin m) (Fin m) ℤ_[p]), IntRep p H R →
    Grows p (fun k => h0 p k H R) (Module.finrank ℚ_[p] (ArtinGalois.TateEulerLimit.galoisInvariantsSpan H (ArtinGalois.TateEulerLimit.integralMatrixRep p R)))

def H1CardLowerBound : Prop :=
  ArtinGalois.TateEulerCharacteristic.FinEuler p → ∀ (H : Subgroup (Γ p)) (m : ℕ) (R : Γ p → Matrix (Fin m) (Fin m) ℤ_[p]), IntRep p H R →
    ∀ (n : ℕ) (v : Fin n → ArtinGalois.TateEulerLimit.H1F H (ArtinGalois.TateEulerLimit.integralMatrixRep p R)), LinearIndependent ℚ_[p] v →
      ∃ C : ℕ, ∀ k, p ^ (k * n) ≤ C * h1 p k H R

def H1CardUpperBound : Prop :=
  ArtinGalois.TateEulerCharacteristic.FinEuler p → ∀ (H : Subgroup (Γ p)) (m : ℕ) (R : Γ p → Matrix (Fin m) (Fin m) ℤ_[p]), IntRep p H R →
    FiniteDimensional ℚ_[p] (ArtinGalois.TateEulerLimit.H1F H (ArtinGalois.TateEulerLimit.integralMatrixRep p R)) →
      ∃ C : ℕ, ∀ k, h1 p k H R ≤ C * p ^ (k * Module.finrank ℚ_[p] (ArtinGalois.TateEulerLimit.H1F H (ArtinGalois.TateEulerLimit.integralMatrixRep p R)))

def LinCount : Prop :=
  ∀ (ι : Type) [Fintype ι] (m : ℕ) (A : Matrix ι (Fin m) ℤ_[p]),
    Grows p (fun k => Nat.card {x : Fin m → ZMod (p ^ k) // (A.map (PadicInt.toZModPow k)).mulVec x = 0})
      (Module.finrank ℚ_[p] (LinearMap.ker (Matrix.toLin' (A.map (algebraMap ℤ_[p] ℚ_[p])))))

end

def LinCountC : Prop := ∀ (q : ℕ) [Fact q.Prime], LinCount q
def LevEqC : Prop := ∀ (q : ℕ) [Fact q.Prime], LevEq q
def DualInvC : Prop := ∀ (q : ℕ) [Fact q.Prime], DualInv q
def H0GrowC : Prop := ∀ (q : ℕ) [Fact q.Prime], H0Grow q
def H1CardLowerBoundAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], H1CardLowerBound q
def H1CardUpperBoundAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], H1CardUpperBound q

def IntegralLimitOfH1Bounds : Prop := H1CardLowerBoundAllPrimes → H1CardUpperBoundAllPrimes → ArtinGalois.TateEulerLimit.IntegralLimitEulerAllPrimes


end ArtinGalois.TateEulerIntegralRep
