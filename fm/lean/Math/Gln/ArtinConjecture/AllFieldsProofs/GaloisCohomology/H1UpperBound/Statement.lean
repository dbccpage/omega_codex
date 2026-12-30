import Gln.ArtinConjecture.AllFieldsProofs.Statements.LocalEulerCharacteristic.IntegralRepresentation
set_option autoImplicit false

open ArtinSoluble.P PadicHodge
open scoped Classical

namespace ArtinGaloisProofs.TorsionH1UpperBound
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def red (k : ℕ) {m : ℕ} (v : Fin m → ℤ_[p]) : Fin m → ZMod (p ^ k) := fun i => PadicInt.toZModPow k (v i)

def ContinuousIntegralCocycles (H : Subgroup (Γ p)) {m : ℕ} (R : Γ p → Matrix (Fin m) (Fin m) ℤ_[p]) : Set (Γ p → Fin m → ℤ_[p]) :=
  {c | (∀ a ∈ H, ∀ b ∈ H, c (a * b) = c a + (R a).mulVec (c b)) ∧ ∀ k, ArtinSoluble.PoitouTate₃.IsContinuousCochain1 (fun g => red k (c g))}

def liftSet (k : ℕ) (H : Subgroup (Γ p)) {m : ℕ} (R : Γ p → Matrix (Fin m) (Fin m) ℤ_[p]) :
    Set (Γ p → Fin m → ZMod (p ^ k)) :=
  {h | ArtinSoluble.PoitouTate₃.Z1 (ArtinGalois.TateEulerIntegralRep.modPrimePowAction p k H R) H h ∧
    ∃ c ∈ ContinuousIntegralCocycles H R, ArtinSoluble.PoitouTate₃.OneCoboundary (ArtinGalois.TateEulerIntegralRep.modPrimePowAction p k H R) H (h - fun g => red k (c g))}

def s1 (k : ℕ) (H : Subgroup (Γ p)) {m : ℕ} (R : Γ p → Matrix (Fin m) (Fin m) ℤ_[p]) : ℕ :=
  ArtinSoluble.PoitouTate₃.numClasses (ArtinGalois.TateEulerIntegralRep.modPrimePowAction p k H R) H (liftSet k H R)

def redL (k j : ℕ) {m : ℕ} (x : Fin m → ZMod (p ^ (k + j))) : Fin m → ZMod (p ^ k) :=
  fun i => ZMod.castHom (pow_dvd_pow p (Nat.le_add_right k j)) (ZMod (p ^ k)) (x i)

def imSet (k j : ℕ) (H : Subgroup (Γ p)) {m : ℕ} (R : Γ p → Matrix (Fin m) (Fin m) ℤ_[p]) :
    Set (Γ p → Fin m → ZMod (p ^ k)) :=
  {h | ArtinSoluble.PoitouTate₃.Z1 (ArtinGalois.TateEulerIntegralRep.modPrimePowAction p k H R) H h ∧ ∃ h', ArtinSoluble.PoitouTate₃.Z1 (ArtinGalois.TateEulerIntegralRep.modPrimePowAction p (k + j) H R) H h' ∧
    ArtinSoluble.PoitouTate₃.OneCoboundary (ArtinGalois.TateEulerIntegralRep.modPrimePowAction p k H R) H (h - fun g => redL k j (h' g))}

def im1 (k j : ℕ) (H : Subgroup (Γ p)) {m : ℕ} (R : Γ p → Matrix (Fin m) (Fin m) ℤ_[p]) : ℕ :=
  ArtinSoluble.PoitouTate₃.numClasses (ArtinGalois.TateEulerIntegralRep.modPrimePowAction p k H R) H (imSet k j H R)

variable (p)

def FinLES : Prop :=
  ∀ (H : Subgroup (Γ p)) (m : ℕ) (R : Γ p → Matrix (Fin m) (Fin m) ℤ_[p]), ArtinGalois.TateEulerIntegralRep.IntRep p H R →
    ∀ k j, 0 < ArtinGalois.TateEulerIntegralRep.h1 p j H R → ArtinGalois.TateEulerIntegralRep.h1 p (k + j) H R ≤ ArtinGalois.TateEulerIntegralRep.h1 p j H R * im1 k j H R

def Konig : Prop :=
  ∀ (H : Subgroup (Γ p)) (m : ℕ) (R : Γ p → Matrix (Fin m) (Fin m) ℤ_[p]), ArtinGalois.TateEulerIntegralRep.IntRep p H R →
    (∀ n, 0 < ArtinGalois.TateEulerIntegralRep.h1 p n H R) → ∀ k, ∃ j, imSet k j H R ⊆ liftSet k H R

def LiftSmall : Prop :=
  ∀ (H : Subgroup (Γ p)) (m : ℕ) (R : Γ p → Matrix (Fin m) (Fin m) ℤ_[p]), ArtinGalois.TateEulerIntegralRep.IntRep p H R →
    FiniteDimensional ℚ_[p] (ArtinGalois.TateEulerLimit.H1F H (ArtinGalois.TateEulerLimit.integralMatrixRep p R)) →
      ∃ C : ℕ, ∀ k, s1 k H R ≤ C * p ^ (k * Module.finrank ℚ_[p] (ArtinGalois.TateEulerLimit.H1F H (ArtinGalois.TateEulerLimit.integralMatrixRep p R)))

end

end ArtinGaloisProofs.TorsionH1UpperBound
