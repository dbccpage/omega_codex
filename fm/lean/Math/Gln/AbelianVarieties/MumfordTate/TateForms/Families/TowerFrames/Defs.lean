import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TorsionTower.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.Defs

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG
open Raw

structure WSz {S : Type} [CommRing S] (Q : ℕ → S → Prop) : Prop where
  mono : ∀ {s s' f}, Q s f → s ≤ s' → Q s' f
  zero : Q 0 0
  one : Q 0 1
  sub : ∀ {s f f'}, Q s f → Q s f' → Q (s + 1) (f - f')
  mul : ∀ {s s' f f'}, Q s f → Q s' f' → Q (s + s' + 1) (f * f')
def NatLow (F : Type) [NormedField F] : Prop := ∀ m : ℕ, m ≠ 0 → (m : ℝ)⁻¹ ≤ ‖(m : F)‖

variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} {N : ℕ}
def RelAll (Φ : Raw K₀ n g) (K : IntermediateField ℚ ℂ) : Prop :=
  ∃ c : TowerCoefficients Φ.ι g (BaseFunction Φ), c.All (· ∈ RegK Φ K) ∧ ∀ N ≠ 0, Rel c N (dz Φ N)
abbrev TowerFrameIndex (Φ : Raw K₀ n g) := Option ((Fin (g + g) → Fin 2) × Φ.ι)
namespace Tow
variable (X : Tow Φ K N)
def W (a : ℕ) : TowerFrameIndex Φ → X.S
  | none => ⟨_, X.rootOfUnity_mem₃⟩ ^ a
  | some x => ⟨_, X.fibreDerivative_mem (fun s => a * (x.1 s : ℕ)) x.2 0⟩
def Fix (a : ℕ) (σ : X.G) : Prop := ∀ x, σ.1 (X.W a x) = X.W a x
def gt (a t : ℕ) : X.S := ∑ x, (t : X.S) ^ (Fintype.equivFin (TowerFrameIndex Φ) x : ℕ) * X.W a x
def Over {F : Type} [Field F] (φ₀ : RegK Φ K →+* F) (φ : X.S →+* F) : Prop := φ.comp (Subring.inclusion X.le) = φ₀
def SeparatesSheets {F : Type} [NormedField F] (φ₀ : RegK Φ K →+* F) (l s a t : ℕ) : Prop := ∀ φ, X.Over φ₀ φ → ‖φ (X.gt a t)‖ ≤ 2 ^ s ∧
  ∀ σ, X.Fix (l * a) σ → ¬X.Fix a σ → (2 ^ s : ℝ)⁻¹ ≤ ‖φ (X.gt a t - σ.1 (X.gt a t))‖
end Tow

end MumfordTateTateForms.LG
