import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.MumfordTateGroup.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.KleinSystems.ThetaSystemExistence
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSystems.KernelModuloLevel

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

variable {K : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] {X : GalRep K n} {p : ℕ} [Fact p.Prime]

abbrev Gp (p : ℕ) [Fact p.Prime] := PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p

def IsHat (h : Gp p →* (ℂ_[p] ≃+* ℂ_[p])) : Prop :=
  (∀ s x, ‖h s x‖ = ‖x‖) ∧ ∀ s (a : PadicAlgCl p), h s (a : ℂ_[p]) = (s a : PadicAlgCl p)

def Ine (s : Gp p) : Prop := ∀ a, ‖a‖ ≤ 1 → ‖s a - a‖ < 1

def Spans (o : ι) (Y : ι → (Fin n → ℂ) → (Fin g → ℂ) → ℂ) : Prop :=
  ∀ (N : ℕ) (i k : ι), N ≠ 0 → ∃ (M : ℕ) (s : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℂ), M ≠ 0 ∧
    ∀ w, Y i 0 w * Y k 0 w ^ (N ^ 2 - 1) = ∑ m ∈ s, c m * Y o (rq M m) ((N : ℂ) • w)

def ThetaSystem₂.Imm (T : ThetaSystem₂ X g ι) : Prop :=
  ∀ v (c : ℂ), (∀ i, fderiv ℂ (T.Y i 0) 0 v = c * T.Y i 0 0) → v = 0

def ThetaSystem₂.Lin (T : ThetaSystem₂ X g ι) (κ : ℂ ≃+* ℂ_[p]) (t : Matrix (Fin g) (Fin n) ℂ) (C : ℝ) : Prop :=
  ∀ (N : ℕ) m, N ≠ 0 → (∃ j, 1 ≤ C * ‖κ (T.Y j (rq N m) 0)‖) ∧ ∀ i, ‖κ (T.Y i (rq N m) 0)‖ ≤ C ∧
    ∀ k, ‖κ (pd k (T.Y i (rq N m)) 0 - (t *ᵥ rq N m) k * T.Y i (rq N m) 0)‖ ≤ C

noncomputable def co (f : ℂ → ℂ) (a : ℕ) : ℂ := iteratedDeriv a f 0 / a.factorial

end MumfordTateTateForms
