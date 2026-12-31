import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSeries.ThetaPairingDefs

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

variable {J : Type} [Fintype J] [DecidableEq J] {d : ℕ}

variable {T : Type}

abbrev Co (g : ℕ) := CharacteristicVector₂ (g + g) → (Fin (g + g) → ℝ) → ℂ
noncomputable def X0 (Ω : Mat ℂ g) : Co g := fun β => tr (ch β) (thetaConstantWithChar Ω)
noncomputable def tw (τ : CharacteristicVector₂ (g + g) → CharacteristicVector₂ (g + g) × Fin 32) (Ω : Mat ℂ g) : Co g :=
  fun β => ee (((τ β).2 : ℕ) / 32) • X0 Ω (τ β).1
def AuxiliaryFunctionProperty (X : Co g) : Prop := ∀ β l, tr (zr (8 • l)) (X β) = X β

structure Sys (n ν r : ℕ) where
  q : Fin 5 → ℤ
  D : ℕ
  a : Fin r → Fin ν × Fin n × Fin 5 → CharacteristicVector₂ n → GaussianInt

variable {ν r : ℕ}

def Sys.IsAdmissibleSystem₂ (S : Sys n ν r) (p : ℕ) (Q : ℝ) : Prop :=
  S.q 0 = 1 ∧ ((p ^ ν : ℕ) : ℤ) ∣ ∑ i, S.q i ^ 2 ∧ ν ≤ Q ∧ S.D ≤ Q ∧ (∀ i s β, ‖(S.a i s β : ℂ)‖ ≤ Q) ∧
    r ≤ Real.exp Q

def Carries {R : Type} [CommRing R] (j : ℕ) (ψ₀ ψ : T → Ten R J (g + g)) (α : Mat R (g + g)) : Prop :=
  ∃ c : R, IsUnit c ∧ αᵀ * StandardAlternatingMatrix₂ R g * α = c • StandardAlternatingMatrix₂ R g ∧ ∀ t, ev (ψ t) α = c ^ j • ψ₀ t

def md (N : ℕ) (ψ : T → Ten ℤ J n) : T → Ten (ZMod N) J n := fun t i => ψ t i

open Classical in
noncomputable def Sys.fv (S : Sys (g + g) ν r) {p : ℕ} [Fact p.Prime] (j : ℕ)
    (ψ₀ : T → Ten (ZMod (p ^ ν)) J (g + g)) (i : Fin r) (X : Co g)
    (ψ : T → Ten (ZMod (p ^ ν)) J (g + g)) : ℂ :=
  ∑ α : Mat (ZMod (p ^ ν)) (g + g) with Carries j ψ₀ ψ α, (∏ s, ∑ β, (S.a i s β : ℂ) *
    X β (rr (p ^ ν) fun b => 8 * S.q s.2.2 * p ^ (s.1 : ℕ) * (α b s.2.1).val)) ^ S.D

noncomputable def Sys.fe (S : Sys (g + g) ν r) {p : ℕ} [Fact p.Prime] (j : ℕ)
    (ψ₀ : T → Ten (ZMod (p ^ ν)) J (g + g)) (e : Fin r → ℤ) (X : Co g)
    (ψ : T → Ten (ZMod (p ^ ν)) J (g + g)) : ℂ := ∑ i, e i * S.fv j ψ₀ i X ψ

def Angle (p : ℕ) (c : ℝ) (X X' : Co g) : Prop :=
  (∀ x, c ≤ ∑ β, ‖X β x‖ ^ 2) ∧ ∀ x x', (∃ l, (p : ℝ) • (x - x') = zr l) → (¬ ∃ l, x - x' = zr l) →
    ‖∑ β, (starRingEnd ℂ) (X β x) * X' β x'‖ ^ 2
      ≤ (1 - c) * ((∑ β, ‖X β x‖ ^ 2) * ∑ β, ‖X' β x'‖ ^ 2)

noncomputable def avg (m : ℕ) (b : Fin (g + g) → ℝ) (F : (Fin (g + g) → ℝ) → ℂ) :
    (Fin (g + g) → ℝ) → ℂ :=
  ∑ l : Fin (g + g) → Fin m, (-1 : ℂ) ^ (fs (fun i => ((l i : ℕ) : ℤ)) ⬝ᵥ sn fun i => ((l i : ℕ) : ℤ)) •
    tr (fun i => ((l i : ℕ) : ℝ)) (tr b F)

def th (a : Fin n) (β : CharacteristicVector₂ n) : Fin n → ℤ := fun i => (if i = a then 4 else 0) + 3 * (β i : ℕ)

def Stable (L : Set (Mat ℝ (g + g))) (k : Mat ℝ (g + g)) : Prop :=
  (∀ X ∈ L, k⁻¹ * (k * X * k⁻¹)ᵀ * k ∈ L) ∧ ∀ X ∈ L, FrameComplexStructure₅ k * X - X * FrameComplexStructure₅ k ∈ L

def IsTate {K : IntermediateField ℚ ℂ} (X : GalRep K n) (j : ℕ) (W : Submodule ℚ (Ten ℚ J n)) : Prop :=
  TateAll X j W ∧ ∀ p : ℕ, p.Prime → ∀ w, TateAt X p j w → (fun i => (w i : ℚ)) ∈ W

def IsHodgeTensor (ξ : Mat ℝ n) (j : ℕ) (w : Ten ℤ J n) : Prop :=
  w = 0 ∨ Fintype.card J = 2 * j ∧ der ξ (fun i => (w i : ℝ)) = 0

def Special (k : Mat ℝ (g + g)) : Prop :=
  ∃ α : Mat ℚ (g + g), IsInSymplecticLieAlgebra α ∧ α.charpoly.Separable ∧ qr α * FrameComplexStructure₅ k = FrameComplexStructure₅ k * qr α

end MumfordTateTateForms
