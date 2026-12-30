import Mathlib

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.K
open Matrix MvPowerSeries
section
variable {R ι n : Type} [CommRing R] [Fintype n]
def IsPrimitiveVector₂ (δ : ι → R) : Prop := ∀ q, (∀ s, q ∣ δ s) → IsUnit q
def IsPluckerVectorUpToFactor {a : ℕ} (e : Fin a → ι → R) (δ : (Fin a → ι) → R) : Prop := ∃ f ≠ 0, ∀ s, f * δ s = (of fun i j => e i (s j)).det
def wg (ρ w : n → R) (i : n × n) : R := ρ i.1 * w i.2 - w i.1 * ρ i.2
def en (ρ d : n → R) (b : Matrix n n R) (i : (n × n) × n × n) : R := wg ρ (fun l => wg d (b l) i.2) i.1
def PreservesLinesSemilinearly (ρ d : n → R) (σ : R → R) (b : Matrix n n R) (u u' : R) : Prop := b *ᵥ (σ ∘ ρ) = u • ρ ∧ d ᵥ* b = u' • σ ∘ d
def IsSlotTensor (ρ d : n → R) {m : ℕ} (y : Fin m → Bool) (δ : (Fin m → n × n) → R) : Prop := ∃ q : R, q ≠ 0 ∧ q • δ ∈ Submodule.span R {t | ∃ w : Fin m → n → R, (∀ j, (bif y j then d else ρ) ⬝ᵥ w j = 0) ∧ t = fun s => ∏ j, wg (bif y j then ρ else d) (w j) (s j)}
def ac [DecidableEq n] {m : ℕ} (y : Fin m → Bool) (J : GL n R) : Matrix (Fin m → n × n) (Fin m → n × n) R := of fun s s' => ∏ j, (bif y j then J.1 else J⁻¹.1ᵀ) (s j).1 (s' j).1 * (bif y j then J.1 else J⁻¹.1ᵀ) (s j).2 (s' j).2
def IsSaturatedBetween (ρ d : n → R) (F : Submodule R (n → R)) : Prop := ρ ∈ F ∧ ∀ w, (w ∈ F → d ⬝ᵥ w = 0) ∧ ∀ f : R, f ≠ 0 → f • w ∈ F → w ∈ F
variable {k I : Type} [Field k] (φ : R →+* MvPowerSeries I k)
def od (v : ι → R) : ℕ∞ := ⨅ i, (φ (v i)).order
def lf [Fintype I] [DecidableEq I] (m : ℕ) (ξ : I → k) (r : R) : k := ∑ e ∈ Finset.univ.finsuppAntidiag m, coeff e (φ r) * ∏ i, ξ i ^ e i
end
def ForAllNonisotropicChains (T : ∀ (k R I n : Type) [Field k] [CommRing R] [Fintype I] [DecidableEq I] [Fintype n] [DecidableEq n], (R →+* MvPowerSeries I k) → Matrix n n k → (I → n → k) → (_ _ : n → R) → Prop) : Prop :=
  ∀ (k R I n : Type) [Field k] [CharZero k] [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [Fintype I] [DecidableEq I] [Fintype n] [DecidableEq n] (φ : R →+* MvPowerSeries I k) (ω : Matrix n n k) (a : I → n → k) (ρ d : n → R),
    Function.Injective φ → ωᵀ = -ω → ω.det ≠ 0 → LinearIndependent k a → (∃ i j, a i ᵥ* ω ⬝ᵥ a j ≠ 0) → d ⬝ᵥ ρ = 0 → (∀ l, 2 ≤ (φ (ρ l) - ∑ i, a i l • X i).order ∧ 2 ≤ (φ (d l) - ∑ i, (a i ᵥ* ω) l • X i).order) → T k R I n φ ω a ρ d
def ChainDegreesNonneg : Prop := ForAllNonisotropicChains fun _ _ _ _ _ _ _ _ _ _ φ _ _ ρ d => ∀ m (y : Fin m → Bool) δ, IsSlotTensor ρ d y δ → m ≤ od φ δ
end ProPGrothendieck.MonodromyTensorLemmas.K
