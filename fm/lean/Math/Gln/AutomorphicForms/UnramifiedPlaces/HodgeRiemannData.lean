import Gln.GaussianModel.TensorProducts.WeilInequality.Cycles

noncomputable section
namespace UnramifiedPlaces
open GaussianTensorProducts GaussianTensorProducts.WeilInequalityCycles Grand Grand.Limit Real Theory Finset Filter Number

variable {I P ι : Type} {n : I → ℕ} [Fintype I] [DecidableEq I] [Setting I n P] {F : ∀ k, GL (Fin (n k)) 𝔸 → ℂ}
  {ρ : ℝ} {q : ℕ} {R C : ι → ℝ} {𝒯 : Theory R P} {S : ι → Finset ℕ} {t : Bool → ι → ℝ}
  {φ : Bool → ι → ℝ → ℝ} {B : Bool → Slot n → ι → P → ℝ} {y : Bool → Slot n → ι → Cls P}

variable (F ρ q C 𝒯 S t φ B y) in
structure Signed : Prop where
  applies (σ) (j : Slot n) : letI α i := t σ i + j * log q; Applies 𝒯 F ρ α (fun i s => φ σ i (s - α i)) (B σ j) (fun i => strip ρ (α i)) (y σ j)
  sign : ∃ (L Q c : ι → ℝ) (x : Bool → Slot n → ι → Cls P), Bounded R Q ∧ (∀ i, 1 ≤ Q i) ∧ Bounded R c ∧ (∀ a i, exp (|site n q t i a| + 1) ≤ c i) ∧
    (∀ i, big (R i) * (1 + |C i| + ∑ σ, ∑ τ, ‖deg (star (y σ 0 i) * y τ 0 i)‖) ≤ c i) ∧
    (∀ σ (j : Slot n), letI α i := t σ i + j * log q
      Applies 𝒯 F ρ α (fun i s => -2 * c i * (1 + exp (-s)) * φ σ i (s - α i)) (fun i => zs (S i)) (fun i => trunkStump q (c i)) (x σ j)) ∧
    ∀ᶠ ω in wide R, ∃ (st : ∀ i, Stumps P ρ (site n q t i) (L i) (S i) (Q i) (ω i)) (o e : Bool → Slot n → ι → Cls P),
      (∀ σ (j : Slot n), letI β i := t σ i + j * log q; letI Z := Applies 𝒯 F ρ β (fun i s => φ σ i (s - β i)) fun i => zs (S i)
        Normed R (fun i => whole (st i) q (c i) (σ, j)) ∧ Z (fun i => own (S i) (ω i) (strip ρ (β i))) (o σ j) ∧ Z (fun i => whole (st i) q (c i) (σ, j)) (e σ j)) ∧
      letI η σ i := y σ 0 i - o σ 0 i + e σ 0 i + x σ 0 i
      ∀ a₀ a₁ : ℂ, ‖a₀‖ ≤ 1 / 2 → ‖a₁‖ ≤ 1 / 2 → ∀ᶠ i in Polar.large R,
        -C i ≤ (-1) ^ half n * (deg (star (a₁ • η true i + a₀ • η false i) * (a₁ • η true i + a₀ • η false i))).re

theorem Signed.sides (h : Signed F ρ q C 𝒯 S t φ B y) (bt : ∀ σ, Bounded R fun i => exp |t σ i|) (ar : ∀ σ i, Around (ρ / 2) 0 (φ σ i))
    (lip : ∀ σ, Lip R (φ σ)) : Sides F ρ q 𝒯 t φ B y :=
  ⟨bt, ar, lip, h.applies⟩

end UnramifiedPlaces
