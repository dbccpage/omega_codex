import Gln.Functoriality.SmallRank.LFunctions.LocalFactors.Statement
open Matrix
namespace LocalFactorsTheory

def RatSeries : Prop := ∀ (σ : Type) [Fintype σ] (q : ℝ) (n D : ℕ)
  (T : Fin n → (σ → ℂ) → Matrix (Fin D) (Fin D) ℂ) (l v : (σ → ℂ) → Fin D → ℂ) (U : Set (σ → ℂ)),
  1 < q → (∀ i j k, Laurent q fun z => T i z j k) → (∀ j, Laurent q fun z => l z j) →
  (∀ j, Laurent q fun z => v z j) → (∀ z ∈ U, ∀ i, ∀ e ∈ spectrum ℂ (T i z), ‖e‖ < 1) →
  (∀ z ∈ U, Summable fun a : Fin n → ℕ => l z ⬝ᵥ (List.ofFn fun i => T i z ^ a i).prod *ᵥ v z) ∧
  RatOn q (fun z => ∑' a : Fin n → ℕ, l z ⬝ᵥ (List.ofFn fun i => T i z ^ a i).prod *ᵥ v z) U

end LocalFactorsTheory
