import Gln.GaussianModel.AllRanks.TestFunctions.Defs
import Gln.GaussianModel.AllRanks.Column.FourierTransform

noncomputable section
namespace Grand.Tube
open 𝔸 Matrix Filter Topology

variable {n : ℕ} [HasField n] {κ : Type} [Fintype κ]

def RegularAt (ℓ : ℕ) (X : Matrix (Fin n) κ 𝔸) : Prop :=
  ∀ y : Fin n → 𝔸f, Tendsto (fun k : ℕ => ℓ ^ k • y) atTop (𝓝 0) → (∀ a, y ᵥ* (multIn n 𝔸f a * X.map Prod.snd) = 0) → y = 0

def SpansBy (C : ℝ) (X : Matrix (Fin n) κ ℝ) : Prop := ∀ e : Fin n → ℝ, ∃ i, ‖e‖ ≤ C * ‖e ᵥ* (multIn n ℝ (fieldBasis n i) * X)‖

def Avoids (Ψ : Test (Fin n × κ) ℂ) : Prop := ∃ C : ℝ, ∀ X, Ψ.mat X ≠ 0 → SpansBy C (X.map Prod.fst)

structure Admissible (ℓ : Fin 2 → ℕ) (Ψ : Test (Fin n × κ) ℂ) : Prop where
  prime (i) : (ℓ i).Prime
  ne : ℓ 0 ≠ ℓ 1
  flat : Avoids (Test.fieldFourierTransform Ψ)
  regular (i X) : Ψ.mat X ≠ 0 → RegularAt (ℓ i) X
  dual (i X) : (Test.fieldFourierTransform Ψ).mat X ≠ 0 → RegularAt (ℓ i) X

end Grand.Tube
