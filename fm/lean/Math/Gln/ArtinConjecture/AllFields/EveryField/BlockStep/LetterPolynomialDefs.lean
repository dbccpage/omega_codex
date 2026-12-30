import Mathlib
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
variable {ι A C 𝔄 k : Type*} [Zero A] [Semiring 𝔄] [SMul C 𝔄] [Field k] {h : ℕ}

def evalWords (f : A → C) (v : ι → 𝔄) (P : List ι →₀ A) : 𝔄 := P.sum fun w c => f c • (w.map v).prod

def evalLetters (f : A → C) (v : ι → 𝔄) (ℓ : ι →₀ A) : 𝔄 := ℓ.sum fun ν c => f c • v ν

structure IsIdem (p : ℕ) (v : ι → Matrix (Fin h) (Fin h) k) (θ : ι → k) (𝒯 : Set ι) (e : List ι →₀ k) : Prop where
  even : ∀ w ∈ e.support, p - 1 ∣ w.length ∧ ∀ ν ∈ w, ν ∈ 𝒯
  one : evalWords id θ e = 1
  tri : ∃ (m : ℕ) (a : Matrix (Fin h) (Fin m) k) (b : Matrix (Fin m) (Fin h) k) (ζ : Fin m → k), a * b = evalWords id v e ∧ b * a = 1 ∧ ζ ^ (p - 1) = 1 ∧
    ∀ w : List ι, (∀ ν ∈ w, ν ∈ 𝒯) → ∀ i, ∀ j ≤ i, (b * (w.map v).prod * a) i j = if j = i then ζ i ^ w.length * (w.map θ).prod else 0

end ArtinAllFields.EF.BlockStep₂
