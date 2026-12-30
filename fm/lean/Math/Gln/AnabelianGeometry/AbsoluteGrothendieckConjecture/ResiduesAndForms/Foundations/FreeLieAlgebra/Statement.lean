import Mathlib

namespace AbsoluteGrothendieck.ResiduesAndForms.C.Lie

inductive Gen (m g : ℕ) : Type
  | xi : Fin m → Gen m g
  | w : Fin g → Gen m g
  | u : Fin g → Gen m g
  deriving DecidableEq

def Gen.wt {m g : ℕ} : Gen m g → ℕ
  | .xi _ => 1
  | .w _ => 1
  | .u _ => 0

def wordWt {m g : ℕ} (v : List (Gen m g)) : ℕ := (v.map Gen.wt).sum

abbrev FreeAlgebraOnGenerators (K : Type*) [Field K] (m g : ℕ) := FreeAlgebra K (Gen m g)

variable {K : Type*} [Field K] {m g : ℕ}

noncomputable abbrev freeAlgebraLetter (K : Type*) [Field K] {m g : ℕ} (a : Gen m g) : FreeAlgebraOnGenerators K m g :=
  FreeAlgebra.ι K a

def br (x y : FreeAlgebraOnGenerators K m g) : FreeAlgebraOnGenerators K m g := x * y - y * x

noncomputable def coeff (x : FreeAlgebraOnGenerators K m g) (v : List (Gen m g)) : K :=
  (FreeAlgebra.equivMonoidAlgebraFreeMonoid x).coeff (FreeMonoid.ofList v)

inductive IsLie : FreeAlgebraOnGenerators K m g → Prop
  | letter (a : Gen m g) : IsLie (FreeAlgebra.ι K a)
  | add {x y : FreeAlgebraOnGenerators K m g} : IsLie x → IsLie y → IsLie (x + y)
  | smul (r : K) {x : FreeAlgebraOnGenerators K m g} : IsLie x → IsLie (r • x)
  | br {x y : FreeAlgebraOnGenerators K m g} : IsLie x → IsLie y → IsLie (br x y)

def HasWt (x : FreeAlgebraOnGenerators K m g) (e : ℕ) : Prop :=
  ∀ v : List (Gen m g), coeff x v ≠ 0 → wordWt v = e

def EqLow (x y : FreeAlgebraOnGenerators K m g) : Prop :=
  ∀ v : List (Gen m g), v.length ≤ 4 → coeff x v = coeff y v

noncomputable def lastCusp (γ : Fin m → FreeAlgebraOnGenerators K m g) (ρ : FreeAlgebraOnGenerators K m g) : FreeAlgebraOnGenerators K m g :=
  -(∑ c : Fin m, freeAlgebraLetter K (.xi c : Gen m g))
    - ((∑ i : Fin g, br (freeAlgebraLetter K (.w i : Gen m g)) (freeAlgebraLetter K (.u i : Gen m g)))
        + ∑ c : Fin m, br (freeAlgebraLetter K (.xi c : Gen m g)) (γ c)) + ρ

def freeLieDerivationCore : Prop :=
  ∀ {K : Type*} [Field K] {m g : ℕ} [CharZero K] (N : FreeAlgebraOnGenerators K m g →ₗ[K] FreeAlgebraOnGenerators K m g) (hN : ∀ x y : FreeAlgebraOnGenerators K m g, N (x * y) = N x * y + x * N y) (hNlie : ∀ a : Gen m g, IsLie (N (freeAlgebraLetter K a))) (hNwt : ∀ a : Gen m g, HasWt (N (freeAlgebraLetter K a)) a.wt) (hLowerBlockUnipotentMaximalIdeal : ∀ (a : Gen m g) (v : List (Gen m g)), v.length ≤ 2 → coeff (N (freeAlgebraLetter K a)) v = 0) (hd : ∀ (a b : Gen m g) (i j : Fin g), coeff (N (freeAlgebraLetter K a)) [b, .u i, .u j] + coeff (N (freeAlgebraLetter K a)) [b, .u j, .u i] = 0) (β : Fin (m + 1) → FreeAlgebraOnGenerators K m g) (hβlie : ∀ c, IsLie (β c)) (hβwt : ∀ c, HasWt (β c) 0) (γ : Fin m → FreeAlgebraOnGenerators K m g) (hγ : ∀ c, γ c ∈ Submodule.span K (Set.range fun i : Fin g => freeAlgebraLetter K (.u i : Gen m g))) (ρ : FreeAlgebraOnGenerators K m g) (hρlie : IsLie ρ) (hρwt : HasWt ρ 1) (hρlow : ∀ v : List (Gen m g), v.length ≤ 2 → coeff ρ v = 0) (hcusp : ∀ c : Fin m, EqLow (N (freeAlgebraLetter K (.xi c))) (br (freeAlgebraLetter K (.xi c)) (β c.castSucc))) (hlast : EqLow (N (lastCusp γ ρ)) (br (lastCusp γ ρ) (β (Fin.last m)))) (c₀ : Fin (m + 1)) (hc₀ : β c₀ = 0),
    (∀ (a : Gen m g) (v : List (Gen m g)), v.length = 3 → coeff (N (freeAlgebraLetter K a)) v = 0) ∧
    (∀ (c : Fin (m + 1)) (v : List (Gen m g)), v.length ≤ 2 → coeff (β c) v = 0)

def freeLieDerivationCoreExample : Prop :=
  ∃ (N : FreeAlgebraOnGenerators ℚ 1 2 →ₗ[ℚ] FreeAlgebraOnGenerators ℚ 1 2) (β : Fin 2 → FreeAlgebraOnGenerators ℚ 1 2) (γ : Fin 1 → FreeAlgebraOnGenerators ℚ 1 2)
      (ρ : FreeAlgebraOnGenerators ℚ 1 2) (c₀ : Fin 2),
      (∀ x y : FreeAlgebraOnGenerators ℚ 1 2, N (x * y) = N x * y + x * N y) ∧
      (∀ a : Gen 1 2, IsLie (N (freeAlgebraLetter ℚ a))) ∧
      (∀ a : Gen 1 2, HasWt (N (freeAlgebraLetter ℚ a)) a.wt) ∧
      (∀ (a : Gen 1 2) (v : List (Gen 1 2)), v.length ≤ 2 → coeff (N (freeAlgebraLetter ℚ a)) v = 0) ∧
      (∀ (a b : Gen 1 2) (i j : Fin 2),
        coeff (N (freeAlgebraLetter ℚ a)) [b, .u i, .u j] + coeff (N (freeAlgebraLetter ℚ a)) [b, .u j, .u i] = 0) ∧
      (∀ c, IsLie (β c)) ∧ (∀ c, HasWt (β c) 0) ∧
      (∀ c, γ c ∈ Submodule.span ℚ (Set.range fun i : Fin 2 => freeAlgebraLetter ℚ (.u i : Gen 1 2))) ∧
      IsLie ρ ∧ HasWt ρ 1 ∧ (∀ v : List (Gen 1 2), v.length ≤ 2 → coeff ρ v = 0) ∧
      (∀ c : Fin 1, EqLow (N (freeAlgebraLetter ℚ (.xi c))) (br (freeAlgebraLetter ℚ (.xi c)) (β c.castSucc))) ∧
      EqLow (N (lastCusp γ ρ)) (br (lastCusp γ ρ) (β (Fin.last 1))) ∧
      β c₀ = 0 ∧
      N (freeAlgebraLetter ℚ (.w 0)) ≠ 0 ∧ β (Fin.last 1) ≠ 0 ∧ γ 0 ≠ 0 ∧ ρ ≠ 0

end AbsoluteGrothendieck.ResiduesAndForms.C.Lie
