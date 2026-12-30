import Gln.GaussianModel.ArthurParameters.Statement

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters
open NumberField IsDedekindDomain Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {ι n m : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {C : Cartan ι}

def value (g : ι → ℂˣ) (μ : ι → ℤ) : ℂ := ∏ i, (g i : ℂ) ^ μ i

structure DualRep (C : Cartan ι) (m : Type) [Fintype m] [DecidableEq m] where
  wt : m → ι → ℤ
  (e f : ι → Matrix m m ℂ)
  wt_e (i a b) : e i a b ≠ 0 → wt a = wt b + Pi.single i 1
  wt_f (i a b) : f i a b ≠ 0 → wt a = wt b - Pi.single i 1
  lie (i j) : e i * f j - f j * e i = if i = j then diagonal fun a => ((C.A i ⬝ᵥ wt a : ℤ) : ℂ) else 0

namespace DualRep
variable (V : DualRep C m)

def lieAlgebra : LieSubalgebra ℂ (Matrix m m ℂ) := .lieSpan ℂ _ (Set.range V.e ∪ Set.range V.f)

def torus (g : ι → ℂˣ) : Matrix m m ℂ := diagonal fun a => value g (V.wt a)

def IsSolution (q : ℕ) (g : ι → ℂˣ) (X : Matrix m m ℂ) : Prop := X ∈ V.lieAlgebra ∧ V.torus g * X = (q : ℂ) • (X * V.torus g)

structure IsProjector (P : Matrix m m ℂ) : Prop where
  idem : P * P = P
  e (i) : Commute P (V.e i)
  f (i) : Commute P (V.f i)

def LengthLe (P : Matrix m m ℂ) (q : ℕ) (g : ι → ℂˣ) (k : ℕ) : Prop := ∀ X, V.IsSolution q g X → X ^ (k + 1) * P = 0

end DualRep

def Chevalley.TraceBound (G : Chevalley C n) (V : DualRep C m) (P : Matrix m m ℂ) (d : ℕ) : Prop :=
  ∀ p k : ℕ, p.Prime → ∃ (c : ℝ) (q₀ : ℕ), ∀ q ≥ q₀, ∀ g, V.LengthLe P q g k → ∃ r₀ : ℕ,
    ∀ (E : Type) [Field E] [NumberField E] (v : HeightOneSpectrum (𝓞 E)),
      (p : 𝓞 E) ∈ v.asIdeal → v.asIdeal.absNorm = q → r₀ ≤ v.asIdeal.ramificationIdx ℤ → G.InSpectrum v g →
        ‖(V.torus g * P).trace‖ ≤ c * √q ^ (k + d)

end ArthurParameters
