import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSystems.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.TensorPowers.Defs02

open scoped NumberField
open Complex Matrix

namespace MumfordTateTateForms
variable {K : IntermediateField ℚ ℂ} {g : ℕ}

structure PolarisedTorusThetaData (K : IntermediateField ℚ ℂ) (g : ℕ) : Type 1 where
  ι : Type
  [fin : Fintype ι]
  Rel : (ℂ ≃+* ℂ) → ℕ → Matrix (Fin (g + g)) (Fin (g + g)) ℤ → Prop
  Θ : Klein K (g + g) g ι Rel
  jets : Θ.Jets
  X : GalRep K (g + g)
  tie : ∀ (γ : ℂ ≃ₐ[K] ℂ) (N : ℕ), N ≠ 0 → ∀ U : Matrix (Fin (g + g)) (Fin (g + g)) ℤ,
    (∀ m, ∃ c : ℂ, ∀ i, γ (Θ.θ i (Θ.P *ᵥ rq N m)) = c * Θ.θ i (Θ.P *ᵥ rq N (U *ᵥ m))) →
      U.map (Int.cast : ℤ → ZMod N) = X.r N γ
attribute [instance] PolarisedTorusThetaData.fin

namespace PolarisedTorusThetaData
variable (Δ : PolarisedTorusThetaData K g) {J : Type} (j : J → ℕ)
noncomputable def per : Matrix (Fin (g + g)) (Fin (g + g)) ℂ :=
  (2 * Real.pi * I : ℂ)⁻¹ • Matrix.of fun a => Fin.addCases (motive := fun _ => Fin (g + g) → ℂ) Δ.Θ.P Δ.Θ.η a
noncomputable def rho (N : ℕ) (γ : ℂ ≃ₐ[K] ℂ) : Matrix (Fin (g + g)) (Fin (g + g)) (ZMod N) := Δ.X.χ N γ⁻¹ • Δ.X.r N γ
noncomputable def conj (N : ℕ) (v : Idx (g + g) j → ℤ) (γ : ℂ ≃ₐ[K] ℂ) : Idx (g + g) j → ZMod N :=
  tensorPowerAction j (Δ.rho N γ) fun x => (v x : ZMod N)
def Indep (l : ℕ) (v : Idx (g + g) j → ℤ) {ρ : ℕ} (γ : Fin ρ → (ℂ ≃ₐ[K] ℂ)) : Prop :=
  ∃ c : ℕ, ∀ (a : ℕ) (x : Fin ρ → ZMod (l ^ a)),
    ∑ k, x k • Δ.conj j (l ^ a) v (γ k) = 0 → ∀ k, (l : ZMod (l ^ a)) ^ c * x k = 0
def Within [Fintype J] (l : ℕ) (v : Idx (g + g) j → ℤ) (V : Submodule ℚ (Idx (g + g) j → ℚ)) : Prop :=
  ∀ lam : Idx (g + g) j → ℤ, (∀ w ∈ V, ∑ x, (lam x : ℚ) * w x = 0) →
    ∀ a γ, ∑ x, (lam x : ZMod (l ^ a)) * Δ.conj j (l ^ a) v γ x = 0
def GalIndep (l : ℕ) [Fact l.Prime] {s : ℕ} (p : Fin s → Fin (g + g) × Fin (g + g)) : Prop :=
  ∀ q : MvPolynomial (Fin s) ℤ_[l], (∀ (a : ℕ) (γ : ℂ ≃ₐ[K] ℂ), MvPolynomial.eval₂ (PadicInt.toZModPow a)
    (fun k => Δ.rho (l ^ a) γ (p k).1 (p k).2) q = 0) → q = 0
end PolarisedTorusThetaData

def PeriodSharp : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (g : ℕ) (Δ : PolarisedTorusThetaData K g) (l : ℕ), I ∈ K → l.Prime →
    ∀ (J : Type) [Fintype J] (j : J → ℕ) (v : Idx (g + g) j → ℤ) (U : Submodule K (Idx (g + g) j → K))
      (V : Submodule ℚ (Idx (g + g) j → ℚ)) (W : Submodule ℂ (Idx (g + g) j → ℂ)) (ρ : ℕ) (γ : Fin ρ → (ℂ ≃ₐ[K] ℂ)),
      tensorPowerAction j Δ.per (fun x => (v x : ℂ)) ∈ cspan U → Δ.Within j l v V → Δ.Indep j l v γ →
      (∀ w ∈ cspan V, tensorPowerAction j Δ.per w ∈ cspan U → w ∈ W) → ρ ≤ Module.finrank ℂ W

def PeriodDegree : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (g : ℕ) (Δ : PolarisedTorusThetaData K g) (l : ℕ) [Fact l.Prime] (s : ℕ)
    (p : Fin s → Fin (g + g) × Fin (g + g)), I ∈ K → Δ.GalIndep l p → (s : Cardinal) ≤ Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ (Set.range (Function.uncurry Δ.Θ.P) ∪ Set.range (Function.uncurry Δ.Θ.η)))

end MumfordTateTateForms
