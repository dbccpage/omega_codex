import Gln.GaussianModel.FormsAsCovers.Correspondence.WeilSubgroupLabels
import Gln.GaussianModel.FormsAsCovers.Correspondence.Hermite.Kernel

namespace FormsAsCovers.Close.Hermite
open GaussianFoundations Filter LanglandsGroupTheory Polynomial
open GaussianFoundations.Ideles (Place DegOne primeClass)
open Maass.Legs (primesAbove CoverPoint)

variable {F : Type} [Field F] [NumberField F] {L : Lin} [World L] {Θ : Integers.Theta L} {Z : Flow} {N : Integers.Cover Θ Z} {Λ : Labels N F} {d : ℕ}

def Unramified (𝔭 : Place F) (U : Subgroup (flow Λ)) : Prop :=
  ∃ (p : Nat.Primes) (Ω : Lin) (_ : Tensor Ω) (x : CoverPoint N Ω), 𝔭 ∈ primesAbove F p ∧ Z.HasLength x.periods (Real.log p) ∧
    (∃ u : Λ.group, u.1 ∈ x.periods ∧ Λ.IsFrob 𝔭 u) ∧ ∀ w, (flowEquiv Λ w).1 ∈ x.periods → (flow Λ).pos w = 0 → w ∈ U

structure Carries (R : Recurrence F) (Fr : DegOne F → flow Λ) (S : Finset (Place F)) (ρ : flow Λ →ₜ* Matrix.unitaryGroup (Fin d) ℂ) : Prop where
  recurrence : ∀ᶠ v in cofinite, aeval (ρ (Fr v)).1 (R.h v) = 0
  unramified : ∀ 𝔭 ∉ S, Unramified 𝔭 ρ.ker

end FormsAsCovers.Close.Hermite
