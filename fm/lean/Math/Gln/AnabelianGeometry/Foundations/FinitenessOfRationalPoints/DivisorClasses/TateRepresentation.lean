import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.TateModule

universe u

namespace PadicSections
namespace B

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

def IsTateRep2 (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (Γ : Type) [Group Γ]
    (act : Γ → ConstantPreservingAut₃ K F) (ρ : Γ →* Matrix ι ι ℤ_[p]) (δ : ConstantPreservingAut₃ K F) (Dt : Matrix ι ι ℤ_[p])
    (χ : Γ →* ℤ_[p]ˣ) : Prop :=
  IsTateRep p Γ act ρ δ Dt χ ∧
    (∀ (γ γ' : Γ) (f : F), (act (γ * γ')).σ f = (act γ).σ ((act γ').σ f)) ∧
    (∀ f : F, (act 1).σ f = f) ∧
    ∀ z : K, δ.σ (algebraMap K F z) = algebraMap K F z

theorem IsTateRep2.toIsTateRep {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    {Γ : Type} [Group Γ] {act : Γ → ConstantPreservingAut₃ K F} {ρ : Γ →* Matrix ι ι ℤ_[p]} {δ : ConstantPreservingAut₃ K F}
    {Dt : Matrix ι ι ℤ_[p]} {χ : Γ →* ℤ_[p]ˣ} (h : IsTateRep2 p Γ act ρ δ Dt χ) :
    IsTateRep p Γ act ρ δ Dt χ := h.1

end B
end PadicSections
