import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.NodesAndBigMonodromy

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Big
open Filter Topology AnabelianReciprocityLaw Count
open scoped Matrix Kronecker

variable {p : ℕ} [Fact p.Prime] {P G : Type} [Group P] [TopologicalSpace P] [Group G] (α : G →* MulAut P)

def cocycles (ψ : P →* ℂ_[p]) : Submodule ℂ_[p] (P → ℂ_[p]) :=
  .span _ {c | Continuous c ∧ ∀ x y, c (x * y) = c x + ψ x * c y}

def IsActionOnTwistedCohomology {N : Subgroup G} {r : ℕ} (ψ : P →* ℂ_[p]) (ρ : N →* Mat r ℂ_[p]) : Prop :=
  ∃ θ : (P → ℂ_[p]) →ₗ[ℂ_[p]] Fin r → ℂ_[p], (cocycles ψ).map θ = ⊤ ∧ ∀ c ∈ cocycles ψ,
    (θ c = 0 ↔ c ∈ Submodule.span ℂ_[p] {fun x => ψ x - 1}) ∧ ∀ n : N, θ (c ∘ α n.1⁻¹) = ρ n *ᵥ θ c

variable (p)

def torelliPart : Subgroup G where
  carrier := {γ | ∀ (l : P →ₜ* Multiplicative ℤ_[p]) y, l (α γ y) = l y}
  one_mem' := by simp
  mul_mem' h h' l y := by rw [map_mul, MulAut.mul_apply, h, h']
  inv_mem' {γ} h l y := by simpa using (h l (α γ⁻¹ y)).symm

structure HasBigImage : Prop where
  spans : ∃ S : Finset P, (∀ y ∈ S, ∃ l : P →ₜ* Multiplicative ℤ_[p], l y ≠ 1) ∧ ∀ ψ : P →* ℂ_[p],
    IsLocallyConstant ψ → (∀ y ∈ S, ψ y ≠ 1) → ∀ (r : ℕ) (ρ : torelliPart p α →* Mat r ℂ_[p]),
    IsActionOnTwistedCohomology α ψ ρ → (r ^ 2 - 1) ^ 2 + 1 ≤
      Module.finrank ℂ_[p] (Submodule.span ℂ_[p] ((fun a => a ⊗ₖ a.adjugateᵀ) '' Set.range ρ))
  traces : ∀ (N : Subgroup G) (l : P →* Multiplicative ℤ_[p]), N.Normal → N ≤ torelliPart p α → Continuous l →
    (∃ ψ : P →* ℂ_[p], IsLocallyConstant ψ ∧ ψ ≠ 1 ∧ ∃ (r : ℕ) (ρ : N →* Mat r ℂ_[p]),
      IsActionOnTwistedCohomology α ψ ρ ∧ Submodule.span ℂ_[p] (Set.range ρ) = ⊤) →
    (∀ η ψ : P →* ℂ_[p], IsLocallyConstant η → IsLocallyConstant ψ → l.ker ≤ η.ker → ψ ≠ 1 → η * ψ ≠ 1 →
      ∀ (r : ℕ) (ρ ρ' : N →* Mat r ℂ_[p]), IsActionOnTwistedCohomology α ψ ρ → IsActionOnTwistedCohomology α (η * ψ) ρ' →
        ∀ n, (ρ n).trace = (ρ' n).trace) → l = 1

structure HasBigLayers {K : Type} [Field K] (X : Extension K) : Prop where
  bigImage : ∀ (G : OpenSubgroup X.E) (V : OpenNormalSubgroup X.Δ) (α : G.toSubgroup →* MulAut V.toSubgroup),
    X.Δ ≤ G.toSubgroup → 6 ≤ V.toSubgroup.index → (∀ e y, (α e y).1 = MulAut.conjNormal e.1 y.1) → HasBigImage p α
  cyclotomic : ∀ᶠ e in 𝓝 1, e ∈ torelliPart p (MulAut.conjNormal : X.E →* MulAut X.Δ) →
    cyclotomicCharacter (AlgebraicClosure K) p (X.proj e).toRingEquiv = 1

def WeilHasBigLayers : Prop :=
  ∀ (g : ℕ) (K : Type) [Field K] [NumberField K] (X : Extension K), IsWeil p g X → HasBigLayers p X

end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Big
