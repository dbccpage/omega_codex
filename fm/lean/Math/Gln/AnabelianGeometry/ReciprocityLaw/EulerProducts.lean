import Gln.AnabelianGeometry.ReciprocityLaw.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
open NumberField Polynomial

variable {K : Type} [Field K] [NumberField K] {ℓ N : ℕ} [Fact ℓ.Prime]
  (ρ : GaloisGroup K →ₜ* GL (Fin N) ℚ_[ℓ]) (ι : PadicAlgCl ℓ ≃+* ℂ)

def HasEulerPolynomial (v : Place K) (Q : ℚ_[ℓ][X]) : Prop :=
  UnramifiedAt ρ v ∧ ∀ σ, IsFrobenius v σ → (ρ σ).val.charpolyRev = Q

def eulerFactor (v : Place K) (Q : ℚ_[ℓ][X]) (s : ℂ) : ℂ :=
  (Q.eval₂ (ι.toRingHom.comp (algebraMap _ _)) ((v.asIdeal.absNorm : ℂ) ^ (-s)))⁻¹

def IsPartialLFunction (S : Finset (Place K)) (f : ℂ → ℂ) : Prop :=
  ∃ (Q : Place K → ℚ_[ℓ][X]) (c : ℝ), (∀ v ∉ S, HasEulerPolynomial ρ v (Q v)) ∧
    ∀ s : ℂ, c < s.re → HasProd (fun v : {v // v ∉ S} => eulerFactor ι v.1 (Q v.1) s) (f s)

def HasEntirePartialLFunction : Prop := ∃ S f, IsPartialLFunction ρ ι S f ∧ Differentiable ℂ f

def HasNoPoleAtTwo : Prop :=
  ∃ S f, IsPartialLFunction ρ ι S f ∧ AnalyticOnNhd ℂ f (insert 2 {s | 2 < s.re})

structure Extension.IsAdmissible (X : Extension K) (p : ℕ) [Fact p.Prime] : Prop where
  odd : p ≠ 2
  density : {v | X.WeightsAt v}.HasDirichletDensity 1
  above : ∀ v : Place K, (p : 𝓞 K) ∈ v.asIdeal → X.WeightsAt v
  finitelyRamified : X.FinitelyRamified p

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
