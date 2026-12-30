import Gln.AnabelianGeometry.ReciprocityLaw.LObjectEntirenessStatement
import Gln.AnabelianGeometry.ReciprocityLaw.LFunctions.Statements

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObjectEntireness
open NumberField Filter
open scoped Polynomial

section
variable {K : Type} [Field K] [NumberField K] (L : Type) [Field L] [NumberField L] [Algebra K L]

abbrev Above (v : Place K) : Type := {w : Place L // w.asIdeal.LiesOver v.asIdeal}

def induced {L : Type} [Field L] [NumberField L] [Algebra K L] {k : Type} [CommRing k] {v : Place K}
    (Q : Above L v → k[X]) : k[X] :=
  ∏ᶠ w, (Q w).comp (.X ^ w.1.asIdeal.inertiaDeg (𝓞 K))

end

def ElementaryUnramified : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K), X.IsHyperbolic →
    ∀ (p : ℕ) [Fact p.Prime] (ε : GaloisGroup K →ₜ* ℤ_[p]ˣ) (Y : X.Level),
    ∀ᶠ w : Place Y.L in cofinite, ∀ r r', IsFrobenius w (Y.proj r) → IsFrobenius w (Y.proj r') →
      Y.elementaryFactor ε r = Y.elementaryFactor ε r'

def EntireInduced : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (p N : ℕ)
    [Fact p.Prime] (ρ : GaloisGroup L →ₜ* GL (Fin N) ℚ_[p]) ι, HasEntirePartialLFunction ρ ι →
    ∀ T : Finset (Place K), ∃ (S : Finset (Place K)) (Q : Place L → ℚ_[p][X]) (c : ℝ) (f : ℂ → ℂ),
      T ⊆ S ∧ Differentiable ℂ f ∧ (∀ v ∉ S, ∀ w : Above L v, HasEulerPolynomial ρ w.1 (Q w.1)) ∧
      ∀ s : ℂ, c < s.re → HasProd
        (fun v : {v // v ∉ S} => eulerFactor ι v.1 (induced fun w : Above L v.1 => Q w.1) s) (f s)

def PoleInduced : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (p N : ℕ)
    [Fact p.Prime] (ρ : GaloisGroup L →ₜ* GL (Fin N) ℚ_[p]) ι, LFunctions.HasZetaFactor ρ ι →
    ∀ (S : Finset (Place K)) (P : Place K → ℚ_[p][X]) (c : ℝ) (f : ℂ → ℂ),
    (∀ v ∉ S, (P v).coeff 0 = 1) →
    (∀ᶠ v in cofinite, ∃ σ : Above L v → GaloisGroup L, (∀ w, IsFrobenius w.1 (σ w)) ∧
      P v = induced fun w => (ρ (σ w)).val.charpolyRev) →
    (∀ s : ℂ, c < s.re → HasProd (fun v : {v // v ∉ S} => eulerFactor ι v.1 (P v.1) s) (f s)) →
    ¬ AnalyticOnNhd ℂ f (insert 2 {s | 2 < s.re})

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObjectEntireness
