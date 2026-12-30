import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzUniqueness.Statement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter
open scoped Classical
namespace ArtinAllFieldsProofs.Z.A

def HeadEuler : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (E : Type) [Field E] [NumberField E] (ιE : E →+* ℂ), Std ι E ιE →
    ∀ (K : Type) [Field K] [NumberField K] [Algebra E K] (S : Set (FinitePlaceType K)), IsLevel ι E ιE K S →
      ∀ w, w ∉ S → ∀ π : Gal K (insert w S) →ₜ* Gal K S, (∀ y, π (cls K _ y) = cls K S y) → ∀ y, IsUnif K w y →
        ∀ (χ : Gal K S →* ℂ_[p]ˣ) k, Cont χ → IsCrit ι E ιE χ k →
          IsCrit ι E ιE (χ.comp π.toMonoidHom) k ∧ (χ (cls K S y) : ℂ_[p]) ∈ Set.range ι ∧
          ∀ᶠ s in far, bracket ι E ιE (insert w S) (χ.comp π.toMonoidHom) k s =
            (1 - inv ι (χ (cls K S y)) * (nrm K w : ℂ) ^ (-s)) * bracket ι E ιE S χ k s

def HeadNormJoin : Prop := U.HeadProfinite → U.HeadVal → U.HeadDetermined → HeadEuler → HeadNorm

end ArtinAllFieldsProofs.Z.A
