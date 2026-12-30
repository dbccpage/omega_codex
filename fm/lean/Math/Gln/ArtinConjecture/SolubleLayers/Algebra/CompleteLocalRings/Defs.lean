import Mathlib
namespace ArtinSoluble.CA
open IsLocalRing

class IsCNL (R : Type) [CommRing R] : Prop where
  [isLocalRing : IsLocalRing R]
  [isNoetherianRing : IsNoetherianRing R]
  [isAdicComplete : IsAdicComplete (maximalIdeal R) R]

attribute [instance 50] IsCNL.isLocalRing IsCNL.isNoetherianRing IsCNL.isAdicComplete

class IsNormalCompleteNoetherianLocal (R : Type) [CommRing R] : Prop extends IsCNL R where
  [isDomain : IsDomain R]
  [isIntegrallyClosed : IsIntegrallyClosed R]

attribute [instance 50] IsNormalCompleteNoetherianLocal.isDomain IsNormalCompleteNoetherianLocal.isIntegrallyClosed

structure IsParam {R ι : Type} [CommRing R] [IsLocalRing R] [Fintype ι] (x : ι → R) : Prop where
  mem : ∀ i, x i ∈ maximalIdeal R
  dim : ringKrullDim (R ⧸ Ideal.span (Set.range x)) + Fintype.card ι ≤ ringKrullDim R

class IsBigCM (R B : Type) [CommRing R] [IsLocalRing R] [CommRing B] [Algebra R B] : Prop where
  isLocalRing (R B) : IsLocalRing B
  complete (R B) : IsAdicComplete (maximalIdeal R) B
  pow_mem (R) : ∀ b : B, ¬ IsUnit b → ∃ n : ℕ, b ^ n ∈ (maximalIdeal R).map (algebraMap R B)
  regular : ∀ {ι : Type} [Fintype ι] {x : ι → R}, IsParam x → ∀ (i : ι) (b : B),
    x i • b ∈ (Ideal.span (x '' {i}ᶜ)).map (algebraMap R B) →
      b ∈ (Ideal.span (x '' {i}ᶜ)).map (algebraMap R B)

class HasBigCM (R : Type) [CommRing R] [IsLocalRing R] : Prop where
  out : ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B), IsBigCM R B

def BigCohenMacaulayAlgebra (R : Type) [CommRing R] [IsLocalRing R] [h : HasBigCM R] : Type := h.out.choose

section
variable (R : Type) [CommRing R] [IsLocalRing R] [h : HasBigCM R]
noncomputable instance : CommRing (BigCohenMacaulayAlgebra R) := h.out.choose_spec.choose
noncomputable instance : Algebra R (BigCohenMacaulayAlgebra R) := h.out.choose_spec.choose_spec.choose
instance : IsBigCM R (BigCohenMacaulayAlgebra R) := h.out.choose_spec.choose_spec.choose_spec
end

end ArtinSoluble.CA
