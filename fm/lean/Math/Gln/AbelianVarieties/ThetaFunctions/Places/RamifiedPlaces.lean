import Gln.AbelianVarieties.ThetaFunctions.Places.FinitelyManyRamified

namespace ThetaGeometricPoints

open NumberField Five
variable {K : Fld}
section
variable {R M M' Γ : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  [Group Γ] {ρ : Representation R (Gal K) M} {ρ' : Representation R (Gal K) M'}
  {e : M →+ M' →+ Additive Qbˣ} {i : Γ →* Gal K}
variable [NumberField K] [Finite M] {w : FinitePrime₄ K} {E : Emb w}

theorem finite_ramified {N : Subgroup (Gal K)} (ho : IsOpenIn N) :
    {w : FinitePrime₄ K | ∃ g, Inert w g ∧ g ∉ N}.Finite :=
  FinitelyManyRamified₂.finite_ramified ho

end

end ThetaGeometricPoints
