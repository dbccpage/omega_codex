import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Hypotheses.ValueLaws
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.StandardTestsDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticHondaDiscDefs
noncomputable section
namespace ArtinSoluble.L.Fam
open Loc
variable {p : ℕ} [Fact p.Prime] {B : Base p}

instance numberField_F₀ : NumberField B.F₀ := ⟨⟩

variable (B) in
structure Source where
  𝔈 : Curve p
  Q : Op.Quad p B.F₀ 𝔈
  ι_eq : Q.ι = B.ι
  σ_eq : ∀ x, Q.σ x = Qb.toC x
  𝔭 : Op.Periods Q
  F : ∀ (K : PField p) [FiniteDimensional ℚ_[p] K] [HasQuad K], Model 𝔈 K
  𝒱 : ∀ W : Basic, Weight W.N
  basic : ∀ W : Basic, 0 < W.κ → (𝒱 W).IsBasic W
  vec : ∀ W (K : PField p) [FiniteDimensional ℚ_[p] K] [HasQuad K], Vec.Vectors (F K) (𝒱 W)
  one : 𝒱 .one = .one
  param : ∀ t, Op.EllipticFunctions.IsParam Q t (𝔭.Ω t)

namespace Source
variable (𝔰 : Source B)

def per (t : Bool) (k : ℤ) : ℂ_[p] :=
  if 1 ≤ k then (k - 1).toNat.factorial * 𝔰.𝔭.Ω t ^ (-k) else (B.ι (-(2 * Real.pi * Complex.I)) / 𝔰.𝔭.Ω t) ^ (-k)

def roots : Roots p ℂ_[p] where
  e := .comp ⟨Units.map (algebraMap (PadicAlgCl p) ℂ_[p]).toMonoidHom, (continuous_algebraMap _ _).units_map _⟩ 𝔰.𝔈.e
  ker x := (map_eq_one_iff _ (Units.map_injective (algebraMap (PadicAlgCl p) ℂ_[p]).injective)).trans (𝔰.𝔈.ker x)

def values (W : Basic) : Values B W where
  per := 𝔰.per
  per_ne t k := by
    have := (𝔰.𝔭.isEis t).ne
    unfold per; split_ifs
    exacts [mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) (zpow_ne_zero _ this),
      zpow_ne_zero _ (div_ne_zero ((map_ne_zero _).2 (neg_ne_zero.2 Complex.two_pi_I_ne_zero)) this)]
  z := 𝔰.roots
  u K _ _ t ϰ n χ := (𝔰.vec W K).u t (ϰ.toMonoidHom.comp (Units.map (Vec.ofUnramifiedQuadraticIntegers (𝔰.F K)).toMonoidHom)) n χ *
    ((ϰ * χ ^ W.N) (Values.pUnit K) : ℂ_[p]) ^ (n / 2)

end Source
end ArtinSoluble.L.Fam
