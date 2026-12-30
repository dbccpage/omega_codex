import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Construction.JetDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Construction.LocalDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Construction.Statement
noncomputable section
namespace ArtinSoluble.L.Multivectors
open Loc
variable {p : ℕ} [Fact p.Prime] {B : Base p} {W : Basic}

structure Setup (V : Fam.Values B W) where
  𝔈 : Curve p
  𝒱 : Weight W.N
  basic : 𝒱.IsBasic W
  F : ∀ (K : PField p) [FiniteDimensional ℚ_[p] K] [HasQuad K], Model 𝔈 K
  vec : ∀ (K : PField p) [FiniteDimensional ℚ_[p] K] [HasQuad K], Vec.Vectors (F K) 𝒱
  u_eq : ∀ (K : PField p) [FiniteDimensional ℚ_[p] K] [HasQuad K] t (ϰ : Chars Kˣ ℂ_[p]) n χ, V.u K t ϰ n χ =
    (vec K).u t (ϰ.toMonoidHom.comp (Units.map (Vec.ofUnramifiedQuadraticIntegers (F K)).toMonoidHom)) n χ * ((ϰ * χ ^ W.N) (Fam.Values.pUnit K) : ℂ_[p]) ^ (n / 2)

def Jet.chars {L : LimitField p} {Λ R A : Type} [CommRing Λ] [IsLocalRing Λ] {X : Fam.Forms B W L Λ} [CommRing R] [Algebra ℂ_[p] R]
    [NormedCommRing A] [NormedAlgebra ℂ_[p] A] [Algebra R A] (J : Jet X R A) : Blocks W.N A fun v : B.PrimesAboveP L => v.K :=
  fun v i => ⟨(Units.map (algebraMap R A).toMonoidHom).comp (J.η v i), (((J.isSph v).smooth i).comp (Units.map _)).continuous⟩

end ArtinSoluble.L.Multivectors
