import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.Density.Main
noncomputable section
namespace ArtinSoluble.L.CharacterCase
open C C.Mix Filter
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {K : LimitField p} {P : Places B K} {S T : Set (Place p)} {z : ArtinSoluble.P.Roots p} {t : Bool}
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Mix.Coef p W] {u : WeightSign B} {ω : K.toSubgroup →ₜ* ℤ_[p]ˣ}
  {d : P.LocalDeterminantGenerators (Iwasawa W (Cl K.toSubgroup T))}

theorem Places.Van.eq_zero (hK : Ground B K) (hT : Wide (halfSystemType B t) K T) (hd : P.IsDets d) {σ : Type} {F : σ → P.Form W T}
    (hF : ∀ j, P.IsForm (F j)) {Φ n} (hΦ : MvPolynomial.IsHomogeneous Φ n) (h : P.Van z t d F Φ) (c : P.Cond ℤ)
    (hc : ∀ v i, ∀ g ∈ (c v i).support, g ∈ commutator (P.G v)) :
    Φ.eval (fun j => Gal.app (F j) fun i => (P.glue c i).mapRange Int.cast Int.cast_zero) = 0 := CharacterDensity.dense hK hT hd hF hΦ h c hc

end ArtinSoluble.L.CharacterCase
