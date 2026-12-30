import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.FiniteOrderValues
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FunctionalEquation.Main

namespace ArtinSoluble.C.Mix
open Z PadicHodge Zeta PowerSeries
variable {p : ℕ} [Fact p.Prime] {B : Base p} {t : Typ B} {K : LimitField p} {S T : Set (Place p)} {fr : Frame t K} {fr' : Frame t.bar K} {z : P.Roots p}
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [Coef p W] [CA.IsCNL W] [PComplete p W]

theorem functional_equation_along_twists (ht : t.Good) (hK : t.Over K) (fixed : IsFixedField K.toSubgroup) {u u'} {a b : Fin fr.n → K.toSubgroup}
    {a' b' : Fin fr'.n → K.toSubgroup} {N N' : ℕ} (hu : IsWtUnit u)
    (hu' : IsWtUnit u') (ha : ∀ i, ↑(a i) ∈ (fr.place i).D ∧ ↑(b i) ∈ (fr.place i).D)
    (ha' : ∀ i, ↑(a' i) ∈ (fr'.place i).D ∧ ↑(b' i) ∈ (fr'.place i).D)
    {F : ∀ T, fr.Form T W} {F' : ∀ T, fr'.Form T W}
    (h : ∀ T, IsLevel K T → S ⊆ T → fr.IsZeta z u (fr.den W a b T ^ N) (F T) ∧ fr'.IsZeta z u' (fr'.den W a' b' T ^ N') (F' T))
    (hS : IsLevel K S) (hT : IsLevel K T) (sub : S ⊆ T) (deep : ∀ w ∈ T \ S, w.IsDeep K) {χ ψ : Twist K} (hχ : IsPt S χ) (hψ : IsPt S ψ)
    (dual : ∀ g, (χ g * ψ g : Qp p) = (ArtinSoluble.eps p g : ℤ_[p]) • 1)
    (alg : ∃ n > 0, ∀ g, ((χ g : Qp p) : ℂ_[p]) ^ n = t.eta (toAbsoluteGalois p g) ^ n)
    (reg : ∀ w ∈ S \ pPlaces p, ¬ TrivOn (up χ) w.D ∧ ¬ TrivOn (up ψ) w.D)
    (d0 : ev S W χ (fr.den W a b S) ≠ 0) (d0' : ev S W ψ (fr'.den W a' b' S) ≠ 0) {c c'} (hc : fr.Spans .univ χ c) (hc' : fr'.Spans .univ ψ c') :
    ∃ q₀ ≠ 0, ∀ l ∈ DirectionsTrivialOn K T S, ∃ q, constantCoeff q = q₀ ∧ along (F T) (ev T W χ) c l = q * along (F' T) (ev T W ψ) c' l⁻¹ := by
  exact MixedFunctionalEquation.Interp.fe ht hK fixed hS hT sub deep (MixedFunctionalEquation.isPt_mono hχ sub) (MixedFunctionalEquation.isPt_mono hψ sub) dual alg reg
    (MixedFunctionalEquation.interp ht hK fixed hu ha (fun T a b => (h T a b).1) hS hT sub hχ d0 hc)
    (MixedFunctionalEquation.interp ht.bar hK fixed hu' ha' (fun T a b => (h T a b).2) hS hT sub hψ d0' hc')

end ArtinSoluble.C.Mix
