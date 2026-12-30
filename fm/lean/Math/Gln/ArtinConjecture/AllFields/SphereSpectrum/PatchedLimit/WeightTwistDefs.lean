import Gln.ArtinConjecture.AllFields.Monodromy.CharacterPoints
import Gln.ArtinConjecture.AllFields.Monodromy.AmpleLevels
noncomputable section
namespace ArtinAllFields.Fld.Lev
open ArtinSoluble
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} (S : F.Lev) (W : Type) [CommRing W] [PComplete p W] (N : ℕ)

def epsAt (V : Set S.primes) : S.H →* ℤ_[p]ˣ := (S.desc F.ε).comp (S.art.comp (S.part V)).toMonoidHom

def flagWt : S.Tor N →* ℤ_[p]ˣ :=
  ∏ i : Fin N, (S.epsAt {v | v.1.place ∈ E.P} ^ i.1 * S.epsAt {v | v.1.place ∈ E.P}ᶜ ^ i.rev.1)⁻¹.comp (Pi.evalMonoidHom (fun _ => S.H) i)

def onFlags : Iwasawa W (S.Tor N) →+* Iwasawa W (S.Tor N) :=
  (Pt.univ W _).twist ((Units.map ((algebraMap W _).comp (padicIntHom p W)).toMonoidHom).comp (S.flagWt N))

end ArtinAllFields.Fld.Lev
