import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.SymbolDefs
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Cone
noncomputable section
namespace ArtinAllFields.EisensteinLadder
open ArtinSoluble Gal IsLocalRing EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O R : Type} [CommRing O] [IsCoef p O] [CommRing R]
  {Th : Theory E O} {n m e c : ℕ} {A : Set (Place p)} {S : F.Lev}
open PowerSeries

def flat (t : Fin (n + 1) → R) (y : Mat (n + 1) R) : Mat (n + 1) R := toMat (Function.update t (.last n) 1) y

structure Site.Arc (σ : Site Th n A S) : Type 1 where
  {Ω : Type}
  [field : Field Ω]
  [char : CharZero Ω]
  ι : σ.Γ.C →+* Ω
  inj : Function.Injective ι
  arc : σ.Γ.X →+* Ω⟦X⟧
  const : ∀ f, constantCoeff (arc f) = ι (σ.Γ.j f)
  arc_t : arc σ.t = PowerSeries.C (ι (σ.Γ.diamondElement₂ σ.Γ.a)) * PowerSeries.X
  x : ConeRepresentation (n + 1) F.G Ω
  x_eq : ∀ g, (x g).m = (flat σ.𝒜.P.t (σ.𝒜.P.x g).y).map (ι.comp σ.Γ.c)
  tr : F.G → σ.Γ.X
  trace : IsTrace tr
  level : ∀ g h : F.G, ↑h ∈ pKer S → tr (g * h) = tr g
  hecke : ∀ g : F.G, ∃ w, FrobIs S w g ∧ tr g = -(Th.hecke σ.Γ.x (F.prime w)).coeff 1
attribute [instance] Site.Arc.field Site.Arc.char

def Site.Arc.T {σ : Site Th n A S} (a : σ.Arc) (g : F.G) : a.Ω⟦X⟧ := a.arc (a.tr g)

end ArtinAllFields.EisensteinLadder
