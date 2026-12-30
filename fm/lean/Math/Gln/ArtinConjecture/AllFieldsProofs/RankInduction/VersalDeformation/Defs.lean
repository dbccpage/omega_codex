import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.SolutionDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SeriesRings
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EventuallyVersal
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)

variable {p : ℕ} [Fact p.Prime] {E₁ : ImagQuad p} (F : Fld E₁) (n : ℕ)

inductive SolutionCoordinate : Type
  | x (g : F.G) (i k : Fin (n + 1))
  | η (v : TamePrime F) (i : Fin (n + 1))
  | j (v : WildPrime F) (i k : Fin (n + 1))

variable {F n}

def solOf {R : Type} [CommRing R] (c : Cmp F n R) (a : SolutionCoordinate F n → R) : Sol F n R :=
  ⟨fun g => 1 + Matrix.of fun i k => a (.x g i k), fun v i => a (.η v i), fun v => 1 + Matrix.of fun i k => a (.j v i k), c⟩

def coords {R : Type} [CommRing R] (P : Sol F n R) : SolutionCoordinate F n → R
  | .x g i k => (P.x g - 1) i k
  | .η v i => P.η v i
  | .j v i k => (P.j v - 1) i k

def cmpMap {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (c : Cmp F n R) : Cmp F n R' :=
  fun v g => (c v g).map f

variable {L : Type} [CommRing L]

def solIdeal (c : Cmp F n L) (S : F.Lev) : Ideal (Ser L (SolutionCoordinate F n)) :=
  ⨅ (B : Type) (_ : CommRing B) (_ : Algebra L B) (_ : ArtinSoluble.CA.IsCNL B) (f : Ser L (SolutionCoordinate F n) →ₐ[L] B) (_ : IsLocalHom f)
    (_ : IsSol S (solOf (cmpMap (algebraMap L B) c) fun a => f (Ser.X L a))), RingHom.ker f

abbrev U (c : Cmp F n L) (S : F.Lev) : Type := Ser L (SolutionCoordinate F n) ⧸ solIdeal c S

def uSol (c : Cmp F n L) (S : F.Lev) : Sol F n (U c S) :=
  solOf (cmpMap (algebraMap L (U c S)) c) fun a => Ideal.Quotient.mk _ (Ser.X L a)

variable (p) in
abbrev Kb : Type := PowerSeries (AlgebraicClosure (ZMod p))

def yb (y : Arc p n) (g : 𝔾 p) : Mat n (Kb p) := (y g).map (PowerSeries.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))))

structure IsPowerSeriesPoint {R : Type} [CommRing R] [IsLocalRing R] (y : Arc p n) (P : Sol F n R) (f : R →+* Kb p) : Prop where
  loc : IsLocalHom f
  x : ∀ g : F.G, (P.x g).map f = yb y g
  chart : ∀ v : TamePrime F, y (tau v.1) = 1 → ∀ i, f (P.η v i) = 0

def Good (S₀ S : F.Lev) (y : Arc p n) : Prop :=
  ∃ m : ℕ, ∀ (R : Type) [CommRing R] [IsLocalRing R] [Finite R] (ι : PowerSeries (ZMod p) →+* R), IsLocalHom ι →
    ∀ z : F.G → Mat n R →+ ZMod p,
      (∀ g h M, z (g * h) M = z g M + z h ((y (↑g)⁻¹).map ι * M * (y ↑g).map ι)) →
      (∀ M, ∃ V : Set F.G, IsOpen V ∧ (1 : F.G) ∈ V ∧ ∀ g h, h ∈ V → z (g * h) M = z g M) →
      (∀ g (l : R), z g (l • 1) = 0) →
      (∀ g ∈ inertiaOff F.G S₀.set, z g = 0) →
      (∀ v : TamePrime F, v.1 ∈ S.primes → v.1 ∉ S₀.primes → ∀ l : R, z (frob v.1) (l • (y ↑(frob v.1)).map ι) = 0) →
      ∃ Z : Mat n R →+ ZMod p, ∀ g M,
        z g (ι PowerSeries.X ^ m • M) = Z M - Z ((y (↑g)⁻¹).map ι * M * (y ↑g).map ι)

structure IsPt {E : PField p} {L : Dom E} {R : Type} [CommRing R] [Algebra L R] (l : L.Pt) (β : R →+* PadicAlgCl p) : Prop where
  onL : ∀ a, β (algebraMap L R a) = l.f a
  le : ∀ a, ‖β a‖ ≤ 1
  lt : ∀ a, ¬ IsUnit a → ‖β a‖ < 1

end ArtinAllFieldsProofs.EventuallyVersal
