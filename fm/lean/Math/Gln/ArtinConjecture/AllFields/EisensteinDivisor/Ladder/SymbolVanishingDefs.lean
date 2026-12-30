import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Statement
import Gln.ArtinConjecture.AllFields.BaseChange.Main.Statement
import Gln.ArtinConjecture.AllFields.BaseChange.Main.Defs
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Basic
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.HeckeFunctions
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.FlagDefs
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.AuxiliarySteps
noncomputable section
namespace ArtinAllFields.EisensteinLadder
open ArtinSoluble Gal Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O R : Type} [CommRing O] [IsCoef p O] [CommRing R]
  [IsLocalRing R] {n : ℕ} {S : F.Lev} (Th : Theory E O)

structure IsChainPt (𝔰 : Ideal (S.𝔸 O (n + 1))) : Prop where
  f1 : F.F1
  deep : S.IsDeep
  large : S.Large
  seed : S.IsSeedPt 𝔰
  chain : S.IsChain (S.ratios 𝔰)

def IsSheet (x : Pt O (S.Tor (n + 1)) R) : Prop :=
  ∃ (B : Type) (_ : CommRing B) (_ : IsLocalRing B) (x₀ : Pt O (S.Tor (n + 1)) B) (π : B →+* R),
    S.IsChart x₀ ∧ Function.Surjective π ∧ RingHom.ker π = Th.sheet x₀ ∧ x = x₀.map π

def locChr (x : Pt O (S.Tor (n + 1)) R) (v : F.Prime) (i : Fin (n + 1)) (g : F.G) : R := x.chr (S.emb i (S.loc v.place g))

structure IsGeneric {Ω : Type} [Field Ω] (x : Pt O (S.Tor (n + 1)) R) (ι : R →+* Ω) (ρ : F.G →* Mat n Ω) : Prop where
  spans : Submodule.span Ω (Set.range ρ) = ⊤
  ker : ∀ g : F.G, ↑g ∈ pKer S → ρ g = 1
  hecke : ∀ w ∉ S, ∀ φ : F.G, w.IsFrob F.G φ → (ρ φ).charpolyRev = (Th.hecke x (F.prime w)).map ι
  loc : ∀ w ∈ S, ∀ g : F.G, ↑g ∈ w.D → (ρ g).charpolyRev = (S.locPoly x w g).map ι
  flag : ∀ v : F.Prime, Wild v → HasFlag (fun g : Dec v => ρ g) fun i g => ι (locChr x v (side (up v) i) g)

def GalAt (𝔰 : Ideal (S.𝔸 O (n + 1))) : Prop :=
  ∃ (R Ω : Type) (_ : CommRing R) (_ : IsLocalRing R) (_ : Field Ω) (x : Pt O (S.Tor (n + 1)) R) (ι : R →+* Ω)
    (ρ : F.G →* Mat n Ω), IsSheet Th x ∧ x.centre = 𝔰 ∧ Function.Injective ι ∧ IsGeneric Th x ι ρ

structure IsOrderRepresentation (x : Pt O (S.Tor (n + 1)) R) (t : Fin n → R) (y : F.G → Mat n R) : Prop where
  mul : ∀ g h, y (g * h) = triangularAlgebraMul t (y g) (y h)
  ker : ∀ g : F.G, ↑g ∈ pKer S → y g = 1
  t_eq : ∀ j, Ideal.span {t j} = (S.famIdeal O fun _ => Finset.Ici j.succ).map x
  spans : Submodule.span R (Set.range y) = ⊤
  diag : ∀ g i, y g i i - x.chr (S.glob i (S.toCl g)) ∈ Ideal.span (Set.range t)
  hecke : ∀ w ∉ S, ∀ φ : F.G, w.IsFrob F.G φ → (toMat t (y φ)).charpolyRev = Th.hecke x (F.prime w)
  loc : ∀ w ∈ S, ∀ g : F.G, ↑g ∈ w.D → (toMat t (y g)).charpolyRev = S.locPoly x w g
  flag : ∀ v : F.Prime, Wild v → HasFlag (fun g : Dec v => Ot.of t (y g)) fun i g => locChr x v (side (up v) i) g
  cont : ∀ {R' : Type} [CommRing R'] (f : R →+* R') (k : ℕ), S.eis O _ ^ k ≤ RingHom.ker (x.map f) →
    letI := (x.map f).toAlgebra; ∀ i l, IsCont (S.𝔸 O (n + 1)) fun g => f (y g i l)

def PartA (n : ℕ) : Prop := ∀ {F : Fld E} {S : F.Lev} {𝔰 : Ideal (S.𝔸 O (n + 1))}, IsChainPt 𝔰 → GalAt Th 𝔰

variable (O F n) in
structure Sd : Type 1 where
  {B : Type}
  [ring : CommRing B]
  [cnl : CA.IsCNL B]
  [dom : IsDomain B]
  [char : CharP B p]
  ι : O →+* B
  χ : Fin (n + 1) → F.G →* Bˣ
  one : ∀ i g, (χ i g : B) - 1 ∈ maximalIdeal B
attribute [instance] Sd.ring Sd.cnl Sd.dom Sd.char

namespace Sd
variable (z : Sd F O n) (S)
def pt : Ideal (S.𝔸 O (n + 1)) := RingHom.ker (Pt.ofChr z.ι (S.sum z.χ))
@[reducible] def res (h : F' ≤ F) : Sd F' O n := ⟨z.ι, fun i => (z.χ i).comp (Fld.res h).toMonoidHom, fun i _ => z.one i _⟩
structure IsAt : Prop extends IsChainPt (z.pt S) where
  has : ∀ i, S.Has (z.χ i)
def InCharts : Prop := ∀ w : Place p, w.IsDeep F.G → ∃ φ : F.G, w.IsFrob F.G φ ∧ ∀ (j : Fin n) (τ : F.G), ↑τ ∈ w.I →
  ∃ c ∈ maximalIdeal z.B, ((z.χ j.castSucc / z.χ j.succ) τ : z.B) - 1 = c * ((z.χ j.castSucc / z.χ j.succ) φ - 1)

structure GoodStep (η : F.Prime → 𝔾 p → ZMod p) (T : F.Lev) (T' : F'.Lev) (ψ : F.G → ZMod p) : Prop where
  le : S ≤ T
  has : T.HasStep T' ψ
  kind : ∀ v ∈ S.primes, ∀ g ∈ Dec v, ψ g = η v g
  fresh : ψ ∉ S.homs (ZMod p)
  below : z.IsAt T
  transverse : T.IsTransverse (T.ratios (z.pt T)) ψ
  above : (z.res has.step.le).IsAt T'
end Sd

structure Spreads (Q : ∀ {F : Fld E} (S : F.Lev), Ideal (S.𝔸 O (n + 1)) → Prop) : Prop where
  near : ∀ {F : Fld E} {S : F.Lev} {𝔰 𝔱 : Ideal (S.𝔸 O (n + 1))}, IsChainPt 𝔰 → IsChainPt 𝔱 → 𝔱 ≤ 𝔰 → (Q S 𝔰 ↔ Q S 𝔱)
  level : ∀ {F : Fld E} {S T : F.Lev} (z : Sd F O n), S ≤ T → z.IsAt S → z.IsAt T → Q T (z.pt T) → Q S (z.pt S)
  step : ∀ {F : Fld E} {S : F.Lev} (z : Sd F O n) (η : F.Prime → 𝔾 p → ZMod p), z.IsAt S →
    (∀ v ∈ S.primes, IsLocClass F v.place (η v)) →
    (∀ {F' : Fld E} (T : F.Lev) (T' : F'.Lev) (ψ) (h : z.GoodStep S η T T' ψ), Q T' ((z.res h.has.step.le).pt T')) → Q S (z.pt S)

end ArtinAllFields.EisensteinLadder
