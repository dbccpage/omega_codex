import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MeasureSystemDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SolutionDefs
import Gln.ArtinConjecture.AllFields.GaloisPoints.Defs
noncomputable section
namespace ArtinAllFields.EF.MC
open ArtinSoluble ArtinSoluble.CA IsLocalRing Gal Filter PowerSeries
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {n : ℕ} {R R' : Type}

variable (p n R) in
@[ext] structure Rep where
  t : Fin n → R
  x : 𝔾 p → Mat n R
  j : Place p → Mat n R
  δ : Place p → 𝔾 p → Fin (n + 1) → R

@[simps] def Rep.map (f : R → R') (P : Rep p n R) : Rep p n R' := ⟨f ∘ P.t, fun g => (P.x g).map f, fun w => (P.j w).map f, fun w g => f ∘ P.δ w g⟩

variable [CommRing R]
def Rep.rep (P : Rep p n R) (F : Fld E) : MatRep F.G (Fin (n + 1)) R := asHom fun g => toMat P.t (P.x g)
def Rep.dat (P : Rep p n R) (F : Fld E) : RankInduction₂.Dat F n R :=
  ⟨⟨0, fun v g => P.δ v.1.place g.1⟩, 0, fun v i => (toMat P.t (P.x (frob v.1)) - 1).charpoly.coeff i⟩
def pointData {F : Fld E} (Q : GPt F n R) : RankInduction₂.Dat F n R :=
  ⟨⟨0, fun v g i => Q.δ v.1 i g⟩, fun v => Q.η v.1, fun v i => (Q.mat (frob v.1) - 1).charpoly.coeff i⟩
def Rep.IsOneMod (P : Rep p n R) (𝔞 : Ideal R) (g : 𝔾 p) : Prop := ∀ i k, (P.x g - 1) i k ∈ 𝔞

variable [IsCNL R]

open Classical in
variable (E) in
structure IsRep (K : Subgroup (𝔾 p)) (S : Set (Place p)) (P : Rep p n R) : Prop where
  t_mem : ∀ j, P.t j ∈ maximalIdeal R
  x_mem : ∀ g ∈ K, P.IsOneMod (maximalIdeal R) g
  j_mem : ∀ w ∈ pPlaces p, ∀ i k, (P.j w - 1) i k ∈ maximalIdeal R
  mul : ∀ g ∈ K, ∀ h ∈ K, P.x (g * h) = triangularAlgebraMul P.t (P.x g) (P.x h)
  cont : ∀ i k, IsCont R fun g : K => P.x g i k
  unr : ∀ w ∉ S, ∀ g ∈ w.I ⊓ K, P.x g = 1
  flag : ∀ w ∈ pPlaces p, ∀ g ∈ K, ∃ b ∈ tri n R (w ∈ E.P),
    triangularAlgebraMul P.t (P.x g) (P.j w) = triangularAlgebraMul P.t (P.j (g • w)) b ∧ (g ∈ w.D → ∀ i, b i i = P.δ w g i)
  tors : ∀ w ∈ pPlaces p, ∀ g ∈ w.D ⊓ K, IsOfFinOrder (cl (w.D ⊓ K) .univ g) → ∀ i, P.δ w g i = 1

def Thin (P : Rep p n R) (𝔞 : Ideal R) (F : Fld E) : Prop := ∀ w ∈ pPlaces p, ∃ g : F.G, ↑g ∈ w.D ∧ F.σ g ≠ 0 ∧ P.IsOneMod 𝔞 g

section
variable {F : Fld E}
structure Meets (T Z : F.Lev) (ψ₀ : F.G → ZMod p) (F' : Fld E) (ψ : F.G → ZMod p) : Prop where
  le : F' ≤ F
  ker : ∀ g : F.G, ↑g ∈ F'.G ↔ ψ g = 0
  level : ∃ S, Mod Z S ∧ ψ ∈ S.homs (ZMod p)
  wild : ∀ w ∈ pPlaces p, ∀ g : F.G, ↑g ∈ w.D → ψ g = ψ₀ g
  ram : ∀ w ∈ tames T, ∃ g : F.G, ↑g ∈ w.I ∧ ψ g ≠ 0
  new : ∃ g ∈ inertiaOff F.G Z.set, ψ g ≠ 0

inductive Purges (keep : 𝔾 p) (N : Set (Place p)) (Φ : Fld E → Prop) : Fld E → Prop
  | done {F : Fld E} : Φ F → Purges keep N Φ F
  | step {F : Fld E} (T Z : F.Lev) (ψ₀) : Mod T Z → tames T ⊆ N → ψ₀ ∈ Z.homs (ZMod p) → (∀ h, ψ₀ ⟨keep, h⟩ = 0) →
      (∀ F' ψ, Meets T Z ψ₀ F' ψ → Purges keep N Φ F') → Purges keep N Φ F

variable (P : Rep p n R) (𝔞 : Ideal R)

structure Clean (A : Set (Place p)) (F : Fld E) : Prop where
  fixed : IsFixedField F.G
  base : F.IsBase (n + 1) A
  isRep : IsRep E F.G (pPlaces p) P
  dies : ∀ w ∈ pPlaces p, ∀ g ∈ w.D ⊓ F.G, P.IsOneMod 𝔞 g

structure IsDisc (A : Set (Place p)) (S : F.Lev) (Q : GPt F n R⟦X⟧) : Prop where
  deep : S.IsDeep
  pt : IsLocPt (.std F A) S Q
  t : ∀ j, Q.t j = .C (P.t j)
  x : ∀ g i k l, ((Q.x g).y i k - .C (P.x g i k)).coeff l ∈ 𝔞
  const : ∀ c l, ((pointData Q).co c).coeff (l + 1) ∈ 𝔞
  sum : ∀ c (e : ℕ), ∀ᶠ m in atTop, ∑ l ∈ .range m, (-1) ^ l * ((pointData Q).co c).coeff l - (P.dat F).co c ∈ maximalIdeal R ^ e

def Reached (F : Fld E) : Prop := ∃ A, Clean P 𝔞 A F ∧ ∃ (S : F.Lev) (Q : _), IsDisc P 𝔞 A S Q

def Cyclic (i : ℕ) (F : Fld E) : Prop := ∃ α ∈ (wildLev F).homs (ZMod (p ^ i)), (α = 0 ∨ Function.Surjective α) ∧
  (∀ w ∈ pPlaces p, ∀ g : F.G, ↑g ∈ w.D → α g = 0) ∧ ∀ g, α g = 0 → P.IsOneMod 𝔞 g

open Classical in
def virtualCharacter {S : F.Lev} (U : OpenSubgroup S.LevelClassGroup) (g : F.G) : ℤ := if S.toCl g ∈ U then 0 else -U.index

structure IsKer (X Q : Set (Place p)) {S : F.Lev} (U : OpenSubgroup S.LevelClassGroup) : Prop where
  cyclic : IsCyclic (S.LevelClassGroup ⧸ U.toSubgroup)
  tame : Tame X Q (QuotientGroup.mk' U.toSubgroup)

def induced (K : Fld E) (X : Set (Place p)) (Φ : ∀ F, IsInGaloisPExtension K F → Prop) : AddSubgroup (K.G → ℤ) := .closure
  {f | ∃ F h, Φ F h ∧ ∃ (S : F.Lev) (U : OpenSubgroup S.LevelClassGroup) (φ : LocallyConstant S.LevelClassGroup ℤ), Mod S S ∧ IsKer X ∅ U ∧
    f = ind K fun g => φ (S.toCl g) * virtualCharacter U g}
end

variable [Algebra ℤ_[p] R]

open Classical in
variable (E) in
def IsAlg (K : Subgroup (𝔾 p)) (e : ℕ) (P : Rep p n R) : Prop := ∀ w : Place p, ∀ g ∈ w.I ⊓ K, (w ∉ pPlaces p → P.x (g ^ p ^ e) = 1) ∧
  (w ∈ pPlaces p → ∀ i, (P.δ w g i * algebraMap ℤ_[p] R ↑(eps p g ^ ((if w ∈ E.P then 1 else -1) * (2 * i.1 - n) : ℤ))) ^ p ^ e = 1)

structure IsTuple {F : Fld E} (S : F.Lev) (P : Rep p n R) : Prop extends IsRep E F.G S.set P where
  finite : Module.Finite ℤ_[p] R
  flat : (p : R) ∈ nonZeroDivisors R
  field : IsFixedField F.G
  f1 : F.F1
  fixed : ∀ w ∈ S, w.IsFixed
  t_dvd : ∀ j, ∃ c : ℕ, P.t j ∣ (p : R) ^ c
  alg : ∃ e, IsAlg E F.G e P
  spans : ∀ L : LimitField p, ∃ c : ℕ, ∀ y : Mat n R, (p : R) ^ c • y ∈ Submodule.span R (P.x '' (F.G ⊓ L.toSubgroup ⊓ epsKer p : Subgroup _))

structure IsApprox {K : Fld E} (Q : K.Lev) (z : Rep p n R) (Q' : ℕ → K.Lev) (Z : ℕ → Rep p n R) : Prop where
  stages : Stages Q Q'
  tuple : ∀ᶠ m in NatHyperfilter, IsTuple (Q' m) (Z m)
  alg : ∃ e, ∀ᶠ m in NatHyperfilter, IsAlg E K.G e (Z m)
  t : ∀ m, (Z m).t = z.t
  x : ∀ s, ofSeq p s ∈ K.G → ∀ e : ℕ, ∀ᶠ m in NatHyperfilter, ∀ i k, (Z m).x (ofAbsGaloisRat p (s m)) i k - z.x (ofSeq p s) i k ∈ maximalIdeal R ^ e
  j : ∀ w ∈ pPlaces p, w ∈ Set.range (Place.ofQ p) → ∀ e : ℕ, ∀ᶠ m in NatHyperfilter, ∀ i k, (Z m).j w i k - z.j w i k ∈ maximalIdeal R ^ e

structure IsFamily {K : Fld E} (Q : K.Lev) (P : Rep p n R) : Prop extends IsRep E K.G Q.set P where
  res : ∀ r : R, ∃ a : ℤ, r - a ∈ maximalIdeal R
  thin : ∀ r : R, (∀ 𝔞 (e : ℕ), maximalIdeal R ^ e ≤ 𝔞 → Thin P 𝔞 K → r ∈ 𝔞) → r = 0
  dense : ∀ r ≠ (0 : R), ∃ (O : Type) (_ : CommRing O) (_ : IsDomain O) (_ : IsDiscreteValuationRing O) (_ : IsCNL O) (_ : Algebra ℤ_[p] O)
    (z : R →ₐ[ℤ_[p]] O), IsLocalHom z ∧ z r ≠ 0 ∧ ∃ (Q' : _) (Z : ℕ → Rep p n R), IsApprox Q (P.map z) Q' fun m => (Z m).map z

end ArtinAllFields.EF.MC
