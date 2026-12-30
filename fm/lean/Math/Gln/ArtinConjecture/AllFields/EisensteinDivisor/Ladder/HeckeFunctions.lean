import Gln.ArtinConjecture.AllFields.Complexes.Statement
noncomputable section
namespace ArtinAllFields
open ArtinSoluble Iwasawa Polynomial Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O R : Type} [CommRing O] [PComplete p O] [CommRing R]
  {N : ℕ} {S : F.Lev}

inductive HVar (p N : ℕ) : Type
  | hecke (w : Place p) (i : ℕ)
  | sym (w : Place p) (g : 𝔾 p) (i : ℕ)

def HVar.place : HVar p N → Place p
  | .hecke w _ | .sym w _ _ => w

def HVar.Ok (S : F.Lev) : HVar p N → Prop
  | .hecke w _ => w ∉ S
  | .sym w g _ => w ∈ S ∧ g ∈ w.D ⊓ F.G

def Fld.Lev.locPoly (S : F.Lev) (x : Pt O (S.Tor N) R) (w : Place p) (g : 𝔾 p) : R[X] :=
  ∏ k, (1 - Polynomial.C (x.chr (S.emb k (S.loc w g)) : R) * Polynomial.X)

def Theory.heckeVariableValue [IsLocalRing R] (Th : Theory E O) (x : Pt O (S.Tor N) R) : HVar p N → R
  | .hecke w i => (Th.hecke x (F.prime w)).coeff i
  | .sym w g i => (S.locPoly x w g).coeff i

structure Theory.IsSubst [IsLocalRing R] (Th : Theory E O) (x : Pt O (S.Tor N) R) {r : ℕ} (w : Fin r → Place p)
    (i : Fin r → ℕ) (φ : MvPowerSeries (Fin r) ℤ_[p] →+* R) : Prop where
  notMem : ∀ k, w k ∉ S
  var : ∀ k, φ (.X k) = (Th.hecke x (F.prime (w k)) - (1 - Polynomial.X) ^ N).coeff (i k)
  eis : ∀ f, ∃ a, φ f - x a ∈ (S.eis O N).map x

structure Fld.Lev.IsAxis (S : F.Lev) (γ : S.LevelClassGroup →ₜ* Multiplicative ℤ_[p]) : Prop where
  surj : Function.Surjective γ
  zeta : ¬ (p : Iwasawa ℤ_[p] (Multiplicative ℤ_[p])) ∣ push ℤ_[p] γ S.zeta

def Pt.along {Γ Δ : Type} [CommGroup Γ] [TopologicalSpace Γ] [CommGroup Δ] [TopologicalSpace Δ]
    (z : Pt O ((Γ × Δ) × Multiplicative ℤ_[p]) R) (γ : Δ →ₜ* Multiplicative ℤ_[p]) : Pt O (Γ × Δ) R :=
  z.pull ((ContinuousMonoidHom.id _).prod (γ.comp (.snd _ _)))

def Pt.fin {Γ Δ : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommGroup Δ] [TopologicalSpace Δ]
    [IsFiniteZpModule p Δ] (x : Pt O Γ R) (U : OpenSubgroup Δ) : Pt O (Γ × Δ) (MonoidAlgebra R (Δ ⧸ U.toSubgroup)) :=
  (x.germ Δ).map (proj U).toRingHom

namespace Fld.Lev.BoundedMeasures
variable {𝔰 : Ideal (S.𝔸 O N)} (θ : S.BoundedMeasures 𝔰) {T : F.Lev} (γ : T.LevelClassGroup →ₜ* Multiplicative ℤ_[p])

structure IsWeierstrassPolynomial (y : Pt O (S.Tor N × T.LevelClassGroup) R) (W : R[X]) : Prop where
  monic : W.Monic
  dvd_iff : ∀ P : R[X], W ∣ P ↔ ∀ {R' : Type} [CommRing R'] (g : R →+* R')
    (z : Pt O ((S.Tor N × T.LevelClassGroup) × Multiplicative ℤ_[p]) R'), z.fst = y.map g → S.Over 𝔰 z.fst.fst →
      θ.val T (z.along γ) = 0 → P.eval₂ g (z.snd.chr (.ofAdd 1) : R') = 0

def weier (y : Pt O (S.Tor N × T.LevelClassGroup) R) : R[X] := Classical.epsilon (θ.IsWeierstrassPolynomial γ y)
end Fld.Lev.BoundedMeasures

def Theory.Adm [IsLocalRing R] (Th : Theory E O) (x : Pt O (S.Tor N) R) (V : Set (Place p)) : Subring R :=
  Subring.closure <|
    {f | ∃ v : HVar p N, v.Ok S ∧ (v.place ∈ pPlaces p → v.place ∈ V) ∧ f = Th.heckeVariableValue x v} ∪
    {f | ∃ (r : ℕ) (w : Fin r → Place p) (i : Fin r → ℕ) (φ : _), Th.IsSubst x w i φ ∧ f ∈ φ.range} ∪
    {f | ∃ (θ : S.BoundedMeasures x.centre) (γ : _) (U : OpenSubgroup S.LevelClassGroup) (i : ℕ) (c : _), Th.IsKatz θ ∧ S.IsAxis γ ∧
      CommGroup.torsion S.LevelClassGroup ≤ U.toSubgroup ∧ f = ((θ.weier γ (x.fin U)).coeff i).coeff c}

end ArtinAllFields
