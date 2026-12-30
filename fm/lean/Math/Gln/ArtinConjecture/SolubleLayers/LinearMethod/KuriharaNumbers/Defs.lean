import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Coefficients.Maps
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.Hypotheses
noncomputable section
namespace ArtinSoluble.L.KuriharaNumbers
open Function
variable {p : ℕ} [Fact p.Prime] {B : Base p} {L L' : LimitField p} [B.Over L.toSubgroup] [B.Over L'.toSubgroup]
  {Λ R R' ι κ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [CommRing R] [CommRing R']
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable (L) in
@[ext] structure KuriharaLevel where
  S : Set (Place p)
  level : IsLevel L.toSubgroup S

instance (T : KuriharaLevel L) : Fact (IsLevel L.toSubgroup T.S) := ⟨T.level⟩

instance : SemilatticeSup (KuriharaLevel L) where
  __ := PartialOrder.lift KuriharaLevel.S fun _ _ => KuriharaLevel.ext
  sup a b := ⟨a.S ∪ b.S, a.level.union b.level.1⟩
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ := Set.union_subset

@[simps] def KuriharaLevel.res (T : KuriharaLevel L) (h : L' ≤ L) : KuriharaLevel L' := ⟨T.S, T.level.mono h⟩

variable (B Λ) in
abbrev Rg (T : KuriharaLevel L) : Type := (Fam.edge B L T.S).𝔸 Λ

abbrev lower {S T : KuriharaLevel L} (h : S ≤ T) : Rg B Λ T →+* Rg B Λ S := Fam.down B le_rfl (show S.S ⊆ T.S from h) (.id Λ)

abbrev norm (T : KuriharaLevel L) (h : L' ≤ L) : Rg B Λ (T.res h) →+* Rg B Λ T := Fam.down B h (show T.S ⊆ (T.res h).S from subset_rfl) (.id Λ)

variable (B L Λ R) in
structure BoundaryTwist where
  T : KuriharaLevel L
  f : Rg B Λ T →+* R

namespace BoundaryTwist
variable (x : BoundaryTwist B L Λ R) (η : 𝔾 p → R)

def iwasawaTwist : Iwasawa Λ (Cl L.toSubgroup x.T.S) →+* R := x.f.comp (algebraMap _ _)
def coef : Λ →+* R := x.iwasawaTwist.comp (algebraMap _ _)
def ch (g : 𝔾 p) : R := x.iwasawaTwist (Iwasawa.of Λ (cl L x.T.S g))
abbrev map (j : R →+* R') : BoundaryTwist B L Λ R' := ⟨x.T, j.comp x.f⟩
abbrev raise {T : KuriharaLevel L} (h : x.T ≤ T) : BoundaryTwist B L Λ R := ⟨T, x.f.comp (lower h)⟩
abbrev res (h : L' ≤ L) : BoundaryTwist B L' Λ R := ⟨x.T.res h, x.f.comp (norm x.T h)⟩

def _root_.ArtinSoluble.L.KuriharaNumbers.KuriharaLevel.IsFin (T : KuriharaLevel L) (η : 𝔾 p → R) : Prop :=
  ∃ (ν : Cl L.toSubgroup T.S →* R) (k : ℕ), ν ^ p ^ k = 1 ∧ ∀ g ∈ L, ν (cl L T.S g) = η g

structure IsMul (f : Rg B Λ x.T →+* R) : Prop where
  ch : ∀ g ∈ L, BoundaryTwist.ch ⟨x.T, f⟩ g = x.ch g * η g
  pow : ∃ (k : ℕ) (h : (Fam.edge B L x.T.S).IsHom (Fam.edge B L x.T.S) (.id _ ^ p ^ k)),
    ∀ a, f (Edge.map h (.id Λ) a) = x.f (Edge.map h (.id Λ) a)

abbrev mul : BoundaryTwist B L Λ R := ⟨x.T, @Classical.epsilon _ ⟨x.f⟩ (x.IsMul η)⟩

structure IsArc (F : BoundaryTwist B L Λ (PowerSeries R)) (Q : ι → Marked p) (a b : ι → R) : Prop where
  le : x.T ≤ F.T
  mem : ∀ i, (Q i).w ∈ F.T.S
  const : ∀ r, (F.f r).constantCoeff = x.f (lower le r)
  arc : System.IsArc Q x.iwasawaTwist le F.iwasawaTwist a b

end BoundaryTwist

variable (B) in
def IsTame (T : KuriharaLevel L) (Q : ι → Marked p) : Prop := ∃ F : Cl L.toSubgroup T.S →ₜ* Multiplicative (ι ⊕ ι → ℤ_[p]),
  (∀ w ∈ pPlaces p, ∀ g ∈ w.D, g ∈ L → F (cl L T.S g) = 1) ∧
    ∀ i, F (cl L T.S (Q i).τ) = .ofAdd (Pi.single (.inl i) 1) ∧ F (cl L T.S (Q i).φ) = .ofAdd (Pi.single (.inr i) 1)

variable (B L Λ) in
structure Sys where
  meas : ∀ T : KuriharaLevel L, Rg B Λ T
  H : Place p → Polynomial Λ

namespace Sys
variable (θ : Sys B L Λ) (x : BoundaryTwist B L Λ R) (Q : ι → Marked p)

@[simps] def base : System L.toSubgroup Λ := ⟨0, θ.H⟩

def val : R := x.f (θ.meas x.T)

def eul (Z : Set (Place p)) : R := x.iwasawaTwist (θ.base.eul x.T.S Z)

def cof (q : Marked p) : R := x.iwasawaTwist (θ.base.cofactor x.T.S q)

structure NormRel (S : Set (Place p)) : Prop where
  level : IsLevel L.toSubgroup S
  H_smul : ∀ w ∉ S, ∀ g ∈ L, θ.H (g • w) = θ.H w
  lower_eq : ∀ (T T' : KuriharaLevel L) (h : T ≤ T'), S ⊆ T.S → ∀ w ∉ T.S, T'.S = T.S ∪ w.prime L → ∀ φ, w.IsFrob L φ →
    lower h (θ.meas T') = algebraMap _ _ (θ.base.euler T.S w φ) * θ.meas T

structure Through : Prop where
  norm : θ.NormRel x.T.S
  base : θ.base.Through x.T.S Q x.iwasawaTwist

def IsKurihara₂ (D : Finset ι → R) : Prop := ∀ (T : KuriharaLevel L) (h : x.T ≤ T), (∀ i, (Q i).w ∈ T.S) →
  Expansion.HasExpansion (x.raise h).f (θ.meas T) (fun i => algebraMap _ _ (Iwasawa.of Λ (cl L T.S (Q i).τ) - 1))
    (fun i => algebraMap _ _ (θ.base.euler T.S (Q i).w (Q i).φ))
    fun J => θ.eul x (T.S \ (x.T.S ∪ ⋃ i, (Q i).w.prime L)) * ((∏ i ∈ J, θ.cof x (Q i)) * D J)

def kurihara₂ : Finset ι → R := Classical.epsilon (θ.IsKurihara₂ x Q)

def poly (J : Finset ι) : R := Ring.inverse (θ.val x) * θ.kurihara₂ x Q J

end Sys
end ArtinSoluble.L.KuriharaNumbers
