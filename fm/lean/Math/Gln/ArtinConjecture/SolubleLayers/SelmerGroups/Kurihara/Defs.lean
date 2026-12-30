import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Defs
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra
import Gln.ArtinConjecture.SolubleLayers.Algebra.Measures.Expansion
noncomputable section
namespace ArtinSoluble
open Polynomial
variable {p : ℕ} {K : Subgroup (𝔾 p)} {A A' B ι : Type} [CommRing A] [CommRing A'] [CommRing B]

structure System (K : Subgroup (𝔾 p)) (A : Type) [CommRing A] where
  meas : ∀ T : Set (Place p), Iwasawa A (Cl K T)
  H : Place p → A[X]

namespace System

variable (K A) in
abbrev lower {S T : Set (Place p)} (h : S ⊆ T) : Iwasawa A (Cl K T) →ₐ[A] Iwasawa A (Cl K S) :=
  Iwasawa.push A (Cl.map le_rfl h)

variable (θ : System K A) (S : Set (Place p))

@[simps] def map (j : A →+* A') : System K A' :=
  ⟨fun T => Iwasawa.mapCoeff _ j (θ.meas T), fun w => (θ.H w).map j⟩

def euler (w : Place p) (φ : 𝔾 p) : Iwasawa A (Cl K S) := aeval (Iwasawa.of A (cl K S φ)) (θ.H w)

def eul (Z : Set (Place p)) : Iwasawa A (Cl K S) :=
  ∏ᶠ (v : MulAction.orbitRel.Quotient K (Place p)) (_ : v.out ∈ Z),
    θ.euler S v.out (Classical.epsilon (v.out.IsFrob K))

def cofactor (q : Marked p) : Iwasawa A (Cl K S) :=
  aeval (Iwasawa.of A (cl K S q.φ)) (-X * derivative (θ.H q.w))

structure NormRel : Prop where
  level : IsLevel K S
  H_smul : ∀ w ∉ S, ∀ g ∈ K, θ.H (g • w) = θ.H w
  lower_eq : ∀ T, IsLevel K T → S ⊆ T → ∀ w ∉ T, ∀ φ, w.IsFrob K φ →
    lower K A Set.subset_union_left (θ.meas (T ∪ w.prime K)) = θ.euler T w φ * θ.meas T

variable [Fintype ι] [DecidableEq ι] (Q : ι → Marked p) (f : Iwasawa A (Cl K S) →+* B)

def IsKurihara (D : Finset ι → B) : Prop :=
  ∀ (T : Set (Place p)) (h : S ⊆ T), IsLevel K T → (∀ i, (Q i).w ∈ T) →
    Expansion.HasExpansion (f.comp (lower K A h).toRingHom) (θ.meas T)
      (fun i => Iwasawa.of A (cl K T (Q i).τ) - 1) (fun i => θ.euler T (Q i).w (Q i).φ)
      fun J => f (θ.eul S (T \ (S ∪ ⋃ i, (Q i).w.prime K))) * ((∏ i ∈ J, f (θ.cofactor S (Q i))) * D J)

open Classical in
def kurihara : Finset ι → B := if h : ∃ D, θ.IsKurihara S Q f D then h.choose else 0

end System
end ArtinSoluble
