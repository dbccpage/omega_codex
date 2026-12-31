import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.Defs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Lines.AuxiliaryPrimesDefs
namespace ArtinSoluble.System
open Iwasawa
variable {p : ℕ} [Fact p.Prime] (K : Subgroup (𝔾 p)) {A B ι : Type} [CommRing A] [CommRing B]

def IsRichPrimeClass (𝒞 : Marked p → Prop) : Prop := ∃ T, IsLevel K T ∧
  Aux.Rich K {a | ∀ q : Marked p, q.IsDeep K → q.w.D ≤ K → q.w ∉ T → a⁻¹ * q.φ ∈ ramKer K T → 𝒞 q}

def IsFree (T : Set (Place p)) (Q : ι → Marked p) : Prop :=
  IsFreeFamily p (Sum.elim (fun i => cl K T (Q i).τ) fun i => cl K T (Q i).φ)

variable {K} (θ : System K A) (S : Set (Place p)) (Q : ι → Marked p) (f : Iwasawa A (Cl K S) →+* B)

structure KuriharaRichHypotheses : Prop where
  odd : p ≠ 2
  complex : TotallyComplex K
  normRel : θ.NormRel S
  rich : IsRichPrimeClass K fun q => IsUnit (f (θ.euler S q.w q.φ))

structure Through : Prop extends θ.KuriharaRichHypotheses S f where
  deep : ∀ i, (Q i).IsDeep K
  notMem : ∀ i, (Q i).w ∉ S
  inj : ∀ i j, ∀ g ∈ K, g • (Q i).w = (Q j).w → i = j
  root : ∀ i, f (θ.euler S (Q i).w (Q i).φ) = 0
  simple : ∀ i, IsUnit (f (θ.cofactor S (Q i)))

variable {S} in
structure IsArc {T : Set (Place p)} (h : S ⊆ T) (F : Iwasawa A (Cl K T) →+* PowerSeries B) (x y : ι → B) :
    Prop where
  const : ∀ r, PowerSeries.constantCoeff (F r) = f (lower K A h r)
  alg : ∀ a, F (algebraMap A _ a) = PowerSeries.C (f (algebraMap A _ a))
  tau : ∀ i, PowerSeries.coeff 1 (F (of A (cl K T (Q i).τ))) = f (of A (cl K S (Q i).τ)) * x i
  phi : ∀ i, PowerSeries.coeff 1 (F (of A (cl K T (Q i).φ))) = -(f (of A (cl K S (Q i).φ)) * y i)

end ArtinSoluble.System
