import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.MeasureHypotheses
import Gln.ArtinConjecture.SolubleLayers.Lagrangians.Identities
noncomputable section
namespace ArtinSoluble.G
open R Iwasawa
variable {p : ℕ} [Fact p.Prime] (D : Setting p)

inductive Reached : LimitField p → Prop
  | K : Reached D.K
  | Kω : Reached D.Kω
  | step {L L' : LimitField p} : Reached L → IsGaloisExt L.toSubgroup L' → L'.toSubgroup.relIndex L = p → ¬ L' ≤ D.K1 → Reached L'

structure IsFld (L : LimitField p) : Prop where
  reached : Reached D L
  conj_mem : ∀ g ∈ L, D.c * g * D.c⁻¹ ∈ L

def Inert (L : LimitField p) (w : Place p) : Prop := D.c • w ∈ w.prime L

def rk (L : LimitField p) : ℕ := p * L.toSubgroup.relIndex D.E.E

def deg (L L' : LimitField p) (w : Place p) : ℕ := L'.toSubgroup.relIndex (w.D ⊓ L)

structure RealExt (L L' : LimitField p) : Prop where
  le : L' ≤ L
  comm : ∀ g ∈ L, ∀ h ∈ L, g * h * g⁻¹ * h⁻¹ ∈ L'
  pPow : ∃ k, L'.toSubgroup.relIndex L = p ^ k
  real : ∀ g ∈ L, D.c * g * D.c⁻¹ * g⁻¹ ∈ L'

structure DeepLevel (L : LimitField p) (S : Set (Place p)) : Prop where
  level : IsLevel L S
  R_subset : D.R ⊆ S
  cStable : D.CStable S
  deep : ∀ w ∈ S, w ∉ pPlaces p → w.IsDeep L

variable {D}

structure Measures (X : Slice D) where
  Θ : Bool → Bool → ∀ (L : LimitField p) (S : Set (Place p)), Iwasawa X.Λ (Cl L.toSubgroup S)
  H : LimitField p → Place p → Polynomial X.Λ

def Measures.sys {X : Slice D} (M : Measures X) (t b : Bool) (L : LimitField p) (h : L ≤ D.K) : System L.toSubgroup X.Λ :=
  ⟨M.Θ t b L, fun w => D.eulerPoly b (D.someFrob L h w) (M.H L w)⟩

structure Imports (X : Slice D) extends Measures X where
  laws : X.Laws
  Θ_K : ∀ t b, Θ t b D.K = X.Θ t b
  H_K : H D.K = X.H
  Θ_layer : ∀ t (L : D.Layer), L.Safe → Θ t false L.U = X.ΘL t L
  H_layer : ∀ L : D.Layer, L.Safe → H L.U = X.HL L
  roots : ∀ L, Reached D L → ∀ w ∉ D.pR, ∀ (B : Type) [Field B] (j : X.Λ →+* B) (α : ZMod p → B), Function.Injective j →
    (X.H w).map j = ∏ i, (1 - .C (α i) * .X) → (H L w).map j = ∏ i, (1 - .C (α i ^ (w.resDeg L / w.resDeg D.K)) * .X)
  normRel : ∀ t L h, Reached D L → (toMeasures.sys t false L h).NormRel D.pR
  conj : ∀ t L, Reached D L → ∀ g ∈ D.K, ∀ (hg : ∀ x ∈ L.toSubgroup, g * x * g⁻¹ ∈ L.toSubgroup) (S S' : Set (Place p))
    (hS : ∀ w, g • w ∈ S' ↔ w ∈ S), IsLevel L S → D.R ⊆ S →
    push X.Λ (Cl.conj g hg fun w => (hS w).1) (Θ t false L S) = Θ t false L S'
  artin : ∀ t L L' (h : L' ≤ L), Reached D L → Reached D L' → ∀ S [IsFiniteZpModule p (Cl L.toSubgroup S)], IsLevel L S → D.R ⊆ S →
    ∀ (B : Type) [CommRing B] [IsDomain B] (j : X.Λ →+* B) (J : Ideal B) [IsAdicComplete J B] (hp : (p : B) ∈ J)
      (σ : Type) [Fintype σ] (η : σ → Cl L.toSubgroup S →* Bˣ) (hη : ∀ i, AdicCont J (η i)),
    Function.Injective j → Function.Injective η → Fintype.card σ = L'.toSubgroup.relIndex L → (∀ i, ∀ g ∈ L', η i (cl L S g) = 1) →
    mapCoeff _ j (push X.Λ (Cl.map (K := L.toSubgroup) (L := L'.toSubgroup) h (subset_refl S)) (Θ t false L' S)) =
      ∏ i, Iwasawa.twist J hp (η i) (hη i) (mapCoeff _ j (Θ t false L S))
  fe : ∀ t L (hL : IsFld D L) S (hS : ∀ w, D.c • w ∈ S → w ∈ S), DeepLevel D L S →
    Associated (Θ t false L S) (push X.Λ (Cl.conj (K := L.toSubgroup) (L := L.toSubgroup) D.c hL.conj_mem hS)⁻¹ (Θ t false L S))
  sign : ∀ t b S (q : D.Probe), DeepLevel D D.K S → q.w ∈ S → (∀ w ∈ S, Inert D D.K w → w ∈ q.w.prime D.K) →
    push X.Λ (D.classGroupToMinusQuotient S) (X.Θ t b S) = 0
  ident : ∀ L L' (h : RealExt D L L') (hK : L' ≤ D.K), IsFld D L → IsFld D L' →
    ∀ k, 1 ≤ k → (∀ g ∈ L', (p : ℤ_[p]) ^ k ∣ eps p g - 1) →
    ∀ S [IsFiniteZpModule p (Tor L.toSubgroup D.c S)], DeepLevel D L S → (∀ w ∈ S, ¬ Inert D L w) → UnramOutside L L' S →
    (∀ w ∈ S, w ∉ pPlaces p → ∃ g : L.toSubgroup, ↑g ∈ w.D ∧ toTor L.toSubgroup D.c S g ≠ 1) →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Q : ι → Marked p),
    (∀ i, (Q i).IsDeep L' ∧ (Q i).w.I ≤ L' ∧ (Q i).w.Split L L') →
    (∀ i, ∃ q : D.Probe, ∃ g ∈ L', (g • Q i).w = q.w ∧ (g • Q i).φ = q.φ ^ deg D.K L' q.w) →
    (∀ i j, (Q j).w ∈ (Q i).w.prime L' → i = j) → (∀ g ∈ L, ∀ i, ∃ j, ∃ x ∈ L', x • g • Q i = Q j) →
    ∀ Dn : Bool → Finset ι → Localization.AtPrime (X.gaussPrime (Tor L.toSubgroup D.c S)),
    (∀ t, (toMeasures.sys t false L' hK).IsKurihara S Q ((algebraMap (Iwasawa X.Λ (Tor L.toSubgroup D.c S)) _).comp
      (push X.Λ ((Tor.ofCl L.toSubgroup D.c S).comp (Cl.map (L := L'.toSubgroup) h.le (subset_refl S)))).toRingHom) (Dn t)) →
    (∀ t, IsUnit (Dn t ∅)) →
    T.HasMatrices (p ^ k) (rk D L') {e | ∃ g ∈ L, ∀ i, g • (Q i).w ∈ (Q (e i)).w.prime L'} (IsLocalRing.maximalIdeal _) (Dn false) (Dn true)

end ArtinSoluble.G
