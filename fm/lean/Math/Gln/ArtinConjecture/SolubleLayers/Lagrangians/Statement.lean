import Gln.ArtinConjecture.SolubleLayers.Lagrangians.Identities
import Gln.ArtinConjecture.SolubleLayers.Lagrangians.UnitBall
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Family
noncomputable section
namespace ArtinSoluble.T
open Filter Ultra Z
variable {p : ℕ} [Fact p.Prime]

variable (p) in
abbrev UltrapowerIntegers : Type := Ball (Ultra ℂ_[p])

def OverReal (K : Subgroup (𝔾 p)) (c σ : 𝔾 p) : Prop := c⁻¹ * (σ⁻¹ * complexConjugation p * σ) ∈ K

structure Setting (B : Base p) (ι Γ : Type) [CommGroup Γ] [TopologicalSpace Γ] where
  seven_le : 7 ≤ p
  two_split : ∀ v : QPlace, v.char = 2 → v.D ≤ B.E.toSubgroup
  m : ℕ
  one_le : 1 ≤ m
  K : LimitField p
  le_E : ∀ g ∈ K, toAbsoluteGalois p g ∈ B.E
  mu : ∀ g ∈ K, (p : ℤ_[p]) ^ m ∣ ArtinSoluble.eps p g - 1
  c : 𝔾 p
  conj_mem : ∀ g ∈ K, c * g * c⁻¹ ∈ K
  sq : c * c ∈ K
  not_mem : toAbsoluteGalois p c ∉ B.E
  eps_c : (p : ℤ_[p]) ^ m ∣ ArtinSoluble.eps p c + 1
  r₂ : 8 ∣ Nat.card {σ : 𝔾 p ⧸ K.toSubgroup // ¬ OverReal K c σ.out}
  half : K.toSubgroup →ₜ* ℤ_[p]ˣ
  half_sq : ∀ g, half g ^ 2 = ArtinSoluble.eps p g
  half_one : ∀ g, (p : ℤ_[p]) ∣ half g - 1
  S : Set (Place p)
  level : IsLevel K S
  split : ∀ w ∈ S, c • w ∈ S ∧ ¬ Inert K c w
  q : ι → Marked p
  deep : ∀ i, (q i).IsDeep K
  inert : ∀ i, Inert K c (q i).w
  distinct : ∀ i j, (q i).w ∈ (q j).w.prime K → i = j
  zpFinite : IsFiniteZpModule p Γ
  torsionFree : IsMulTorsionFree Γ
  γ : K.toSubgroup →ₜ* Γ
  surj : Function.Surjective γ
  anti : ∀ g h : K.toSubgroup, (h : 𝔾 p) = c * g * c⁻¹ → γ h = (γ g)⁻¹
  unr : UnrOut (S ∪ ⋃ i, (q i).w.prime K) γ
  free : IsFreeFamily p fun i => γ ⟨(q i).τ, (deep i).isTau.1.2⟩

namespace Setting
variable {B : Base p} {ι Γ A : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CommRing A]
  (X : Setting B ι Γ)
def r : ℕ := p * (X.K.toSubgroup.index / 2)
def τ (i : ι) : Γ := X.γ ⟨(X.q i).τ, (X.deep i).isTau.1.2⟩
def ker (J : Finset ι) : Subgroup Γ := (Subgroup.closure (X.τ '' (↑J)ᶜ)).topologicalClosure
abbrev Tor (J : Finset ι) : Type := Γ ⧸ X.ker J
def tautologicalCharacter (J : Finset ι) : X.K.toSubgroup →ₜ* X.Tor J :=
  ContinuousMonoidHom.comp ⟨QuotientGroup.mk' _, continuous_quot_mk⟩ X.γ
def down (J : Finset ι) : X.Tor J →ₜ* X.Tor ∅ :=
  ⟨QuotientGroup.map _ _ (.id Γ) (Subgroup.topologicalClosure_mono (Subgroup.closure_mono (Set.image_mono (by simp)))),
    continuous_quot_lift _ continuous_quot_mk⟩
def modulus (J : Finset ι) : Set (Place p) := X.S ∪ ⋃ i ∈ J, (X.q i).w.prime X.K
variable (A) in
abbrev Series : Type := ∀ J : Finset ι, Iwasawa A (X.Tor J)
def IsLead (Θ : X.Series A) (D : Finset ι → Iwasawa A (X.Tor ∅)) : Prop :=
  ∀ J, ∃ Θ', Θ J = Θ' * ∏ i ∈ J, (Iwasawa.of A (X.τ i : X.Tor J) - 1) ∧ Iwasawa.push A (X.down J) Θ' = D J
def IsKatz (π : ℕ → Form) (x : A →+* UltrapowerIntegers p) (η : X.K.toSubgroup → Ultra ℂ_[p]) (Θ : Bool → X.Series A) : Prop :=
  ∀ star J, B.IsMeas star π (X.modulus J) ((Ball _).subtype.comp x) η (X.tautologicalCharacter J) (Θ star J)

structure IsForms (π : ℕ → Form) : Prop where
  field : IsFieldSeq X.K.toSubgroup fun n => (π n).G
  rank : ∀ᶠ n in NatHyperfilter, (π n).N = p
  polarised : ∀ c' : ℕ → GQ, X.c⁻¹ * ofSeq p c' ∈ X.K → ∀ᶠ n in NatHyperfilter, (π n).Polarised (c' n)
  gap : (∃ σ, OverReal X.K X.c σ) → ∃ σ : ℕ → GQ, OverReal X.K X.c (ofSeq p σ) ∧
    ∀ᶠ n in NatHyperfilter, ∀ k ∈ (π n).wt (σ n), k + 1 ∉ (π n).wt (σ n)
  unr : ∀ v, Place.ofSeq p v ∉ X.S → ∀ᶠ n in NatHyperfilter, (π n).Unr (v n)

variable (B) in
def _root_.ArtinSoluble.T.TameAt (π : ℕ → Form) (v : ℕ → QPlace) (ϕ : ℕ → Fin p → GQ → ℂ_[p]) : Prop :=
  ∀ᶠ n in NatHyperfilter, (π n).IsSumAt B.ι (v n) (ϕ n) ∧ ∃ k, ¬ (v n).char ∣ k ∧ ∀ i, ∀ g ∈ (v n).I ⊓ (π n).G, ϕ n i g ^ k = 1
structure IsTame (π : ℕ → Form) : Prop extends X.IsForms π where
  tame : ∀ w ∈ X.S, w ∉ pPlaces p → ∃ v ϕ, Place.ofSeq p v ∈ w.prime X.K ∧ TameAt B π v ϕ

structure Moves : Prop where
  isAnticyclotomic : ∃ (a : B.E.toSubgroup →ₜ* Multiplicative ℤ_[p]) (l : X.Tor ∅ →ₜ* Multiplicative ℤ_[p]), a ≠ 1 ∧
    (∀ g h : B.E.toSubgroup, (h : GQ) = Qb.conj * g * Qb.conj⁻¹ → a h = (a g)⁻¹) ∧
    ∀ g, l (X.tautologicalCharacter ∅ g) = a ⟨toAbsoluteGalois p g, X.le_E g g.2⟩
  dec : ∀ w ∈ X.S, w ∉ pPlaces p → ∃ g : X.K.toSubgroup, ↑g ∈ w.D ∧ X.tautologicalCharacter ∅ g ≠ 1

def Permutes (δ : 𝔾 p) (e : Equiv.Perm ι) : Prop := ∀ i, δ • (X.q i).w ∈ (X.q (e i)).w.prime X.K ∧
  ∀ h : X.K.toSubgroup, (h : 𝔾 p) = δ * (X.q i).τ * δ⁻¹ → X.γ h = X.τ (e i)
def ActsBy (δ : 𝔾 p) {J : Finset ι} (a : X.Tor J →ₜ* X.Tor J) : Prop :=
  ∀ g h : X.K.toSubgroup, (h : 𝔾 p) = δ * g * δ⁻¹ → a (X.tautologicalCharacter J g) = X.tautologicalCharacter J h
structure IsSymmetry (Δ : Subgroup (𝔾 p)) : Prop where
  galois : IsGaloisExt Δ X.K
  pGroup : ∃ k, X.K.toSubgroup.relIndex Δ = p ^ k
  comm : ∀ δ ∈ Δ, (X.c * δ)⁻¹ * (δ * X.c) ∈ X.K
  stable : IsStable Δ X.S
  perm : ∀ δ ∈ Δ, ∃ e, X.Permutes δ e
  acts : ∀ δ ∈ Δ, ∀ g h : X.K.toSubgroup, (h : 𝔾 p) = δ * g * δ⁻¹ → X.γ g = 1 → X.γ h = 1
end Setting

def Preserves (Δ : Subgroup (𝔾 p)) (π : ℕ → Form) : Prop :=
  ∀ δ : ℕ → GQ, ofSeq p δ ∈ Δ → ∀ᶠ n in NatHyperfilter, (π n).IsConj (δ n) (π n)

def LagrangianAtClassicalPoint (B : Base p) : Prop :=
  ∀ (ι Γ : Type) [Fintype ι] [LinearOrder ι] [CommGroup Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (X : Setting B ι Γ) (Δ : Subgroup (𝔾 p)) (π : ℕ → Form) (Θ : Bool → X.Series (UltrapowerIntegers p)),
    (∀ σ, ¬ OverReal X.K X.c σ) →
    X.Moves → X.IsSymmetry Δ → X.IsTame π → Preserves Δ π → X.IsKatz π (.id _) (fun g => ofZp p (X.half g)) Θ →
    (∀ star (J : Finset ι), Odd J.card → Θ star J = 0) ∧ ∃ D : Bool → _, (∀ star, X.IsLead (Θ star) (D star)) ∧
      HasRoots (p ^ X.m) X.r
        {s | ∃ δ ∈ Δ, ∃ a, X.Permutes δ s.1 ∧ X.ActsBy δ a ∧ s.2 = (Iwasawa.push (UltrapowerIntegers p) a).toRingHom}
        (fun U => Iwasawa.mapCoeff _ (IsLocalRing.residue (UltrapowerIntegers p)) U ≠ 0) (D false) (D true)

def HasClassical {A : Type} [CommRing A] (pts : Set (A →+* UltrapowerIntegers p)) : Prop :=
  ∃ (O : Type) (_ : CommRing O) (_ : IsDomain O) (_ : IsDiscreteValuationRing O)
    (_ : IsAdicComplete (IsLocalRing.maximalIdeal O) O) (j : O →+* UltrapowerIntegers p) (l : ℕ)
    (f : MvPowerSeries (Fin l) O →+* A) (a : A),
    Function.Injective j ∧ IsLocalHom j ∧ Function.Injective f ∧ f.Finite ∧ a ≠ 0 ∧
    ∀ x : A →+* UltrapowerIntegers p, (∀ c, x (f (MvPowerSeries.C c)) = j c) →
      (∀ i, ∃ k, (1 + x (f (MvPowerSeries.X i))) ^ p ^ k = 1) → x a ≠ 0 → x ∈ pts

open IsLocalRing in
def LagrangianInFamily (B : Base p) : Prop :=
  ∀ (ι Γ A : Type) [Fintype ι] [DecidableEq ι] [CommGroup Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A]
    (X : Setting B ι Γ) (Δ : Subgroup (𝔾 p)) (Θ : Bool → X.Series A), (∀ σ, ¬ OverReal X.K X.c σ) → X.Moves → X.IsSymmetry Δ →
    HasClassical {x | ∃ π, X.IsTame π ∧ Preserves Δ π ∧ X.IsKatz π x (fun g => ofZp p (X.half g)) Θ} →
    (∀ star (J : Finset ι), Odd J.card → Θ star J = 0) ∧ ∃ D : Bool → _, (∀ star, X.IsLead (Θ star) (D star)) ∧
      ∀ (𝔓 : Ideal A) (χ : X.Tor ∅ →* Aˣ) (hχ : Iwasawa.AdicCont (maximalIdeal A) χ),
        𝔓.IsPrime → 𝔓.height = 1 → (p : A) ∈ 𝔓 → (∀ star, Iwasawa.eval (.id A) _ χ hχ (D star ∅) ∉ 𝔓) →
        (∀ δ ∈ Δ, ∀ g h : X.K.toSubgroup, (h : 𝔾 p) = δ * g * δ⁻¹ → χ (X.tautologicalCharacter ∅ h) = χ (X.tautologicalCharacter ∅ g)) →
        HasMatrices (p ^ X.m) X.r {e | ∃ δ ∈ Δ, X.Permutes δ e} 𝔓
          (Iwasawa.eval (.id A) _ χ hχ ∘ D false) (Iwasawa.eval (.id A) _ χ hχ ∘ D true)

namespace Setting
variable {B : Base p} {ι Γ : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  (X : Setting B ι Γ) (F : Flip B) (τ : GQ)

structure Flipped : Prop where
  fixed : IsFixedField X.K.toSubgroup
  le_k : ∀ g ∈ X.K, toAbsoluteGalois p g ∈ F.k
  real : ∃ σ, OverReal X.K X.c σ
  conj_k : Qb.conj⁻¹ * toAbsoluteGalois p X.c ∈ F.k
  induces : F.Induces τ
  deep : ∀ w ∈ X.S, w ∉ pPlaces p → w.IsDeep X.K
  basis : X.ker ∅ = ⊤
  trivialOnDecomposition : ∀ w ∈ pPlaces p, ∀ g : X.K.toSubgroup, ↑g ∈ w.D → X.γ g = 1

def d : ℕ := p * (X.K.toSubgroup.index / F.k.toSubgroup.index)

structure Pair where
  π : ℕ → Form
  forms : X.IsForms π
  weight : ∃ k : GQ → Finset ℤ, ∀ᶠ n in NatHyperfilter, (π n).wt = k
  unr_mixed : ∀ᶠ n in NatHyperfilter, ∀ v ∈ F.mixed, (π n).Unr v
  α : ℕ → GQ → ℂ_[p]
  η : X.K.toSubgroup → Ultra ℂ_[p]
  lim : IsFnSeq η α
  char : ∃ S', IsSetSeq X.S S' ∧ ∀ᶠ n in NatHyperfilter, IsChar (π n).G (S' n) (α n)
  central : ∀ᶠ n in NatHyperfilter, ∀ g ∈ X.K,
    α n (toAbsoluteGalois p (X.c * g * (X.c * g))) = -algebraMap ℚ_[p] ℂ_[p] ((ArtinSoluble.eps p (X.c * g) : ℤ_[p]) : ℚ_[p])
  bounded : ∃ α₀ : GQ → ℂ_[p], ∀ᶠ n in NatHyperfilter, ∀ v : QPlace, v.char = p → ∀ g ∈ v.I ⊓ (π n).G, α n g = α₀ g
  e : ℕ
  critical : ∀ᶠ n in NatHyperfilter, ∃ π', (π n).IsTwist B.ι (α n) π' ∧ π'.Critical (F.type τ) ∧
    (e : ℤ) = ∑ᶠ (σ : GQ ⧸ π'.G) (_ : σ.out ∈ F.embeddingsOver₂ (Qb.conj * τ)), ∑ k ∈ π'.wt σ.out, (2 * k - 1)

structure IsDepth (n : ℕ) (θ : X.K.toSubgroup →ₜ* ℂ_[p]) : Prop where
  finite : ∃ k, 0 < k ∧ ∀ g, θ g ^ k = 1
  anti : ∀ g h : X.K.toSubgroup, (h : 𝔾 p) = X.c * g * (X.c * g) → θ h = 1
  unr : UnrOut X.S θ
  depth : ∃ ξ : ℤ_[p]ˣ →* ℂ_[p], (∀ u : ℤ_[p]ˣ, (p : ℤ_[p]) ∣ u - 1 → (ξ u = 1 ↔ (p : ℤ_[p]) ^ n ∣ u - 1)) ∧
    ∀ v ∈ F.mixed ∩ B.P true, ∀ g : X.K.toSubgroup, ↑g ∈ (Place.ofQ p v).I → θ g = ξ (ArtinSoluble.eps p g)

namespace Pair
variable {X F τ} (Y : X.Pair F τ) (θ : X.K.toSubgroup →ₜ* ℂ_[p])
def twist (g : X.K.toSubgroup) : Ultra ℂ_[p] := Y.η g * algebraMap ℂ_[p] _ (θ g)
def HasVal (J : Finset ι) (f : X.K.toSubgroup → Ultra ℂ_[p]) (z : Ultra ℂ_[p]) : Prop :=
  ∃ (S' : _) (f' : _) (π' : ℕ → Form) (k : ℕ), IsSetSeq (X.modulus J) S' ∧ IsFnSeq f f' ∧ 0 < k ∧
    (∀ᶠ n in NatHyperfilter, (∀ g ∈ (Y.π n).G, f' n g ^ k = 1) ∧ (Y.π n).IsTwist B.ι (Y.α n * f' n) (π' n)) ∧
    HasLim (fun n => F.Val τ (π' n) (S' n)) z
def IsFlipped (b : Ultra ℂ_[p]) (Θ : X.Series (UltrapowerIntegers p)) : Prop :=
  ∀ J (U : OpenSubgroup (X.Tor J)) (χ : X.Tor J →* (Ultra ℂ_[p])ˣ) (h : ∀ g ∈ U, χ g = 1),
    Y.HasVal J (fun g => algebraMap ℂ_[p] _ (θ g) * χ (X.tautologicalCharacter J g))
      (b * Iwasawa.evalLevel (Ball _).subtype χ U h (Iwasawa.proj U (Θ J)))
def IsPoint : Prop := ∀ w ∈ X.S, w ∉ pPlaces p → ∃ v ϕ, Place.ofSeq p v ∈ w.prime X.K ∧ TameAt B Y.π v ϕ ∧
  ∀ i, ∃ (s : ℕ → GQ) (h : ofSeq p s ∈ X.K) (z : _), (∀ᶠ n in NatHyperfilter, s n ∈ (v n).D) ∧ HasLim (fun n => ϕ n i (s n)) z ∧
    z * Y.twist θ ⟨_, h⟩ ≠ 1
end Pair
end Setting

variable (p) in
def Steps (k₀ : ℕ) (k : GQ → Finset ℤ) : Prop :=
  ∃ κ : ℕ, k₀ ≤ κ ∧ ∀ g, ∃ a : ℤ, k g = (Finset.range p).image fun i : ℕ => a + κ * i

def FlippedLagrangianLimitTheorem {B : Base p} (F : Flip B) (k₀ : ℕ) : Prop :=
  ∀ (ι Γ : Type) [Fintype ι] [LinearOrder ι] [CommGroup Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (X : Setting B ι Γ) (τ : GQ), X.Flipped F τ → ∃ sign : ι → ℤˣ, ∀ Y : X.Pair F τ, (∀ᶠ n in NatHyperfilter, Steps p k₀ (Y.π n).wt) →
    (∀ J : Finset ι, Odd J.card → (∀ Θ, X.IsKatz Y.π (.id _) Y.η Θ → ∀ star, Θ star J = 0) ∧
      ∀ b ≠ 0, ∀ Θ, Y.IsFlipped 1 b Θ → Θ J = 0) ∧
    ∀ (ν : ℕ → ℕ) (θ : ℕ → _) (Θ : ℕ → Bool → X.Series (UltrapowerIntegers p)) (b : ℕ → _) (Θτ : ℕ → X.Series (UltrapowerIntegers p)),
      Tendsto ν NatHyperfilter atTop →
      (∀ᶠ i in NatHyperfilter, X.IsDepth F (ν i) (θ i) ∧ Y.IsPoint (θ i) ∧ X.IsKatz Y.π (.id _) (Y.twist (θ i)) (Θ i) ∧
        b i ≠ 0 ∧ Y.IsFlipped (θ i) (b i) (Θτ i)) →
      ∃ (D : ℕ → Bool → _) (Dτ : ℕ → _) (E : Bool → Finset ι → Ball (Ultra (Ultra ℂ_[p])))
        (Eb : Finset ι → Ball (Ultra (Ultra ℂ_[p]))),
        (∀ᶠ i in NatHyperfilter, (∀ star, X.IsLead (Θ i star) (D i star)) ∧ X.IsLead (Θτ i) (Dτ i)) ∧
        (∀ star J, HasLim (fun i => (Iwasawa.aug (UltrapowerIntegers p) _ (D i star J)).1) (E star J).1) ∧
        (∀ J, HasLim (fun i => (p : Ultra ℂ_[p]) ^ (ν i * Y.e) * b i * (Iwasawa.aug (UltrapowerIntegers p) _ (Dτ i J)).1) (Eb J).1) ∧
        HasThreeRoots (p ^ X.m) X.r (X.d F) sign (E false) (E true) Eb
end ArtinSoluble.T
