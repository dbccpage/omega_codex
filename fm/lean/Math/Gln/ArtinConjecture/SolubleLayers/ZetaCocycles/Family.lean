import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Form
import Gln.ArtinConjecture.SolubleLayers.Algebra.Analysis.Ultrapower
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.Defs

noncomputable section

namespace ArtinSoluble.Z

open Polynomial Filter Ultra

variable {p : ℕ} [Fact p.Prime]

variable (p) in
def WittSubring : Subring ℂ_[p] := (Subring.closure {z | ∃ n : ℕ, ¬ p ∣ n ∧ z ^ n = 1}).topologicalClosure

variable (p) in
def ofZp : ℤ_[p] →+* Ultra ℂ_[p] :=
  (algebraMap ℂ_[p] _).comp ((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom)

def IsFieldSeq (L : Subgroup (𝔾 p)) (G : ℕ → Subgroup GQ) : Prop := ∀ s, ofSeq p s ∈ L ↔ ∀ᶠ m in NatHyperfilter, s m ∈ G m

def IsSetSeq (S : Set (Place p)) (S' : ℕ → Set QPlace) : Prop := ∀ v, Place.ofSeq p v ∈ S ↔ ∀ᶠ m in NatHyperfilter, v m ∈ S' m

def IsFnSeq {L : Subgroup (𝔾 p)} (f : L → Ultra ℂ_[p]) (f' : ℕ → GQ → ℂ_[p]) : Prop :=
  ∀ s (h : ofSeq p s ∈ L), HasLim (fun m => f' m (s m)) (f ⟨_, h⟩)

def UnrOut {L : Subgroup (𝔾 p)} {G : Type} [One G] (S : Set (Place p)) (γ : L → G) : Prop :=
  ∀ w ∉ S, ∀ g : L, ↑g ∈ w.I → γ g = 1

def Base.HasKatz (B : Base p) (star : Bool) {L : Subgroup (𝔾 p)} (π : ℕ → Form) (S : Set (Place p))
    (f : L → Ultra ℂ_[p]) (z : Ultra ℂ_[p]) : Prop :=
  ∃ S' f', IsSetSeq S S' ∧ IsFnSeq f f' ∧ (∀ᶠ m in NatHyperfilter, IsFn (π m).G (S' m) (f' m)) ∧
    HasLim (fun m => B.katz star (π m) (S' m) (f' m)) z

open Classical in
def Base.IsMeas (B : Base p) (star : Bool) {L : Subgroup (𝔾 p)} (π : ℕ → Form) (S : Set (Place p))
    {A G : Type} [CommRing A] [CommGroup G] [TopologicalSpace G] (x : A →+* Ultra ℂ_[p])
    (η : L → Ultra ℂ_[p]) (γ : L →ₜ* G) (Θ : Iwasawa A G) : Prop :=
  ∀ (U : OpenSubgroup G) (c : G ⧸ U.toSubgroup),
    B.HasKatz star π S (fun g => if (γ g : G ⧸ U.toSubgroup) = c then η g else 0) (x ((Iwasawa.proj U Θ).coeff c))

structure Family (B : Base p) (L : LimitField p) (A : Type) [CommRing A] where
  le_E : ∀ g ∈ L, toAbsoluteGalois p g ∈ B.E
  isLocalRing : IsLocalRing A
  isNoetherianRing : IsNoetherianRing A
  complete : IsAdicComplete (IsLocalRing.maximalIdeal A) A
  pts : Set (A →+* Ultra ℂ_[p])
  countable : pts.Countable
  dense : ∀ a, (∀ x ∈ pts, x a = 0) → a = 0
  norm_lt : ∀ x ∈ pts, ∀ a, ¬ IsUnit a → ‖x a‖ < 1
  consts : ∀ c : ℕ → WittSubring p, ∃ b, ∀ x ∈ pts, HasLim (fun m => (c m : ℂ_[p])) (x b)
  residue : ∀ a, ∃ (c : ℕ → WittSubring p) (b : A), (∀ x ∈ pts, HasLim (fun m => (c m : ℂ_[p])) (x b)) ∧ ¬ IsUnit (a - b)
  N : ℕ
  S₀ : Set (Place p)
  level : IsLevel L S₀
  π : (A →+* Ultra ℂ_[p]) → ℕ → Form
  field : ∀ x ∈ pts, IsFieldSeq L.toSubgroup fun m => (π x m).G
  rank : ∀ x ∈ pts, ∀ᶠ m in NatHyperfilter, (π x m).N = N
  unr : ∀ x ∈ pts, ∀ v, Place.ofSeq p v ∉ S₀ → ∀ᶠ m in NatHyperfilter, (π x m).Unr (v m)
  H : Place p → A[X]
  H_smul : ∀ w, ∀ g ∈ L, H (g • w) = H w
  euler : ∀ x ∈ pts, ∀ v, Place.ofSeq p v ∉ S₀ → ∀ i,
    HasLim (fun m => ((π x m).H B.ι (v m)).coeff i) (x ((H (Place.ofSeq p v)).coeff i))

def Inert (L : Subgroup (𝔾 p)) (c : 𝔾 p) (w : Place p) : Prop := c • w ∈ w.prime L

structure IsCentral {L : Subgroup (𝔾 p)} (c : 𝔾 p) (η : L →ₜ* ℤ_[p]ˣ) : Prop where
  sq : ∀ g, η g ^ 2 = eps p g
  unr : UnrOut (pPlaces p) η
  transfer : ∀ g h : L, (h : 𝔾 p) = c * g * (c * g) → η h = -eps p (c * g)

namespace Family

variable {B : Base p} {L L₁ : LimitField p} {A G : Type} [CommRing A] [CommGroup G] [TopologicalSpace G]
  (X : Family B L A)

def EulerAt (Q : Set (Place p)) : Prop := ∀ x ∈ X.pts, ∀ v, Place.ofSeq p v ∈ Q → ∀ i,
  HasLim (fun m => ((X.π x m).H B.ι (v m)).coeff i) (x ((X.H (Place.ofSeq p v)).coeff i))

def HasMeasuresAt (S : Set (Place p)) : Prop :=
  ∀ (star : Bool) (G : ℕ → Subgroup GQ) (S' T' : ℕ → Set QPlace) (f : ℕ → GQ → ℂ_[p]),
    IsFieldSeq L.toSubgroup G → IsSetSeq S S' →
    (∀ᶠ m in NatHyperfilter, B.IsModulus star (G m) (S' m) (T' m) ∧ IsFn (G m) (S' m) (f m) ∧ ∀ g ∈ G m, f m g ∈ WittSubring p) →
    ∃ a, ∀ x ∈ X.pts, HasLim (fun m => B.katzThetaMeasure star (X.π x m) (S' m) (T' m) (f m)) (x a)

def HasMeasures : Prop := ∀ S, IsLevel L S → X.S₀ ⊆ S → X.HasMeasuresAt S

def IsMeas (star : Bool) (S : Set (Place p)) (η : L.toSubgroup →ₜ* ℤ_[p]ˣ) (γ : L.toSubgroup →ₜ* G)
    (Θ : Iwasawa A G) : Prop :=
  ∀ x ∈ X.pts, B.IsMeas star (X.π x) S x (fun g => ofZp p (η g)) γ Θ

def meas (star : Bool) (S : Set (Place p)) (η : L.toSubgroup →ₜ* ℤ_[p]ˣ) (γ : L.toSubgroup →ₜ* G) : Iwasawa A G :=
  Classical.epsilon (X.IsMeas star S η γ)

def system [Algebra ℤ_[p] A] (star : Bool) (η : L.toSubgroup →ₜ* ℤ_[p]ˣ) : System L.toSubgroup A where
  meas S := X.meas star S η (toCl L S)
  H w := (X.H w).comp
    (C (algebraMap ℤ_[p] A (η (Classical.epsilon fun φ : L.toSubgroup => w.IsFrob L φ))) * Polynomial.X)

def Shares (X₁ : Family B L₁ A) (r : ℕ → Form → Form → Prop) : Prop :=
  ∀ a, (∀ x ∈ X.pts, x ∈ X₁.pts → (∀ᶠ m in NatHyperfilter, r m (X.π x m) (X₁.π x m)) → x a = 0) → a = 0

def IsBC (X₁ : Family B L₁ A) : Prop := X.Shares X₁ fun _ => Form.IsBC

def Toral (w : Place p) : Prop := w.IsDeep L ∧ ∃ (v : ℕ → QPlace) (τ : ℕ → GQ) (δ : Fin X.N → A),
  Place.ofSeq p v ∈ w.prime L ∧ (∀ᶠ m in NatHyperfilter, τ m ∈ (v m).I) ∧ (Place.ofSeq p v).IsTau L (ofSeq p τ) ∧
  (∀ i, ¬ IsUnit (δ i - 1)) ∧ ∀ x ∈ X.pts, ∃ γ : ℕ → Fin X.N → GQ → ℂ_[p],
    (∀ᶠ m in NatHyperfilter, (X.π x m).IsSumAt B.ι (v m) (γ m) ∧ ∃ n, ∀ i, ∀ g ∈ (v m).I ⊓ (X.π x m).G, γ m i g ^ p ^ n = 1) ∧
    ∀ i, HasLim (fun m => γ m i (τ m)) (x (δ i))

structure Polarised (c : 𝔾 p) : Prop where
  mu : ∀ g ∈ L, (p : ℤ_[p]) ∣ eps p g - 1
  conj_mem : ∀ g ∈ L, c * g * c⁻¹ ∈ L
  sq : c * c ∈ L
  not_mem : toAbsoluteGalois p c ∉ B.E
  eps_c : (p : ℤ_[p]) ∣ eps p c + 1
  forms : ∀ c' : ℕ → GQ, c⁻¹ * ofSeq p c' ∈ L → ∀ x ∈ X.pts, ∀ᶠ m in NatHyperfilter, (X.π x m).Polarised (c' m)
  toral : ∀ w ∈ X.S₀, w ∉ pPlaces p → X.Toral w

end Family

end ArtinSoluble.Z
