import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Points.BoundaryRing
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Selmer.Defs
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.Specialisation
noncomputable section
namespace ArtinSoluble.L.Rep
open R hiding Setting
open IsLocalRing Iwasawa
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : Slice D.toR} [X.Principal]

variable (X) in
structure IsSys (b : Bool) (θ : System D.K.toSubgroup (BoundaryRing D X.Λ)) : Prop where
  normRel : θ.NormRel D.pR
  H_eq : ∀ w ∉ D.pR, w.IsDeep D.K → ∀ φ : D.GK, w.IsFrob D.K φ → θ.H w = ((X.H w).map (algebraMap _ _)).comp
    (.C ((D.branch (BoundaryRing D X.Λ) b φ : BoundaryRing D X.Λ) * (edgeΓ D).univ X.Λ (D.toΓ φ)) * .X)

structure Split (Y : SelmerModules X) (θ : Bool → Bool → System D.K.toSubgroup (BoundaryRing D X.Λ)) where
  isSys : ∀ s b, IsSys X b (θ s b)
  mod : Bool → SafeModules D.toR ((boundaryRingReduction X).O ⊥)
  atlas : ∀ s {B : D.Layer} {Q} x (h : X.SafeAt B Q (under x)), B.IsAnticyclotomic₂ → B.Sufficient (under x) Q →
    ∃ Z, Layers.Atlas x B Q (boundarySite h.site) (mod s).family Z ∧ ∀ q g, Z (.inl q) g ↔ ¬ Z (.inr q) g
  iso : ∀ s {Q}, (⊤ : D.Layer).Sufficient (⊥ : D.Pt X.toSliceRing) Q →
    ∀ v ∈ (mod s).mod ⊤ Q, ∀ v' ∈ (mod s).mod ⊤ Q, Charts.form id v v' = 0
  between : ∀ s {L : D.Layer} {Q}, L.Safe → L.Splits Q → (⊤ : D.Layer).Sufficient (⊥ : D.Pt X.toSliceRing) Q →
    (∀ v ∈ (Y.mod false).mod L Q, toBoundaryRing X ∘ v ∈ (mod s).mod L Q) ∧
      (mod s).mod L Q ≤ .span _ ((toBoundaryRing X ∘ ·) '' (Y.mod true).mod L Q)
  sup : ∀ {B : D.Layer} {Q} x, B.IsAnticyclotomic₂ → B.Sufficient (under x) Q → ∀ v : B.Places Q ⊕ B.Places Q → (boundaryRingReduction X).O x,
    (boundaryRingReduction X).spec bot_le ∘ v ∈ Submodule.span ((boundaryRingReduction X).O ⊥) ((toBoundaryRing X ∘ ·) '' (Y.mod true).mod B Q) →
    ∃ a : Bool → _, v = a true + a false ∧ ∀ s, (boundaryRingReduction X).spec (bot_le (a := x)) ∘ a s ∈ (mod s).mod B Q
  minors : Y.relabel.lam = 1 → ∀ s b {S} [IsFiniteZpModule p (Cl D.K.toSubgroup S)], D.IsLarge S → D.CStable S →
    ∀ {L : D.Layer} {Q} {U : OpenSubgroup (Cl D.K.toSubgroup S)}, L.Safe → L.Abelian → UnramOutside D.K L.U S → L.Splits Q →
    (⊤ : D.Layer).Sufficient (⊥ : D.Pt X.toSliceRing) Q → (∀ q ∈ Q, toCl _ S q.φK = 1) →
    (∀ g : D.GK, ↑g ∈ L.U → toCl _ S g ∈ U) →
    ∀ d, (θ s b).IsKurihara S (fun q : Q => q.1.toMarked)
      ((proj U).toRingHom.comp (mapCoeff _ (algebraMap _ ((boundaryRingReduction X).O ⊥)))) d →
    ∀ M : Matrix Q (L.Places Q ⊕ L.Places Q) ((boundaryRingReduction X).O ⊥), (∀ v ∈ (mod s).mod L Q, M.mulVec v = 0) →
    ∀ I J, d I * R.Divides.minor b U M J = d J * R.Divides.minor b U M I

def Kills (θ : System D.K.toSubgroup (BoundaryRing D X.Λ)) : Prop :=
  ∀ {S}, D.IsLarge S → D.CStable S → ∀ x : PrimeSpectrum (BoundaryRing D X.Λbar), D.MemOpenSet (under x) →
  ∀ (k : Type) [Field k] (f : Iwasawa (BoundaryRing D X.Λbar) (Cl D.K.toSubgroup S) →+* k), (RingHom.ker f).height ≤ 1 →
    RingHom.ker f ≤ x.asIdeal.comap (aug _ _) → ∀ Z, IsPrimeSet D.K.toSubgroup Z →
  ∃ J : Finset D.Probe, (⊤ : D.Layer).Splits J ∧ (∀ q ∈ J, q.w ∉ Z ∧ D.Simple (under x) q ∧ toCl _ S q.φK = 1) ∧
    ∀ d, θ.IsKurihara S (fun q : J => q.1.toMarked) (f.comp (mapCoeff _ (boundaryRingReduction X).π)) d → d ≠ 0

end ArtinSoluble.L.Rep
