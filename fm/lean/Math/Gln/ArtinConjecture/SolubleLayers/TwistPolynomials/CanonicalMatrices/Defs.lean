import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Setting
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.Hypotheses

noncomputable section

namespace ArtinSoluble.G.Can
open R Iwasawa Charts

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {A : Type} [CommRing A]

variable (D) in
structure Case where
  L : D.Layer
  Q : Finset D.Probe
  safe : L.Safe
  splits : L.Splits Q

variable (D A) in
abbrev Ker : Type := Bool → ∀ L : D.Layer, Matrix (D.Probe × L.Gal) (D.Probe × L.Gal) A

structure Shape (G : Ker D A) (L : D.Layer) (Q : Finset D.Probe) : Prop where
  skew : ∀ t, IsSkew (fun z : L.Places Q => (z.1, L.cGal z.2)) (L.on Q (G t L))
  inv : ∀ t, ∀ q ∈ Q, ∀ q' ∈ Q, ∀ h g g' : L.Gal, G t L (q, h * g) (q', h * g') = G t L (q, g) (q', g')
  push : ∀ t (L' : D.Layer) (h : L ≤ L'), ∀ q ∈ Q, ∀ q' ∈ Q, ∀ (g : L.Gal) (k : L'.Gal),
    G t L' (q, Setting.Layer.res h g) (q', k) = ∑ g' with Setting.Layer.res h g' = k, G t L (q, g) (q', g')
  rank : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (a a' : ι → L.Places Q),
    L.r < Fintype.card ι → ((L.on Q (G false L) - L.on Q (G true L)).submatrix a a').det = 0

def Rational (F : Set A) (G : Ker D A) (L : D.Layer) (Q : Finset D.Probe) : Prop :=
  ∀ t (z w : L.Places Q) (c d : Q), letI g := L.block Q (G false L) 1; letI M := L.on Q (G t L)
    (M z w + M w z) * (g z.1 c * g w.1 c) ∈ F ∧ (M z w - M w z) * (g z.1 c * g w.1 d * g c d) ∈ F

variable (C : Ctx D)

def big : Filter C.UnitValuedFunctions := .generate {U | ∃ (χ₀ : C.UnitValuedFunctions) (P : Finset D.Probe), C.Nice D.K χ₀ (fun q : D.Probe => q.w) ∧
  U = {χ | C.Nice D.K χ (fun q : D.Probe => q.w) ∧ C.Dominates D.K (Setting.primesUnderProbes P) χ χ₀}}

abbrev layerTwistPolynomial (χ : C.UnitValuedFunctions) (L : D.Layer) (Q : Finset D.Probe) : Bool → Finset (L.Places Q) → C.Ω :=
  C.P L.U C.inc χ fun z : L.Places Q => (L.marked z.1 z.2).w

abbrev groundTwistPolynomial (χ : C.UnitValuedFunctions) (Q : Finset D.Probe) : Bool → Finset Q → C.Ω := C.P D.K C.inc χ fun q : Q => q.1.w

def coefField (χ : C.UnitValuedFunctions) : Subfield C.Ω :=
  .closure {a | ∃ (x : Case D) (t : Bool), a ∈ Set.range (layerTwistPolynomial C χ x.L x.Q t) ∪ Set.range (groundTwistPolynomial C χ x.Q t)}

structure Solves (χ : C.UnitValuedFunctions) (G : Ker D C.Ω) (L : D.Layer) (Q : Finset D.Probe) : Prop extends Shape G L Q where
  poly : ∀ t, pminor (L.on Q (G t L)) = layerTwistPolynomial C χ L Q t
  base : ∀ t, pminor (L.block Q (G t L) 1) = groundTwistPolynomial C χ Q t

def HasExp (χ : C.UnitValuedFunctions) (m : ℕ) (G : Ker D C.Ω) (L : D.Layer) (Q : Finset D.Probe) : Prop :=
  L.Abelian → ∀ t b (η : L.Gal →* C.Oˣ) (k : ℕ), (∀ g, η g ^ p ^ k = 1) →
    ∀ ν : C.UnitValuedFunctions, (∀ g : D.GK, ν g = η (L.toGal g) ^ m * D.branch C.O b g) →
    pminor (L.block Q (G t L) fun g => C.inc (η g) * (L.branchGal b g : ℤ)) = groundTwistPolynomial C (χ * ν) Q t

variable (X : Slice D) (S₀ : Set (Place p)) [IsFiniteZpModule p (D.T S₀)]

structure Regular : Prop where
  good : D.IsGoodModulus S₀
  cStable : D.CStable S₀
  unit : ∀ t b, push X.Λ (D.classGroupToMinusQuotient S₀) (X.Θ t b S₀) ∉ X.gaussPrime _
  unitL : ∀ t (L : D.Layer), L.Safe → push X.Λ (D.toTorus L.le_K subset_rfl) (X.ΘL t L S₀) ∉ X.gaussPrime _

structure SolvesAt (e : Iwasawa X.Λ (D.T S₀) →+* A) (lam : ℤ_[p]ˣ) (G : Ker D A) (L : D.Layer) (Q : Finset D.Probe) :
    Prop extends Shape G L Q where
  G1 : ∀ t, (X.layerMeasureSystem t L).IsKurihara S₀ (fun z : L.Places Q => L.marked z.1 z.2)
    (e.comp (Iwasawa.push X.Λ (D.toTorus L.le_K subset_rfl)).toRingHom)
    fun J => e (Iwasawa.push X.Λ (D.toTorus L.le_K subset_rfl) (X.ΘL t L S₀)) * pminor (L.on Q (G t L)) J
  G6 : L.Abelian → ∀ t b (S : Set (Place p)) (hS : S₀ ⊆ S) [IsFiniteZpModule p (Cl D.K.toSubgroup S)],
    IsLevel D.K S → (∀ w ∈ S \ S₀, D.Good w) → ∀ (η : L.Gal →* Aˣ) (k : ℕ) (m : ℤ),
    (∀ g, η g ^ p ^ k = 1) → (p : ℤ_[p]) ^ k ∣ (lam : ℤ_[p]) - m →
    ∀ (ν : Cl D.K.toSubgroup S →* Aˣ) (U : OpenSubgroup (Cl D.K.toSubgroup S)) (hU : ∀ g ∈ U, ν g = 1),
    (∀ g, ν (toCl _ S g) = η (L.toGal g) ^ m) →
    (X.sys t b).IsKurihara S (fun q : Q => q.1.toMarked) (twistAt (D.toTorus le_rfl hS) e ν U hU)
      fun J => twistAt (D.toTorus le_rfl hS) e ν U hU (X.Θ t b S) *
        pminor (L.block Q (G t L) fun g => η g * (L.branchGal b g : ℤ)) J

def locRange {R : Type} [CommRing R] (𝔮 : Ideal R) (e : R →+* A) : Set A := {z | ∃ d ∉ 𝔮, ∃ a, e d * z = e a}

abbrev barTwist : Iwasawa X.Λ (Cl D.K.toSubgroup S₀) →+* FractionRing (Iwasawa X.Λbar (D.T S₀)) :=
  ((algebraMap (Iwasawa X.Λbar (D.T S₀)) _).comp (mapCoeff _ (Ideal.Quotient.mk X.𝔓))).comp
    (push X.Λ (D.classGroupToMinusQuotient S₀)).toRingHom

def Linked (a b : D.Probe) : Prop := ∀ t Q, (⊤ : D.Layer).Splits Q → ∀ (ha : a ∈ Q) (hb : b ∈ Q), ∃ x ≠ 0,
  (X.sys t false).kurihara S₀ (fun q : Q => q.1.toMarked) (barTwist X S₀) {⟨a, ha⟩, ⟨b, hb⟩} =
    barTwist X S₀ (X.Θ t false S₀) * x ^ 2

end ArtinSoluble.G.Can
