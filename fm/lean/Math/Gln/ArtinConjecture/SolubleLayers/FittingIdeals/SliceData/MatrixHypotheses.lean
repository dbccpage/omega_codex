import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Slice
import Gln.ArtinConjecture.SolubleLayers.Algebra.PluckerCharts.Defs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Lines.Defs

noncomputable section
namespace ArtinSoluble.R
open Iwasawa Charts

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {A B 𝔬 : Type} [CommRing A] [CommRing B] [CommRing 𝔬]

def twistAt {G T : Type} [CommGroup G] [TopologicalSpace G] [CommGroup T] [TopologicalSpace T] [IsFiniteZpModule p G]
    [IsFiniteZpModule p T] [PComplete p A] (γ : G →ₜ* T) (e : Iwasawa A T →+* B) (ν : G →* Bˣ) (U : OpenSubgroup G)
    (hU : ∀ g ∈ U, ν g = 1) : Iwasawa A G →+* B :=
  (evalLevel e ν U hU).comp <| (proj U).toRingHom.comp <|
    (prodEquiv A T G).toAlgHom.toRingHom.comp (push A (γ.prod (ContinuousMonoidHom.id G))).toRingHom

namespace Setting

variable (D) in
def toTorus {U : LimitField p} (hU : U ≤ D.K) {S₀ S : Set (Place p)} (h : S₀ ⊆ S) : Cl U.toSubgroup S →ₜ* D.T S₀ :=
  (D.classGroupToMinusQuotient S₀).comp (Cl.map hU h)

namespace Layer

variable (L : D.Layer) (Q : Finset D.Probe)

abbrev on (G : Matrix (D.Probe × L.Gal) (D.Probe × L.Gal) A) : Matrix (L.Places Q) (L.Places Q) A :=
  G.submatrix (fun z => (z.1.1, z.2)) fun z => (z.1.1, z.2)

def block (G : Matrix (D.Probe × L.Gal) (D.Probe × L.Gal) A) (η : L.Gal → A) : Matrix Q Q A :=
  .of fun q q' => ∑ g, G (q.1, 1) (q'.1, g) * η g

def branchGal (b : Bool) : L.Gal →* ℤˣ := cond b L.ωGal 1

end Layer
end Setting

structure Matrices (X : Slice D) (S₀ : Set (Place p)) (e : Iwasawa X.Λ (D.T S₀) →+* 𝔬) where
  G : Bool → ∀ L : D.Layer, Matrix (D.Probe × L.Gal) (D.Probe × L.Gal) 𝔬
  lam : ℤ_[p]ˣ
  sign : Bool → ℤˣ
  gauge : Bool → D.Probe → ℤˣ
  regular : ∀ t b, IsUnit (e (push X.Λ (D.classGroupToMinusQuotient S₀) (X.Θ t b S₀)))
  G1_unit : ∀ t (L : D.Layer), L.Safe → IsUnit (e (push X.Λ (D.toTorus L.le_K subset_rfl) (X.ΘL t L S₀)))
  G1 : ∀ t (L : D.Layer) Q, L.Safe → L.Splits Q →
    (X.layerMeasureSystem t L).IsKurihara S₀ (fun z : L.Places Q => L.marked z.1 z.2)
      (e.comp (push X.Λ (D.toTorus L.le_K subset_rfl)).toRingHom)
      fun J => e (push X.Λ (D.toTorus L.le_K subset_rfl) (X.ΘL t L S₀)) * pminor (L.on Q (G t L)) J
  G2_skew : ∀ t (L : D.Layer) Q, L.Safe → L.Splits Q →
    IsSkew (fun z : L.Places Q => (z.1, L.cGal z.2)) (L.on Q (G t L))
  G2_inv : ∀ t (L : D.Layer) Q, L.Safe → L.Splits Q → ∀ q ∈ Q, ∀ q' ∈ Q, ∀ h g g' : L.Gal,
    G t L (q, h * g) (q', h * g') = G t L (q, g) (q', g')
  G3 : ∀ t (L L' : D.Layer) (h : L ≤ L') Q, L.Safe → L.Splits Q → ∀ q ∈ Q, ∀ q' ∈ Q, ∀ (g : L.Gal) (k : L'.Gal),
    G t L' (q, Setting.Layer.res h g) (q', k) = ∑ g' with Setting.Layer.res h g' = k, G t L (q, g) (q', g')
  G4 : ∀ (L : D.Layer) Q, L.Safe → L.Splits Q → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (a a' : ι → L.Places Q),
    L.r < Fintype.card ι → ((L.on Q (G false L) - L.on Q (G true L)).submatrix a a').det = 0
  G5 : ∀ (κ : Type) [Field κ] [Algebra (Iwasawa X.Λbar (D.T S₀)) κ] (π : 𝔬 →+* κ),
    (∀ a, π (e a) = algebraMap (Iwasawa X.Λbar (D.T S₀)) κ (mapCoeff _ (Ideal.Quotient.mk X.𝔓) a)) →
    ∀ t b Q, (⊤ : D.Layer).Splits Q → ∀ q q' : Q,
      π ((⊤ : D.Layer).block Q (G t ⊤) (fun g => ((⊤ : D.Layer).branchGal b g : ℤ)) q q') =
        ((sign b * gauge b q * gauge b q' : ℤˣ) : ℤ) *
          (((X.V.twist (D.branch _ b)).twistBy (D.toT S₀)).base κ).green (Iwasawa X.Λbar (D.T S₀)) S₀
            (S₀ \ (D.side t).P) (fun q : Q => q.1.toMarked) (fun _ => Pi.single 0 1) q q'
  G6 : ∀ t b (L : D.Layer) Q, L.Safe → L.Abelian → L.Splits Q →
    ∀ (S : Set (Place p)) (hS : S₀ ⊆ S) [IsFiniteZpModule p (Cl D.K.toSubgroup S)] [IsFiniteZpModule p (D.T S₀)],
    IsLevel D.K S → (∀ w ∈ S \ S₀, D.Good w) →
    ∀ (B : Type) [CommRing B] (j : 𝔬 →+* B) (η : L.Gal →* Bˣ) (k : ℕ) (m : ℤ),
    (∀ g, η g ^ p ^ k = 1) → (p : ℤ_[p]) ^ k ∣ (lam : ℤ_[p]) - m →
    ∀ (ν : Cl D.K.toSubgroup S →* Bˣ) (U : OpenSubgroup (Cl D.K.toSubgroup S)) (hU : ∀ g ∈ U, ν g = 1),
    (∀ g, ν (toCl _ S g) = η (L.toGal g) ^ m) →
    (X.sys t b).IsKurihara S (fun q : Q => q.1.toMarked) (twistAt (D.toTorus le_rfl hS) (j.comp e) ν U hU)
      fun J => twistAt (D.toTorus le_rfl hS) (j.comp e) ν U hU (X.Θ t b S) *
        pminor (L.block Q ((G t L).map j) fun g => η g * (L.branchGal b g : ℤ)) J
  G7 : ∀ (L : D.Layer) Q, L.Safe → L.Splits Q → ∀ q ∈ Q, ∃ Q', Q ⊆ Q' ∧ L.Splits Q' ∧
    (∀ q' ∈ Q', q' ∉ Q → (X.H q'.w).map (Ideal.Quotient.mk X.𝔓) = (X.H q.w).map (Ideal.Quotient.mk X.𝔓)) ∧
    ∀ O : Subring 𝔬, (∀ a, e a ∈ O) → (∀ z w, (⊤ : D.Layer).block Q' (G false ⊤) 1 z w ∈ O) →
      ∀ t z w, ∃ d ∈ O, d ≠ 0 ∧ d * L.on Q (G t L) z w ∈ O

end ArtinSoluble.R
