import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ArtinConjecture.GaloisFields.Statements.HidaFamilies.SimplePointComponents
import Gln.ArtinConjecture.GaloisFields.Statements.Families.SimplePoints
set_option autoImplicit false
open NumberField Filter Polynomial
noncomputable section
namespace ArtinGalois.Fam.SubfieldDescentStep
open ArtinGalois.Fam
open DworkFamily.St (Fld Ql)

def GermLift : Prop := ∀ (R T k : Type) [CommRing R] [CommRing T] [Algebra R T] [Field k] (σ : Type)
  (x : T →+* k) (s0 : R →+* MvPowerSeries σ k),
  (∀ r, MvPowerSeries.constantCoeff (s0 r) = x (algebraMap R T r)) →
  ∀ [(RingHom.ker x).IsPrime], Algebra.IsEtaleAt R (RingHom.ker x) →
  ∃ g : T →+* MvPowerSeries σ k, g.comp (algebraMap R T) = s0 ∧ ∀ t, MvPowerSeries.constantCoeff (g t) = x t

def LiesSub : Prop := ∀ [CanP] (B : Base) (D : Datum B) (K1 K2 : Fld) [NumberField K1] [NumberField K2] (h1 : D.kF ≤ K1)
  (h12 : K1 ≤ K2) (h2 : K2 ≤ D.K) (l : ℕ), ArtinGalois.Data.CycExt l K1 K2 →
  ∃ L : DatumLiesOver (D.sub K1 h1 (h12.trans h2)) (D.sub K2 (h1.trans h12) h2), ∀ g, L.ν g = g

def SatPow : Prop := ∀ (B : Base) (R : Subring (Ql B.p)) (a : Multiset ℂ) (f : ℕ),
  (∀ i, (hp B a).coeff i ∈ R) → ∀ i, (hp B (a.map (· ^ f))).coeff i ∈ R



def OccurrenceFieldIndependent : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (H : Type) (C : Cx D c H) (K L : Type) [Field K] [Field L]
  (ι : K →+* L) (y : bT D c →+* K) (i : ℕ), C.FamilyComplexHypotheses → (C.OccursInDegree i (ι.comp y) ↔ C.OccursInDegree i y)


end ArtinGalois.Fam.SubfieldDescentStep
