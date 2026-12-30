import Mathlib
import Gln.ArtinConjecture.AllFieldsProofs.Statements.SatoTate.Lemmas
import Gln.ArtinConjecture.AllFieldsProofs.Statements.MainTheorem.Defs

set_option autoImplicit false

noncomputable section

open scoped NumberField Real Pointwise
open IsDedekindDomain NumberField Filter Topology Asymptotics DworkFamily.St

namespace ArtinAllFieldsProofs.SatoTateObjects

open ArtinAllFieldsProofs.ST
open scoped Classical

abbrev incl {K F : Fld} (h : K ≤ F) : K →+* F := (IntermediateField.inclusion h).toRingHom

abbrev up {K F : Fld} (E : WeierstrassCurve K) (h : K ≤ F) : WeierstrassCurve F := E.map (incl h)

abbrev Pts {K : Fld} (E : WeierstrassCurve K) : Type := (E.toAffine.baseChange Qb).Point

def act {K : Fld} (E : WeierstrassCurve K) (g : Gal K) : Pts E →+ Pts E :=
  WeierstrassCurve.Affine.Point.map (W' := E.toAffine)
    ((IntermediateField.fixingSubgroupEquiv K g).toAlgHom)

abbrev Tors {K : Fld} (E : WeierstrassCurve K) : AddSubgroup (Pts E) := AddCommGroup.torsion (Pts E)

def geometricTorsion {K : Fld} (E : WeierstrassCurve K) (M : ℕ) : AddSubgroup (Pts E) :=
  (nsmulAddMonoidHom (α := Pts E) M).ker

def torsCoords {K : Fld} (E : WeierstrassCurve K) (M : ℕ) : Set Qb :=
  {z | ∃ (x y : Qb) (h : (E.toAffine.baseChange Qb).Nonsingular x y),
    (WeierstrassCurve.Affine.Point.some x y h : Pts E) ∈ geometricTorsion E M ∧ (z = x ∨ z = y)}

def torsField {K : Fld} (E : WeierstrassCurve K) (M : ℕ) : Fld :=
  K ⊔ IntermediateField.adjoin ℚ (torsCoords E M)

def frobRoots (a q : ℤ) : ℂ × ℂ :=
  (((a : ℂ) + ((a : ℂ) ^ 2 - 4 * q) ^ (1 / 2 : ℂ)) / 2, ((a : ℂ) - ((a : ℂ) ^ 2 - 4 * q) ^ (1 / 2 : ℂ)) / 2)

def trueRoots (n : ℕ) (a q : ℤ) : Multiset ℂ :=
  (Multiset.range (n + 1)).map fun i => (frobRoots a q).1 ^ i * (frobRoots a q).2 ^ (n - i)

def trueSat (n : ℕ) (a q : ℤ) : Multiset ℂ :=
  (trueRoots n a q).map fun z => z / ((Real.sqrt q : ℝ) : ℂ) ^ n

def satAt {F : Fld} [NumberField F] (E : WeierstrassCurve F) (n : ℕ) (v : HeightOneSpectrum (𝓞 F)) :
    Multiset ℂ :=
  trueSat n (frobTrace E v) (normPlace v)

def wtTriv {F : Type} [Field F] (n : ℕ) : (F →+* ℂ) → Fin (n + 1) → ℤ := fun _ j => -(j.val : ℤ)

def Aut {K : Fld} (E : WeierstrassCurve K) (n : ℕ) (F : Fld) [NumberField F] (h : K ≤ F) : Prop :=
  ∃ A : AutomorphicRepresentation.Rep F (n + 1), A.Cuspidal ∧ ArtinAllFieldsProofs.Top.HasWt A (wtTriv n) ∧
    ∀ᶠ v in cofinite, A.HasSatakeParameters v (satAt (up E h) n v)

def SymmetricPowerTraceAsymptotic {F : Fld} [NumberField F] (E : WeierstrassCurve F) (n : ℕ) : Prop :=
  (fun x : ℝ => ∑ᶠ v ∈ goodUpTo E x, symTrace n (frobAngle E v)) =o[atTop] (fun x : ℝ => x / Real.log x)

def Ordinary {K : Fld} [NumberField K] (E : WeierstrassCurve K) (p : ℕ) : Prop :=
  p.Prime ∧ 5 ≤ p ∧ ArtinAllFieldsProofs.Top.Splits p K ∧
    ∀ v : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ v.asIdeal → GoodAt E v ∧ ¬ (p : ℤ) ∣ frobTrace E v

def restrictEmbedding₂ (M : Fld) (g : AbsGaloisRat) : M →ₐ[ℚ] Qb := g.toAlgHom.comp M.val

def share (K M : Fld) (C : Set AbsGaloisRat) : ℝ :=
  ((restrictEmbedding₂ M '' C).ncard : ℝ) / ((restrictEmbedding₂ M '' (Gal K : Set AbsGaloisRat)).ncard : ℝ)

def fixOf (M : Fld) (g : AbsGaloisRat) : Fld :=
  IntermediateField.fixedField (Subgroup.closure {g} ⊔ Gal M)

def resDeg {F F' : Fld} [NumberField F] [NumberField F'] (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 F')) : ℕ :=
  Nat.log (normPlace v) (normPlace w)

def IsBC {F F' : Fld} [NumberField F] [NumberField F'] {N : ℕ} (A : AutomorphicRepresentation.Rep F N) (B : AutomorphicRepresentation.Rep F' N) : Prop :=
  ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, ∃ a, A.HasSatakeParameters v a ∧
    ∀ (P : Ideal Zb) (w : HeightOneSpectrum (𝓞 F')), P.IsMaximal → P.under (𝓞 F) = v.asIdeal →
      w.asIdeal = P.under (𝓞 F') → B.HasSatakeParameters w (a.map fun z => z ^ resDeg v w)

def GalInv (F : Fld) {F' : Fld} [NumberField F'] {N : ℕ} (B : AutomorphicRepresentation.Rep F' N) : Prop :=
  ∀ᶠ w : HeightOneSpectrum (𝓞 F') in cofinite, ∀ (w' : HeightOneSpectrum (𝓞 F')) (P Q : Ideal Zb),
    P.IsMaximal → Q.IsMaximal → w.asIdeal = P.under (𝓞 F') → w'.asIdeal = Q.under (𝓞 F') →
    (∃ σ ∈ Gal F, σ • P = Q) → ∀ a, B.HasSatakeParameters w a ↔ B.HasSatakeParameters w' a

def IsTwist {F : Fld} [NumberField F] {N : ℕ} (A : AutomorphicRepresentation.Rep F N) (ψ : Gal F →* ℂˣ) (A' : AutomorphicRepresentation.Rep F N) : Prop :=
  ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, ∀ (P : Ideal Zb) (g : AbsGaloisRat) (hg : g ∈ Gal F),
    P.IsMaximal → P.under (𝓞 F) = v.asIdeal → IsFrob F P g →
      ∀ a, A.HasSatakeParameters v a → A'.HasSatakeParameters v (a.map fun z => ((ψ ⟨g, hg⟩ : ℂˣ) : ℂ) * z)

def InfAt {F : Fld} [NumberField F] {N : ℕ} (A : AutomorphicRepresentation.Rep F N) (τ : F →+* ℂ) : Set (Multiset ℂ) :=
  {l | ∃ φ ∈ A.V, φ ∉ A.W ∧ RamanujanSelberg.HasInfinitesimalCharacter τ (ArtinAllFieldsProofs.Top.twist ((1 - (N : ℂ)) / 2) φ) l}

end ArtinAllFieldsProofs.SatoTateObjects
