import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AxisInjectivity.Statements
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.Defs
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
namespace ArtinGalois.Fam.GaloisReciprocityTransfer
open ArtinGalois.Fam
open DworkFamily.St (Qb Zb Ql AbsGaloisRat Gal Ine Fld DecompositionGroupAt)
open ArtinGalois.Data (LieOverSamePlace)

abbrev toK {k : Type} [Field k] [NumberField k] (w : HeightOneSpectrum (𝓞 k)) :
    (w.adicCompletionIntegers k)ˣ →* (w.adicCompletion k)ˣ :=
  Units.map (w.adicCompletionIntegers k).subtype.toMonoidHom

abbrev gU {k : Type} [Field k] [NumberField k] (w : HeightOneSpectrum (𝓞 k)) :
    (𝓞 k)ˣ →* (w.adicCompletionIntegers k)ˣ :=
  Units.map (algebraMap (𝓞 k) (w.adicCompletionIntegers k)).toMonoidHom

abbrev compositeField {B : Base} {D : Datum B} (A : F0 D) : Fld := D.kF ⊔ A.M

def CompositumCMStructure : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D), ∃ (_ : NumberField (compositeField A)) (_ : IsCMField (compositeField A)),
  (∀ x : compositeField A, ((IsCMField.complexConj (compositeField A) x : compositeField A) : Qb) = A.c0 (x : Qb)) ∧ (∀ x ∈ A.Gv, A.c0 x ∈ A.Gv) ∧
  (∀ x ∈ D.F, A.c0 x = x) ∧ A.c0 * A.c0 = 1 ∧
  (∀ P : Ideal Zb, P.IsMaximal → LieOverSamePlace A.Gv P A.Pv → ArtinGalois.Data.Over B.p P) ∧
  (∀ P : Ideal Zb, ArtinGalois.Data.Over B.p P → DecompositionGroupAt P ⊓ Gal D.F ≤ Gal (compositeField A)) ∧
  (∀ P P' : Ideal Zb, LieOverSamePlace A.Gv P A.Pv → LieOverSamePlace A.Gv P' (A.c0 • A.Pv) →
    P.under (𝓞 (compositeField A)) ≠ P'.under (𝓞 (compositeField A)))

def GalOfLoc : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Fld) [NumberField k] [IsCMField k]
  (S : Finset (HeightOneSpectrum (𝓞 k)))
  (χ : ∀ w : HeightOneSpectrum (𝓞 k), (w.adicCompletionIntegers k)ˣ →* Multiplicative ℤ_[p]),
  (∀ w, Continuous (χ w)) → (∀ w ∉ S, χ w = 1) → (∀ u : (𝓞 k)ˣ, ∏ w ∈ S, χ w (gU w u) = 1) →
  ∃ (n : ℕ) (θ : Gal k →* Multiplicative ℤ_[p]), 0 < n ∧ Continuous θ ∧
    (∀ (w : HeightOneSpectrum (𝓞 k)) (P : Ideal Zb) (hP : P.IsMaximal) (hw : P.under (𝓞 k) = w.asIdeal)
      (g : AbsGaloisRat) (hW : g ∈ WeilDeligneTheory.WW k P) (hk : g ∈ Gal k) (b : (w.adicCompletionIntegers k)ˣ),
      (toK w b : w.adicCompletion k) = (WeilDeligneTheory.weilReciprocityMap ⟨k, inferInstance, w, P, hP, hw⟩ ⟨g, hW⟩ : w.adicCompletion k) →
      θ ⟨g, hk⟩ = χ w b ^ n) ∧
    ∀ w : HeightOneSpectrum (𝓞 k), w ∉ S → ∀ P : Ideal Zb, P.IsMaximal → P.under (𝓞 k) = w.asIdeal →
      ∀ (h : AbsGaloisRat) (_ : h ∈ Ine P) (hk : h ∈ Gal k), θ ⟨h, hk⟩ = 1

def ArtinMapEqReciprocityAlongEmbedding : Prop := LocalCorrespondence.LLC → ∀ (F : Fld) [NumberField F] (v : RamanujanSelberg.Pl F) (ar : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec),
  LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ (p : ℕ) [Fact p.Prime] (i : Qb →+* (LocalCorrespondence.lf v).Kb) (σ : Qb →+* Ql p) (P : Ideal Zb)
  (u : (LocalCorrespondence.lf v).W) (g : AbsGaloisRat), RegularReciprocity.St.Over v i → RegularReciprocity.St.InduceSamePrime i σ P → RegularReciprocity.St.IsWeilGroupImage i u g →
  ∃ (hP : P.IsMaximal) (ho : P.under (𝓞 F) = v.asIdeal) (hg : g ∈ WeilDeligneTheory.WW F P),
    (WeilDeligneTheory.weilReciprocityMap ⟨F, inferInstance, v, P, hP, ho⟩ ⟨g, hg⟩ : v.adicCompletion F) = (ar (LocalCorrespondence.lf v) u : (LocalCorrespondence.lf v).K)

def CarriesReciprocity (F k : Fld) [NumberField F] [NumberField k] (v : RamanujanSelberg.Pl F) (w : RamanujanSelberg.Pl k)
    (ν : (w.adicCompletionIntegers k)ˣ →* (v.adicCompletionIntegers F)ˣ) : Prop :=
  Continuous ν ∧ ∀ (P : Ideal Zb) (hP : P.IsMaximal) (hv : P.under (𝓞 F) = v.asIdeal)
    (hw : P.under (𝓞 k) = w.asIdeal) (g : AbsGaloisRat) (hF : g ∈ WeilDeligneTheory.WW F P) (hk : g ∈ WeilDeligneTheory.WW k P)
    (b : (w.adicCompletionIntegers k)ˣ),
    (toK w b : w.adicCompletion k) = (WeilDeligneTheory.weilReciprocityMap ⟨k, inferInstance, w, P, hP, hw⟩ ⟨g, hk⟩ : w.adicCompletion k) →
    (toK v (ν b) : v.adicCompletion F) = (WeilDeligneTheory.weilReciprocityMap ⟨F, inferInstance, v, P, hP, hv⟩ ⟨g, hF⟩ : v.adicCompletion F)

def LocNu : Prop := ∀ (F k : Fld) [NumberField F] [NumberField k], F ≤ k →
  (∀ (v : RamanujanSelberg.Pl F) (w : RamanujanSelberg.Pl k) (P : Ideal Zb) (hP : P.IsMaximal) (hv : P.under (𝓞 F) = v.asIdeal)
    (hw : P.under (𝓞 k) = w.asIdeal), DecompositionGroupAt P ⊓ Gal F ≤ Gal k →
    (∃ ν, CarriesReciprocity F k v w ν) ∧ ∀ (g : AbsGaloisRat) (hF : g ∈ WeilDeligneTheory.WW F P), ∃ hk : g ∈ WeilDeligneTheory.WW k P,
      Valued.v (WeilDeligneTheory.weilReciprocityMap ⟨F, inferInstance, v, P, hP, hv⟩ ⟨g, hF⟩ : v.adicCompletion F) = 1 →
      Valued.v (WeilDeligneTheory.weilReciprocityMap ⟨k, inferInstance, w, P, hP, hw⟩ ⟨g, hk⟩ : w.adicCompletion k) = 1) ∧
  ∀ (v : RamanujanSelberg.Pl F) (w w' : RamanujanSelberg.Pl k) (P : Ideal Zb) (σ : AbsGaloisRat), P.IsMaximal → P.under (𝓞 F) = v.asIdeal →
    P.under (𝓞 k) = w.asIdeal → DecompositionGroupAt P ⊓ Gal F ≤ Gal k → σ ∈ Gal F → (∀ x ∈ k, σ x ∈ k) →
    (σ • P).under (𝓞 k) = w'.asIdeal → ∀ ν ν', CarriesReciprocity F k v w ν → CarriesReciprocity F k v w' ν' →
    ∀ u u' : (𝓞 k)ˣ, ((u' : k) : Qb) = σ⁻¹ ((u : k) : Qb) → ν' (gU w' u) = ν (gU w u')

def N_join : Prop := CompositumCMStructure → GalOfLoc → ArtinMapEqReciprocityAlongEmbedding → LocNu → ArtinGalois.Fam.LocalUnitInjectivity.GalChar
end ArtinGalois.Fam.GaloisReciprocityTransfer
