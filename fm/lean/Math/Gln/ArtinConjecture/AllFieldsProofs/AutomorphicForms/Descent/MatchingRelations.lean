import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.Descent.Defs
set_option autoImplicit false
noncomputable section
namespace ThetaMeasures.Desc
open DworkFamily.St ArtinGalois.Aut ArtinGalois.Data NumberField

variable {p : ℕ} [Fact p.Prime]

def Shift {F : Type} [Field F] [NumberField F] (S : RamanujanSelberg.RealIsobaricSum F) (x : ℝ) : Prop := ∀ i, S.x i = x

def FrobAt {n : ℕ} (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (ρ : Rep p n) (v : RamanujanSelberg.Pl K) (a : Multiset ℂ) : Prop :=
  ∀ Q : Ideal Zb, Q.IsMaximal → v.asIdeal = Q.under (𝓞 K) → ∀ g, IsFrob K Q g →
    (ρ g⁻¹).val.charpoly = ((a.map fun z => Polynomial.X - Polynomial.C z).prod).map ι.symm.toRingHom

def MatchOff {n : ℕ} (ι : Ql p ≃+* ℂ) (F : Fld) [NumberField F] (S0 : Finset ℕ) (ρ : Rep p n) (S : RamanujanSelberg.RealIsobaricSum F) : Prop :=
  (∃ x, Shift S x) ∧ (∀ j, Sph (S.f j).φ) ∧ ∀ v : RamanujanSelberg.Pl F, (∀ l ∈ S0, l.Prime → (l : 𝓞 F) ∉ v.asIdeal) →
    ∃ a, IsobaricHasSatakeParameter S v a ∧ FrobAt ι F ρ v a

def IsBaseChangeOfSum {F K : Fld} [NumberField F] [NumberField K] (h : F ≤ K) (Sd : RamanujanSelberg.RealIsobaricSum F) (S : RamanujanSelberg.RealIsobaricSum K) : Prop :=
  letI := ArtinGalois.alg h
  (∀ x, Shift Sd x → Shift S x) ∧ (∀ j, Sph (S.f j).φ) ∧ S.rank = Sd.rank ∧ Sd.r ≤ S.r ∧
  (∀ᶠ w in Filter.cofinite, ∀ a, IsobaricHasSatakeParameter Sd (w.under (𝓞 F)) a →
    IsobaricHasSatakeParameter S w (a.map (· ^ w.asIdeal.inertiaDeg (𝓞 F)))) ∧
  (∀ (w : InfinitePlace K) (hw : w.IsComplex) (hv : (w.comap (algebraMap F K)).IsComplex) (P : Multiset (ℤ × ℂ)),
    IsobaricHasComplexParameter _ hv Sd P → IsobaricHasComplexParameter w hw S (orient (w.comap (algebraMap F K)) w P)) ∧
  ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ (w : RamanujanSelberg.Pl K) (e : LocalCorrespondence.Ext (LocalCorrespondence.lf (w.under (𝓞 F))) (LocalCorrespondence.lf w)), e.Over →
    ∀ (k : ℕ) (U : LocalCorrespondence.WD (LocalCorrespondence.lf (w.under (𝓞 F))) k), IsobaricHasFiniteParameter r (w.under (𝓞 F)) Sd U →
      ∃ V : LocalCorrespondence.WD (LocalCorrespondence.lf w) k, IsobaricHasFiniteParameter r w S V ∧ (∀ w' w0, e.Im w' w0 → V.tr w' = U.tr w0) ∧ (V.N = 0 → U.N = 0)

end ThetaMeasures.Desc
