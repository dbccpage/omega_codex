import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.LocalRankBound
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGalois.EntirenessBoundedConductor
def BCLocAll : Prop := ∀ (k K : DworkFamily.St.Fld) [NumberField k] [IsCMField k] [NumberField K] (h : k ≤ K) (N : ℕ)
  (f : RamanujanSelberg.Form k), ArtinGalois.FieldTowers.Polarised N f → ∀ SK : RamanujanSelberg.RealIsobaricSum K, (∀ i, ArtinGalois.Aut.Sph (SK.f i).φ) →
  (letI := ArtinGalois.alg h; ∀ᶠ u : RamanujanSelberg.Pl K in cofinite, ∃ a, RamanujanSelberg.Sat (u.under (𝓞 k)) f.φ a ∧
    SK.HasIsobaricSatakeParameters u (a.map fun z => z ^ u.asIdeal.inertiaDeg (𝓞 k))) →
  ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r →
  ∀ (w : RamanujanSelberg.Pl k) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f.n), ArtinGalois.Aut.Loc w f.φ σ →
  letI := ArtinGalois.alg h; ∀ (u : RamanujanSelberg.Pl K) (j : LocalCorrespondence.Ext (LocalCorrespondence.lf w) (LocalCorrespondence.lf u)), u.under (𝓞 k) = w → j.Over →
    ∃ V : LocalCorrespondence.WD (LocalCorrespondence.lf u) f.n, LocalCorrespondence.WD.IsRes j (r _ f.n σ) V ∧ ArtinGalois.Aut.IsobaricHasFiniteParameter r u SK V
def BCDeepL : Prop := BCLocAll → BCDeep
end ArtinGalois.EntirenessBoundedConductor
