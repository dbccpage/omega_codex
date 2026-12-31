import Gln.ArtinConjecture.GaloisFields.Statements.BrauerInduction.LocalComponentExtension
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGalois.CharacterMultiplicity
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf)
def XiUnr : Prop := AllL fun _ _ r => ∀ (F M L : DworkFamily.St.Fld) [NumberField F] [NumberField M] [NumberField L]
  (hM : F ≤ M) (hL : M ≤ L), FiniteDimensional ℚ L → (letI := ArtinGalois.alg (hM.trans hL); IsGalois F L) →
  ∀ ξ : RamanujanSelberg.Form M, ArtinGalois.InducedDatumApproximation.FinChar ξ → (letI := ArtinGalois.alg hL; EqAtAlmostAllPlaces (res L (cuspFormDatum ξ)) 1) → ∀ c : Fam M, OfForm r ξ c →
  ∀ u : RamanujanSelberg.Pl F, ArtinGalois.BrauerParameterFamilies.UnrIn F L (hM.trans hL) u → letI := ArtinGalois.alg hM;
  ∀ (w : RamanujanSelberg.Pl M) (e : LocalCorrespondence.Ext (lf u) (lf w)), w.asIdeal.under (𝓞 F) = u.asIdeal → e.Over →
    ∀ g' : (lf w).W, LocalCorrespondence.LF.deg g' = 0 → (c.fin w).ρ g' = 1
def XiExtN : Prop := XiUnr → XiExt
end ArtinGalois.CharacterMultiplicity
