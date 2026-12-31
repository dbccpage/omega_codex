import Gln.ArtinConjecture.GaloisFields.Statements.BrauerInduction.TraceConjugation
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGalois.CharacterRestrictionTraces
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf)
def ConjMult : Prop := AllL fun _ _ r => ∀ (F L : DworkFamily.St.Fld) [NumberField F] [NumberField L] (h : F ≤ L),
  FiniteDimensional ℚ L → (letI := ArtinGalois.alg h; IsGalois F L) → ∀ A : RamanujanSelberg.RealIsobaricSum F, IsSum A → ∀ u : RamanujanSelberg.Pl F,
  ∀ (M M' : DworkFamily.St.Fld) [NumberField M] [NumberField M'] (hM : F ≤ M) (hM' : F ≤ M'),
    ArtinGalois.FieldTowers.ALayer F L M → ArtinGalois.FieldTowers.ALayer F L M' →
  ∀ σ ∈ DworkFamily.St.Gal F, M.map (σ : DworkFamily.St.Qb →ₐ[ℚ] DworkFamily.St.Qb) = M' →
  ∀ (SM : RamanujanSelberg.RealIsobaricSum M), IsSum SM → (letI := ArtinGalois.alg hM; EqAtAlmostAllPlaces (isobaricSumDatum SM) (res M (isobaricSumDatum A))) → ∀ ψ : Fam M, OfSum r SM ψ →
  ∃ (SM' : RamanujanSelberg.RealIsobaricSum M') (ψ' : Fam M'), IsSum SM' ∧ (letI := ArtinGalois.alg hM'; EqAtAlmostAllPlaces (isobaricSumDatum SM') (res M' (isobaricSumDatum A))) ∧
    OfSum r SM' ψ' ∧ ∃ hn : ψ.n = ψ'.n,
  ∀ (w : RamanujanSelberg.Pl M) (w' : RamanujanSelberg.Pl M') (e : LocalCorrespondence.Ext (lf u) (lf w)) (e' : LocalCorrespondence.Ext (lf u) (lf w')) (i : DworkFamily.St.Qb →+* (lf u).Kb),
    (letI := ArtinGalois.alg hM; e.Over) → (letI := ArtinGalois.alg hM'; e'.Over) → RegularReciprocity.St.Over u i →
    RegularReciprocity.St.Over w (e.b.toRingHom.comp (i.comp (σ : DworkFamily.St.Qb →+* DworkFamily.St.Qb))) → RegularReciprocity.St.Over w' (e'.b.toRingHom.comp i) →
    ∀ (μ : (lf u).W →* ℂˣ) (μ₁ : (lf w).W →* ℂˣ) (μ₂ : (lf w').W →* ℂˣ), IsOpen {g | μ g = 1} →
      (∀ g' g, e.Im g' g → μ₁ g' = μ g) → (∀ g' g, e'.Im g' g → μ₂ g' = μ g) →
      mult (hn ▸ ψ.fin w : LocalCorrespondence.WD (lf w) ψ'.n) μ₁ = mult (ψ'.fin w') μ₂
def ConjMultN : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.E.Ops → ConjMult
end ArtinGalois.CharacterRestrictionTraces
