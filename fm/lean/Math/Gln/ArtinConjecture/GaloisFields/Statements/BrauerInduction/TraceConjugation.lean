import Gln.ArtinConjecture.GaloisFields.Statements.BrauerInduction.Families
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicBaseChange.TraceCompatibility
set_option autoImplicit false
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGalois.CharacterRestrictionTraces
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf)

def TrConj : Prop := ∀ (x : LocalCorrespondence.LF) (n : ℕ) (V : LocalCorrespondence.WD x n) (τ : x.Kb ≃ₐ[x.K] x.Kb) (g h : x.W),
  (∀ z, (h : Gal(x.Kb/x.K) × Multiplicative ℤ).1 z = τ ((g : Gal(x.Kb/x.K) × Multiplicative ℤ).1 (τ.symm z))) →
    V.tr h = V.tr g

def CompletionExtensionUnique : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] (w : RamanujanSelberg.Pl K)
  (e e' : LocalCorrespondence.Ext (lf (w.under (𝓞 F))) (lf w)), e.Over → e'.Over → e.f = e'.f

def ExtMid : Prop := ∀ (F E K : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Field K] [NumberField K]
  [Algebra F E] [Algebra E K] [Algebra F K] [IsScalarTower F E K] (v : RamanujanSelberg.Pl F) (u : RamanujanSelberg.Pl E) (w : RamanujanSelberg.Pl K),
  u.under (𝓞 F) = v → w.under (𝓞 E) = u → ∀ e : LocalCorrespondence.Ext (lf v) (lf w), e.Over →
    ∃ (e₁ : LocalCorrespondence.Ext (lf v) (lf u)) (e₂ : LocalCorrespondence.Ext (lf u) (lf w)), e₁.Over ∧ e₂.Over ∧ ∀ z, e.b z = e₂.b (e₁.b z)

def ParameterTransportDegreeOne : Prop := ∀ (x y : LocalCorrespondence.LF) (e : LocalCorrespondence.Ext x y), Function.Surjective e.f → x.q = y.q →
  ∀ (n : ℕ) (V' : LocalCorrespondence.WD y n), ∃ V : LocalCorrespondence.WD x n, V.N = V'.N ∧ (∀ w' w, e.Im w' w → V.ρ w = V'.ρ w') ∧
    (SmallF V' → SmallF V)

def DecLayer : Prop := ∀ (F L : DworkFamily.St.Fld) [NumberField F] [NumberField L] (h : F ≤ L),
  FiniteDimensional ℚ L → (letI := ArtinGalois.alg h; IsGalois F L) → ∀ u : RamanujanSelberg.Pl F, ArtinGalois.BrauerParameterFamilies.UnrIn F L h u →
  ∀ i : DworkFamily.St.Qb →+* (lf u).Kb, RegularReciprocity.St.Over u i →
  ∀ (M₀ : DworkFamily.St.Fld) [NumberField M₀] (hM₀ : F ≤ M₀),
    DworkFamily.St.Gal M₀ = Subgroup.closure {g | g ∈ DworkFamily.St.Gal F ∧ ∃ w, RegularReciprocity.St.IsWeilGroupImage i w g} ⊔ DworkFamily.St.Gal L →
    ArtinGalois.FieldTowers.ALayer F L M₀ ∧ ∃ (w₀ : RamanujanSelberg.Pl M₀) (i₀ : DworkFamily.St.Qb →+* (lf w₀).Kb) (e₀ : LocalCorrespondence.Ext (lf u) (lf w₀)),
      RegularReciprocity.St.Over w₀ i₀ ∧ (letI := ArtinGalois.alg hM₀; w₀.asIdeal.under (𝓞 F) = u.asIdeal ∧ e₀.Over) ∧
      Function.Surjective e₀.f ∧ (lf u).q = (lf w₀).q ∧ ∀ z, i₀ z = e₀.b (i z)

def Lift : Prop := ∀ (E E' : DworkFamily.St.Fld) [NumberField E] [NumberField E'] (h : E ≤ E') (w : RamanujanSelberg.Pl E) (w' : RamanujanSelberg.Pl E'),
  (letI := ArtinGalois.alg h; w'.under (𝓞 E) = w) → ∀ (i : DworkFamily.St.Qb →+* (lf w).Kb) (i' : DworkFamily.St.Qb →+* (lf w').Kb)
    (e : LocalCorrespondence.Ext (lf w) (lf w')), RegularReciprocity.St.Over w i → RegularReciprocity.St.Over w' i' → (letI := ArtinGalois.alg h; e.Over) →
    (∀ z, i' z = e.b (i z)) → ∀ (g : (lf w).W) (γ : DworkFamily.St.AbsGaloisRat), RegularReciprocity.St.IsWeilGroupImage i g γ → γ ∈ DworkFamily.St.Gal E' → ∃ g', e.Im g' g

def ConjTr : Prop := AllL fun _ _ r => ∀ (F L : DworkFamily.St.Fld) [NumberField F] [NumberField L] (h : F ≤ L),
  FiniteDimensional ℚ L → (letI := ArtinGalois.alg h; IsGalois F L) → ∀ A : RamanujanSelberg.RealIsobaricSum F, IsSum A → ∀ u : RamanujanSelberg.Pl F,
  ∀ (M M' : DworkFamily.St.Fld) [NumberField M] [NumberField M'] (hM : F ≤ M) (hM' : F ≤ M'),
    ArtinGalois.FieldTowers.ALayer F L M → ArtinGalois.FieldTowers.ALayer F L M' →
  ∀ σ ∈ DworkFamily.St.Gal F, M.map (σ : DworkFamily.St.Qb →ₐ[ℚ] DworkFamily.St.Qb) = M' →
  ∀ (SM : RamanujanSelberg.RealIsobaricSum M), IsSum SM → (letI := ArtinGalois.alg hM; EqAtAlmostAllPlaces (isobaricSumDatum SM) (res M (isobaricSumDatum A))) → ∀ ψ : Fam M, OfSum r SM ψ →
  ∃ (SM' : RamanujanSelberg.RealIsobaricSum M') (ψ' : Fam M'), IsSum SM' ∧ (letI := ArtinGalois.alg hM'; EqAtAlmostAllPlaces (isobaricSumDatum SM') (res M' (isobaricSumDatum A))) ∧
    OfSum r SM' ψ' ∧
  ∀ (w : RamanujanSelberg.Pl M) (w' : RamanujanSelberg.Pl M') (e : LocalCorrespondence.Ext (lf u) (lf w)) (e' : LocalCorrespondence.Ext (lf u) (lf w')) (i : DworkFamily.St.Qb →+* (lf u).Kb),
    (letI := ArtinGalois.alg hM; e.Over) → (letI := ArtinGalois.alg hM'; e'.Over) → RegularReciprocity.St.Over u i →
    RegularReciprocity.St.Over w (e.b.toRingHom.comp (i.comp (σ : DworkFamily.St.Qb →+* DworkFamily.St.Qb))) → RegularReciprocity.St.Over w' (e'.b.toRingHom.comp i) →
    ∀ h g g', e.Im g h → e'.Im g' h → (ψ'.fin w').tr g' = (ψ.fin w).tr g

def EmbUp : Prop := ∀ (E E' : DworkFamily.St.Fld) [NumberField E] [NumberField E'] (h : E ≤ E') (w : RamanujanSelberg.Pl E)
  (i : DworkFamily.St.Qb →+* (lf w).Kb), RegularReciprocity.St.Over w i → ∃ (w' : RamanujanSelberg.Pl E') (i' : DworkFamily.St.Qb →+* (lf w').Kb) (e : LocalCorrespondence.Ext (lf w) (lf w')),
    (letI := ArtinGalois.alg h; w'.under (𝓞 E) = w ∧ e.Over) ∧ RegularReciprocity.St.Over w' i' ∧ ∀ z, i' z = e.b (i z)

def EmbConj : Prop := ∀ (F : DworkFamily.St.Fld) [NumberField F] (u : RamanujanSelberg.Pl F) (i i' : DworkFamily.St.Qb →+* (lf u).Kb),
  RegularReciprocity.St.Over u i → RegularReciprocity.St.Over u i' → ∃ δ ∈ DworkFamily.St.Gal F, ∀ z, i' z = i (δ z)

def RankEq : Prop := AllExt fun F K _ _ _ _ _ => ∀ (S : RamanujanSelberg.RealIsobaricSum F) (S' : RamanujanSelberg.RealIsobaricSum K), IsSum S → IsSum S' →
  EqAtAlmostAllPlaces (isobaricSumDatum S') (res K (isobaricSumDatum S)) → S'.rank = S.rank

def LayerTrGlue : Prop := TrConj → ExtMid → ParameterTransportDegreeOne → DecLayer → Lift → ConjTr → EmbUp → EmbConj → RankEq →
  ArtinGalois.BrauerParameterFamilies.LayerTrN

end ArtinGalois.CharacterRestrictionTraces
