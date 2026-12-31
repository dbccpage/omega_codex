import Gln.Functoriality.Statements.Statements.AdmissibleFields.Temperedness
import Gln.Functoriality.Statements.Statements.AdmissibleFields.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.SatakeForm.TemperedParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.NumberFieldModels
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.FormAndRepresentation
import Gln.Functoriality.SmallRank.Assembly.CuspForms.Main
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.GlobalConverse
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.LocalConverse
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.Converse
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.FiniteVectors
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanInfinitePlaces.CyclicSubspaces
import Gln.Functoriality.SmallRank.AutomorphicForms.PrimeRankBaseChange.SingleMember
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanInfinitePlaces.HilbertSpaceCoefficient
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
namespace AdmissibleField
namespace OneTemperedPlace
open RamanujanSelberg
open AutomorphicRepresentationsGL hiding WBC IsCusp SCusp blk
open TotallyRealFunctoriality (ofUnitaryCusp)
theorem modelA (H : Prerequisites₂) (F : Type) [Field F] [NumberField F] (a : SolubleTowers.Admissible F) :
    ∃ (k : CharactersWithLocalConditions.Fld) (_ : NumberField k) (σ : k ≃+* F) (pl : RamanujanSelberg.Pl F ≃ RamanujanSelberg.Pl k), SolubleTowers.Adm k ∧
      ∀ f : RamanujanSelberg.Form F, ∃ π : AutomorphicRepresentationsGL.UC k, CyclicBaseChange.FormModel σ pl f π := by
  obtain ⟨k, k', _, _, _, s, σ, -, -, -, hT, hAd, -⟩ := H.model₂ F F
  refine ⟨k, inferInstance, s, AutomorphicRepresentationsGL.plE s, hAd a, fun f => ?_⟩
  obtain ⟨y, hn, hs, hi, hj, ht⟩ := CyclicBaseChange.FormCuspidalModel.dnG f
  obtain ⟨x, r, hx⟩ := CyclicBaseChange.FormCuspidalModel.rel s y
  refine ⟨x, ⟨r.hn.trans hn, fun v a h => ?_, fun τ l h => (r.hinf τ).trans (hi τ l h), fun P v h => hx P v (hj P v h),
    fun T => ht (RamanujanSelberg.ClauseTransportFieldIso.temperedCondition_of_rel r (RamanujanSelberg.TemperedSatakeParameter.temperedCondition_of_tempered ⟨H.I, H.Z⟩ H.jacB x T))⟩⟩
  obtain ⟨p, e⟩ := hs v a h
  exact ⟨(r.hsph v).2 p, (r.hsat v p).trans e⟩
theorem model2 (H : Prerequisites₂) (F : Type) [Field F] [NumberField F] (a : SolubleTowers.Admissible F) :
    ∃ (k : CharactersWithLocalConditions.Fld) (_ : NumberField k) (pl : RamanujanSelberg.Pl F ≃ RamanujanSelberg.Pl k), SolubleTowers.Adm k ∧
      ∀ f : Form F, ∃ (π₀ : Cusp F (Fin f.n)) (π : UC k), (∀ v a, Sat v f.φ a → satR π₀ v = a) ∧
        (∀ P v, CyclicBaseChange.JacquetExponentsSatisfy P (π₀.loc v) → CyclicBaseChange.JacquetExponentsSatisfy P (π.1.2.loc (pl v))) ∧ (TotallyRealAndCMFunctoriality.Tempered π → f.Tempered) := by
  obtain ⟨k, k', _, _, _, s, σ, -, -, -, hT, hAd, -⟩ := H.model₂ F F
  refine ⟨k, inferInstance, AutomorphicRepresentationsGL.plE s, hAd a, fun f => ?_⟩
  obtain ⟨⟨⟨m, π₀⟩, h0, hu⟩, hn, hs, hi, hj, ht⟩ := CyclicBaseChange.FormCuspidalModel.dnG f
  obtain ⟨x, r, hx⟩ := CyclicBaseChange.FormCuspidalModel.rel s ⟨⟨m, π₀⟩, h0, hu⟩
  obtain ⟨n, φ, pos, cusp⟩ := f
  simp only at hn
  subst hn
  exact ⟨π₀, x, fun v a h => (hs v a h).2, fun P v h => hx P v h, fun T => ht (RamanujanSelberg.ClauseTransportFieldIso.temperedCondition_of_rel r (RamanujanSelberg.TemperedSatakeParameter.temperedCondition_of_tempered ⟨H.I, H.Z⟩ H.jacB x T))⟩
theorem tempered_of_temperedAE₄ (H : Prerequisites₂) (F : Type) [Field F] [NumberField F] (h : SolubleTowers.Admissible F) (f : RamanujanSelberg.Form F) (hf : f.IsTemperedAtAlmostAllPlaces) :
    f.Tempered := by
  obtain ⟨k, _, σ, pl, ak, m⟩ := modelA H F h
  obtain ⟨π, M⟩ := m f
  refine M.tmp (H.t4A k ak π ?_)
  have e : ∀ᶠ v in cofinite, CMBaseChange.Tp {ofUnitaryCusp π} (pl v) := hf.mono fun v ⟨a, ha, hn⟩ => by
    obtain ⟨s, e⟩ := M.sat v a ha
    refine ⟨AutomorphicTensorProduct.isobaric_spherical_singleton_iff.2 s, fun α hα => hn α ?_⟩
    rw [AutomorphicTensorProduct.isobaric_satake_singleton] at hα
    exact e ▸ hα
  have e2 := pl.symm.injective.tendsto_cofinite.eventually e
  exact e2.mono fun v h => by simpa using h
theorem tempered_of_exists_tempered_finite_place (H : Prerequisites₂) (o : In.TemperedOfOneFinitePlace) (F : Type) [Field F] [NumberField F] (h : SolubleTowers.Admissible F) (f : Form F) (hE : CyclicBaseChange.IsHeckeEigenformAlmostEverywhere f.φ)
    (ht : ∃ v, IsTemperedAtPlace (finitePlaceEmbedding v) f.φ) : f.Tempered := by
  obtain ⟨v, ψ, hψ, hP, μ, _, _, hL⟩ := ht
  obtain ⟨k, _, pl, ak, m⟩ := model2 H F h
  obtain ⟨π₀, π, hs, hj, ht⟩ := m f
  obtain ⟨ad, B, hB, hc, -⟩ := RamanujanSelberg.formCoefficientToAllCoefficients_holds RamanujanSelberg.strongMultiplicityOneSatake_holds F f.n ψ π₀ v μ f.pos hψ (by
    filter_upwards [hE, hP] with u ⟨a, h⟩ h2
    exact (hs u a h).symm ▸ h2 a h) inferInstance inferInstance
  have jb := (RamanujanSelberg.casselmanCriterionConverse_holds F f.n v _ B (RamanujanSelberg.satakeLocalComponentProperties_holds F f.n π₀ v).1 ad hB).1 (hc fun ν hν p hp => hL ν hν p hp)
  have jp : CyclicBaseChange.JacquetExponentsSatisfy (· ≤ 1) (π₀.loc v) := ⟨SymplecticTransfer.unif v, UnitarySimilitudeShimura.HeckePolynomialTransfer.val_unif, fun i i0 i1 y c hy he => jb i i0 i1 _ UnitarySimilitudeShimura.HeckePolynomialTransfer.val_unif y c hy he⟩
  exact ht (o k ak π ⟨pl v, (H.jacT k π _ (hj _ v jp)).1⟩)
theorem oneInf (H : Prerequisites₂) (o : In.TemperedOfHalfIntegralExponents) (F : Type) [Field F] [NumberField F] (h : SolubleTowers.Admissible F) (f : Form F)
    (ht : ∃ τ, CyclicBaseChange.IsTemperedAtInfinitePlace τ f.φ) : f.Tempered := by
  obtain ⟨τ, l, il, hl⟩ := ht
  obtain ⟨k, _, σ, pl, ak, m⟩ := modelA H F h
  obtain ⟨π, M⟩ := m f
  refine M.tmp (o k ak π ⟨τ.comp (σ : k →+* F), fun e he => ?_⟩)
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 he
  exact hl z (M.inf τ l il ▸ hz)
theorem convI : CyclicBaseChange.V.ArchimedeanTemperedConverse :=
  CyclicBaseChange.V.archimedeanTemperedConverse_holds (fun 𝕜 _ => ⟨CyclicBaseChange.V.smallLowerBlockVolume_holds 𝕜, CyclicBaseChange.V.hold 𝕜, CyclicBaseChange.V.kFiniteCoefficientDecay_holds 𝕜, CyclicBaseChange.V.langlandsLimitAgainstDecay_holds 𝕜, CyclicBaseChange.V.zer 𝕜⟩) CyclicBaseChange.V.hilEx CyclicBaseChange.V.invariantProbMeasureUnique_holds CyclicBaseChange.V.mem
end OneTemperedPlace
open OneTemperedPlace
theorem endOne (H : Prerequisites₂) (oF : In.TemperedOfOneFinitePlace) (oI : In.TemperedOfHalfIntegralExponents) : OneTemperedPlaceSuffices := fun F _ _ hF f hE ht => by
  rcases ht with ht | ht
  · exact tempered_of_exists_tempered_finite_place H oF F hF f hE ht
  obtain ⟨π, n, s, -⟩ := RamanujanSelberg.dnF F f
  obtain ⟨f', n', s', i'⟩ := RamanujanSelberg.up F π
  have of : RamanujanSelberg.IsVectorOf₂ f π := ⟨n.symm, hE.mono fun v ⟨a, h⟩ => by rw [(s v a h).2]; exact h⟩
  have t : ∃ τ, CyclicBaseChange.IsTemperedAtInfinitePlace τ f'.φ := by
    rcases ht with ⟨w, hw, t⟩ | ⟨w, hw, t⟩
    · exact ⟨w.embedding, _, i' _, CyclicBaseChange.V.GlobalToHilbertCoefficient.halfR hw ((convI F π f of).1 w hw t)⟩
    · exact ⟨w.embedding, _, i' _, CyclicBaseChange.V.GlobalToHilbertCoefficient.halfC hw ((convI F π f of).2 w hw t)⟩
  refine tempered_of_temperedAE₄ H F hF f (hE.mono fun v ⟨a, h⟩ => ⟨a, h, (oneInf H oI F hF f' t).2.2.2.1 v a ?_⟩)
  obtain ⟨p, e⟩ := s v a h
  rw [← e]; exact s' v p
end AdmissibleField
