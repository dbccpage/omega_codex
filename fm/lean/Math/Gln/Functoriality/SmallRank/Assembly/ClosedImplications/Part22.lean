import Gln.Functoriality.SmallRank.Assembly.EndTheorems.Part03
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part02
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part21
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.E.GL2BaseChangeComposition
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le)
variable {F L : Fld} [NumberField F] [NumberField L]
include hGA1 in
theorem _root_.FurtherClosedImplications.FurtherAutomorphicImplications.E.GL2BaseChangeComposition.eventually_good_place (π : CF F) : ∀ᶠ v in cofinite, IsUnramifiedAtConjugates π v := by
  by_cases c : Nonempty (IsCMField F)
  · obtain ⟨_⟩ := c
    have a := AutomorphicTensorProduct.sph_ev (ClosedImplications.SO.M.I hGA1) ({π} : Isob F)
    have b : ∀ᶠ v in cofinite, SphI {π} (AutomorphicTensorProduct.cv v) := (TotallyRealFunctoriality.complexConjPlace_injective.tendsto_cofinite).eventually a
    exact (a.and b).mono fun v e => ⟨e.1, by intro _; exact e.2⟩
  · exact (AutomorphicTensorProduct.sph_ev (ClosedImplications.SO.M.I hGA1) ({π} : Isob F)).mono fun v e => ⟨e, by intro i; exact absurd ⟨i⟩ c⟩
include hGA1 in
theorem _root_.FurtherClosedImplications.FurtherAutomorphicImplications.E.GL2BaseChangeComposition.key (b : BaseChangeTotallyComplex) {π : CF F} (tr : TotallyRealFunctoriality.IsTotallyRealOrCM₂ F) (rk : π.rk = 2) (un : π.f.Unitary) (h : F ≤ L) (B : Finset (AutomorphicTensorProduct.Pl L)) :
    ∃ χ X, TotallyRealFunctoriality.Dbl (tv h π) χ X ∧ DoubledSumLocalBehaviour h π B X ∧ (∀ v ∈ B, TotallyRealFunctoriality.TrivAt χ v) ∧ ∃ p ∉ B, ¬ χ.Unr p := by
  obtain ⟨E, _, s, σ, χ, cmE, C, hR, hK⟩ := SolubleTowers.M.qe L (B.image (und (rationals_le L)))
  obtain ⟨nEK, p, hp, hpu⟩ := hK L le_rfl
  obtain ⟨_, -, -⟩ := SolubleTowers.twF.2.2.2.2.2.2 L E
  rcases SolubleTowers.cmp Q0 E 2 s σ χ C Nat.prime_two L (L ⊔ E) (rationals_le L) rfl with c | ⟨τ₀, τ, -, D⟩
  · exact absurd c nEK
  have totC : IsTotallyComplex (L ⊔ E : Fld) := SolubleTowers.CyclicPatching.isTotallyComplex_of_le₃ le_sup_right inferInstance
  have hF₁ : F ≤ L ⊔ E := h.trans D.le
  obtain ⟨A₁, uA, rA, eA, iA⟩ := b F (L ⊔ E) hF₁ π tr rk un totC
  have AI := (ClosedImplications.AutomorphicImplications.C.automorphicInduction_totallyComplex_top hGA1) CyclicBaseChange.C.centralCharacter_aux_statement L (L ⊔ E) 2 τ₀ τ _ D Nat.prime_two (.inr ⟨rfl, totC⟩)
  obtain ⟨X, uX, wX, iX⟩ := (FurtherClosedImplications.FurtherAutomorphicImplications.E.GL2BaseChangeComposition.exists_weakInduction_infinityType_sum hGA1) D.le AI A₁ uA
  have pX := fun v => SolubleTowers.wXa (ClosedImplications.SO.M.I hGA1) L (L ⊔ E) D.le A₁ X v uA uX wX
  have rX : rank X = 4 := by
    rw [((BaseChangeAndInduction.Main.wOps L (L ⊔ E) D.le X X A₁ A₁).1 wX).2.1, rA, AutomorphicTensorProduct.relfinrank_cyc D Nat.prime_two]
  have tvB : ∀ v ∈ B, lch (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (rationals_le L) χ) v = 1 := fun v hv => by
    rw [localCharacter_nmH_eq_characterCompNorm rfl, hR _ (Finset.mem_image_of_mem _ hv)]; rfl
  have cor : ∀ v, (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (rationals_le L) χ).Unr v → IsUnramifiedAtConjugates π (und h v) → SphI X v ∧
      satI X v = TotallyRealFunctoriality.doubledMultiset (lch (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (rationals_le L) χ) v (SymplecticTransfer.unif v) : ℂ) (tv h π v) := fun v hu g => by
    refine (FurtherClosedImplications.FurtherAutomorphicImplications.E.GL2BaseChangeComposition.core2 hGA1) D (fun a m => ?_) pX hu fun x hx => ?_
    · obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 m
      exact pow_ne_zero _ (SolubleTowers.Tc.satake_isobaric_ne_zero (ClosedImplications.SO.M.I hGA1) g.1 c hc)
    · have e := BaseChangeAndInduction.mem_placesOver₆.1 hx
      have e1 : und hF₁ x = und h v := by rw [← e]; exact BaseChangeAndInduction.placeUnder_trans₂ h D.le x
      have e2 : fd hF₁ x = fd h v * fd D.le x := by rw [← e]; exact BaseChangeAndInduction.fd_trans h D.le x
      obtain ⟨a, c⟩ := eA x (e1 ▸ g)
      refine ⟨a, c.trans ?_⟩
      rw [e1, e2, tv, Multiset.map_map]
      exact Multiset.map_congr rfl fun y _ => pow_mul _ _ _
  refine ⟨LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (rationals_le L) χ, X, ⟨TotallyRealFunctoriality.V4.eta_sq D, ?_⟩, ⟨uX, rX, fun w hw g => ?_, fun φ => ?_⟩, tvB, p,
    fun m => hp (Finset.mem_image_of_mem _ m), hpu⟩
  · filter_upwards [LocalCoefficients.BaseChangeRankOne.unr_ae (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (rationals_le L) χ), SolubleTowers.Tc.eventually_placeBelow₂ h ((FurtherClosedImplications.FurtherAutomorphicImplications.E.GL2BaseChangeComposition.eventually_good_place hGA1) π)] with v u g
    exact (cor v u g).2
  · have e := tvB w hw
    obtain ⟨a, c⟩ := cor w (SolubleTowers.Tc.unramified_of_lch_eq_one e) g
    refine ⟨a, c.trans ?_⟩
    rw [e]; simp [TotallyRealFunctoriality.doubledMultiset]
  · rw [iX]
    have e : ∀ φ' ∈ Finset.univ.filter (fun φ' : (L ⊔ E : Fld) →+* ℂ => φ'.comp (incl D.le) = φ),
        isobaricInfinitesimalCharacter A₁ φ' = isobaricInfinitesimalCharacter {π} (φ.comp (incl h)) := fun φ' m => by
      rw [iA, ← (Finset.mem_filter.1 m).2]; rfl
    rw [Finset.sum_congr rfl e, Finset.sum_const, card_over, AutomorphicTensorProduct.relfinrank_cyc D Nat.prime_two, two_nsmul]
include hGA1 in
theorem _root_.FurtherClosedImplications.FurtherAutomorphicImplications.E.GL2BaseChangeComposition.baseChange_of_totallyComplex (b : BaseChangeTotallyComplex) : BaseChangeGL2₂ := by
  intro F L _ _ h π tr rk un
  obtain ⟨U, hU⟩ := TotallyRealFunctoriality.half BaseChangeAndInduction.Main.glob (AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds (ClosedImplications.SO.M.I hGA1)) L (tv h π) (DoubledSumLocalBehaviour h π)
    (fun B B' X s H => ⟨H.1, H.2.1, fun w m g => H.2.2.1 w (s m) g, H.2.2.2⟩) ((FurtherClosedImplications.FurtherAutomorphicImplications.E.GL2BaseChangeComposition.key hGA1) b tr rk un h)
  obtain ⟨χ₀, -, d₀, p₀⟩ := hU ∅
  have uU : AutomorphicTensorProduct.Unit U := fun π m => p₀.1 π (Multiset.mem_add.2 (.inl m))
  have rU : rank U = 2 := by
    have := p₀.2.1
    simp only [rank, Multiset.map_add, Multiset.sum_add] at this
    have e := rank_tw χ₀ U
    simp only [rank] at e ⊢
    omega
  refine ⟨U, uU, rU, fun w g => ?_, fun φ => ?_⟩
  · obtain ⟨χ, tv', -, pU⟩ := hU {w}
    obtain ⟨s, e⟩ := pU.2.2.1 w (Finset.mem_singleton_self w) g
    have sU := (SolubleTowers.Tc.sph_add.1 s).1
    have sT := (SolubleTowers.Tc.sph_add.1 s).2
    have t : satI (twI χ U) w = satI U w := by
      have := SolubleTowers.Tc.satake_isobaric_map (fun π => cf (π.f.tw χ) π.2) (· * (χ.loc w (SymplecticTransfer.unif w) : ℂ)) U w fun π m =>
        BaseChangeAndInduction.SupportCharacterSeparation.sat_tw BaseChangeAndInduction.Main.glob π.f π.2 χ (sU π m) (sT _ (Multiset.mem_map_of_mem _ m))
      refine this.trans ?_
      have e1 : χ.loc w = 1 := tv' w (Finset.mem_singleton_self w)
      rw [e1]; simp
    rw [TotallyRealFunctoriality.satakeOfIsobaric_add, t] at e
    exact ⟨sU, SolubleTowers.Tc.half_cancel e⟩
  · have e := p₀.2.2.2 φ
    have t : isobaricInfinitesimalCharacter (twI χ₀ U) φ = isobaricInfinitesimalCharacter U φ := by
      simp only [isobaricInfinitesimalCharacter, twI, Multiset.bind_map]
      exact Multiset.bind_congr fun a _ => inf_q a.f χ₀ d₀.1 φ
    have a : isobaricInfinitesimalCharacter (U + twI χ₀ U) φ = isobaricInfinitesimalCharacter U φ + isobaricInfinitesimalCharacter (twI χ₀ U) φ := Multiset.add_bind _ _ _
    rw [a, t] at e
    exact SolubleTowers.Tc.half_cancel e
end CyclicBaseChange.E.GL2BaseChangeComposition
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace CyclicBaseChange.E
include hGA1 in
theorem _root_.FurtherClosedImplications.FurtherAutomorphicImplications.E.baseChangeInput (b : BaseChangeTotallyComplex) : BaseChangeGL2₂ := (FurtherClosedImplications.FurtherAutomorphicImplications.E.GL2BaseChangeComposition.baseChange_of_totallyComplex hGA1) b
end CyclicBaseChange.E
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace CyclicBaseChange
include hGA1 in
theorem _root_.FurtherClosedImplications.FurtherAutomorphicImplications.baseChange2_of (h : CyclicBaseChange.E.BaseChangeGL2₂) : CyclicBaseChange.BaseChangeGL2FiniteExtension :=
  BaseChangeModelTransport.main RamanujanSelberg.dnF RamanujanSelberg.up RamanujanSelberg.upS' RamanujanSelberg.tr (SolubleTowers.modelsInAlgClosure_of_towers SolubleTowers.twF) (SolubleTowers.plD (ClosedImplications.SO.M.I hGA1)) h
end CyclicBaseChange
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace CyclicBaseChange
open E
include hGA1 in
theorem _root_.FurtherClosedImplications.FurtherAutomorphicImplications.baseChange2_core (c : BaseChangeToSplittingField) : BaseChangeGL2FiniteExtension := (FurtherClosedImplications.FurtherAutomorphicImplications.baseChange2_of hGA1) ((FurtherClosedImplications.FurtherAutomorphicImplications.E.baseChangeInput hGA1) (bcc ((FurtherClosedImplications.FurtherAutomorphicImplications.E.patch hGA1) towerTranslation_proof) (fam fld towerTranslation_proof (FurtherClosedImplications.FurtherAutomorphicImplications.E.dat hGA1) c)))
end CyclicBaseChange
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace CyclicBaseChange
include hGA1 in
theorem _root_.FurtherClosedImplications.FurtherAutomorphicImplications.baseChange2C_of (h : BaseChangeGL2FiniteExtension) : BaseChangeGL2CuspidalOfSymmetricPowers :=
  A.BesselSymmetricPowerKernels.baseChangeGL2Cuspidal_of_baseChange A.meanB A.plK' A.ip' A.dual_cusp_form_properties A.corrEx (ClosedImplications.AutomorphicImplications.ramanujan_gl_rank_le_six hGA1) h
end CyclicBaseChange
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace CyclicBaseChange
include hGA1 in
theorem _root_.FurtherClosedImplications.FurtherAutomorphicImplications.baseChange2 : BaseChangeGL2FiniteExtension := (FurtherClosedImplications.FurtherAutomorphicImplications.baseChange2_core hGA1) (E.core (ClosedImplications.AutomorphicImplications.Top.inn hGA1) (ClosedImplications.AutomorphicImplications.Top.o2 hGA1).mb E.geo (FurtherClosedImplications.FurtherAutomorphicImplications.E.spec hGA1) (FurtherClosedImplications.FurtherAutomorphicImplications.E.dualDatumExists_holds hGA1))
include hGA1 in
theorem _root_.FurtherClosedImplications.FurtherAutomorphicImplications.baseChange2C : BaseChangeGL2CuspidalOfSymmetricPowers := (FurtherClosedImplications.FurtherAutomorphicImplications.baseChange2C_of hGA1) (FurtherClosedImplications.FurtherAutomorphicImplications.baseChange2 hGA1)
end CyclicBaseChange
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace CyclicBaseChange
include hGA1 in
theorem _root_.FurtherClosedImplications.FurtherAutomorphicImplications.baseChange_gl_two_statements : BaseChangeGL2FiniteExtension ∧ BaseChangeGL2CuspidalOfSymmetricPowers ∧ BaseChangeGLTwoTotallyReal := ⟨(FurtherClosedImplications.FurtherAutomorphicImplications.baseChange2 hGA1), (FurtherClosedImplications.FurtherAutomorphicImplications.baseChange2C hGA1), baseChangeTotallyReal_of_baseChange2 (FurtherClosedImplications.FurtherAutomorphicImplications.baseChange2 hGA1)⟩
end CyclicBaseChange
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.J
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicRepresentationsGL
open PolarisedDeformation (pt)
open AutomorphicTensorProduct (Isob cf satI WBC twI SphI und fd)
open TotallyRealModularity (sI)
include hGA1 hCoh in
theorem _root_.FurtherClosedImplications.FurtherAutomorphicImplications.J.bcA (hB : CyclicBaseChange.E.BaseChangeGL2₂) : BcA := by
  intro F K _ _ _ h π hw
  let u : UC F := ⟨⟨2, π⟩, two_pos, hw.1⟩
  have T : TotallyRealAndCMFunctoriality.Tempered u := (ModusPonensForm.main_theorem_of_hypothesis hGA1).c3a F u (by show 2 ≤ 5; omega)
  have H : RamanujanSelberg.TemperedSatakeParameter.H := ⟨AutomorphicTensorProduct.TensorProductFromCohomology.tensorProduct_hypotheses_of hCoh, (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1)⟩
  obtain ⟨A, uA, rA, hG, hI⟩ := hB F K h (cf π two_pos) (Or.inl ‹_›) rfl hw.1
  have nc : ∀ v : AutomorphicTensorProduct.Pl F, (π.loc v).Sph → CyclicBaseChange.E.IsUnramifiedAtConjugates (cf π two_pos) v := fun v s => ⟨fun c hc => by
      rw [Multiset.mem_singleton] at hc; subst hc; exact s, fun {i} => by
      exfalso
      obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
      exact InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w) (IsTotallyReal.isReal w)⟩
  have key : ∀ w : AutomorphicTensorProduct.Pl K, (π.loc (und h w)).Sph →
      SphI A w ∧ satI A w = (AutomorphicTensorProduct.sat (π.loc (und h w))).map (· ^ fd h w) := fun w s => by
    have t := hG w (nc _ s)
    rw [TotallyRealModularity.Bx.satI_singleton₂] at t
    exact t
  have ae : ∀ᶠ w in cofinite, (π.loc (und h w)).Sph := BaseChangeAndInduction.eventually_placeUnder (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae π)
  refine ⟨A, uA, rA, ?_, ?_, fun φ => ?_, ?_⟩
  · refine ae.mono fun w s => ⟨(key w s).1, fun α hα => ?_⟩
    rw [(key w s).2] at hα
    obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hα
    rw [norm_pow, ((RamanujanSelberg.TemperedSatakeParameter.tempered_parameter_iff_of_spherical H u _ s).1 (T.1 _)).2 β hβ, one_pow]
  · exact ae.mono fun w s => (key w s).2.trans (by rw [TotallyRealModularity.Bx.satI_singleton₂])
  · rw [hI φ]
    show (Multiset.bind {cf π two_pos} fun c => c.f.inf (φ.comp (incl h))) = _
    rw [Multiset.singleton_bind]
    exact (TotallyRealModularity.weightTwoIffInfinitesimalCharacter_holds _ π hw.1).1 hw _
  · rintro P hP ⟨hP', s⟩ hl
    have e : und h (pt K P hP).v = (pt F P hP).v := CMBaseChange.und_eq_of_under_eq h P _ _ rfl rfl
    have f : fd h (pt K P hP).v = 1 := CMBaseChange.inertiaDeg_eq_one_of_decomposition_le h P hP _ rfl hl
    have t := key (pt K P hP).v (e ▸ s)
    refine ⟨t.1, ?_⟩
    rw [sI, t.2, e, f]
    simp
end CyclicBaseChange.J
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace CyclicBaseChange
open E
namespace J
include hGA1 in
theorem _root_.FurtherClosedImplications.FurtherAutomorphicImplications.J.baseChange_statement_holds : BaseChangeGL2₂ := (FurtherClosedImplications.FurtherAutomorphicImplications.E.baseChangeInput hGA1) (bcc ((FurtherClosedImplications.FurtherAutomorphicImplications.E.patch hGA1) towerTranslation_proof) (fam fld towerTranslation_proof (FurtherClosedImplications.FurtherAutomorphicImplications.E.dat hGA1) (E.core (ClosedImplications.AutomorphicImplications.Top.inn hGA1) (ClosedImplications.AutomorphicImplications.Top.o2 hGA1).mb E.geo (FurtherClosedImplications.FurtherAutomorphicImplications.E.spec hGA1) (FurtherClosedImplications.FurtherAutomorphicImplications.E.dualDatumExists_holds hGA1))))
end J
namespace J
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.FurtherAutomorphicImplications.J.third_closed_statement : J.TotallyRealJInvariantStatement := J.totallyRealJInvariantOfInputs₂ TotallyRealModularity.gm (FurtherClosedImplications.ModularityImplications.modFld hGA1 hCoh hSBg) TotallyRealModularity.trEq' (ClosedImplications.FirstModularityImplications.baseChangeInductionTraces_of hGA1) TotallyRealModularity.tw1 TotallyRealModularity.gSpl TotallyRealModularity.tw2 J.solubleTotallyRealApproximation_holds J.quadraticHeckeCharacterExists_holds
  (J.exT (ClosedImplications.AutomorphicImplications.Top.inn hGA1) (SolubleTowers.wXb (ClosedImplications.AutomorphicImplications.Top.inn hGA1)) SolubleTowers.twF) ((FurtherClosedImplications.FurtherAutomorphicImplications.J.bcA hGA1 hCoh) (FurtherClosedImplications.FurtherAutomorphicImplications.J.baseChange_statement_holds hGA1))
end J
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.FurtherAutomorphicImplications.realJAny : TotallyRealJModularityAnyField := realJAny_of (FurtherClosedImplications.FurtherAutomorphicImplications.J.third_closed_statement hGA1 hCoh hSBg) EllipticTateModule.mainCM TotallyRealModularity.j0 (EllipticTateModule.UnitaryHeckeCharacterCM.partialLFunction_entire RankinSelbergTheory.Main.part BaseChangeAndInduction.Main.glob)
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.FurtherAutomorphicImplications.fromQ : RationalEllipticCurveModularityAnyField := rationalEllipticCurveModularity_of_totallyRealJ (FurtherClosedImplications.FurtherAutomorphicImplications.realJAny hGA1 hCoh hSBg)
end CyclicBaseChange
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open CharactersWithLocalConditions AutomorphyLiftingStatement
namespace DworkFamily
include hGA1 hCoh in
open AutomorphicTensorProduct.TensorProductFromCohomology in
theorem _root_.FurtherClosedImplications.DworkFamilyAutomorphy.bdClosed : TowerDescent₂ ∧ DescentFromBiquadraticCM ∧ QuadraticStepRamification ∧ NilpotentDescent ∧ Desc :=
  have h := hCoh
  have g : PolarisedDeformation.GaloisRepresentationAtSplitPlace := (fun _ : _root_.UnitarySimilitudeShimura.HasCoh => (ModusPonensForm.galois_representation_property_of hGA1)) h
  have O : TotallyRealFunctoriality.Open := (fun _ : _root_.UnitarySimilitudeShimura.HasCoh => (ModusPonensForm.LL.LocalLanglandsConsequences.op hGA1)) h
  have Z : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists := (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1)
  have I : AutomorphicTensorProduct.In := tensorProduct_hypotheses_of h
  bdAll (lifting_first_hypotheses_hold.de g) lifting_auxiliary_third_holds lifting_auxiliary_first_holds (lifting_first_hypotheses_hold.gt g) ((fun _ : _root_.UnitarySimilitudeShimura.HasCoh => (ModusPonensForm.lifting_auxiliary_second_of hGA1)) h) O.op4.op1.dn
    SP_unitaryIsobaricStrongMultiplicityOne weakLiftFormalProperties_holds O.bcW global_property_holds exponent_finite_place_holds BaseChangeAndInduction.Main.archimedeanBaseChange_holds
    AutomorphicTensorProduct.places AutomorphicTensorProduct.splitF AutomorphicTensorProduct.quad' PolarisedDeformation.flMain (AutomorphicRepresentationsGL.GaloisRepresentationBasics.wtOps (TotallyRealFunctoriality.CentralCharacterParameters.bas Z)) I
    (SolubleTowers.mtA I SolubleTowers.art) SolubleTowers.art O.aiW (fun K _ h => PolarisedDeformation.fd_cm K h)
    BaseChangeAndInduction.Main.poleX O.op4.op3.X2' Z LocalLanglandsCorrespondence.M.rs
    (fun x _ k => let ⟨_, hs⟩ := Z x; LocalLanglandsCorrespondence.continuous_galois_character_reciprocity.wc_ch_eq_chQ Z hs k)
    (fun _ _ _ cS cT e => CMBaseChange.cuspidal_support_eq_of_Wc_eq LocalLanglandsCorrespondence.galA (LocalLanglandsCorrespondence.galB LocalLanglandsCorrespondence.galA) Z cS cT e)
    (WeilDeligneTheory.rec' ClassFieldsTheory.classFieldTheory_of_reciprocity WeilDeligneTheory.weil) LocalLanglandsCorrespondence.M.rt SP_gammaComparisonOverExtensions rankinSelberg_functional_equation_holds (fun _ _ _ π => RankinSelbergTheory.WhittakerModels.same_self π) godement_jacquet_holds rankinSelberg_auxiliary_hypothesis
include hGA1 hCoh in
theorem _root_.FurtherClosedImplications.DworkFamilyAutomorphy.fontaineMazur_compatible_system : FontaineMazurCompatibleSystem₂ :=
  have b := (FurtherClosedImplications.DworkFamilyAutomorphy.bdClosed hGA1 hCoh)
  fontaineMazur_compatible_system_of_descent G.fam big2Main
    (automorphy_change_of_prime ((ModusPonensForm.lifting_hypotheses_bundle_of hGA1)) AutomorphicTensorProduct.TensorProductFromCohomology.UB_unitaryBaseChangeAscent AutomorphicTensorProduct.TensorProductFromCohomology.UB_unitaryBaseChangeDescent)
    b.2.2.2.2 b.1 b.2.1 b.2.2.1
namespace St
include hGA1 hCoh in
theorem _root_.FurtherClosedImplications.DworkFamilyAutomorphy.FontaineMazurStatements₂.fontaineMazur_statement_holds : St.FontaineMazurSystemsOddPrimeRank :=
  St.compatibleSystemAutomorphy_of (FurtherClosedImplications.DworkFamilyAutomorphy.fontaineMazur_compatible_system hGA1 hCoh) T.lat T.cuspFormInfinitesimalChar_holds
end St
end DworkFamily
end
