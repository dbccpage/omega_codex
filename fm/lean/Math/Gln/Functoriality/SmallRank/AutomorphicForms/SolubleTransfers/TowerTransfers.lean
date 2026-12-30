import Gln.Functoriality.SmallRank.Assembly.SolubleTransfers.StatementComparison
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.SatakeBounds
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.RamificationResidueDegree
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.EulerFactors
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.GaloisActionOnPlaces
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.HeckeCharacterComponents
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.ConverseTheorem
section
open NumberField Filter Matrix
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
namespace E1
section
variable {k K : Fld} [NumberField k] [NumberField K]

theorem satake_singleton_ofUnitaryCusp₂ (π : UC K) (v : AutomorphicTensorProduct.Pl K) : satI ({TotallyRealFunctoriality.ofUnitaryCusp π} : Isob K) v = RamanujanSelberg.sat π v := by
  simp only [satI, Multiset.singleton_bind]; rfl

theorem unit_one (π : UC K) : AutomorphicTensorProduct.Unit ({TotallyRealFunctoriality.ofUnitaryCusp π} : Isob K) := fun a ha => by
  rw [Multiset.mem_singleton] at ha; subst ha; exact π.2.2

theorem sph_one (π : UC K) (v : AutomorphicTensorProduct.Pl K) : SphI ({TotallyRealFunctoriality.ofUnitaryCusp π} : Isob K) v ↔ RamanujanSelberg.sph π v := by
  simp only [SphI, Multiset.mem_singleton, forall_eq]; rfl

theorem infinityType_singleton_ofUnitaryCusp (π : UC K) (φ : K →+* ℂ) : isobaricInfinitesimalCharacter ({TotallyRealFunctoriality.ofUnitaryCusp π} : Isob K) φ = RamanujanSelberg.inf π φ := by
  simp only [isobaricInfinitesimalCharacter, Multiset.singleton_bind]; rfl

theorem r1 [Algebra k K] (I : AutomorphicTensorProduct.In) (hA : AIt) (hW : WXa) (hP : PlaceDictionary₃) {n : ℕ} (h : k ≤ K) (hi : RamanujanSelberg.Inc k K)
    (ha : Adm k) (ht : PrimeCyclicTowerLe n k K) : RamanujanSelberg.R1 k K := by
  intro π
  have hB := unit_one π
  obtain ⟨A, uA, wA, iA⟩ := hA n k K h ha ht {TotallyRealFunctoriality.ofUnitaryCusp π} hB
  obtain ⟨p1, p2, p3, p4, p5⟩ := hP k K h hi
  obtain ⟨S, -, hS, hSat⟩ := p5 A
  obtain ⟨uS, iS⟩ := hS uA
  refine ⟨S, uS, fun v hv => ?_, fun τ => ?_⟩
  · have hU := (p3 v (fun w hw => (hv w hw).1)).1
    have hsB : ∀ w, und h w = v → SphI ({TotallyRealFunctoriality.ofUnitaryCusp π} : Isob K) w := fun w hw =>
      (sph_one π w).2 (hv w (by rw [← (p1 w).1]; exact hw)).2
    obtain ⟨sA, eA⟩ := hW k K h _ A v hB uA wA hU hsB
    have e2 := (p4 (satI A v) (fun w => satI ({TotallyRealFunctoriality.ofUnitaryCusp π} : Isob K) w) v
      (fun c => CMBaseChange.satake_ne_zero₂ I sA 0 c rfl) (fun w hw c => CMBaseChange.satake_ne_zero₂ I (hsB w hw) 0 c rfl)).1 eA
    have h3 := hSat v sA
    rw [e2] at h3
    simpa only [satake_singleton_ofUnitaryCusp₂] using h3
  · rw [iS, iA]
    simp only [infinityType_singleton_ofUnitaryCusp, p2]

theorem r6 [Algebra k K] (hB : BCt) (hP : PlaceDictionary₃) {n : ℕ} (h : k ≤ K) (hi : RamanujanSelberg.Inc k K)
    (ha : Adm k) (ht : PrimeCyclicTowerLe n k K) : RamanujanSelberg.R6 k K := by
  intro π
  obtain ⟨A, -, hU, hX⟩ := hB n k K h ha ht {TotallyRealFunctoriality.ofUnitaryCusp π}
  obtain ⟨uA, -, iA⟩ := hU (unit_one π)
  obtain ⟨p1, p2, p3, p4, p5⟩ := hP k K h hi
  obtain ⟨-, -, -, -, p5'⟩ := hP K K le_rfl (fun x => rfl)
  obtain ⟨S, -, hS, hSat⟩ := p5' A
  obtain ⟨uS, iS⟩ := hS uA
  refine ⟨S, uS, fun w hw => ?_, fun τ => ?_⟩
  · have hu := (p1 w).1
    obtain ⟨s1, s2⟩ := hX w ((sph_one π _).2 (by rw [hu]; exact hw))
    have h3 := hSat w s1
    rw [s2, satake_singleton_ofUnitaryCusp₂, (p1 w).1, (p1 w).2] at h3
    exact h3
  · rw [iS, iA, infinityType_singleton_ofUnitaryCusp, p2]
end
end E1
end SolubleTowers
end
end
section
open NumberField Filter IsDedekindDomain
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
noncomputable section
namespace SolubleTowers
open AutomorphicRepresentationsGL hiding WBC IsCusp SCusp blk
open RamanujanSelberg
namespace E1
section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem ev_under {P : Pl F → Prop} (h : ∀ᶠ v in cofinite, P v) : ∀ᶠ w : Pl E in cofinite, P (w.under (𝓞 F)) := by
  rw [eventually_cofinite] at h ⊢
  refine (Set.Finite.biUnion h fun v _ => (placesOver₃ E v).finite_toSet).subset fun w hw => ?_
  exact Set.mem_biUnion (x := w.under (𝓞 F)) hw (mem_placesOver_iff₃.2 rfl)

theorem ev_over {P : Pl E → Prop} (h : ∀ᶠ w in cofinite, P w) :
    ∀ᶠ v : Pl F in cofinite, ∀ w : Pl E, w.under (𝓞 F) = v → P w := by
  rw [eventually_cofinite] at h ⊢
  refine (h.image fun w => w.under (𝓞 F)).subset fun v hv => ?_
  simp only [Set.mem_setOf_eq, not_forall] at hv
  obtain ⟨w, hw, hp⟩ := hv
  exact ⟨w, hp, hw⟩

theorem smul_ideal (c : E ≃ₐ[F] E) (I : Ideal (𝓞 E)) :
    c • I = I.comap (RamificationInertiaTransport.oi c⁻¹.toRingEquiv : 𝓞 E →+* 𝓞 E) := by
  ext x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_comap]
  rfl

def BU (π : UC F) (π' : UC E) : Prop := ∀ᶠ w : Pl E in cofinite, sph π (w.under (𝓞 F)) ∧ sph π' w ∧
  sat π' w = (sat π (w.under (𝓞 F))).map (· ^ w.asIdeal.inertiaDeg (𝓞 F))
def AV (π' : UC E) (π : UC F) : Prop := ∀ᶠ v : Pl F in cofinite, sph π v ∧ (∀ w : Pl E, w.under (𝓞 F) = v → sph π' w) ∧
  sat π v = ∑ᶠ w ∈ {w : Pl E | w.under (𝓞 F) = v}, (sat π' w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 F)))
variable (F) in
def IsGaloisInvariant (π' : UC E) : Prop := ∀ c : E ≃ₐ[F] E, ∀ᶠ w : Pl E in cofinite, ∀ w' : Pl E,
  w'.asIdeal = w.asIdeal.comap (RamificationInertiaTransport.oi c.toRingEquiv : 𝓞 E →+* 𝓞 E) → sph π' w ∧ sph π' w' ∧ sat π' w' = sat π' w
variable (F E) in
def CuspidalityCriteria : Prop := (∀ π : UC F, Xor (∃ π' : UC E, BU π π') (∃ π' : UC E, AV π' π)) ∧
  ∀ π' : UC E, (IsGaloisInvariant F π' ↔ ∃ π : UC F, BU π π') ∧ (¬ IsGaloisInvariant F π' ↔ ∃ π : UC F, AV π' π)

def FormParametersMatch {K : Type} [Field K] [NumberField K] (f : Form K) (π : UC K) : Prop := ∀ v a, Sat v f.φ a → sph π v ∧ sat π v = a
def FormParametersMatchAE {K : Type} [Field K] [NumberField K] (f : Form K) (π : UC K) : Prop := ∀ᶠ v in cofinite, Sat v f.φ (sat π v)

theorem dn_ex (T : SolubleTowers.AutomorphicTransferInputs) {K : Type} [Field K] [NumberField K] (f : Form K) : ∃ π : UC K, FormParametersMatch f π :=
  let ⟨π, _, h, _⟩ := T.dn K f; ⟨π, h⟩

theorem sph_ae (T : SolubleTowers.AutomorphicTransferInputs) {K : Type} [Field K] [NumberField K] (π : UC K) : ∀ᶠ v in cofinite, sph π v :=
  ((T.rkl T.up K).1 π).2.2

theorem up_ex (T : SolubleTowers.AutomorphicTransferInputs) {K : Type} [Field K] [NumberField K] (π : UC K) : ∃ f : Form K, FormParametersMatchAE f π :=
  let ⟨f, _, h, _⟩ := T.up K π; ⟨f, (sph_ae T π).mono h⟩

theorem formParametersMatchAE_of_unramified_ae {K : Type} [Field K] [NumberField K] {f : Form K} {π : UC K} (h : FormParametersMatch f π) (u : IsAlmostEverywhereUnramifiedForm f) : FormParametersMatchAE f π :=
  u.mono fun v ⟨a, ha⟩ => by rw [(h v a ha).2]; exact ha

variable {f : Form F} {g : Form E} {π : UC F} {π' : UC E}

theorem baseChange_of_isWeakBaseChange (hf : FormParametersMatch f π) (hg : FormParametersMatch g π') (h : IsWeakBaseChange f g) : BU π π' := h.mono fun w ⟨a, h1, h2⟩ => by
  obtain ⟨s1, e1⟩ := hf _ _ h1
  obtain ⟨s2, e2⟩ := hg _ _ h2
  exact ⟨s1, s2, by rw [e1, e2]⟩

theorem isWeakBaseChange_of_baseChange (hf : FormParametersMatchAE f π) (hg : FormParametersMatchAE g π') (h : BU π π') : IsWeakBaseChange f g := by
  filter_upwards [ev_under hf, hg, h] with w a b c
  exact ⟨_, a, by rw [← c.2.2]; exact b⟩

theorem induction_of_isWeakAutomorphicInduction (hf : FormParametersMatch f π) (hg : FormParametersMatch g π') (h : IsWeakAutomorphicInduction₂ g f) : AV π' π := by
  obtain ⟨b, h1, h2⟩ := h
  filter_upwards [ev_over h1, h2] with v a c
  obtain ⟨s, e⟩ := hf _ _ c
  refine ⟨s, fun w hw => (hg _ _ (a w hw)).1, ?_⟩
  rw [e]
  refine finsum_mem_congr rfl fun w hw => ?_
  rw [(hg _ _ (a w hw)).2]

theorem isWeakAutomorphicInduction_of_induction (hf : FormParametersMatchAE f π) (hg : FormParametersMatchAE g π') (h : AV π' π) : IsWeakAutomorphicInduction₂ g f :=
  ⟨sat π', hg, by filter_upwards [hf, h] with v a c; rw [← c.2.2]; exact a⟩

theorem isGaloisInvariant_of_parametersMatch (hg : FormParametersMatch g π') (hG : FormParametersMatchAE g π') (h : Invariant F g) : IsGaloisInvariant F π' := fun c => by
  filter_upwards [h c⁻¹, hG] with w a b w' e
  have e' : w'.asIdeal = c⁻¹ • w.asIdeal := by rw [e, smul_ideal, inv_inv]
  obtain ⟨s1, s2⟩ := hg _ _ (a w' e' _ b)
  exact ⟨(hg _ _ b).1, s1, s2⟩

theorem inv_of (hg : FormParametersMatch g π') (hG : FormParametersMatchAE g π') (h : IsGaloisInvariant F π') : Invariant F g := fun c => by
  have hq : ∀ᶠ w : Pl E in cofinite, ∀ w' : Pl E, w'.asIdeal = c • w.asIdeal → Sat w' g.φ (sat π' w') := by
    unfold FormParametersMatchAE at hG
    rw [eventually_cofinite] at hG ⊢
    refine (Set.Finite.biUnion hG fun w' _ => Set.Subsingleton.finite
      (s := {w : Pl E | w'.asIdeal = c • w.asIdeal}) fun a ha b hb => ?_).subset fun w hw => ?_
    · exact HeightOneSpectrum.ext (smul_left_cancel c (ha.symm.trans hb))
    · simp only [Set.mem_setOf_eq, not_forall] at hw
      obtain ⟨w', e, hw'⟩ := hw
      exact Set.mem_biUnion (x := w') hw' e
  filter_upwards [h c⁻¹, hq] with w p q w' e a ha
  have e' : w'.asIdeal = w.asIdeal.comap (RamificationInertiaTransport.oi (c⁻¹).toRingEquiv : 𝓞 E →+* 𝓞 E) := by rw [e, smul_ideal]
  obtain ⟨-, -, s⟩ := p w' e'
  rw [← (hg _ _ ha).2, ← s]
  exact q w' e

theorem crit (T : SolubleTowers.AutomorphicTransferInputs) (h : CuspidalityCriteria F E) : Criteria F E := by
  refine ⟨fun f u => ?_, fun g u => ?_⟩
  · obtain ⟨π, hd⟩ := dn_ex T f
    have hG := formParametersMatchAE_of_unramified_ae hd u
    have e1 : (∃ g : Form E, IsWeakBaseChange f g) ↔ ∃ π' : UC E, BU π π' :=
      ⟨fun ⟨g, hb⟩ => let ⟨π', d⟩ := dn_ex T g; ⟨π', baseChange_of_isWeakBaseChange hd d hb⟩,
       fun ⟨π', hb⟩ => let ⟨g, gg⟩ := up_ex T π'; ⟨g, isWeakBaseChange_of_baseChange hG gg hb⟩⟩
    have e2 : (∃ g : Form E, IsWeakAutomorphicInduction₂ g f) ↔ ∃ π' : UC E, AV π' π :=
      ⟨fun ⟨g, hb⟩ => let ⟨π', d⟩ := dn_ex T g; ⟨π', induction_of_isWeakAutomorphicInduction hd d hb⟩,
       fun ⟨π', hb⟩ => let ⟨g, gg⟩ := up_ex T π'; ⟨g, isWeakAutomorphicInduction_of_induction hG gg hb⟩⟩
    rw [e1, e2]
    exact h.1 π
  · obtain ⟨π', hd⟩ := dn_ex T g
    have hG := formParametersMatchAE_of_unramified_ae hd u
    have e0 : Invariant F g ↔ IsGaloisInvariant F π' := ⟨isGaloisInvariant_of_parametersMatch hd hG, inv_of hd hG⟩
    have e1 : (∃ f : Form F, IsWeakBaseChange f g) ↔ ∃ π : UC F, BU π π' :=
      ⟨fun ⟨f, hb⟩ => let ⟨π, d⟩ := dn_ex T f; ⟨π, baseChange_of_isWeakBaseChange d hd hb⟩,
       fun ⟨π, hb⟩ => let ⟨f, gg⟩ := up_ex T π; ⟨f, isWeakBaseChange_of_baseChange gg hG hb⟩⟩
    have e2 : (∃ f : Form F, IsWeakAutomorphicInduction₂ g f) ↔ ∃ π : UC F, AV π' π :=
      ⟨fun ⟨f, hb⟩ => let ⟨π, d⟩ := dn_ex T f; ⟨π, induction_of_isWeakAutomorphicInduction d hd hb⟩,
       fun ⟨π, hb⟩ => let ⟨f, gg⟩ := up_ex T π; ⟨f, isWeakAutomorphicInduction_of_induction gg hG hb⟩⟩
    rw [e0, e1, e2]
    exact h.2 π'
end
end E1
end SolubleTowers
end
end
section
open NumberField Filter IsDedekindDomain
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
noncomputable section
namespace SolubleTowers
open AutomorphicRepresentationsGL hiding WBC IsCusp SCusp blk
open RamanujanSelberg
open RamanujanSelberg.RamificationInertiaTransport (oi)
namespace E1
section
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K]
def MatchedPlacesParameters (pl : Pl K ≃ Pl k) (π : UC K) (p : UC k) : Prop :=
  (∀ v, sph p (pl v) ↔ sph π v) ∧ ∀ v, sph π v → sat p (pl v) = sat π v

theorem MatchedPlacesParameters.symm {pl : Pl K ≃ Pl k} {π : UC K} {p : UC k} (h : MatchedPlacesParameters pl π p) : MatchedPlacesParameters pl.symm p π := by
  refine ⟨fun v => ?_, fun v hv => ?_⟩
  · have := h.1 (pl.symm v)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  · have h1 := h.1 (pl.symm v)
    have h2 := h.2 (pl.symm v)
    rw [Equiv.apply_symm_apply] at h1 h2
    exact (h2 (h1.1 hv)).symm

theorem asIdeal_place_symm_eq_comap (σ : k ≃+* K) (pl : Pl K ≃ Pl k) (h : ∀ v, (pl v).asIdeal = v.asIdeal.comap (oi σ : 𝓞 k →+* 𝓞 K)) (v : Pl k) :
    (pl.symm v).asIdeal = v.asIdeal.comap (oi σ.symm : 𝓞 K →+* 𝓞 k) := by
  have h1 := h (pl.symm v)
  rw [Equiv.apply_symm_apply] at h1
  rw [h1, Ideal.comap_comap]
  ext x
  have : ((oi σ : 𝓞 k →+* 𝓞 K).comp (oi σ.symm : 𝓞 K →+* 𝓞 k)) x = x := RingOfIntegers.ext (by simp)
  rw [Ideal.mem_comap, this]
end
section
variable {f k F K : Type} [Field f] [NumberField f] [Field k] [NumberField k] [Field F] [NumberField F] [Field K]
  [NumberField K] [Algebra f k] [Algebra F K] (s : f ≃+* F) (σ : k ≃+* K)
  (hc : ∀ x, σ (algebraMap f k x) = algebraMap F K (s x)) (plF : Pl F ≃ Pl f) (plK : Pl K ≃ Pl k)
  (hF : ∀ v, (plF v).asIdeal = v.asIdeal.comap (oi s : 𝓞 f →+* 𝓞 F))
  (hK : ∀ v, (plK v).asIdeal = v.asIdeal.comap (oi σ : 𝓞 k →+* 𝓞 K))
  {π : UC F} {π' : UC K} {p : UC f} {p' : UC k}
include hc hF hK

theorem baseChange_of_matchedPlacesParameters (a : MatchedPlacesParameters plF π p) (b : MatchedPlacesParameters plK π' p') (h : BU p p') : BU π π' := by
  have hu := RamificationInertiaTransport.under_placeTransport s σ hc plF plK hF hK
  have hfd : ∀ w : Pl K, (plK w).asIdeal.inertiaDeg (𝓞 f) = w.asIdeal.inertiaDeg (𝓞 F) := fun w => by
    rw [hK]; exact RamificationInertiaTransport.f_eq s σ hc w
  refine (plK.injective.tendsto_cofinite.eventually h).mono fun w ⟨h1, h2, h3⟩ => ?_
  rw [hu] at h1 h3
  have s1 := (a.1 _).1 h1
  have s2 := (b.1 _).1 h2
  refine ⟨s1, s2, ?_⟩
  rw [← b.2 _ s2, h3, a.2 _ s1, hfd]

theorem induction_of_matchedPlacesParameters (a : MatchedPlacesParameters plF π p) (b : MatchedPlacesParameters plK π' p') (h : AV p' p) : AV π' π := by
  have hu := RamificationInertiaTransport.under_placeTransport s σ hc plF plK hF hK
  have hfd : ∀ w : Pl K, (plK w).asIdeal.inertiaDeg (𝓞 f) = w.asIdeal.inertiaDeg (𝓞 F) := fun w => by
    rw [hK]; exact RamificationInertiaTransport.f_eq s σ hc w
  have hover : ∀ (v : Pl F) (w : Pl K), (plK w).under (𝓞 f) = plF v ↔ w.under (𝓞 F) = v := fun v w => by
    rw [hu]; exact plF.injective.eq_iff
  refine (plF.injective.tendsto_cofinite.eventually h).mono fun v ⟨h1, h2, h3⟩ => ?_
  have s1 := (a.1 _).1 h1
  have s2 : ∀ w : Pl K, w.under (𝓞 F) = v → sph π' w := fun w hw => (b.1 w).1 (h2 _ ((hover v w).2 hw))
  refine ⟨s1, s2, ?_⟩
  rw [← a.2 _ s1, h3]
  refine (finsum_mem_eq_of_bijOn plK ⟨fun w hw' => (hover v w).2 hw', plK.injective.injOn, fun w0 h0 => ?_⟩
    fun w hw' => ?_).symm
  · obtain ⟨w, rfl⟩ := plK.surjective w0
    exact ⟨w, (hover v w).1 h0, rfl⟩
  · rw [b.2 w (s2 w hw'), hfd]

omit hF in
theorem isGaloisInvariant_of_matchedPlacesParameters (b : MatchedPlacesParameters plK π' p') (h : IsGaloisInvariant f p') : IsGaloisInvariant F π' := fun c => by
  let c0 : k ≃ₐ[f] k := AlgEquiv.ofRingEquiv (f := σ.trans (c.toRingEquiv.trans σ.symm)) fun x => by
    have e : c (algebraMap F K (s x)) = algebraMap F K (s x) := c.commutes _
    show σ.symm (c (σ (algebraMap f k x))) = _
    rw [hc, e, ← hc, RingEquiv.symm_apply_apply]
  refine (plK.injective.tendsto_cofinite.eventually (h c0)).mono fun w hw w' e => ?_
  have e' : (plK w').asIdeal = (plK w).asIdeal.comap (oi c0.toRingEquiv : 𝓞 k →+* 𝓞 k) := by
    rw [hK, hK, e, Ideal.comap_comap, Ideal.comap_comap]
    ext x
    have : ((oi c.toRingEquiv : 𝓞 K →+* 𝓞 K).comp (oi σ : 𝓞 k →+* 𝓞 K)) x =
        ((oi σ : 𝓞 k →+* 𝓞 K).comp (oi c0.toRingEquiv : 𝓞 k →+* 𝓞 k)) x :=
      RingOfIntegers.ext (by
        show c (σ (x : k)) = σ (σ.symm (c (σ (x : k))))
        rw [RingEquiv.apply_symm_apply])
    rw [Ideal.mem_comap, Ideal.mem_comap, this]
  obtain ⟨s1, s2, s3⟩ := hw _ e'
  have t1 := (b.1 _).1 s1
  have t2 := (b.1 _).1 s2
  exact ⟨t1, t2, by rw [← b.2 _ t1, ← b.2 _ t2, s3]⟩
end
section
variable {f k F K : Type} [Field f] [NumberField f] [Field k] [NumberField k] [Field F] [NumberField F] [Field K]
  [NumberField K] [Algebra f k] [Algebra F K] (s : f ≃+* F) (σ : k ≃+* K)
  (hc : ∀ x, σ (algebraMap f k x) = algebraMap F K (s x))
include hc
theorem cuspidalityCriteria_transport (hT : Tr) (h : CuspidalityCriteria f k) : CuspidalityCriteria F K := by
  obtain ⟨plF, hF, fwF, bwF⟩ := RamificationInertiaTransport.tr2 hT s
  obtain ⟨plK, hK, fwK, bwK⟩ := RamificationInertiaTransport.tr2 hT σ
  have hc' : ∀ x, σ.symm (algebraMap F K x) = algebraMap f k (s.symm x) := fun x => by
    apply σ.injective
    rw [hc, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  have hF' := asIdeal_place_symm_eq_comap s plF hF
  have hK' := asIdeal_place_symm_eq_comap σ plK hK
  have bu1 : ∀ {π π' p p'}, MatchedPlacesParameters plF π p → MatchedPlacesParameters plK π' p' → (BU π π' ↔ BU p p') := fun a b =>
    ⟨baseChange_of_matchedPlacesParameters s.symm σ.symm hc' plF.symm plK.symm hF' hK' a.symm b.symm, baseChange_of_matchedPlacesParameters s σ hc plF plK hF hK a b⟩
  have av1 : ∀ {π π' p p'}, MatchedPlacesParameters plF π p → MatchedPlacesParameters plK π' p' → (AV π' π ↔ AV p' p) := fun a b =>
    ⟨induction_of_matchedPlacesParameters s.symm σ.symm hc' plF.symm plK.symm hF' hK' a.symm b.symm, induction_of_matchedPlacesParameters s σ hc plF plK hF hK a b⟩
  have iv1 : ∀ {π' p'}, MatchedPlacesParameters plK π' p' → (IsGaloisInvariant F π' ↔ IsGaloisInvariant f p') := fun b =>
    ⟨isGaloisInvariant_of_matchedPlacesParameters s.symm σ.symm hc' plK.symm hK' b.symm, isGaloisInvariant_of_matchedPlacesParameters s σ hc plK hK b⟩
  have rF : ∀ π : UC F, ∃ p, MatchedPlacesParameters plF π p := fun π => let ⟨p, d⟩ := fwF π; ⟨p, d.hsph, d.hsat⟩
  have rF' : ∀ p : UC f, ∃ π, MatchedPlacesParameters plF π p := fun p => let ⟨π, d⟩ := bwF p; ⟨π, d.hsph, d.hsat⟩
  have rK : ∀ π : UC K, ∃ p, MatchedPlacesParameters plK π p := fun π => let ⟨p, d⟩ := fwK π; ⟨p, d.hsph, d.hsat⟩
  have rK' : ∀ p : UC k, ∃ π, MatchedPlacesParameters plK π p := fun p => let ⟨π, d⟩ := bwK p; ⟨π, d.hsph, d.hsat⟩
  refine ⟨fun π => ?_, fun π' => ?_⟩
  · obtain ⟨p, a⟩ := rF π
    have e1 : (∃ π' : UC K, BU π π') ↔ ∃ p' : UC k, BU p p' :=
      ⟨fun ⟨π', q⟩ => let ⟨p', b⟩ := rK π'; ⟨p', (bu1 a b).1 q⟩, fun ⟨p', q⟩ => let ⟨π', b⟩ := rK' p'; ⟨π', (bu1 a b).2 q⟩⟩
    have e2 : (∃ π' : UC K, AV π' π) ↔ ∃ p' : UC k, AV p' p :=
      ⟨fun ⟨π', q⟩ => let ⟨p', b⟩ := rK π'; ⟨p', (av1 a b).1 q⟩, fun ⟨p', q⟩ => let ⟨π', b⟩ := rK' p'; ⟨π', (av1 a b).2 q⟩⟩
    rw [e1, e2]
    exact h.1 p
  · obtain ⟨p', b⟩ := rK π'
    have e1 : (∃ π : UC F, BU π π') ↔ ∃ p : UC f, BU p p' :=
      ⟨fun ⟨π, q⟩ => let ⟨p, a⟩ := rF π; ⟨p, (bu1 a b).1 q⟩, fun ⟨p, q⟩ => let ⟨π, a⟩ := rF' p; ⟨π, (bu1 a b).2 q⟩⟩
    have e2 : (∃ π : UC F, AV π' π) ↔ ∃ p : UC f, AV p' p :=
      ⟨fun ⟨π, q⟩ => let ⟨p, a⟩ := rF π; ⟨p, (av1 a b).1 q⟩, fun ⟨p, q⟩ => let ⟨π, a⟩ := rF' p; ⟨π, (av1 a b).2 q⟩⟩
    rw [iv1 b, e1, e2]
    exact h.2 p'
end
section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem invariant_of_baseChange (hT : Tr) {π : UC F} {π' : UC E} (h : BU π π') : IsGaloisInvariant F π' := fun c => by
  obtain ⟨pl, hp, -, -⟩ := RamificationInertiaTransport.tr2 hT c.toRingEquiv
  have hid : ∀ v : Pl F, ((Equiv.refl (Pl F)) v).asIdeal = v.asIdeal.comap (oi (RingEquiv.refl F) : 𝓞 F →+* 𝓞 F) := fun v => by
    ext x
    have : (oi (RingEquiv.refl F) : 𝓞 F →+* 𝓞 F) x = x := RingOfIntegers.ext rfl
    rw [Ideal.mem_comap, this]; rfl
  have hcc : ∀ x, c.toRingEquiv (algebraMap F E x) = algebraMap F E (RingEquiv.refl F x) := fun x => c.commutes x
  have hu := RamificationInertiaTransport.under_placeTransport (RingEquiv.refl F) c.toRingEquiv hcc (Equiv.refl _) pl hid hp
  have hfd : ∀ w : Pl E, (pl w).asIdeal.inertiaDeg (𝓞 F) = w.asIdeal.inertiaDeg (𝓞 F) := fun w => by
    rw [hp]; exact RamificationInertiaTransport.f_eq (RingEquiv.refl F) c.toRingEquiv hcc w
  filter_upwards [h, pl.injective.tendsto_cofinite.eventually h] with w a b w' e
  have e' : w' = pl w := HeightOneSpectrum.ext (by rw [e, hp])
  subst e'
  refine ⟨a.2.1, b.2.1, ?_⟩
  rw [b.2.2, a.2.2, hu, hfd]
  rfl
end
end E1
end SolubleTowers
end
end
section
open NumberField Filter IsDedekindDomain
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
noncomputable section
namespace SolubleTowers
open AutomorphicRepresentationsGL hiding WBC IsCusp SCusp blk
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open RamanujanSelberg.RamificationInertiaTransport (oi)
namespace E1
section
variable {k k' : Fld} [NumberField k] [NumberField k'] [Algebra k k'] {π : UC k} {π' : UC k'}

theorem baseChange_iff_weakBaseChange (T : AutomorphicTransferInputs) (h : k ≤ k') (p1 : ∀ w : AutomorphicTensorProduct.Pl k', und h w = w.under (𝓞 k) ∧ fd h w = w.asIdeal.inertiaDeg (𝓞 k)) :
    BU π π' ↔ WBC h {TotallyRealFunctoriality.ofUnitaryCusp π} {TotallyRealFunctoriality.ofUnitaryCusp π'} := by
  constructor
  · intro b
    refine b.mono fun w ⟨_, _, e⟩ => ?_
    rw [satake_singleton_ofUnitaryCusp₂, satake_singleton_ofUnitaryCusp₂, (p1 w).1, (p1 w).2]; exact e
  · intro b
    filter_upwards [ev_under (E := k') (sph_ae T π), sph_ae T π', b] with w x y c
    rw [satake_singleton_ofUnitaryCusp₂, satake_singleton_ofUnitaryCusp₂, (p1 w).1, (p1 w).2] at c
    exact ⟨x, y, c⟩

theorem induction_iff_isWeakInduction (T : AutomorphicTransferInputs) (I : AutomorphicTensorProduct.In) (h : k ≤ k') (p1 : ∀ w : AutomorphicTensorProduct.Pl k', und h w = w.under (𝓞 k) ∧ fd h w = w.asIdeal.inertiaDeg (𝓞 k))
    (p4 : ∀ (a : Multiset ℂ) (b : AutomorphicTensorProduct.Pl k' → Multiset ℂ) (v : AutomorphicTensorProduct.Pl k), 0 ∉ a → (∀ w, und h w = v → 0 ∉ b w) →
      (eulerPolynomial₂ a = ∏ w ∈ ov h v, Polynomial.expand ℂ (fd h w) (eulerPolynomial₂ (b w)) ↔
        a = ∑ᶠ w ∈ {w : AutomorphicTensorProduct.Pl k' | w.under (𝓞 k) = v}, (b w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 k))))) :
    AV π' π ↔ IsWeakAutomorphicInduction h {TotallyRealFunctoriality.ofUnitaryCusp π'} {TotallyRealFunctoriality.ofUnitaryCusp π} := by
  have key : ∀ v : AutomorphicTensorProduct.Pl k, RamanujanSelberg.sph π v → (∀ w : AutomorphicTensorProduct.Pl k', w.under (𝓞 k) = v → RamanujanSelberg.sph π' w) →
      (eulerPolynomial₂ (satI ({TotallyRealFunctoriality.ofUnitaryCusp π} : Isob k) v) = ∏ᶠ w ∈ {w | und h w = v},
          Polynomial.expand ℂ (fd h w) (eulerPolynomial₂ (satI ({TotallyRealFunctoriality.ofUnitaryCusp π'} : Isob k') w)) ↔
        RamanujanSelberg.sat π v = ∑ᶠ w ∈ {w : AutomorphicTensorProduct.Pl k' | w.under (𝓞 k) = v}, (RamanujanSelberg.sat π' w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 k)))) := by
    intro v a b
    have s1 : SphI ({TotallyRealFunctoriality.ofUnitaryCusp π} : Isob k) v := (sph_one π v).2 a
    have s2 : ∀ w, und h w = v → SphI ({TotallyRealFunctoriality.ofUnitaryCusp π'} : Isob k') w := fun w hw =>
      (sph_one π' w).2 (b w (by rw [← (p1 w).1]; exact hw))
    have e := p4 (satI ({TotallyRealFunctoriality.ofUnitaryCusp π} : Isob k) v) (fun w => satI ({TotallyRealFunctoriality.ofUnitaryCusp π'} : Isob k') w) v
      (fun c => CMBaseChange.satake_ne_zero₂ I s1 0 c rfl) (fun w hw c => CMBaseChange.satake_ne_zero₂ I (s2 w hw) 0 c rfl)
    rw [BaseChangeAndInduction.Ai.finprod_places_over_eq_prod (h := h) v]
    simpa only [satake_singleton_ofUnitaryCusp₂] using e
  constructor
  · intro q
    refine q.mono fun v ⟨a, b, c⟩ => ?_
    exact (key v a b).2 c
  · intro q
    filter_upwards [sph_ae T π, ev_over (F := k) (sph_ae T π'), q] with v a b c
    exact ⟨a, b, (key v a b).1 c⟩

theorem card_twistOrbit_singleton (η : Hecke k) (d : ℕ) (a : CF k) : Multiset.card (twistOrbitSum η d {a}) = d := by
  simp [twistOrbitSum, twI, Multiset.card_sum]

theorem conj_eq_self_of_isGaloisInvariant (T : AutomorphicTransferInputs) (I : AutomorphicTensorProduct.In) (τ : k' ≃+* k') (hτ : ∀ x : k, τ (algebraMap k k' x) = algebraMap k k' x) (h : IsGaloisInvariant k π') :
    cjI τ {TotallyRealFunctoriality.ofUnitaryCusp π'} = {TotallyRealFunctoriality.ofUnitaryCusp π'} := by
  obtain ⟨pl, hp, -, -⟩ := RamanujanSelberg.RamificationInertiaTransport.tr2 T.tr τ
  let c : k' ≃ₐ[k] k' := AlgEquiv.ofRingEquiv (f := τ) hτ
  have hb : ∀ w : AutomorphicTensorProduct.Pl k', below τ.toRingHom w = pl w := fun w => by
    have ex : ∃ v : AutomorphicTensorProduct.Pl k', ∀ x : 𝓞 k', x ∈ v.asIdeal ↔ RingOfIntegers.mapRingHom τ.toRingHom x ∈ w.asIdeal :=
      ⟨pl w, fun x => by rw [hp]; rfl⟩
    have sp := Classical.epsilon_spec ex
    apply HeightOneSpectrum.ext
    ext x
    refine (sp x).trans ?_
    rw [hp]; rfl
  have ae : ∀ᶠ w : AutomorphicTensorProduct.Pl k' in cofinite, satI (cjI τ {TotallyRealFunctoriality.ofUnitaryCusp π'}) (pl w) = satI {TotallyRealFunctoriality.ofUnitaryCusp π'} (pl w) := by
    refine (h c).mono fun w q => ?_
    obtain ⟨s1, s2, s3⟩ := q (pl w) (by rw [hp]; rfl)
    have e := (BaseChangeAndInduction.UnitarityOfLifts.spherical_and_satake_conj_below I.glob I.exp (TotallyRealFunctoriality.ofUnitaryCusp π').f (TotallyRealFunctoriality.ofUnitaryCusp π').2 π'.2.2 τ w s1).2
    rw [hb] at e
    rw [satake_singleton_ofUnitaryCusp₂]
    simp only [BaseChangeAndInduction.cjI, satI, Multiset.map_singleton, Multiset.singleton_bind]
    exact e.trans s3.symm
  refine I.smo k' _ _ (BaseChangeAndInduction.LocalBaseChange₃.unitary_isobaricConj₂ (unit_one π') τ) (unit_one π') ?_
  have := pl.symm.injective.tendsto_cofinite.eventually ae
  simpa using this
end
section
variable {k k' : Fld} [NumberField k] [NumberField k'] [Algebra k k'] {d : ℕ} {t : G} {τ : k' ≃+* k'} {η : Hecke k}
theorem model (T : AutomorphicTransferInputs) (I : AutomorphicTensorProduct.In) (hAC : CyclicInductionAndBaseChange) (hP : PlaceDictionary₃) (hi : RamanujanSelberg.Inc k k') (ha : Adm k) (C : CycExt k k' d t τ η)
    (hd : d.Prime) : CuspidalityCriteria k k' := by
  obtain ⟨aI, aB, f1, f2, -⟩ := hAC k k' d t τ η C hd ha
  obtain ⟨p1, -, -, p4, -⟩ := hP k k' C.le hi
  have toUC : ∀ {l : Fld} [NumberField l] (b : CF l), AutomorphicTensorProduct.Unit ({b} : Isob l) → ∃ ρ : UC l, TotallyRealFunctoriality.ofUnitaryCusp ρ = b :=
    fun b u => ⟨⟨b.1, b.2, u b (Multiset.mem_singleton_self b)⟩, rfl⟩
  have hτ : ∀ x : k, τ (algebraMap k k' x) = algebraMap k k' x := fun x => by
    apply Subtype.ext
    rw [C.res, hi x]
    exact C.mem x
  have d1 := hd.one_lt
  refine ⟨fun π => ?_, fun π' => ?_⟩
  · have ua := unit_one π
    obtain ⟨A', uA', wA', -⟩ := aB (TotallyRealFunctoriality.ofUnitaryCusp π) π.2.2
    by_cases ht : twI η {TotallyRealFunctoriality.ofUnitaryCusp π} = {TotallyRealFunctoriality.ofUnitaryCusp π}
    · obtain ⟨b, ub, eA, cb, wb⟩ := (f1 _ A' ua uA' wA').2 ht
      obtain ⟨ρ, rfl⟩ := toUC b ub
      refine Or.inr ⟨⟨ρ, (induction_iff_isWeakInduction T I C.le p1 p4).2 wb⟩, ?_⟩
      rintro ⟨ρ', hρ⟩
      have w2 := (baseChange_iff_weakBaseChange T C.le p1).1 hρ
      have e : A' = {TotallyRealFunctoriality.ofUnitaryCusp ρ'} := I.smo k' _ _ uA' (unit_one ρ') (by
        filter_upwards [wA', w2] with w x y
        rw [x, y])
      have c1 := congrArg Multiset.card e
      rw [eA, BaseChangeAndInduction.TwistActionPoleCount.card_orb] at c1
      simp at c1
      omega
    · have c := (f1 _ A' ua uA' wA').1 ht
      obtain ⟨b, rfl⟩ := Multiset.card_eq_one.1 c
      obtain ⟨ρ, rfl⟩ := toUC b uA'
      refine Or.inl ⟨⟨ρ, (baseChange_iff_weakBaseChange T C.le p1).2 wA'⟩, ?_⟩
      rintro ⟨ρ', hρ⟩
      have w2 := (induction_iff_isWeakInduction T I C.le p1 p4).1 hρ
      exact ht ((I.p1 k k' d t τ η C hd {TotallyRealFunctoriality.ofUnitaryCusp π} {TotallyRealFunctoriality.ofUnitaryCusp π} {TotallyRealFunctoriality.ofUnitaryCusp ρ'} {TotallyRealFunctoriality.ofUnitaryCusp ρ'} ua ua (unit_one ρ') (unit_one ρ')).2.1.1 w2).2
  · have ub := unit_one π'
    obtain ⟨A, uA, wA, -⟩ := aI (TotallyRealFunctoriality.ofUnitaryCusp π') π'.2.2
    have key : cjI τ {TotallyRealFunctoriality.ofUnitaryCusp π'} = {TotallyRealFunctoriality.ofUnitaryCusp π'} → ∃ π : UC k, BU π π' := fun hc => by
      obtain ⟨a, ua, -, wa⟩ := (f2 _ A ub uA wA).2 hc
      obtain ⟨ρ, rfl⟩ := toUC a ua
      exact ⟨ρ, (baseChange_iff_weakBaseChange T C.le p1).2 wa⟩
    have back : (∃ π : UC k, BU π π') → IsGaloisInvariant k π' := fun ⟨π, h⟩ => invariant_of_baseChange T.tr h
    have cj := conj_eq_self_of_isGaloisInvariant (π' := π') T I τ hτ
    refine ⟨⟨fun h => key (cj h), back⟩, fun h => ?_, ?_⟩
    · have nc : cjI τ {TotallyRealFunctoriality.ofUnitaryCusp π'} ≠ {TotallyRealFunctoriality.ofUnitaryCusp π'} := fun e => h (back (key e))
      have c := (f2 _ A ub uA wA).1 nc
      obtain ⟨a, rfl⟩ := Multiset.card_eq_one.1 c
      obtain ⟨ρ, rfl⟩ := toUC a uA
      exact ⟨ρ, (induction_iff_isWeakInduction T I C.le p1 p4).2 wA⟩
    · rintro ⟨ρ, hρ⟩ hv
      have w2 := (induction_iff_isWeakInduction T I C.le p1 p4).1 hρ
      obtain ⟨a, -, eA, -⟩ := (f2 _ {TotallyRealFunctoriality.ofUnitaryCusp ρ} ub (unit_one ρ) w2).2 (cj hv)
      have c1 := congrArg Multiset.card eA
      rw [card_twistOrbit_singleton] at c1
      simp at c1
      omega
end
end E1
end SolubleTowers
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers
theorem e1 (T : AutomorphicTransferInputs) (I : AutomorphicTensorProduct.In) (m : ModelsInAlgClosure) (hP : PlaceDictionary₃) (hA : AIt) (hW : WXa) (hB : BCt) : E1 := by
  intro K K' _ _ _ _ _ ha ht
  obtain ⟨k, k', _, _, _, s, σ, hle, hi, hc, -, hAd, hTw, -⟩ := m K K'
  obtain ⟨n, hn⟩ := hTw ht
  have h1 := E1.r1 I hA hW hP hle hi (hAd ha) hn
  have h6 := E1.r6 hB hP hle hi (hAd ha) hn
  obtain ⟨t1, t6⟩ := T.t16 T.tr k k' K K' s σ hc
  have e := (T.e2 T.dn T.up T.isobaricSumRealization₂ T.rkl T.rks K).2.2.2.2.2 K'
  exact ⟨e.1 (t1 h1), e.2 (t6 h6)⟩

theorem e2 (T : AutomorphicTransferInputs) (I : AutomorphicTensorProduct.In) (m : ModelsInAlgClosure) (hP : PlaceDictionary₃) (hC : CyclicInductionAndBaseChange) : E2 := by
  intro K K' _ _ _ _ _ ha hG hp
  obtain ⟨k, k', _, _, _, s, σ, hle, hi, hc, -, hAd, -, hCy⟩ := m K K'
  obtain ⟨t, τ, η, C⟩ := hCy hG hp
  exact E1.crit T (E1.cuspidalityCriteria_transport s σ hc T.tr (E1.model T I hC hP hi (hAd ha) C hp))
end SolubleTowers
end
end
