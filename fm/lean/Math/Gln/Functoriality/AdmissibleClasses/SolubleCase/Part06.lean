import Gln.Functoriality.AdmissibleClasses.SolubleCase.Basic
import Gln.Functoriality.AdmissibleClasses.SolubleCase.Part05
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.ArtinOverTowers
import Gln.Functoriality.SmallRank.LFunctions.Asai.DualsAndTwists
import Gln.Functoriality.SmallRank.Assembly.SolubleTransfers.ArtinAndTensorProducts
namespace AdmissibleClasses.P.SO
export _root_.SolubleTowers (SplitImaginaryQuadraticExists₂ NonUnitaryIsobaricCyclicTransfer Cmp MtA MtB ExU MtE Eig ArtinReciprocityForCharacters VAg HasFiniteLevel₅ Sol PrimeCyclicTowerLe inc MatchesAlmostEverywhere₂ PrimeWithFrobenius)
end AdmissibleClasses.P.SO
namespace AdmissibleClasses.P.SO.SolubleArtinTowers
export _root_.SolubleTowers.SolubleArtinAutomorphy (tv DoubledSumLocalMatch sol_comp isWeakInduction_of_unramified_euler character_trace_mul_one_add Chf_ch_of_FL e0 ind_eq dbl_at sat_one half_cancel eigenvalues_at_frobenius_of_unramified)
end AdmissibleClasses.P.SO.SolubleArtinTowers
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [NumberFieldClassFrame]
set_option linter.unusedSectionVars false
open NumberField
open Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SO.SolubleArtinTowers
open _root_.AutomorphicRepresentationsGL hiding WBC
open _root_.WeilDeligneTheory
open _root_.CharactersWithLocalConditions
open _root_.AutomorphyLiftingStatement
open _root_.AutomorphicTensorProduct
open _root_.BaseChangeAndInduction
open _root_.UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le)
variable {F : Fld} [NumberField F] {n : ℕ}
theorem key (I : AutomorphicTensorProduct.In) (hC : SolubleArtinTotallyComplex) (hQ : SplitImaginaryQuadraticExists₂) (hAC : ArthurClozelCyclic) (hN : NonUnitaryIsobaricCyclicTransfer) (hCm : Cmp) (hT : TwF) (hA : MtA) (hB : MtB)
    (hU : ExU) (hE : MtE) (hG : Eig) (hR : ArtinReciprocityForCharacters) (hV : VAg) (tw : Tow F) (ρ : Gal F →* Mat n ℂ) (fl : HasFiniteLevel₅ ρ) (sol : Sol ρ)
    (B : Finset (AutomorphicTensorProduct.Pl F)) :
    ∃ χ X, TotallyRealFunctoriality.Dbl (tv ρ) χ X ∧ DoubledSumLocalMatch ρ B X ∧ (∀ v ∈ B, TotallyRealFunctoriality.TrivAt χ v) ∧ ∃ p ∉ B, ¬ χ.Unr p := by
  obtain ⟨E, _, s, σ, χ, cmE, C, hχ, hK⟩ := hQ F (B.image (und (rationals_le F)))
  obtain ⟨nEK, p, hp, hpu⟩ := hK F le_rfl
  obtain ⟨_, -, -⟩ := hT.2.2.2.2.2.2 F E
  rcases hCm Q0 E 2 s σ χ C Nat.prime_two F (F ⊔ E) (rationals_le F) rfl with c | ⟨τ₀, τ, -, D⟩
  · exact absurd c nEK
  have admF : Adm F := tw
  have tcF : IsAdmissibleTotallyComplex (F ⊔ E) := ⟨adm_step D Nat.prime_two admF,
    CyclicBaseChange.C.SolubleTransferFields.upC E (F ⊔ E) le_sup_right inferInstance ((CyclicBaseChange.C.SolubleTransferFields.totallyComplex_iff_isTotallyComplex E).2 inferInstance)⟩
  have fl₁ : HasFiniteLevel₅ (ρ.comp (inc D.le)) := by
    obtain ⟨L, fL, hL⟩ := fl
    exact ⟨L, fL, fun g hg => hL _ hg⟩
  obtain ⟨A₁, mA₁⟩ := hC (F ⊔ E) n (ρ.comp (inc D.le)) tcF fl₁ (sol_comp _ _ sol)
  obtain ⟨aAI, -, -⟩ := hAC F (F ⊔ E) 2 _ _ _ D Nat.prime_two admF
  obtain ⟨-, nAI⟩ := hN F (F ⊔ E) 2 _ _ _ D Nat.prime_two
  obtain ⟨X, uX, pX⟩ := nAI aAI A₁
  have uX := uX mA₁.1
  have wX : IsWeakAutomorphicInduction D.le A₁ X := isWeakInduction_of_unramified_euler I D pX
  obtain ⟨ξ, hξ, art⟩ := D.eta
  have fξ : HasFiniteLevel₅ ξ := ⟨F ⊔ E, inferInstance, fun g hg => (hξ g).2 hg⟩
  have cψ := character_trace_mul_one_add hV ρ fl ξ fξ
  have mI := ((hB F (F ⊔ E) D.le X A₁ (WeilDeligneTheory.ch (ρ.comp (inc D.le)))).2 (Chf_ch_of_FL _ fl₁) mA₁ uX).1 wX
  have mψ : MatchesAlmostEverywhere₂ X (subgroupExtendByZero₃ fun g : Gal F => (ρ g).trace * (1 + (ξ g : ℂ))) := (hA F X X _ _ mI).1 fun g hg => by
    rw [show subgroupExtendByZero₃ (fun g : Gal F => (ρ g).trace * (1 + (ξ g : ℂ))) g = _ from e0 _ ⟨g, hg⟩]
    exact (ind_eq D ρ ξ hξ ⟨g, hg⟩).symm
  have tvB : ∀ v ∈ B, lch (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (rationals_le F) χ) v = 1 := fun v hv => by
    rw [localCharacter_nmH_eq_characterCompNorm rfl, hχ _ (Finset.mem_image_of_mem _ hv)]; rfl
  have loc1 : ∀ w : PrimeWithFrobenius F, w.v ∈ B → ∀ g : Gal F, (g : G) ∈ WW F w.P → ξ g = 1 := fun w hw g hg => by
    have e := ((hR F).2.2 ξ _ fξ art).2 w.P w.hP g ⟨g, hg⟩ rfl
    have e2 : (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (rationals_le F) χ).loc w.v = 1 := tvB _ hw
    rw [e, e2]; rfl
  refine ⟨LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (rationals_le F) χ, X, ⟨TotallyRealFunctoriality.V4.eta_sq D, ?_⟩, ⟨uX, fun w hw u => ?_⟩, tvB, p,
    fun m => hp (Finset.mem_image_of_mem _ m), hpu⟩
  · obtain ⟨L, fL, hL⟩ := fl
    obtain ⟨Bi, hBi⟩ := (hE F).2.1 (L ⊔ (F ⊔ E)) inferInstance
    obtain ⟨Bu, hBu⟩ := LocalLanglandsCorrespondence.pg.off_of_ev (LocalCoefficients.BaseChangeRankOne.unr_ae (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (rationals_le F) χ))
    obtain ⟨-, Bo, hBo⟩ := ((hA F X X _ 0 mψ).2.2.2.2.2.2.2.2.1 ξ _ fξ art).2.1
    refine LocalLanglandsCorrespondence.pg.ev_of_off (B := Bi ∪ Bu ∪ Bo) fun P hP o => ?_
    obtain ⟨w, rfl⟩ := (hE F).1 P hP
    have o1 : Off Bi w.P := fun p m => o p (Finset.mem_union_left _ (Finset.mem_union_left _ m))
    have o2 : Off Bu w.P := fun p m => o p (Finset.mem_union_left _ (Finset.mem_union_right _ m))
    have o3 : Off Bo w.P := fun p m => o p (Finset.mem_union_right _ m)
    obtain ⟨-, e⟩ := dbl_at hU hE hG ρ ⟨L, fL, hL⟩ ξ cψ mψ w fun g hg => by
      have i := hBi w.P w.hP o1 hg
      rw [Gal_sup] at i
      exact ⟨hL g i.1, (hξ g).2 i.2⟩
    refine e.trans ?_
    have e1 := hBo w.P hP o3 w.g w.mem
    rw [sat_one _ (hBu w.P hP o2), w.dg, e0] at e1
    have e2 : (ξ w.g : ℂ) = (lch (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (rationals_le F) χ) w.v (SymplecticTransfer.unif w.v) : ℂ) := by
      have e3 : (ξ w.g : ℂ) = (((LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (rationals_le F) χ).loc (PolarisedDeformation.pt F w.P hP).v (SymplecticTransfer.unif (PolarisedDeformation.pt F w.P hP).v) : ℂˣ) : ℂ) := by
        simpa using e1
      exact e3
    rw [e2]
  · have u' : ∀ g : Gal F, (g : G) ∈ Ine w.P → ρ g = 1 ∧ ξ g = 1 := fun g hg =>
      ⟨u g hg, loc1 w hw g ((WeilDeligneTheory.weil.le (PolarisedDeformation.pt F w.P w.hP)).1 ⟨hg, g.2⟩)⟩
    obtain ⟨s', e⟩ := dbl_at hU hE hG ρ fl ξ cψ mψ w u'
    refine ⟨s', e.trans ?_⟩
    rw [loc1 w hw w.g w.mem]
    simp
theorem solubleArtinOverTower_of_cyclic_baseChange (I : AutomorphicTensorProduct.In) (hC : SolubleArtinTotallyComplex) (hQ : SplitImaginaryQuadraticExists₂) (hAC : ArthurClozelCyclic) (hN : NonUnitaryIsobaricCyclicTransfer) (hCm : Cmp) (hT : TwF) (hA : MtA) (hB : MtB)
    (hU : ExU) (hE : MtE) (hG : Eig) (hR : ArtinReciprocityForCharacters) (hV : VAg) : SolubleArtinOverTower := by
  intro F _ n ρ tw fl sol
  obtain ⟨U, hU'⟩ := TotallyRealFunctoriality.half I.glob (AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds I) F (tv ρ) (DoubledSumLocalMatch ρ) (fun B B' X s H => ⟨H.1, fun w m u => H.2 w (s m) u⟩)
    (key I hC hQ hAC hN hCm hT hA hB hU hE hG hR hV tw ρ fl sol)
  have uU : AutomorphicTensorProduct.Unit U := by
    obtain ⟨χ, -, -, pU⟩ := hU' ∅
    exact fun π m => pU.1 π (Multiset.mem_add.2 (.inl m))
  obtain ⟨L, fL, hL⟩ := id fl
  obtain ⟨Bi, hBi⟩ := (hE F).2.1 L fL
  refine ⟨U, ((hE F).2.2.2 U _ (Chf_ch_of_FL ρ fl)).2.1 uU ⟨Bi, fun w o => ?_⟩⟩
  have u : ∀ g : Gal F, (g : G) ∈ Ine w.P → ρ g = 1 := fun g hg => hL g (hBi w.P w.hP o hg)
  obtain ⟨χ, tv', -, pU⟩ := hU' {w.v}
  obtain ⟨s, e⟩ := pU.2 w (Finset.mem_singleton_self _) u
  have sU : SphI U w.v := fun π m => s π (Multiset.mem_add.2 (.inl m))
  have sT : SphI (twI χ U) w.v := fun π m => s π (Multiset.mem_add.2 (.inr m))
  have t : satI (twI χ U) w.v = satI U w.v := by
    have e1 : χ.loc w.v = 1 := tv' _ (Finset.mem_singleton_self _)
    simp only [satI, twI, Multiset.bind_map]
    refine Multiset.bind_congr fun π m => ?_
    rw [BaseChangeAndInduction.SupportCharacterSeparation.sat_tw I.glob π.f π.2 χ (sU π m) (sT _ (Multiset.mem_map_of_mem _ m)), e1]
    simp
  rw [TotallyRealFunctoriality.satakeOfIsobaric_add, t] at e
  rw [half_cancel e]
  exact eigenvalues_at_frobenius_of_unramified hE ρ fl w u
end SO.SolubleArtinTowers
end
end
end AdmissibleClasses.P
namespace AdmissibleClasses.P.SO
export _root_.SolubleTowers (MtA MtB HasFiniteLevel₅ MatchesAlmostEverywhere₂ Sol inc RelativeGaloisSubgroup)
end AdmissibleClasses.P.SO
namespace AdmissibleClasses.P.SO.SolubleArtinTowers
export _root_.SolubleTowers.SolubleArtinAutomorphy (ker_fld sol_step matchesAlmostEverywhere_nsmul_trivial e0 inf_n rad_fld sol_K)
end AdmissibleClasses.P.SO.SolubleArtinTowers
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [NumberFieldClassFrame]
set_option linter.unusedSectionVars false
open NumberField
open Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SO.SolubleArtinTowers
open _root_.AutomorphicRepresentationsGL hiding WBC
open _root_.WeilDeligneTheory
open _root_.CharactersWithLocalConditions
open _root_.AutomorphyLiftingStatement
open _root_.AutomorphicTensorProduct
open _root_.BaseChangeAndInduction
variable {F : Fld} [NumberField F] {n : ℕ}
theorem infinitesimalCharacter_eq_replicate_zero_of_soluble (I : AutomorphicTensorProduct.In) (hBt : BCt) (hT : TwF) (hA : MtA) (hB : MtB) (ρ : Gal F →* Mat n ℂ) (A : Isob F) (fl : HasFiniteLevel₅ ρ)
    (m : MatchesAlmostEverywhere₂ A (WeilDeligneTheory.ch ρ)) (ad : Adm F) (sol : Sol ρ) (φ : F →+* ℂ) : isobaricInfinitesimalCharacter A φ = Multiset.replicate n 0 := by
  obtain ⟨M, le, fd, e⟩ := ker_fld ρ fl
  have nM : NumberField M := { to_charZero := inferInstance, to_finiteDimensional := fd }
  obtain ⟨k, tw⟩ := hT.2.1 F M inferInstance (sol_step le fd e sol)
  obtain ⟨A', -, hu, ex⟩ := hBt k F M le ad tw A
  obtain ⟨uA', -, hi⟩ := hu m.1
  have wbc : WBC le A A' :=
    ((BaseChangeAndInduction.ev_ov' (h := le)).2 ((AutomorphicTensorProduct.sph_ev I A).mono fun v s w hw => hw ▸ s)).mono fun w s => (ex w s).2
  have m' := ((hB F M le A A' (WeilDeligneTheory.ch ρ)).1 m uA').1 wbc
  have mn := (hA M _ 0 _ (WeilDeligneTheory.ch ρ) (matchesAlmostEverywhere_nsmul_trivial hA m' n)).1 fun g hg => by
    have gF : g ∈ Gal F := Gal_anti le hg
    have k1 : (⟨g, gF⟩ : Gal F) ∈ ρ.ker := by rw [← e]; exact hg
    have k2 : ρ ⟨g, gF⟩ = 1 := k1
    rw [show WeilDeligneTheory.ch ρ g = _ from e0 _ (⟨g, gF⟩ : Gal F), k2]
    simp only [Pi.smul_apply, show subgroupExtendByZero₃ (fun g : Gal M => (((1 : Gal M →* ℂˣ) g : ℂˣ) : ℂ)) g = _ from e0 _ (⟨g, hg⟩ : Gal M)]
    simp
  have eA : A' = n • CMBaseChange.heckeCharIsobaric (Hecke.one M) := (hA M A' _ _ 0 m').2.2.1 mn
  obtain ⟨φ', rfl⟩ := BaseChangeAndInduction.InductionLocalClassLemmas.ext_emb le φ
  rw [← hi, eA, inf_n]
theorem infinitesimalCharacter_zero_of_weakBaseChange (I : AutomorphicTensorProduct.In) (hBt : BCt) (hT : TwF) (hA : MtA) (hB : MtB) (hb : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (hr : TotallyRealFunctoriality.ReRes) : Inf0 := by
  intro F _ n ρ A fl m h φ
  rcases h with ⟨ad, sol⟩ | ⟨tr, r⟩
  · exact infinitesimalCharacter_eq_replicate_zero_of_soluble I hBt hT hA hB ρ A fl m ad sol φ
  obtain ⟨N, nN, kN, sN, cN⟩ := r
  obtain ⟨L₀, _, le, tL, gL, rfl⟩ := rad_fld tr ρ fl N kN cN
  obtain ⟨A', uA', wA⟩ := hb F L₀ le (.inl tr) (.inl tL) A m.1
  have m' := ((hB F L₀ le A A' (WeilDeligneTheory.ch ρ)).1 m uA').1 wA
  have fl' : HasFiniteLevel₅ (ρ.comp (inc le)) := by
    obtain ⟨L, fL, hL⟩ := fl
    exact ⟨L, fL, fun g hg => hL _ hg⟩
  have m2 : MatchesAlmostEverywhere₂ A' (WeilDeligneTheory.ch (ρ.comp (inc le))) := (hA L₀ A' A' _ _ m').1 fun g hg => by
    rw [show WeilDeligneTheory.ch (ρ.comp (inc le)) g = _ from e0 _ (⟨g, hg⟩ : Gal L₀),
      show WeilDeligneTheory.ch ρ g = _ from e0 _ (⟨g, Gal_anti le hg⟩ : Gal F)]
    rfl
  have ss : SolStep L₀ L₀ := ⟨le_rfl, inferInstance, by
    show ∃ _ : (RelativeGaloisSubgroup L₀ L₀).Normal, Group.IsSolvable (Gal L₀ ⧸ RelativeGaloisSubgroup L₀ L₀)
    rw [show RelativeGaloisSubgroup L₀ L₀ = ⊤ from Subgroup.subgroupOf_self _]
    have : Subsingleton (Gal L₀ ⧸ (⊤ : Subgroup (Gal L₀))) := QuotientGroup.subsingleton_quotient_top
    exact ⟨inferInstance, inferInstance⟩⟩
  have sol' : Sol (ρ.comp (inc le)) := sol_K le le_rfl ss ρ kN sN
  obtain ⟨φ', rfl⟩ := BaseChangeAndInduction.InductionLocalClassLemmas.ext_emb le φ
  have r1 : (InfinitePlace.mk (φ'.comp (incl le))).IsReal := IsTotallyReal.isReal _
  have r2 : (InfinitePlace.mk φ').IsReal := IsTotallyReal.isReal _
  have := tr
  have e := (hr F L₀ le A A' (.inl tL) m.1 uA' wA).1 ⟨_, r1⟩ ⟨_, r2⟩ (by
    show (InfinitePlace.mk φ').comap (incl le) = InfinitePlace.mk (φ'.comp (incl le))
    exact InfinitePlace.comap_mk _ _)
  rw [CyclicBaseChange.BaseChangeInfinitePlaces.infinitesimalChar_eq_of_isReal A _ r1, ← e, ← CyclicBaseChange.BaseChangeInfinitePlaces.infinitesimalChar_eq_of_isReal A' _ r2]
  exact infinitesimalCharacter_eq_replicate_zero_of_soluble I hBt hT hA hB _ A' fl' m2 ((hT.2.2.2.2.2.1 L₀).1 (.inl tL)) sol' φ'
end SO.SolubleArtinTowers
end
end
end AdmissibleClasses.P
namespace AdmissibleClasses.P.SO
export _root_.SolubleTowers (VAg MtA SplitImaginaryQuadraticExists₂ NonUnitaryIsobaricCyclicTransfer Cmp MtB ExU MtE Eig ArtinReciprocityForCharacters)
end AdmissibleClasses.P.SO
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [NumberFieldClassFrame]
set_option linter.unusedSectionVars false
open NumberField
open Filter
noncomputable section
namespace SO
theorem solubleArtinTotallyComplex_holds (hP : SolubleInductionAllDegrees) (hV : VAg) (hA : MtA) : SolubleArtinTotallyComplex := SolubleArtinTowers.solubleArtinTotallyComplex_of_induction hP hV hA
theorem solubleArtinOverTower_of_arthurClozel (I : AutomorphicTensorProduct.In) (hC : SolubleArtinTotallyComplex) (hQ : SplitImaginaryQuadraticExists₂) (hAC : ArthurClozelCyclic) (hN : NonUnitaryIsobaricCyclicTransfer) (hCm : Cmp) (hT : TwF) (hA : MtA) (hB : MtB)
    (hU : ExU) (hE : MtE) (hG : Eig) (hR : ArtinReciprocityForCharacters) (hV : VAg) : SolubleArtinOverTower := SolubleArtinTowers.solubleArtinOverTower_of_cyclic_baseChange I hC hQ hAC hN hCm hT hA hB hU hE hG hR hV
theorem infinitesimalCharacter_zero_of_admissibleCyclic (I : AutomorphicTensorProduct.In) (hBt : BCt) (hT : TwF) (hA : MtA) (hB : MtB) (hb : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (hr : TotallyRealFunctoriality.ReRes) : Inf0 :=
  SolubleArtinTowers.infinitesimalCharacter_zero_of_weakBaseChange I hBt hT hA hB hb hr
end SO
end
end
end AdmissibleClasses.P
namespace AdmissibleClasses.P.SO.M
export _root_.SolubleTowers.M (I hx infO qe)
end AdmissibleClasses.P.SO.M
namespace AdmissibleClasses.P.SO
export _root_.SolubleTowers (infTc cmp)
end AdmissibleClasses.P.SO
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [NumberFieldClassFrame]
set_option linter.unusedSectionVars false
namespace SO.M
open _root_.UnitaryConverseTheorem.SolubleBaseChangeInduction
theorem infta : InfCharTensorAdmissible := infTa I (infTc I (TotallyRealFunctoriality.archimedean_input_of_extended_form hx) ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds) infO arthur_clozel_induction_baseChange qe cmp twF
end SO.M
end
end AdmissibleClasses.P
namespace AdmissibleClasses.P.SO.M
export _root_.SolubleTowers.M (I xU mA mB v1 vg kp qe nonUnitaryLifts_holds O hx)
end AdmissibleClasses.P.SO.M
namespace AdmissibleClasses.P.SO
export _root_.SolubleTowers (monI wXb art mtE eig cmp wXt equalOrbitSums_holds l6 l7 l8 l9 mono)
end AdmissibleClasses.P.SO
namespace AdmissibleClasses.P.SO.Sh
export _root_.SolubleTowers.Sh (xG rtG)
end AdmissibleClasses.P.SO.Sh
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [NumberFieldClassFrame]
set_option linter.unusedSectionVars false
namespace SO.M
theorem rf : Ref := ref I monI xU (wXb I) art mtE
theorem base_change_condition_holds : AxB := axB Sh.xG eig mA
theorem induction_condition_holds : AxI := axI monI ac mA mB v1 vg twF
theorem upp : Up := up I twF cmp bct ac mA mB v1 vg monI
theorem soluble_step_property_all : SolubleInductionAllDegrees := pAll base_change_condition_holds induction_condition_holds (axE I monI ac mA eig twF art rf induction_condition_holds) (axP monI xU (wXb I) mtE)
  (axT I mA ac twF tpu (wXb I) (wXt I) xU eig monI equalOrbitSums_holds mtE rf base_change_condition_holds) (l6 eig) (l7 eig) (l8 eig) (l9 eig) (m9 rf mtE monI)
  (m10 rf mtE monI kp upp) (m11 Sh.rtG eig monI xU kp upp mtE twF rf) (m12 eig tpu mA monI vg mtE) (m4 mono vg v1 art mA) twF
theorem solubleArtinTotallyComplex_holds₂ : SolubleArtinTotallyComplex := solubleArtinTotallyComplex_holds soluble_step_property_all vg mA
theorem solubleArtinOverTower_holds : SolubleArtinOverTower := solubleArtinOverTower_of_arthurClozel I solubleArtinTotallyComplex_holds₂ qe ac nonUnitaryLifts_holds cmp twF mA mB xU mtE eig art vg
theorem infinitesimalCharacter_zero_holds : Inf0 := infinitesimalCharacter_zero_of_admissibleCyclic I bct twF mA mB O.bcW (TotallyRealFunctoriality.real_place_restriction hx ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds RankinSelbergTheory.Main.ms O.aiW O.op4.op3.reI')
end SO.M
end
end AdmissibleClasses.P
