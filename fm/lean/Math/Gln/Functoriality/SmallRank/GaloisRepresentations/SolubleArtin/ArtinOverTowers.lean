import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.StrongArtin
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.Halving
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.StrongMultiplicityOne
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.CyclicChains
import Gln.Functoriality.SmallRank.NumberFields.BiquadraticExtensions.Existence
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.SatakeFrobeniusTraces
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.HeckeCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.EulerFactors
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.LocalFactorsOfPairs
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.SolubleArtinAutomorphy
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le)
variable {F : Fld} [NumberField F] {n : ℕ}
def DoubledSumLocalMatch (ρ : Gal F →* Mat n ℂ) (B : Finset (AutomorphicTensorProduct.Pl F)) (X : Isob F) : Prop :=
  AutomorphicTensorProduct.Unit X ∧ ∀ w : PrimeWithFrobenius F, w.v ∈ B → (∀ g : Gal F, (g : G) ∈ Ine w.P → ρ g = 1) →
    SphI X w.v ∧ satI X w.v = tv ρ w.v + tv ρ w.v

theorem dbl_at (hU : ExU) (hE : MtE) (hG : Eig) (ρ : Gal F →* Mat n ℂ) (fl : HasFiniteLevel₅ ρ) (ξ : Gal F →* ℂˣ)
    (cψ : Chf F (subgroupExtendByZero₃ fun g : Gal F => (ρ g).trace * (1 + (ξ g : ℂ)))) {X : Isob F}
    (hX : MatchesAlmostEverywhere₂ X (subgroupExtendByZero₃ fun g : Gal F => (ρ g).trace * (1 + (ξ g : ℂ)))) (w : PrimeWithFrobenius F)
    (u : ∀ g : Gal F, (g : G) ∈ Ine w.P → ρ g = 1 ∧ ξ g = 1) :
    SphI X w.v ∧ satI X w.v = tv ρ w.v + (tv ρ w.v).map ((ξ w.g : ℂ) * ·) := by
  have ur : ∀ g ∈ LocalInertiaGroup F w.P, subgroupExtendByZero₃ (fun g : Gal F => (ρ g).trace * (1 + (ξ g : ℂ))) g =
      subgroupExtendByZero₃ (fun g : Gal F => (ρ g).trace * (1 + (ξ g : ℂ))) 1 := fun g hg => by
    have m : g ∈ Gal F := hg.2
    rw [show subgroupExtendByZero₃ (fun g : Gal F => (ρ g).trace * (1 + (ξ g : ℂ))) g = _ from e0 _ ⟨g, m⟩,
      show subgroupExtendByZero₃ (fun g : Gal F => (ρ g).trace * (1 + (ξ g : ℂ))) 1 = _ from e0 _ (1 : Gal F)]
    simp only [(u ⟨g, m⟩ hg.1).1, (u ⟨g, m⟩ hg.1).2, map_one]
  obtain ⟨tp, mt⟩ := hU F X _ w.P w.hP cψ hX ur
  have ev := ((hE F).2.2.2 X _ cψ).1 w mt
  have ev2 := ev_dbl ρ ξ (eigenvalues_at_frobenius_of_unramified hE ρ fl w fun g hg => (u g hg).1)
  exact ⟨tp.1, hG.1 _ _ fun j => (ev j).trans (ev2 j).symm⟩

theorem gal_of {E K : Fld} [NumberField E] [NumberField K] {d : ℕ} {s : G} {σ : K ≃+* K} {η : Hecke E}
    (C : CycExt E K d s σ η) : GalOver E K := by
  refine ⟨C.le, fun g hg h hh => ?_⟩
  obtain ⟨ξ, e, -⟩ := C.hom
  have hk : h ∈ Gal E := IntermediateField.fixingSubgroup_le C.le hh
  have := (e ⟨g * h * g⁻¹, mul_mem (mul_mem hg hk) (inv_mem hg)⟩).1 (by
    have e1 : (⟨g * h * g⁻¹, mul_mem (mul_mem hg hk) (inv_mem hg)⟩ : Gal E) = ⟨g, hg⟩ * ⟨h, hk⟩ * ⟨g, hg⟩⁻¹ := rfl
    rw [e1, map_mul, map_mul, map_inv, (e ⟨h, hk⟩).2 hh]; simp)
  exact this

theorem isWeakInduction_of_unramified_euler (I : AutomorphicTensorProduct.In) {K : Fld} [NumberField K] {d s σ η} (C : CycExt F K d s σ η) {A₁ : Isob K} {X : Isob F}
    (p : ∀ v, UnrIn C.le v → (∀ w, und C.le w = v → SphI A₁ w) → SphI X v ∧ eulerPolynomial₂ (satI X v) = CMBaseChange.inducedEulerFactor C.le A₁ v) :
    IsWeakAutomorphicInduction C.le A₁ X := by
  filter_upwards [(CMBaseChange.f1 F K (gal_of C)).2.2.1, (BaseChangeAndInduction.ev_ov' (h := C.le)).1 (AutomorphicTensorProduct.sph_ev I A₁)] with v a b
  rw [(p v a b).2, CMBaseChange.inducedEulerFactor]
  exact (BaseChangeAndInduction.Ai.finprod_places_over_eq_prod C.le v _).symm

theorem character_trace_mul_one_add (hV : VAg) (ρ : Gal F →* Mat n ℂ) (fl : HasFiniteLevel₅ ρ) (ξ : Gal F →* ℂˣ) (fξ : HasFiniteLevel₅ ξ) :
    Chf F (subgroupExtendByZero₃ fun g : Gal F => (ρ g).trace * (1 + (ξ g : ℂ))) := by
  have c1 := Chf_ch_of_FL ρ fl
  have c3 := ((hV F).1 _ _ c1 (charFn_chr ξ fξ)).2.1
  obtain ⟨d, r, a, b⟩ := ((hV F).1 _ _ c1 c3).1
  refine ⟨d, r, a, fun g => ?_⟩
  rw [← b g, e0]
  simp only [Pi.add_apply, Pi.mul_apply, WeilDeligneTheory.ch, e0]
  ring

theorem sat_one (η : Hecke F) {v : AutomorphicTensorProduct.Pl F} (u : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (η.loc v)) :
    satI (CMBaseChange.heckeCharIsobaric η) v = {((η.loc v (SymplecticTransfer.unif v) : ℂˣ) : ℂ)} := by
  rw [CMBaseChange.heckeCharIsobaric, LocalLanglandsCorrespondence.pg.satake_isobaric_singleton₂]; exact PolarisedDeformation.quotientKrullDim.satake_heckeChar_eq_singleton η u

theorem key (I : AutomorphicTensorProduct.In) (hC : StrongArtinTotallyComplex) (hQ : SplitImaginaryQuadraticExists₂) (hAC : CyclicInductionAndBaseChange) (hN : NonUnitaryIsobaricCyclicTransfer) (hCm : Cmp) (hT : TwF) (hA : MtA) (hB : MtB)
    (hU : ExU) (hE : MtE) (hG : Eig) (hR : ArtinReciprocityForCharacters) (hV : VAg) (tw : Tow F) (ρ : Gal F →* Mat n ℂ) (fl : HasFiniteLevel₅ ρ) (sol : Sol ρ)
    (B : Finset (AutomorphicTensorProduct.Pl F)) :
    ∃ χ X, TotallyRealFunctoriality.Dbl (tv ρ) χ X ∧ DoubledSumLocalMatch ρ B X ∧ (∀ v ∈ B, TotallyRealFunctoriality.TrivAt χ v) ∧ ∃ p ∉ B, ¬ χ.Unr p := by
  obtain ⟨F₀, _, m, tr, tw0⟩ := tw
  obtain ⟨E, _, s, σ, χ, cmE, C, hχ, hK⟩ := hQ F (B.image (und (rationals_le F)))
  obtain ⟨nEK, p, hp, hpu⟩ := hK F le_rfl
  obtain ⟨_, -, -⟩ := hT.2.2.2.2.2.2 F E
  obtain ⟨_, cm2, -⟩ := hT.2.2.2.2.2.2 E F₀
  have cm := cm2 tr cmE
  rcases hCm Q0 E 2 s σ χ C Nat.prime_two F (F ⊔ E) (rationals_le F) rfl with c | ⟨τ₀, τ, -, D⟩
  · exact absurd c nEK
  have tw' : PrimeCyclicTowerLe m (E ⊔ F₀) (F ⊔ E) := by
    rw [sup_comm E F₀]; exact (hT.1 m F₀ F tw0).2.2.2.2.1 E inferInstance inferInstance
  have tcF : IsTowerOverCMField (F ⊔ E) := ⟨E ⊔ F₀, inferInstance, m, cm, tw'⟩
  have admF : Adm F := (hT.2.2.2.2.2.1 F).2.1 (.inl ⟨F₀, inferInstance, m, tr, tw0⟩)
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

theorem half_cancel {s t : Multiset ℂ} (e : s + s = t + t) : s = t := Multiset.ext.2 fun a => by
  have := congrArg (Multiset.count a) e
  simp only [Multiset.count_add] at this
  omega

theorem strongArtinTower_of_hypotheses (I : AutomorphicTensorProduct.In) (hC : StrongArtinTotallyComplex) (hQ : SplitImaginaryQuadraticExists₂) (hAC : CyclicInductionAndBaseChange) (hN : NonUnitaryIsobaricCyclicTransfer) (hCm : Cmp) (hT : TwF) (hA : MtA) (hB : MtB)
    (hU : ExU) (hE : MtE) (hG : Eig) (hR : ArtinReciprocityForCharacters) (hV : VAg) : StrongArtinTower := by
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
end SolubleTowers.SolubleArtinAutomorphy
