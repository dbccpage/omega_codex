import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.LiftingDefs
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.DegreeOnePlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.BallsAndConductor

open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems RankTwoModularityLifting
open QuaternionJacquetLanglands (Const FormsOfLevel₃ IntegralUnitaryLevel pw)
open HilbertGaloisRepresentation.A (CMQuaternionData AdelicUnitaryGroupFacts)
open UnitarySimilitudeShimura (GLw KOs EigV subgroupFixedVectors SplitE Over)

noncomputable section
namespace TotallyRealModularity.FontaineLaffaille
namespace u

theorem exists_local_compatible_rep_unitary (hG : HilbertGaloisRepresentation.A.UnitaryGaloisCompatibilityAwayFromL) (hU : QuaternionJacquetLanglands.RestrictionToUnitaryGroup) (hO : QuaternionJacquetLanglands.One) (hS : QuaternionJacquetLanglands.UnitaryGroupLatticeProperties) (d : CMQuaternionData) (𝒟 : RankTwoUnitaryDatum d.Q d.C) (l : ℕ) [Fact l.Prime]
    (ι : Ql l ≃+* ℂ) (x : 𝒟.X) (σ) (χ) (hKL : IsChainCMExtension d.F d.K) (hc : Const d.Q.Γ σ) (hp : QuaternionJacquetLanglands.Pair σ χ) (hn : ¬ QuaternionJacquetLanglands.FactorsThroughDet σ)
    (hV : 𝒟.V x = QuaternionJacquetLanglands.Res d.C σ χ) (hL : 𝒟.uc.OccursAtTameParahoricLevel l x) (hsp : EllipticTateModule.SplC l d.E₀) : ∃ R, LC 𝒟.uc ι x R := by

  obtain ⟨r, hr, -, polarization_condition, hloc⟩ :=
    hG d l ι σ χ hc hp hn hsp
  have hR := hU d.F d.K d.C d.Q hKL.alg d.two σ χ hc hp
  have hfd := hKL.fd
  refine ⟨r, hr, hKL.kp ▸ polarization_condition, fun P hP hl hns => ?_, fun P hP hl hgd => ?_⟩
  · have hw : Ov (d.placeUnder₈ P hP) P := (UnitaryDatumConstruction₂.liesOver_iff_exists _ _).2 ⟨hP, rfl⟩
    have hcw : conjPlace d.K (d.placeUnder₈ P hP) = d.placeUnder₈ P hP := by
      by_contra h; exact hns (((UnitaryDatumConstruction₂.dict d.K hfd).2.2.2.2.1 _ P hw).2 h)
    refine (hloc P hP hl).1 hcw (hR.2.2.2.2.2.2.2.2.2 _ hcw d.unr ?_)
    obtain ⟨Φ, h1, h2, h3⟩ := CrystallineLocalComponents.fix hfd 𝒟 hL hcw
    exact ⟨Φ, hV ▸ h1, h2, h3⟩
  · have hne := CrystallineLocalComponents.conjPlace_ne_of_good hfd hgd
    obtain ⟨τ, hτ⟩ := (hR.2.2.2.2.2.2.2.2.1 _ hne).1
    obtain ⟨hg, -, hi⟩ := (hR.2.2.2.2.2.2.2.2.1 _ hne).2 τ _ hτ (𝒟.hi _ hgd)
    have hnt : ∃ h : AutomorphicComparison.GLv (Fin 2) (PolarisedDeformation.pt d.K P hP).v, h.val.det = 1 ∧ τ.π h ≠ 1 := by
      obtain ⟨v, e, ρ, -, hl', rfl⟩ := hτ
      exact CrystallineLocalComponents.ntriv hO d.Q hc hn χ e hl'
    exact ⟨τ, hg, by show QuaternionJacquetLanglands.IsIsotypic₂ _ (𝒟.V x) τ; rw [hV]; exact hi, hnt, (hloc P hP hl).2 τ hne hτ⟩


theorem crisOfU (hC : HilbertGaloisRepresentation.A.UnitaryGaloisRepCrystalline) (hU : QuaternionJacquetLanglands.UnitaryGroupLatticeProperties) (d : CMQuaternionData) (𝒟 : RankTwoUnitaryDatum d.Q d.C) (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ)
    (x : 𝒟.X) (R σ : Rep 2 (Ol l)) (kit : AdelicUnitaryGroupFacts d) (hkl : IsChainCMExtension d.F d.K) (pc : d.IsIsotypicPiece (𝒟.V x)) (nd : ∀ f ∈ 𝒟.V x, f ≠ 0 → ¬ d.Det f)
    (live : 𝒟.uc.OccursAtTameParahoricLevel l x) (l2 : l ≠ 2) (spl : EllipticTateModule.SplC l d.E₀) (one : RankTwoModularityLifting.One 𝒟.uc ι x R) (rep : IsRep (Gal d.K) σ)
    (irr : Irr (Gal d.K) (red σ)) (iso : AutomorphyLiftingStatement.Iso (Gal d.K) (gen σ) (gen R))
    (hg : ∃ g ∈ Gal d.K, ‖eps l g + 1‖ < 1 ∧ (red σ g).val.trace = 0) (P : Ideal Zb) (hP : P.IsMaximal) (lP : (l : Zb) ∈ P) :
    TameTaylorWilesSystems.Box 2 1 d.K P σ := by

  obtain ⟨S, b, χ, adm, away, occ⟩ := live
  obtain ⟨f, ⟨hfV, hfQ⟩, f0⟩ := (Submodule.ne_bot_iff _).1 occ
  obtain ⟨ho, hc, -⟩ := hU d.F d.K d.C d.Q hkl.alg d.two
  have hfd := hkl.fd
  have hSg : ∀ w ∈ S, Gd (PolarisedDeformation.kp d.K) ∅ w := fun w hw => (adm.1 w hw).1
  have hSK := SplitDegreeOnePlaces.mem_SK_principalLevelOn_of_mem_SQ 𝒟 adm hfQ
  have hα : ∀ w : TameTaylorWilesSystems.Pl d.K, ∃ a : Fin 2 → ℂ, ∀ _ : conjPlace d.K w ≠ w, ∀ g ∈ 𝒟.V x,
      g ∈ subgroupFixedVectors (KOs w 2) (d.ρ (𝒟.D.i w)) → EigV w 2 (d.ρ (𝒟.D.i w)) g a := fun w => by
    by_cases h : conjPlace d.K w ≠ w
    · obtain ⟨a, ha⟩ := kit.scal (𝒟.V x) w (𝒟.D.i w) pc h (𝒟.hi w (SplitDegreeOnePlaces.gd_of_conj_ne hfd h))
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose α hα using hα
  have hi : ∀ {w : TameTaylorWilesSystems.Pl d.K} {i : GLw w 2 →* d.Γ}, SplitE d.E₀ w → d.At (SplitDegreeOnePlaces.PrincipalLevelOn S) i (KOs w 2) →
      i = 𝒟.D.i w := fun sp h => by
    have ne := HilbertGaloisRepresentation.AlgebraicFormAveraging.splitE_ne sp
    obtain ⟨i₀, -, -, -, -, u, -⟩ := kit.inc _ ne
    exact (u _ h.1).trans (u _ (𝒟.hi _ (SplitDegreeOnePlaces.gd_of_conj_ne hfd ne))).symm
  have eg : d.IsHeckeEigenform (SplitDegreeOnePlaces.PrincipalLevelOn S) f α := ⟨SplitDegreeOnePlaces.oc_Ul kit ho hc fun w hw => SplitDegreeOnePlaces.ne_of hfd (hSg w hw), hSK, f0,
    fun w i sp h => by
      obtain rfl := hi sp h
      exact hα w (HilbertGaloisRepresentation.AlgebraicFormAveraging.splitE_ne sp) f hfV (SplitDegreeOnePlaces.fix_of hSK h)⟩
  have : P.IsMaximal := hP
  have sE : SplitE d.E₀ (CharactersWithLocalConditions.placeUnderMaximalIdeal₃ d.K P) := UnitarySimilitudeShimura.DegreeOnePlaces₂.split_of_dec (hP := hP) d.base P (spl P hP lP)
  have gw := SplitDegreeOnePlaces.gd_of_conj_ne hfd (HilbertGaloisRepresentation.AlgebraicFormAveraging.splitE_ne sE)
  have oP : Ov (CharactersWithLocalConditions.placeUnderMaximalIdeal₃ d.K P) P := ⟨hP, rfl⟩
  refine hC d l ι (SplitDegreeOnePlaces.PrincipalLevelOn S) f α ∅ σ l2 eg (nd f hfV f0) rep irr ?_ hg (CharactersWithLocalConditions.placeUnderMaximalIdeal₃ d.K P) (𝒟.D.i _) ⟨P, hP, rfl⟩ sE
    (SplitDegreeOnePlaces.at_of 𝒟 gw hSg fun w' hw' => SplitDegreeOnePlaces.apart_of hfd oP lP (away w' hw')) lP
  intro w i v _ sp h lv φ fr
  obtain rfl := hi sp h
  have ne' := HilbertGaloisRepresentation.AlgebraicFormAveraging.splitE_ne sp
  have fx := SplitDegreeOnePlaces.fix_of hSK h
  have hI : f ∈ 𝒟.V x ⊓ Iso (tr 𝒟.D w) (Kx w 2) 1 := ⟨hfV, (IwahoriCharacters.mem_Iso _).2 fun u hu => by
    exact (UnitarySimilitudeShimura.Hk.mem_subgroupFixedVectors₂.1 fx u (by rwa [UnitarySimilitudeShimura.LocalHeckeLift.kos_eq, ← UnitaryFormTowers.maximalCompact_eq_integralGL₃])).trans (one_smul ℂ _).symm⟩
  obtain ⟨-, hs⟩ := one.sph w v.P (SplitDegreeOnePlaces.gd_of_conj_ne hfd ne') ⟨v.max, v.ov.symm⟩ lv ((Submodule.ne_bot_iff _).2 ⟨f, hI, f0⟩)
  obtain ⟨h1, h2⟩ := hs (SymplecticTransfer.unif w) φ HilbertGaloisRepresentation.IsRamificationPair.valuation_uniformizer_eq_exp_neg_one fr f hI
  obtain ⟨e1, e2⟩ := SplitDegreeOnePlaces.eig_vals (ρ := tr 𝒟.D w) (hα w ne' f hfV fx) f0 h1 h2
  obtain ⟨t1, t2⟩ := SplitDegreeOnePlaces.trace_eq_and_det_eq_of_iso iso (inv_mem fr.1)
  rw [← t1, ← t2]
  exact ⟨e1, e2⟩

variable (I : CrystallineLocalComponents.In) (d : CMQuaternionData) (hK : IsChainCMExtension d.F d.K) (𝒬 : QuaternionJacquetLanglands.UnitaryGroupTwoDatum d.Q d.C) {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ)
include I hK

theorem exR (hs : EllipticTateModule.SplC l d.E₀) (x : (CrystallineLocalComponents.mk 𝒬).uc.X) (hL : (CrystallineLocalComponents.mk 𝒬).uc.OccursAtTameParahoricLevel l x) :
    ∃ R, RankTwoModularityLifting.One (CrystallineLocalComponents.mk 𝒬).uc ι x R ∧ (QuaternionJacquetLanglands.FactorsThroughDet x.1.1 → ¬ Irr (Gal d.K) (gen R)) := by
  obtain ⟨⟨σ, χ⟩, hc, hp⟩ := x
  by_cases ho : QuaternionJacquetLanglands.FactorsThroughDet σ
  · obtain ⟨θ, h1, h2⟩ := I.ou I.hl I.ur I.on d.F d.K hK d.Q d.C σ χ hc hp ho
    obtain ⟨R, a, b⟩ := I.g1 I.hl I.us d.F d.K hK d.Q d.C (CrystallineLocalComponents.mk 𝒬) l ι ⟨(σ, χ), hc, hp⟩ θ
      (I.qd d.F d.K hK d.Q d.C).1 h1 h2 hL
    exact ⟨R, a, fun _ => b⟩
  · obtain ⟨R, hR⟩ := exists_local_compatible_rep_unitary I.gu I.ur I.on I.us d (CrystallineLocalComponents.mk 𝒬) l ι ⟨(σ, χ), hc, hp⟩ σ χ hK hc hp ho rfl hL hs
    exact ⟨R, I.gn I.gl l d.K (CrystallineLocalComponents.mk 𝒬).uc ι _ R hR, fun h => (ho h).elim⟩

theorem cris (hl : 2 < l) (hs : EllipticTateModule.SplC l d.E₀) (x : (CrystallineLocalComponents.mk 𝒬).uc.X) (hL : (CrystallineLocalComponents.mk 𝒬).uc.OccursAtTameParahoricLevel l x) (R : Rep 2 (Ol l))
    (hO : RankTwoModularityLifting.One (CrystallineLocalComponents.mk 𝒬).uc ι x R) (hi : QuaternionJacquetLanglands.FactorsThroughDet x.1.1 → ¬ Irr (Gal d.K) (gen R)) (ρb : Rep 2 (kl l))
    (hB : PolarisedDeformation.Big d.K ρb) (hg : ∃ g ∈ Gal d.K, ‖eps l g + 1‖ < 1 ∧ (ρb g).val.trace = 0) (σ' : Rep 2 (Ol l))
    (hσ : σ' ∈ Lifts (Gal d.K) ρb) (hI : AutomorphyLiftingStatement.Iso (Gal d.K) (gen σ') (gen R)) (P : Ideal Zb)
    (hP : P.IsMaximal) (hlP : (l : Zb) ∈ P) : TameTaylorWilesSystems.Box 2 1 d.K P σ' := by
  have hρ : Irr (Gal d.K) ρb := PolarisedDeformation.hu.irr_mono inf_le_left hB.1
  have hr : Irr (Gal d.K) (red σ') := fun V hV => hρ V fun h hh v hv => by
    rw [← hσ.2 h hh]; exact hV h hh v hv
  have hn : ¬ QuaternionJacquetLanglands.FactorsThroughDet x.1.1 := fun ho => hi ho (PolarisedDeformation.hu.irr_iso hI (TensorProductLifting.irr_gen hr))
  obtain ⟨⟨σ, χ⟩, hc, hp⟩ := x
  have hR := I.ur d.F d.K d.C d.Q hK.alg d.two σ χ hc hp
  refine crisOfU I.cu I.us d (CrystallineLocalComponents.mk 𝒬) l ι ⟨(σ, χ), hc, hp⟩ R σ' (I.ki d) hK
    ⟨hR.2.2.2.2.1, hR.2.2.2.2.2.2.1, fun w i hw hi => ?_⟩ (I.nd d _ _ hc hp hn) hL hl.ne' hs hO hσ.1 hr hI ?_
    P hP hlP
  · obtain ⟨τ, hτ⟩ := (hR.2.2.2.2.2.2.2.2.1 w hw).1
    exact ⟨τ, (hR.2.2.2.2.2.2.2.2.1 w hw).2 τ i hτ hi⟩
  · obtain ⟨g, hg, h1, h2⟩ := hg
    exact ⟨g, hg, h1, by rw [hσ.2 g hg]; exact h2⟩


omit I hK in
theorem exists_unitary_galoisRep_det_crystalline (I : CrystallineLocalComponents.In) (d : CMQuaternionData) (hK : IsChainCMExtension d.F d.K) : ∃ 𝒟 : RankTwoUnitaryDatum d.Q d.C, ∀ (l : ℕ) [Fact l.Prime]
    (ι : Ql l ≃+* ℂ), 2 < l → EllipticTateModule.SplC l d.E₀ → ∃ r : 𝒟.uc.X → Rep 2 (Ol l), IsGal 𝒟.uc ι r ∧ Det 𝒟.uc ι r ∧
      ∀ ρb : Rep 2 (kl l), PolarisedDeformation.Big d.K ρb →
        (∃ g ∈ Gal d.K, ‖eps l g + 1‖ < 1 ∧ (ρb g).val.trace = 0) → Cris 𝒟.uc r ρb := by
  obtain ⟨𝒬⟩ := I.ud d.F d.K d.C d.Q hK.alg d.two
  refine ⟨CrystallineLocalComponents.mk 𝒬, fun l _ ι hl hs => ?_⟩
  have hE : ∀ x, ∃ R, (CrystallineLocalComponents.mk 𝒬).uc.OccursAtTameParahoricLevel l x →
      RankTwoModularityLifting.One (CrystallineLocalComponents.mk 𝒬).uc ι x R ∧ (QuaternionJacquetLanglands.FactorsThroughDet x.1.1 → ¬ Irr (Gal d.K) (gen R)) := fun x => by
    by_cases h : (CrystallineLocalComponents.mk 𝒬).uc.OccursAtTameParahoricLevel l x
    · obtain ⟨R, a⟩ := exR I d hK 𝒬 ι hs x h
      exact ⟨R, fun _ => a⟩
    · exact ⟨fun _ => 1, fun h' => (h h').elim⟩
  choose r hr using hE
  refine ⟨r, ⟨fun x h => (hr x h).1.cont, fun x h => (hr x h).1.pol,
    fun x P h hP hl hs => (hr x h).1.inert P hP hl hs,
    fun x w P h a b c e => ⟨((hr x h).1.sph w P a b c e).1, fun ϖ φ u v f m =>
      (((hr x h).1.sph w P a b c e).2 ϖ φ u v f m).1⟩,
    fun x w P ϖ b hb χ u h => (hr x h).1.ps w P ϖ b hb χ u⟩,
    fun x w P ϖ φ h a b c u v f m => ?_, fun ρb hB hq x h σ' hσ hI P hP hlP =>
    cris I d hK 𝒬 ι hl hs x h _ (hr x h).1 (hr x h).2 ρb hB hq σ' hσ hI P hP hlP⟩
  by_cases h0 : f = 0
  · subst h0; simp
  · exact (((hr x h).1.sph w P a b c (Submodule.ne_bot_iff _ |>.2 ⟨f, m, h0⟩)).2 ϖ φ u v f m).2


end u
end TotallyRealModularity.FontaineLaffaille
