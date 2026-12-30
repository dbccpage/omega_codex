import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.CongruentCoefficients

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace AutomorphyLifting
namespace IharaSystemOccurrence
open _root_.TameTaylorWilesSystems hiding Aut
open _root_.TameTaylorWilesSystems.HeckeEigensystems
noncomputable section

theorem systemLargePrime_of_iwahoriBlockCharacter₂ (hUD : AutomorphyLifting.UnitaryFormsExistOddRank) (hAO : AutomorphyLifting.T.AutOf0) (hST : AutomorphyLifting.LR.T.TaylorWilesSystemExists) (hC : AutomorphyLifting.CrystallineWeightZeroOddRank) (hG4 : AutomorphyLifting.CuspFormLocalPropertyOddRank)
    (hF : TameTaylorWilesSystems.T.FinIdx) (hU : TameTaylorWilesSystems.T.IwahoriUOperatorsCommute) (hJ : TameTaylorWilesSystems.T.Jac) (hPs : TameTaylorWilesSystems.T.Psi) (hAt : PolarisedDeformation.K.At) (hG : BaseChangeAndInduction.Glob)
    (hSg : AutomorphicTensorProduct.UnitaryCuspSmallCentres) (hFm : TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange) (hH1 : TameTaylorWilesSystems.T.H1) (hBlk : ParahoricCharacters.IwahoriBlockCharacter) : AutomorphyLifting.SystemLargePrime := by
  intro a
  obtain ⟨C₁, hC₁⟩ := hG4 a
  refine ⟨max C₁ (a + 2), ?_⟩
  intro l _ K _ ι π' R' Y T hk hBf hLg hOk hYT hCov
  have ha : 0 < a := lt_trans zero_lt_one hk.one
  have hfk : FiniteDimensional ℚ K := inferInstance
  have hu : π'.Unitary := hk.w0.1.1
  have hlt : a + 2 < l := lt_of_le_of_lt (le_max_right _ _) hLg.1
  have hidx : a < (Gal (AutomorphyLiftingStatement.cyc l)).relIndex (Gal K) := by
    have := A2.relIndex_cyc (l := l) (K := K) fun P hP hl => hLg.2 P hP hl
    omega
  let Q : Finset (Pl K) := Y.T.attach.image fun P => (PolarisedDeformation.pt K P.1 (hOk.reps.1 P.1 P.2)).v
  have qm : ∀ P ∈ Y.T, ∃ w ∈ Q, Ov w P := fun P hP =>
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨P, hP⟩), UnitaryFormTowers.liesOver_place₂ _⟩
  have qo : ∀ w ∈ Q, ∃ P ∈ Y.T, Ov w P := fun w hw => by
    obtain ⟨P, -, rfl⟩ := Finset.mem_image.1 hw
    exact ⟨P.1, P.2, UnitaryFormTowers.liesOver_place₂ _⟩
  choose β χ ζ N hζ ht hv hb using fun w : Pl K => loc_data ha hOk w
  obtain ⟨𝒢, -, -, h𝒢⟩ := hUD l a K ι hk.odd hk.one hBf
  obtain ⟨𝒟⟩ := h𝒢 0 UnitaryFormTowers.isDominantConjSelfDualWeight_zero
  obtain ⟨E₁, hE₁, hρ₁⟩ := 𝒢.int
  obtain ⟨E₀, hE₁₀, hE₀, hζE, hE₀'⟩ := exists_field K hfk hk.att.1 E₁ hE₁ (Q.image ζ) (2 ^ a)
  refine ⟨E₀, hE₀, fun E hE hRes => ?_⟩
  have hfE := hRes.fd
  have hρE : ∀ g i j, 𝒢.ρ g i j ∈ OE E := fun g i j => by
    have := LocalLiftingRing.mem_coefficientRing_iff.1 (hρ₁ g i j)
    exact LocalLiftingRing.mem_coefficientRing_iff.2 ⟨hE (hE₁₀ this.1), this.2⟩
  have hpw : ∀ w j y, (χ w j y) ^ l ^ N w = 1 := fun w j y => by
    obtain ⟨n, e⟩ := hv w j y
    rw [e, ← pow_mul, mul_comm, pow_mul, hζ, one_pow]
  have h : P2 ι π' R' Y T Q β χ := ⟨hk, hOk, hYT, hCov, qm, qo, ht,
    fun w j y => RootOfUnityCharacter₂.close_one (hpw w j y), fun w j y => ⟨_, hpw w j y⟩, hb, hRes.reps⟩
  have hm : ∀ w ∈ Q, ∀ j y, χ w j y ∈ OE E := fun w hw j y => by
    obtain ⟨n, e⟩ := hv w j y
    refine LocalLiftingRing.mem_coefficientRing_iff.2 ⟨?_, (RootOfUnityCharacter₂.norm_root (pow_ne_zero _ (Fact.out : l.Prime).ne_zero) (hpw w j y)).le⟩
    rw [e]
    exact pow_mem (hE (hζE _ (Finset.mem_image_of_mem _ hw))) n
  have hsm := small_par 𝒢 E Q (fun w hw => h.gdQ hw) (BlockParahoricSubgroup β) (fun w _ => h.principalCongruence_le_parahoricLevel hF w) hidx
  obtain ⟨D', -, hDp, hη⟩ := hAO l a K ι T 𝒢 𝒟 Q (BlockParahoricSubgroup β) E hk.odd hk.one hk.fd (fun P hP ho => (h.placesHypothesis_definiteUnitary P hP ho).2)
    hRes.reps.1 hfE hρE hsm fun w hw => h.gdQ hw
  have hAd : ∀ k, Nonempty (SphericityModuleData 𝒢 𝒟 Q (BlockParahoricSubgroup β) D' (ηk β χ E k)) := fun k => by
    obtain ⟨τ, 𝒜, e, hτ, hx⟩ := hη (ηk β χ E k) (h.admissible_parahoricLevel hF hm k (Finset.Subset.refl Q))
    exact ⟨⟨τ, 𝒜, e, hτ, fun x => (hx x).1, fun x => (hx x).2⟩⟩
  let A : ∀ k, SphericityModuleData 𝒢 𝒟 Q (BlockParahoricSubgroup β) D' (ηk β χ E k) := fun k => (hAd k).some
  obtain ⟨y₀, hg₀, hy₀⟩ := 𝒟.desc π' ⟨hk.w0.1, hk.w0.2, fun P hP _ => hk.sph P hP (Set.notMem_empty _)⟩
  have hglob := 𝒟.glob y₀ Q (BlockParahoricSubgroup β) (fun w g => (ηk β χ E true w g : Ql l)) hg₀ (h.admissible_parahoricLevel hF hm true (Finset.Subset.refl Q))
    (fun w hw => ?_) (fun w hgd hap => ?_)
  rotate_left
  · rw [hy₀]
    obtain ⟨P, hP, hov⟩ := qo w hw
    obtain ⟨h1, h2⟩ := hk.sph P hov.1 (Set.notMem_empty _)
    rw [S1.place_eq_of_over hov h1] at h2
    obtain ⟨v, hv0, hvf⟩ := h2
    refine UnitaryFormTowers.iso_ne_bot hv0 (fun u hu' => hvf u ?_) _ fun g => ?_
    · rw [← UnitaryFormTowers.maximalCompact_eq_integralGL₃]; exact S1.parahoric_le_maximalCompact_of_finiteIndex hF _ hu'
    · rw [ηk_true]; simp
  · rw [hy₀]
    obtain ⟨P, hP⟩ := S1.exists_liesOver₂ w
    obtain ⟨h1, h2⟩ := hk.sph P hP.1 (Set.notMem_empty _)
    rwa [S1.place_eq_of_over hP h1] at h2
  set x₀ := (A true).e.symm y₀
  have hex : (A true).e x₀ = y₀ := (A true).e.apply_symm_apply y₀
  have hocc : (A true).𝒜.OccursAtLevel ∅ 0 1 x₀ := (sphericityModule_occurs_empty_iff hDp (A true) x₀).2 (by rw [hex]; exact hglob)
  have hIrrK : Irr (Gal K) (red R') := hk.irr.mono inf_le_left
  have hAx : PolarisedDeformation.IsAttachedIntegerExponent π' ι (PolarisedDeformation.hf a) ((A true).𝒜.r x₀) := by
    have := 𝒟.att y₀ hg₀; rw [(A true).hr, hex]; rwa [hy₀] at this
  obtain ⟨-, -, hri⟩ := (hAt l a K ι π' (PolarisedDeformation.hf a) R' ha hu hk.att).2.2.2.1 _ hAx
  obtain ⟨X, hX⟩ := hri hIrrK
  have hCg : HasSameResidualTraces K (red R') ((A true).𝒜.r x₀) := cg_conj X hX fun _ _ => rfl
  obtain ⟨hE₀a, hE₀b⟩ := hE₀' E hE hfE
  have hLg' : PolarisedDeformation.Lrg C₁ l K := ⟨lt_of_le_of_lt (le_max_left _ _) hLg.1, hLg.2⟩
  obtain ⟨d, M₀, hSys, hM⟩ := hST l a E (PolarisedDeformation.kp K) K T (red R') 𝒢.Γ (𝒢.D.levelAtPlaces Q (BlockParahoricSubgroup β)) 𝒢.Δ D' _ Bool
    (fun k => (A k).τ) (fun k => (A k).𝒜) (Y.S K) hRes hE₀a hE₀b
    (fun k k' u hu' i j => cong_k h hm A k k' hu' i j)
    (fun k x Q' b' χ' hB hocc' σ hσ hi P hPT =>
      h.localProperty_of_occurs (fun P s b τ π R r1 r2 r3 r5 r6 r8 r9 r10 r11 r12 r13 =>
          hC₁ l K ι π R P s b τ r1 r2 r3 hBf hLg' r5 r6 r8 r9 r10 r11 r12 r13)
        hC hBf hAt hAO hF hG hFm hH1 hBlk hfE hρE hidx hm hDp k (A k) hB hocc' hσ hi hPT)
    ⟨true, x₀, hocc, hCg⟩
  refine ⟨d, M₀, hSys, fun b z => ?_⟩
  obtain ⟨x, hxo, hxi⟩ := (hM b).1 z
  have hbs := hSys.base b z
  have hIz : Irr (Gal K) (red ((M₀ b).r z)) := fun V hV => hIrrK V fun g hg v hv => by
    rw [← hbs.lift.2 g hg]; exact hV g hg v hv
  rw [(A b).hr] at hxi
  have hgd := good_form_of_irreducible_reduction hIz hxi
  have hm' := 𝒟.mem _ hgd
  refine ⟨𝒟.π ((A b).e x), ⟨⟨hm'.conjSelfDual₂, hm'.wt⟩, attached_of_good_of_iso hgd hbs.lift.1 hxi, fun P hP _ h2 => ?_,
    fun P h1 => absurd h1 (Set.notMem_empty _)⟩,
    h.lev hAO hF hU hJ hPs hSg hG hFm hH1 hBlk hfE hρE hidx hm hDp b (A b) hgd hxo⟩
  refine sphericityModule_spherical_of_occurs hF hG ha h.placesHypothesis_definiteUnitary hDp (h.admissible_parahoricLevel hF hm b (Finset.Subset.refl Q)) (A b) adm_nil hgd hxo hP
    fun w hw P' hov s => h2 fun o => ?_
  obtain ⟨P₁, hP₁, hov₁⟩ := qo w (by simpa using hw)
  exact h.mem_conjugatePrimes_of_over_same_place hP₁ hov₁ hov (S1.out_same o s)

end
end IharaSystemOccurrence

theorem systemLargePrime_of_freeBaseChange (hU : AutomorphyLifting.UnitaryFormsExistOddRank) (hA : AutomorphyLifting.T.AutOf0) (hS : AutomorphyLifting.LR.T.TaylorWilesSystemExists) (_hO : AutomorphyLifting.T.Out0) (hC : AutomorphyLifting.CrystallineWeightZeroOddRank)
    (_hG0 : AutomorphyLifting.GaloisRepresentationExistsOddRank) (h4 : AutomorphyLifting.CuspFormLocalPropertyOddRank) (hF : _root_.TameTaylorWilesSystems.T.FinIdx) (hUC : _root_.TameTaylorWilesSystems.T.IwahoriUOperatorsCommute) (hJ : _root_.TameTaylorWilesSystems.T.Jac)
    (hPs : _root_.TameTaylorWilesSystems.T.Psi) (_hL : _root_.TameTaylorWilesSystems.T.PrincipalSeriesOfTraces) (_hLo : PolarisedDeformation.K.Lo) (hAt : PolarisedDeformation.K.At) (hG : BaseChangeAndInduction.Glob)
    (hSg : AutomorphicTensorProduct.UnitaryCuspSmallCentres) (hFm : _root_.TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange) (hH1 : _root_.TameTaylorWilesSystems.T.H1) (hBlk : _root_.TameTaylorWilesSystems.ParahoricCharacters.IwahoriBlockCharacter) : AutomorphyLifting.SystemLargePrime :=
  IharaSystemOccurrence.systemLargePrime_of_iwahoriBlockCharacter₂ hU hA hS hC h4 hF hUC hJ hPs hAt hG hSg hFm hH1 hBlk
end AutomorphyLifting
