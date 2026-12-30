import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryEveryRank.LocalLevel
import Gln.Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.UnlinkedSupports
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace AutomorphyLifting
namespace E
namespace SystemTransportLargePrime
open _root_.TameTaylorWilesSystems hiding Aut
open _root_.TameTaylorWilesSystems.HeckeEigensystems
noncomputable section
variable {l a : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]
variable {ι : Ql l ≃+* ℂ} {π' : Cusp K (Fin a)} {R' : Rep a (Ol l)} {Y : PolarisedDeformation.TameTypeData l a}
  {T : Finset (Ideal Zb)} {Q : Finset (Pl K)} {β : ∀ w : Pl K, SymplecticTransfer.Blocks a}
  {χ : ∀ w : Pl K, Fin a → Fv w → Ql l} {E : Cf l}

namespace P2
variable (h : P2 ι π' R' Y T Q β χ)
include h

theorem ell_not_mem_over_auxiliary_everyRank : ∀ w ∈ Q, ∀ P', Ov w P' → (l : Zb) ∉ P' := fun w hw P' hov => by
  obtain ⟨P₁, hP₁, hov₁⟩ := h.qo w hw
  exact h.ok.dv.ne P' (h.mem_U_of_over_same_place hP₁ hov₁ hov)

variable {𝒢 : DefiniteUnitaryGroupDatum l a K ∅} {𝒟 : UD0 𝒢 ι 0} {D' : Fac (PolarisedDeformation.kp K) K T a 𝒢.Γ (𝒢.D.levelAtPlaces Q (BlockParahoricSubgroup β))}

theorem localProperty_of_occurs (hG4 : ∀ (P : Ideal Zb) (s : ℕ) (b : Fin s → ℕ) (τ : G) (π : Cusp K (Fin a)) (R : Rep a (Ol l)),
      Rg π → π.Wt 0 → IsAttachedHalfExponent π ι (hf a) R → Irr (Gal K) (red R) →
      (∀ P' : Ideal Zb, (l : Zb) ∈ P' → P'.IsMaximal → PolarisedDeformation.Sph π P') → (l : Zb) ∉ P → PolarisedDeformation.Spl K P →
      loc K P ≤ Gal (AutomorphyLiftingStatement.cyc l) → (∀ g ∈ loc K P, red R g = 1) → TameTaylorWilesSystems.GeneratesProLInertia l K P τ → PolarisedDeformation.HasParahoricFixedVector π P b →
      TameTaylorWilesSystems.JordanTypeEquations b (fun _ => 1) (gen R τ).val)
    (hC : AutomorphyLifting.E.CrystallineWeightZeroEveryRank) (hBf : IsDefiniteUnitaryBaseField l a K) (hAt : AutomorphyLifting.E.At)
    (hAO : AutomorphyLifting.E.T.AutOf0) (hF : TameTaylorWilesSystems.T.FinIdx) (hG : BaseChangeAndInduction.Glob) (hFm : TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange) (hH1 : TameTaylorWilesSystems.T.H1)
    (hBlk : ParahoricCharacters.IwahoriBlockCharacter) (hfE : FiniteDimensional ℚ_[l] E)
    (hρE : ∀ g i j, 𝒢.ρ g i j ∈ OE E) (hidx : a < (Gal (AutomorphyLiftingStatement.cyc l)).relIndex (Gal K))
    (hm : ∀ w ∈ Q, ∀ j y, χ w j y ∈ OE E) (hp : D'.p = 𝒢.D.p) (k : Bool)
    (A : SphericityModuleDataEveryRank 𝒢 𝒟 Q (BlockParahoricSubgroup β) D' (ηk β χ E k)) {x : A.𝒜.X} {Q' : Finset (Pl K)} {b' : Pl K → Fin a → ℕ}
    {χ' : ∀ w : Pl K, Fin a → Fv w → Ql l} (hB : Adm (PolarisedDeformation.kp K) T Q' b' χ') (hx : A.𝒜.OccursAtLevel Q' b' χ' x)
    {σ : Rep a (Ol l)} (hσ : σ ∈ Lifts (Gal K) (red R')) (hi : AutomorphyLiftingStatement.Iso (Gal K) (gen σ) (gen (A.𝒜.r x)))
    {P : Ideal Zb} (hPT : P ∈ T) : Y.S K k P σ := by
  have ha : 0 < a := lt_trans zero_lt_one h.hk.one
  have hmax := h.Trp.1 P hPT
  have hadm := h.admJ_parahoric_of_subset hF hm k (Finset.Subset.refl Q)
  have hIrr : Irr (Gal K) (red σ) := fun V hV => (h.hk.irr.mono inf_le_left) V fun g hg v hv => by
    rw [← hσ.2 g hg]; exact hV g hg v hv
  rw [A.hr] at hi
  have hgd := good_of_irreducible_red_of_iso hIrr hi
  have hm' := 𝒟.mem _ hgd
  have hatt := isAttachedHalfExponent_of_good_of_iso hgd hσ.1 hi
  have hrg := inDefiniteUnitaryRange_of_weight_zero hm' h.hk.one h.hk.bf.fd
  have box := fun {P₁ : Ideal Zb} (hP₁ : P₁.IsMaximal) (hl : (l : Zb) ∈ P₁) =>
    sph_ell hF hG ha h.placesHypothesis_everyRank hp hadm h.ell_not_mem_over_auxiliary_everyRank A hB hgd hx hP₁ hl
  have hy := (sphericity_occ_iff_inf_SJ_ne_bot h.placesHypothesis_everyRank hp A hB x).1 hx
  refine ⟨fun hl => hC l a K ι _ σ hrg hm'.wt hBf hatt hIrr P hmax hl (box hmax hl), fun hPY => ?_⟩
  obtain ⟨w₀, hw₀, hov⟩ := h.qm P hPY
  cases k
  · have := h.type_false hAO hF hFm hH1 hBlk hfE hρE hidx hm hPY hw₀ hov (A.e x) hB hy
      (irr_r hAt ha hσ.1 hIrr hi) hi
    simpa using this
  · obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hy
    have hpar := h.mem_iso_parahoric_of_mem_SJ hF hm true hB (Submodule.mem_inf.1 hf).2 hw₀
    have := hG4 P (Y.s P) (Y.n P) (Y.τ P) (𝒟.π (A.e x)) σ hrg hm'.wt hatt hIrr
      (fun P₁ hl hP₁ => box hP₁ hl) (h.ok.dv.ne P (inU hPY)) (h.ok.dv.spl P (inU hPY)) (h.ok.q P hPY)
      (fun g hg => by rw [hσ.2 g hg.2]; exact h.ok.triv P hPY g hg) (h.ok.gen P hPY)
      (h.parF_of_mem_iso_parahoric hF hG (A.e x) hgd (Submodule.mem_inf.1 hf).1 hf0 hw₀ hpar hPY hov)
    simpa using this

theorem lev (hAO : AutomorphyLifting.E.T.AutOf0) (hF : TameTaylorWilesSystems.T.FinIdx) (hU : TameTaylorWilesSystems.T.IwahoriUOperatorsCommute) (hJ : TameTaylorWilesSystems.T.Jac) (hPs : TameTaylorWilesSystems.T.Psi)
    (hSg : AutomorphicTensorProduct.UnitaryCuspSmallCentres) (hG : BaseChangeAndInduction.Glob) (hFm : TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange) (hH1 : TameTaylorWilesSystems.T.H1)
    (hBlk : ParahoricCharacters.IwahoriBlockCharacter) (hfE : FiniteDimensional ℚ_[l] E)
    (hρE : ∀ g i j, 𝒢.ρ g i j ∈ OE E) (hidx : a < (Gal (AutomorphyLiftingStatement.cyc l)).relIndex (Gal K))
    (hm : ∀ w ∈ Q, ∀ j y, χ w j y ∈ OE E) (hp : D'.p = 𝒢.D.p) (k : Bool)
    (A : SphericityModuleDataEveryRank 𝒢 𝒟 Q (BlockParahoricSubgroup β) D' (ηk β χ E k)) {x : A.𝒜.X} (hgd : 𝒟.gd (A.e x)) (hx : A.𝒜.OccursAtLevel ∅ 0 1 x) :
    Y.Lev ι k (𝒟.π (A.e x)) := by
  intro P hPY
  have hy := (sphericity_occ_iff_inf_SJ_ne_bot h.placesHypothesis_everyRank hp A adm_nil x).1 hx
  obtain ⟨w₀, hw₀, hov⟩ := h.qm P hPY
  cases k
  · simpa using h.principalSeries_characters_false_everyRank hAO hF hU hJ hPs hSg hG hFm hH1 hBlk hfE hρE hidx hm hPY hw₀ hov (A.e x) hgd adm_nil hy
  · obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hy
    have hpar := h.mem_iso_parahoric_of_mem_SJ hF hm true adm_nil (Submodule.mem_inf.1 hf).2 hw₀
    simpa using h.parF_of_mem_iso_parahoric hF hG (A.e x) hgd (Submodule.mem_inf.1 hf).1 hf0 hw₀ hpar hPY hov

end P2

theorem cong_k (h : P2 ι π' R' Y T Q β χ)
    (hm : ∀ w ∈ Q, ∀ j y, χ w j y ∈ OE E) {𝒢 : DefiniteUnitaryGroupDatum l a K ∅} {𝒟 : UD0 𝒢 ι 0}
    {D' : Fac (PolarisedDeformation.kp K) K T a 𝒢.Γ (𝒢.D.levelAtPlaces Q (BlockParahoricSubgroup β))} (A : ∀ k, SphericityModuleDataEveryRank 𝒢 𝒟 Q (BlockParahoricSubgroup β) D' (ηk β χ E k)) (k k' : Bool)
    {u : 𝒢.Γ} (hu : u ∈ 𝒢.D.levelAtPlaces Q (BlockParahoricSubgroup β)) (i j : Fin 𝒢.n × Fin 𝒟.d) :
    (A k).τ u i j - (A k').τ u i j ∈ maximalIdeal (OE E) := by
  let c : Bool → Ql l := fun k => ∏ w ∈ Q, (ηk β χ E k w (𝒢.D.p w u⁻¹) : Ql l)
  have hct : c true = 1 := Finset.prod_eq_one fun w _ => by rw [ηk_true]; rfl
  have hpar : ∀ w ∈ Q, 𝒢.D.p w u⁻¹ ∈ Par w (bl β w) := fun w hw => by
    rw [map_inv]
    exact inv_mem (((UnitaryFormTowers.mem_levelAtPlaces _ _ _ u).1 hu).2 w hw)
  have hcf : ‖c false - 1‖ < 1 := by
    have := (CgF.prod_congr_norm Q (fun w => (ηk β χ E false w (𝒢.D.p w u⁻¹) : Ql l)) (fun _ => 1) fun w hw => by
      rw [ηk_val (hm w hw)]
      exact ⟨(CgF.norm_blockChar_eq_one (h.isTameChar_chiK false w) (hpar w hw)).le, by simp,
        ReductionIsomorphism.norm_blockChar_sub_one_lt_one (h.isTameChar_chiK false w) (fun j y _ => h.near w j y) (hpar w hw)⟩).2.2
    rw [Finset.prod_const_one] at this
    exact this
  have hτ : ∀ k, ((A k).τ u i j : Ql l) = c k * 𝒢.τ 𝒟.ξ u i j := fun k => (A k).hτ u i j
  have ht : ‖𝒢.τ 𝒟.ξ u i j‖ ≤ 1 := by
    have h1 := hτ true
    rw [hct, one_mul] at h1
    rw [← h1]
    exact mem_padicClosureIntegers_iff_norm_le_one₂.1 (LocalLiftingRing.mem_coefficientRing_iff.1 ((A true).τ u i j).2).2
  have hd : ‖c k - c k'‖ < 1 := by
    cases k <;> cases k'
    · simp
    · rw [hct]; exact hcf
    · rw [hct, norm_sub_rev]; exact hcf
    · simp
  rw [mem_lam]
  have e : (((A k).τ u i j - (A k').τ u i j : OE E) : Ql l) = (c k - c k') * 𝒢.τ 𝒟.ξ u i j := by
    rw [sub_mul, ← hτ, ← hτ]; rfl
  rw [e, norm_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) ht) hd


end
end SystemTransportLargePrime
end E
end AutomorphyLifting
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace AutomorphyLifting
namespace E
namespace SystemTransportLargePrime
open _root_.TameTaylorWilesSystems hiding Aut
open _root_.TameTaylorWilesSystems.HeckeEigensystems
noncomputable section

theorem systemLargePrime_of_iwahoriBlockCharacter (hUD : AutomorphyLifting.E.UnitaryFormsExistEveryRank) (hAO : AutomorphyLifting.E.T.AutOf0) (hST : AutomorphyLifting.E.T.TaylorWilesSystemExistsEveryRank) (hC : AutomorphyLifting.E.CrystallineWeightZeroEveryRank) (hG4 : AutomorphyLifting.E.CuspFormLocalPropertyEveryRank)
    (hF : TameTaylorWilesSystems.T.FinIdx) (hU : TameTaylorWilesSystems.T.IwahoriUOperatorsCommute) (hJ : TameTaylorWilesSystems.T.Jac) (hPs : TameTaylorWilesSystems.T.Psi) (hAt : AutomorphyLifting.E.At) (hG : BaseChangeAndInduction.Glob)
    (hSg : AutomorphicTensorProduct.UnitaryCuspSmallCentres) (hFm : TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange) (hH1 : TameTaylorWilesSystems.T.H1) (hBlk : ParahoricCharacters.IwahoriBlockCharacter) : AutomorphyLifting.E.SystemLargePrime := by
  intro a
  obtain ⟨C₁, hC₁⟩ := hG4 a
  refine ⟨max C₁ (a + 2), ?_⟩
  intro l _ K _ ι π' R' Y T hk hLg hOk hYT hCov
  have hBf := hk.bf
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
  obtain ⟨𝒢, -, -, h𝒢⟩ := hUD l a K ι hk.one hBf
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
  have hsm := small_par 𝒢 E Q (fun w hw => h.gdQ hw) (BlockParahoricSubgroup β) (fun w _ => h.principalCongruenceSubgroupGL_le_JP hF w) hidx
  obtain ⟨D', -, hDp, hη⟩ := hAO l a K ι T 𝒢 𝒟 Q (BlockParahoricSubgroup β) E hk.one hk.bf.fd (fun P hP ho => (h.placesHypothesis_everyRank P hP ho).2)
    hRes.reps.1 hfE hρE hsm fun w hw => h.gdQ hw
  have hAd : ∀ k, Nonempty (SphericityModuleDataEveryRank 𝒢 𝒟 Q (BlockParahoricSubgroup β) D' (ηk β χ E k)) := fun k => by
    obtain ⟨τ, 𝒜, e, hτ, hx⟩ := hη (ηk β χ E k) (h.admJ_parahoric_of_subset hF hm k (Finset.Subset.refl Q))
    exact ⟨⟨τ, 𝒜, e, hτ, fun x => (hx x).1, fun x => (hx x).2⟩⟩
  let A : ∀ k, SphericityModuleDataEveryRank 𝒢 𝒟 Q (BlockParahoricSubgroup β) D' (ηk β χ E k) := fun k => (hAd k).some
  obtain ⟨y₀, hg₀, hy₀⟩ := 𝒟.desc π' ⟨hk.w0.1, hk.w0.2, fun P hP _ => hk.sph P hP⟩
  have hglob := 𝒟.glob y₀ Q (BlockParahoricSubgroup β) (fun w g => (ηk β χ E true w g : Ql l)) hg₀ (h.admJ_parahoric_of_subset hF hm true (Finset.Subset.refl Q))
    (fun w hw => ?_) (fun w hgd hap => ?_)
  rotate_left
  · rw [hy₀]
    obtain ⟨P, hP, hov⟩ := qo w hw
    obtain ⟨h1, h2⟩ := hk.sph P hov.1
    rw [S1.place_eq_of_over hov h1] at h2
    obtain ⟨v, hv0, hvf⟩ := h2
    refine UnitaryFormTowers.iso_ne_bot hv0 (fun u hu' => hvf u ?_) _ fun g => ?_
    · rw [← UnitaryFormTowers.maximalCompact_eq_integralGL₃]; exact S1.parahoric_le_maximalCompact_of_finiteIndex hF _ hu'
    · rw [ηk_true]; simp
  · rw [hy₀]
    obtain ⟨P, hP⟩ := S1.exists_liesOver₂ w
    obtain ⟨h1, h2⟩ := hk.sph P hP.1
    rwa [S1.place_eq_of_over hP h1] at h2
  set x₀ := (A true).e.symm y₀
  have hex : (A true).e x₀ = y₀ := (A true).e.apply_symm_apply y₀
  have hocc : (A true).𝒜.OccursAtLevel ∅ 0 1 x₀ := (sphericity_occ_empty_iff_inf_SJ_ne_bot hDp (A true) x₀).2 (by rw [hex]; exact hglob)
  have hIrrK : Irr (Gal K) (red R') := hk.irr.mono inf_le_left
  have hAx : IsAttachedHalfExponent π' ι (hf a) ((A true).𝒜.r x₀) := by
    have := 𝒟.att y₀ hg₀; rw [(A true).hr, hex]; rwa [hy₀] at this
  obtain ⟨-, -, hri⟩ := ((hAt l a K ι π' (hf a) R').2 ha hu hk.att).2.2.2.1 _ hAx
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
  have hgd := good_of_irreducible_red_of_iso hIz hxi
  have hm' := 𝒟.mem _ hgd
  refine ⟨𝒟.π ((A b).e x), ⟨⟨hm'.conjSelfDual₂, hm'.wt⟩, isAttachedHalfExponent_of_good_of_iso hgd hbs.lift.1 hxi, fun P hP h2 => ?_⟩,
    h.lev hAO hF hU hJ hPs hSg hG hFm hH1 hBlk hfE hρE hidx hm hDp b (A b) hgd hxo⟩
  refine sphericity_spherical_of_occ_of_apart hF hG ha h.placesHypothesis_everyRank hDp (h.admJ_parahoric_of_subset hF hm b (Finset.Subset.refl Q)) (A b) adm_nil hgd hxo hP
    fun w hw P' hov s => h2 fun o => ?_
  obtain ⟨P₁, hP₁, hov₁⟩ := qo w (by simpa using hw)
  exact h.mem_U_of_over_same_place hP₁ hov₁ hov (S1.out_same o s)

end
end SystemTransportLargePrime

theorem systemLargePrime_of_formsFreeBaseChange (hU : AutomorphyLifting.E.UnitaryFormsExistEveryRank) (hA : AutomorphyLifting.E.T.AutOf0) (hS : AutomorphyLifting.E.T.TaylorWilesSystemExistsEveryRank) (hC : AutomorphyLifting.E.CrystallineWeightZeroEveryRank) (h4 : AutomorphyLifting.E.CuspFormLocalPropertyEveryRank)
    (hF : _root_.TameTaylorWilesSystems.T.FinIdx) (hUC : _root_.TameTaylorWilesSystems.T.IwahoriUOperatorsCommute) (hJ : _root_.TameTaylorWilesSystems.T.Jac) (hPs : _root_.TameTaylorWilesSystems.T.Psi)
    (hAt : AutomorphyLifting.E.At) (hG : BaseChangeAndInduction.Glob) (hSg : AutomorphicTensorProduct.UnitaryCuspSmallCentres) (hFm : _root_.TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange) (hH1 : _root_.TameTaylorWilesSystems.T.H1)
    (hBlk : _root_.TameTaylorWilesSystems.ParahoricCharacters.IwahoriBlockCharacter) : AutomorphyLifting.E.SystemLargePrime :=
  SystemTransportLargePrime.systemLargePrime_of_iwahoriBlockCharacter hU hA hS hC h4 hF hUC hJ hPs hAt hG hSg hFm hH1 hBlk
end E
end AutomorphyLifting

end
