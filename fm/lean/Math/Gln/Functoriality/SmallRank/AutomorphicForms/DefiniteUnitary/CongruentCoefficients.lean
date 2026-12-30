import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.LocalLevel
import Gln.Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.UnlinkedSupports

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
variable {l a : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]
variable {ι : Ql l ≃+* ℂ} {π' : Cusp K (Fin a)} {R' : Rep a (Ol l)} {Y : PolarisedDeformation.TameTypeData l a}
  {T : Finset (Ideal Zb)} {Q : Finset (Pl K)} {β : ∀ w : Pl K, SymplecticTransfer.Blocks a}
  {χ : ∀ w : Pl K, Fin a → Fv w → Ql l} {E : Cf l}

namespace P2
variable (h : P2 ι π' R' Y T Q β χ)
include h

theorem ell_not_mem_over_auxiliary : ∀ w ∈ Q, ∀ P', Ov w P' → (l : Zb) ∉ P' := fun w hw P' hov => by
  obtain ⟨P₁, hP₁, hov₁⟩ := h.qo w hw
  exact h.ok.dv.ne P' (h.mem_conjugatePrimes_of_over_same_place hP₁ hov₁ hov)

variable {𝒢 : DefiniteUnitaryGroupDatum l a K ∅} {𝒟 : UD0 𝒢 ι 0} {D' : Fac (PolarisedDeformation.kp K) K T a 𝒢.Γ (𝒢.D.levelAtPlaces Q (BlockParahoricSubgroup β))}

theorem localProperty_of_occurs (hG4 : ∀ (P : Ideal Zb) (s : ℕ) (b : Fin s → ℕ) (τ : G) (π : Cusp K (Fin a)) (R : Rep a (Ol l)),
      PolarisedDeformation.Rg π → π.Wt 0 → PolarisedDeformation.IsAttachedIntegerExponent π ι (PolarisedDeformation.hf a) R → Irr (Gal K) (red R) →
      (∀ P' : Ideal Zb, (l : Zb) ∈ P' → P'.IsMaximal → PolarisedDeformation.Sph π P') → (l : Zb) ∉ P → PolarisedDeformation.Spl K P →
      loc K P ≤ Gal (AutomorphyLiftingStatement.cyc l) → (∀ g ∈ loc K P, red R g = 1) → TameTaylorWilesSystems.GeneratesProLInertia l K P τ → PolarisedDeformation.HasParahoricFixedVector π P b →
      TameTaylorWilesSystems.JordanTypeEquations b (fun _ => 1) (gen R τ).val)
    (hC : AutomorphyLifting.CrystallineWeightZeroOddRank) (hBf : IsDefiniteUnitaryBaseField l a K) (hAt : PolarisedDeformation.K.At)
    (hAO : AutomorphyLifting.T.AutOf0) (hF : TameTaylorWilesSystems.T.FinIdx) (hG : BaseChangeAndInduction.Glob) (hFm : TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange) (hH1 : TameTaylorWilesSystems.T.H1)
    (hBlk : ParahoricCharacters.IwahoriBlockCharacter) (hfE : FiniteDimensional ℚ_[l] E)
    (hρE : ∀ g i j, 𝒢.ρ g i j ∈ OE E) (hidx : a < (Gal (AutomorphyLiftingStatement.cyc l)).relIndex (Gal K))
    (hm : ∀ w ∈ Q, ∀ j y, χ w j y ∈ OE E) (hp : D'.p = 𝒢.D.p) (k : Bool)
    (A : SphericityModuleData 𝒢 𝒟 Q (BlockParahoricSubgroup β) D' (ηk β χ E k)) {x : A.𝒜.X} {Q' : Finset (Pl K)} {b' : Pl K → Fin a → ℕ}
    {χ' : ∀ w : Pl K, Fin a → Fv w → Ql l} (hB : Adm (PolarisedDeformation.kp K) T Q' b' χ') (hx : A.𝒜.OccursAtLevel Q' b' χ' x)
    {σ : Rep a (Ol l)} (hσ : σ ∈ Lifts (Gal K) (red R')) (hi : AutomorphyLiftingStatement.Iso (Gal K) (gen σ) (gen (A.𝒜.r x)))
    {P : Ideal Zb} (hPT : P ∈ T) : Y.S K k P σ := by
  have ha : 0 < a := lt_trans zero_lt_one h.hk.one
  have hmax := h.Trp.1 P hPT
  have hadm := h.admissible_parahoricLevel hF hm k (Finset.Subset.refl Q)
  have hIrr : Irr (Gal K) (red σ) := fun V hV => (h.hk.irr.mono inf_le_left) V fun g hg v hv => by
    rw [← hσ.2 g hg]; exact hV g hg v hv
  rw [A.hr] at hi
  have hgd := good_form_of_irreducible_reduction hIrr hi
  have hm' := 𝒟.mem _ hgd
  have hatt := attached_of_good_of_iso hgd hσ.1 hi
  have hrg := regular_of_conjSelfDualSphericalInert_weightZero hm' h.hk.odd h.hk.one h.hk.fd
  have box := fun {P₁ : Ideal Zb} (hP₁ : P₁.IsMaximal) (hl : (l : Zb) ∈ P₁) =>
    sph_ell hF hG ha h.placesHypothesis_definiteUnitary hp hadm h.ell_not_mem_over_auxiliary A hB hgd hx hP₁ hl
  have hy := (sphericityModule_occurs_iff h.placesHypothesis_definiteUnitary hp A hB x).1 hx
  refine ⟨fun hl => hC l a K ι _ σ hrg hm'.wt hBf hatt hIrr P hmax hl (box hmax hl), fun hPY => ?_⟩
  obtain ⟨w₀, hw₀, hov⟩ := h.qm P hPY
  cases k
  · have := h.type_false hAO hF hFm hH1 hBlk hfE hρE hidx hm hPY hw₀ hov (A.e x) hB hy
      (irr_r hAt ha hσ.1 hIrr hi) hi
    simpa using this
  · obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hy
    have hpar := h.mem_parahoric_isotypic_of_mem_levelForms hF hm true hB (Submodule.mem_inf.1 hf).2 hw₀
    have := hG4 P (Y.s P) (Y.n P) (Y.τ P) (𝒟.π (A.e x)) σ hrg hm'.wt hatt hIrr
      (fun P₁ hl hP₁ => box hP₁ hl) (h.ok.dv.ne P (inU hPY)) (h.ok.dv.spl P (inU hPY)) (h.ok.q P hPY)
      (fun g hg => by rw [hσ.2 g hg.2]; exact h.ok.triv P hPY g hg) (h.ok.gen P hPY)
      (h.parahoricFixed_of_isotypic hF hG (A.e x) hgd (Submodule.mem_inf.1 hf).1 hf0 hw₀ hpar hPY hov)
    simpa using this

theorem lev (hAO : AutomorphyLifting.T.AutOf0) (hF : TameTaylorWilesSystems.T.FinIdx) (hU : TameTaylorWilesSystems.T.IwahoriUOperatorsCommute) (hJ : TameTaylorWilesSystems.T.Jac) (hPs : TameTaylorWilesSystems.T.Psi)
    (hSg : AutomorphicTensorProduct.UnitaryCuspSmallCentres) (hG : BaseChangeAndInduction.Glob) (hFm : TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange) (hH1 : TameTaylorWilesSystems.T.H1)
    (hBlk : ParahoricCharacters.IwahoriBlockCharacter) (hfE : FiniteDimensional ℚ_[l] E)
    (hρE : ∀ g i j, 𝒢.ρ g i j ∈ OE E) (hidx : a < (Gal (AutomorphyLiftingStatement.cyc l)).relIndex (Gal K))
    (hm : ∀ w ∈ Q, ∀ j y, χ w j y ∈ OE E) (hp : D'.p = 𝒢.D.p) (k : Bool)
    (A : SphericityModuleData 𝒢 𝒟 Q (BlockParahoricSubgroup β) D' (ηk β χ E k)) {x : A.𝒜.X} (hgd : 𝒟.gd (A.e x)) (hx : A.𝒜.OccursAtLevel ∅ 0 1 x) :
    Y.Lev ι k (𝒟.π (A.e x)) := by
  intro P hPY
  have hy := (sphericityModule_occurs_iff h.placesHypothesis_definiteUnitary hp A adm_nil x).1 hx
  obtain ⟨w₀, hw₀, hov⟩ := h.qm P hPY
  cases k
  · simpa using h.principalSeries_characters_false hAO hF hU hJ hPs hSg hG hFm hH1 hBlk hfE hρE hidx hm hPY hw₀ hov (A.e x) hgd adm_nil hy
  · obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hy
    have hpar := h.mem_parahoric_isotypic_of_mem_levelForms hF hm true adm_nil (Submodule.mem_inf.1 hf).2 hw₀
    simpa using h.parahoricFixed_of_isotypic hF hG (A.e x) hgd (Submodule.mem_inf.1 hf).1 hf0 hw₀ hpar hPY hov

end P2

theorem cong_k (h : P2 ι π' R' Y T Q β χ)
    (hm : ∀ w ∈ Q, ∀ j y, χ w j y ∈ OE E) {𝒢 : DefiniteUnitaryGroupDatum l a K ∅} {𝒟 : UD0 𝒢 ι 0}
    {D' : Fac (PolarisedDeformation.kp K) K T a 𝒢.Γ (𝒢.D.levelAtPlaces Q (BlockParahoricSubgroup β))} (A : ∀ k, SphericityModuleData 𝒢 𝒟 Q (BlockParahoricSubgroup β) D' (ηk β χ E k)) (k k' : Bool)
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
      exact ⟨(CgF.norm_blockChar_eq_one (h.isTameChar_switched false w) (hpar w hw)).le, by simp,
        ReductionIsomorphism.norm_blockChar_sub_one_lt_one (h.isTameChar_switched false w) (fun j y _ => h.near w j y) (hpar w hw)⟩).2.2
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
end IharaSystemOccurrence
end AutomorphyLifting
