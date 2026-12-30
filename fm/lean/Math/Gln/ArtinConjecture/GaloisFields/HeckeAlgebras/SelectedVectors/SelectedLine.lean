import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.HeckeOperatorsLocalGlobal
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryPlaces.OperatorsCutSpan
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryPlaces.LocalIdentification
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SelectedClassScalars
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule ArtinGaloisProofs.f43 ArtinGaloisProofs.SelectedPartAuxiliaryPlace
open ArtinGalois.Fam (gE ringZPow SelectedEigenvectors EvAt)
open DworkFamily.St (Ql)
variable {x : LocalCorrespondence.LF} {p : ℕ} [Fact p.Prime]

theorem eigenvalue_eq_of_mem_maxGenEigenspace {V : Type} [AddCommGroup V] [Module ℂ V] {T : Module.End ℂ V} {a c : ℂ} {v : V} (h0 : v ≠ 0)
    (ha : T v = a • v) (hc : v ∈ T.maxGenEigenspace c) : a = c := by
  by_contra hne
  have h1 : v ∈ gE T ({c} : Set ℂ) := mem_gE (P := ({c} : Set ℂ)) (Set.mem_singleton c) hc
  have h2 : v ∈ T.maxGenEigenspace a := Module.End.mem_maxGenEigenspace T a v |>.2 ⟨1, by simp [ha]⟩
  exact h0 (gE_single (T := T) (P := ({c} : Set ℂ)) (a := a) (fun h => hne (Set.mem_singleton_iff.1 h)) h2 h1)

set_option maxHeartbeats 800000 in
theorem hecke_scalar_on_selected_line (h43 : TwoBlockEigenspaceLine) (hp : p ≠ 2) (ι : Ql p ≃+* ℂ) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    {b N : ℕ} (hN : N = 2 * b + 1) (σ' : LocalCorrespondence.Irr x N) (σ : LocalCorrespondence.Irr x (2 * b + 1)) (hσ : hN ▸ σ' = σ) (hg : σ.Generic)
    (hq : ‖ι.symm (x.q : ℂ) - 1‖ < 1) (ϖ : x.Kˣ) (χ : x.K →*₀ ℂ) (hχ : IsChi 1 ϖ χ) (Φ : x.W)
    (hΦ : (a x Φ : x.K) = ϖ) (hC : C3 ι a r b σ' χ Φ) :
    ∃ (v : σ.V) (cp cm : ℕ → ℂ), v ∈ SelectedEigenvectors ι b σ ϖ χ ∧ v ≠ 0 ∧ EvAt b σ ϖ χ v cp cm ∧
      (∀ j ≤ b + 1, ∀ u ∈ Cut ι x.q b (EigenspaceHeckeOperator σ' (b + 1) hχ le_rfl), EigenspaceHeckeOperator σ' (b + 1) hχ le_rfl j u = cp j • u) ∧
      ∀ j ≤ b, ∀ u ∈ Cut ι x.q b (EigenspaceHeckeOperator σ' (b + 1) hχ le_rfl),
        EigenspaceHeckeOperator σ' (b + 1) hχ le_rfl (b + 1 + j) u = (cp (b + 1) * cm j) • u := by
  subst hN
  subst hσ
  change LocalCorrespondence.Irr x (2 * b + 1) at σ'
  have hF : InvertiblePartIsoJacquet := invertiblePartIsoJacquetOfAdmissible_holds jacAdm_holds parahoricEigenspaceFinite_holds
  have hdim := (local43 h43 hp ι hL rfl σ' hg x.q rfl hq ϖ χ hχ Φ hΦ).1 hC
  have hsel := selected_span_eq_generalised_eigenvectors ι hF σ' hg hχ hq
  set C := Cut ι x.q b (EigenspaceHeckeOperator σ' (b + 1) hχ le_rfl) with hCdef
  obtain ⟨s, hs, hs0⟩ : ∃ s ∈ SelectedEigenvectors ι b σ' ϖ χ, s ≠ (0 : σ'.V) := by
    by_contra hh
    push Not at hh
    have h0 : C = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun u hu => Subtype.ext ?_
      have h1 : u.1 ∈ Submodule.span ℂ (SelectedEigenvectors ι b σ' ϖ χ) := hsel.le ⟨u, hu, rfl⟩
      rw [Submodule.span_eq_bot.2 hh] at h1
      exact (Submodule.mem_bot ℂ).1 h1
    rw [h0, finrank_bot] at hdim
    exact zero_ne_one hdim
  obtain ⟨u0, hu0, hu0s⟩ : ∃ u ∈ C, u.1 = s := hsel.ge (Submodule.subset_span hs)
  have hu00 : u0 ≠ 0 := fun e => hs0 (by rw [← hu0s, e]; rfl)
  have hline : ∀ u ∈ C, ∃ c : ℂ, c • u0 = u := fun u hu => by
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨u0, hu0⟩ : C) fun e => hu00 (congrArg Subtype.val e)).1 hdim ⟨u, hu⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  have hsel' := hs
  obtain ⟨hinv, cp, cm, hRp, hRm, hgp, ⟨cz, hcz, hgz, hgm⟩, hp0, hm0⟩ := hs
  let M := InvertibleEigenSubmodule σ' (b + 1) 1 ϖ χ hχ.1
  let H : ℕ → Module.End ℂ M := HeckeOnInvertiblePart σ' (b + 1) hχ le_rfl
  let E := EJs σ' (b + 1) 1 ϖ χ
  let i0 : M →ₗ[ℂ] E := Submodule.inclusion (MI_le_EJs σ' (b + 1) hχ)
  have : FiniteDimensional ℂ M := Submodule.finiteDimensional_of_le (MI_le_EJs σ' (b + 1) hχ)
  have hmap : ∀ w : M, i0 w ∈ C ↔ w ∈ Cut ι x.q b H :=
    cut_map ι i0 (Submodule.inclusion_injective _) fun m _ w => rfl
  let w : M := ⟨s, hinv⟩
  have hw0 : w ≠ 0 := fun e => hs0 (congrArg Subtype.val e)
  have hiw : i0 w = u0 := Subtype.ext hu0s.symm
  have hw : w ∈ Cut ι x.q b H := (hmap w).1 (hiw ▸ hu0)
  have hH : ∀ m m', Commute (H m) (H m') := fun m m' => commute_HM_of_generic σ' (b + 1) hχ le_rfl hF hg (by omega) m m'
  have hi : ∀ m, H m w ∈ Cut ι x.q b H := fun m => by
    have hg' : ∀ (S : Module.End ℂ M) (Q : Set ℂ), Commute S (H m) → w ∈ gE S Q → H m w ∈ gE S Q :=
      fun S Q k hz => (iSup₂_le (a := (gE S Q).comap (H m)) fun a ha u hu =>
        mem_gE ha (Module.End.mapsTo_maxGenEigenspace_of_comm k a hu)) hz
    simp only [Cut, Submodule.mem_inf, Submodule.mem_iInf] at hw ⊢
    exact ⟨⟨hg' _ _ (hH _ _) hw.1.1,
      fun j => hg' _ _ (((hH _ _).smul_left _).sub_left ((Commute.one_left _).smul_left _)) (hw.1.2 j)⟩,
      fun j => hg' _ _ (((hH _ _).smul_left _).sub_left ((hH _ _).smul_left _)) (hw.2 j)⟩
  have heig : ∀ m, ∃ c : ℂ, H m w = c • w := fun m => by
    obtain ⟨c, hc⟩ := hline _ ((hmap _).2 (hi m))
    exact ⟨c, Submodule.inclusion_injective _ (by rw [← hiw, ← map_smul] at hc; exact hc.symm)⟩
  have hval : ∀ m c, w ∈ (H m).maxGenEigenspace c → H m w = c • w := fun m c hc => by
    obtain ⟨a, ha⟩ := heig m
    rw [← eigenvalue_eq_of_mem_maxGenEigenspace hw0 ha hc]
    exact ha
  have hz1 : w ∈ (H (b + 1)).maxGenEigenspace cz := (genEigenvec_central_iff σ' (b + 1) hχ le_rfl cz w).1 hgz
  have hpw : w ∈ (H (b + 1)).maxGenEigenspace (cp (b + 1)) := by
    refine (gEv_iff_mem_maxGenEigenspace_HM σ' (b + 1) hχ le_rfl (b + 1) _ w).1 ?_
    rw [← parahoric_hecke_diagonal_eq σ' (b + 1) hχ (b + 1)]
    exact hgp _ (by omega) le_rfl
  have hczp : cz = cp (b + 1) := eigenvalue_eq_of_mem_maxGenEigenspace hw0 (hval _ _ hz1) hpw
  subst hczp
  have hP : ∀ j ≤ b + 1, H j w = cp j • w := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [hp0, one_smul]
      exact LinearMap.congr_fun (HM_zero_eq_one σ' (b + 1) hχ le_rfl) w
    · refine hval _ _ ((gEv_iff_mem_maxGenEigenspace_HM σ' (b + 1) hχ le_rfl j _ w).1 ?_)
      rw [← parahoric_hecke_diagonal_eq σ' (b + 1) hχ j]
      exact hgp j hj0 hj
  have hM : ∀ j ≤ b, H (b + 1 + j) w = (cp (b + 1) * cm j) • w := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [hm0, mul_one, add_zero]
      exact hP _ le_rfl
    · refine hval _ _ ((gEv_iff_mem_maxGenEigenspace_HM σ' (b + 1) hχ le_rfl (b + 1 + j) _ w).1 ?_)
      rw [← hkJ_lp_mul_lm_eq_HJ σ' (b + 1) hχ j]
      exact hgm j hj0 hj
  have hall : ∀ m c, H m w = c • w → ∀ u ∈ C, EigenspaceHeckeOperator σ' (b + 1) hχ le_rfl m u = c • u := fun m c hc u hu => by
    obtain ⟨d, rfl⟩ := hline u hu
    rw [map_smul, ← hiw, show EigenspaceHeckeOperator σ' (b + 1) hχ le_rfl m (i0 w) = i0 (H m w) from rfl, hc, map_smul, smul_comm]
  exact ⟨s, cp, cm, hsel', hs0, ⟨hp0, hm0, hgp, hgz, hgm⟩, fun j hj => hall _ _ (hP j hj),
    fun j hj => hall _ _ (hM j hj)⟩

end ArtinGaloisProofs.SelectedClassScalars
