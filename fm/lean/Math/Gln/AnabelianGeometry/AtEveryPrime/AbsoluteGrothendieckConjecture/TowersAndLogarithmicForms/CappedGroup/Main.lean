import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CappedGroup.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CappedGroup.HodgeTate
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CappedGroup.StableCuspClass
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CappedGroup.Marking
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CappedGroup.GaloisAction

namespace AbsoluteGrothendieck.CrossedProductTowers.GM
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_nhds_action_cusp_eq_conj_cyclotomic_atEveryPrime (hCus : Cus_Cut_atEveryPrime p) {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) (U : Subgroup X.F) (hU : IsOpen (U : Set X.F))
    (y : U) (hy : (y : X.F) ≠ 1) (c : Fin X.n) (hl : IsLift U (X.x c) y) :
    ∃ (e : Multiplicative ℤ_[p] →* U) (O : Set (padicAbsGaloisGroup p)), Continuous e ∧ e (Multiplicative.ofAdd 1) = y ∧
      IsOpen O ∧ (1 : padicAbsGaloisGroup p) ∈ O ∧ ∀ σ : A.G1, (σ : padicAbsGaloisGroup p) ∈ O → ∃ w ∈ U, A.ρ1 σ y =
        w * (e (Multiplicative.ofAdd ((padicCyclotomicChar (σ : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p])) : X.F) * w⁻¹ := by
  obtain ⟨s, hs⟩ := hl
  have h1 := mem_procyclic_self₃ (y : X.F)
  rw [hs] at h1
  have h2 : s⁻¹ * y * s ∈ Cyc (X.x c) := by simpa [mul_assoc] using cyc_conj_mem s⁻¹ h1.1
  obtain ⟨μ, hμ⟩ := exists_padicHom_eq_of_mem_procyclic _ (continuous_cuspParametrization_atEveryPrime A c) _ (cuspParametrization_one_atEveryPrime A c) h2
  have hyμ : s * gmEAtEveryPrime A c (Multiplicative.ofAdd μ) * s⁻¹ = y := by rw [hμ]; group
  obtain ⟨O, hO, hO1, hOk⟩ := exists_nhds_one_preserves_cusp_class_atEveryPrime A hCus U hU c s μ (hyμ ▸ y.2) (hyμ ▸ hy)
  let e0 : Multiplicative ℤ_[p] →* X.F := (MulAut.conj s).toMonoidHom.comp ((gmEAtEveryPrime A c).comp (GmDat.padicMulLeftHom μ))
  have he0 : Continuous e0 :=
    (continuous_const.mul ((continuous_cuspParametrization_atEveryPrime A c).comp (GmDat.continuous_padicMulLeftHom μ))).mul continuous_const
  have he1 : e0 (Multiplicative.ofAdd 1) = y := by
    show s * gmEAtEveryPrime A c (Multiplicative.ofAdd (μ * 1)) * s⁻¹ = y
    rw [mul_one, hyμ]
  have hmem : ∀ b, e0 b ∈ U := fun b =>
    procyclic_le_of_isClosed₂ (Subgroup.isClosed_of_isOpen _ hU) y.2 (padicHom_apply_mem_procyclic e0 he0 _ he1 (Multiplicative.toAdd b))
  refine ⟨e0.codRestrict U hmem, O, he0.subtype_mk _, Subtype.ext he1, hO, hO1, fun σ hσ => ?_⟩
  obtain ⟨w, hw, h⟩ := hOk σ hσ
  rw [hyμ] at h
  exact ⟨w, hw, h⟩

theorem GmDatAtEveryPrime.gm_ht (D : GmDatAtEveryPrime p) : HasHodgeTateHomology D.gm_ρQ :=
  hodgeTate_of_surjective_equivariant₂_atEveryPrime D.galoisSubgroup_isOpen D.gm_ρG D.gm_ρQ D.cappedProjectionHom D.continuous_cappedProjectionHom D.cappedProjectionHom_surjective (fun σ z => (D.gm_ρQ_mk σ z).symm)
    D.X.hyp.1.1 (hodgeTate_restrict_openSubgroup D.galoisSubgroup_le D.U D.hU D.A.ρ1 D.gm_ρG D.gm_ρG_apply D.A.ht)

theorem cap_main_atEveryPrime (hEx : GenusZeroDataExistAtEveryPrime p) (hCus : Cus_Cut_atEveryPrime p) : QuotientByCuspInertiaAtEveryPrime p := by
  intro X A c0 c t hAt hne
  obtain ⟨N, hN, hNt, c1, s, hs⟩ := exists_small_subgroup_four_doubleCosets_atEveryPrime X A c0 c t hne
  refine ⟨N, hN, fun U hU hUN => ⟨?_, fun y0 hy0 => ?_⟩⟩
  · obtain ⟨_, m, _, _, y, -, -, h⟩ := exists_markSys_last_cusp_eq_inf_atEveryPrime X c t U hU
    exact ⟨_, h⟩
  obtain ⟨g', m, α', β', y, hM, hCO, ⟨v, hv, hlast⟩, hm, hy1, e1, he1⟩ := exists_marking_capped_cusp_last_atEveryPrime hCus X A c0 c t U hU
    (fun h n hn => hNt h n (hUN hn)) c1 s (fun j k u hu => hs j k u (hUN hu)) y0 hy0
  obtain ⟨H1, hH1, ρU, hρU, hMU, -, hWU⟩ := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.Top.restriction_to_open_subgroup_atEveryPrime p X.H0 X.F X.ρ X.g X.n X.α X.β X.x X.hyp
    U g' (m + 1) α' β' y hU hM hCO
  have hk := fun e => (hCO.1 e).elim fun c' h => exists_nhds_action_cusp_eq_conj_cyclotomic_atEveryPrime hCus A U hU (y e) (hy1 e) c' h
  choose ye O continuous_family₂ cuspParam_one hO hO1 hOk using hk
  obtain ⟨OU, hOU, hOU1, hOUk⟩ := exists_isOpen_nhds_one_stabilizes_atEveryPrime A U hU
  obtain ⟨OH, hOH, hOHe⟩ := isOpen_induced_iff.1 hMU.1.2.1
  have hOH1 : (1 : padicAbsGaloisGroup p) ∈ OH := by
    have : (1 : padicInertiaSubgroup p) ∈ (H1 : Set (padicInertiaSubgroup p)) := H1.one_mem
    rw [← hOHe] at this
    exact this
  obtain ⟨M, hMs⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (((A.G1_open.inter hOU).inter hOH).inter (isOpen_iInter_of_finite hO))
    ⟨⟨⟨A.G1.one_mem, hOU1⟩, hOH1⟩, Set.mem_iInter.2 hO1⟩
  have hy0U : y0 ∈ U := by
    have := mem_procyclic_self₃ y0
    rw [hy0] at this
    exact this.2
  let D : GmDatAtEveryPrime p :=
    { X := X, A := A, U := U, hU := hU, y0 := y0, gU := g', m := m, αU := α', βU := β', y := y, hM := hM
      hCO := hCO, v := v, hv := hv, hlast := hlast, hy0 := hy0U, hm := hm, c0 := c0, hAt0 := hAt, e1 := e1
      he1 := he1, H1 := H1, hH1 := hH1, ρU := ρU, hρU := hρU, hMU := hMU, hWU := hWU X.w01
      G2 := M.toSubgroup, galoisSubgroup_isOpen := M.isOpen', galoisSubgroup_le := fun σ hσ => (hMs hσ).1.1.1
      mem_inertiaSubgroup_of_mem := fun τ hτ => by
        have : τ ∈ Subtype.val ⁻¹' OH := (hMs hτ).1.2
        rw [hOHe] at this
        exact this
      action_mem_openSubgroup := fun σ hσ => hOUk σ (hMs hσ).1.1.2
      ye := ye, continuous_family₂ := continuous_family₂, cuspParam_one := cuspParam_one
      hkeep := fun e σ hσ => hOk e σ (Set.mem_iInter.1 (hMs hσ).2 e) }
  exact ⟨D.gm_Y hEx, D.cappedArithAction hEx D.gm_ht, D.cappedProjection, D.gm_cap hEx D.gm_ht, hm, e1, D.atCusp_cappedProjectionHom⟩

end

end AbsoluteGrothendieck.CrossedProductTowers.GM
