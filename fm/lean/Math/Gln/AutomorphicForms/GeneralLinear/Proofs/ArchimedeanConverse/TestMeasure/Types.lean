import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.TestMeasure.ProductDatum
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Places.AdditiveCharacterConductor
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.SchwartzBruhat.Majorant

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TestMeasureTypes
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanConverse

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

open GeneralLinearForms.Proofs₂.LocalWhittakerTest

theorem main : ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.SimpleSupercuspidalTypeExists → ConverseTheoremPreliminaries.St_f1 → ExistsCharacterWithNontrivialPowers → RamifiedGroupAndCharacterExist := fun B hty hf ht k _ _ _ _ m S u₀ M hm hu hUn hM => by
  obtain ⟨D, hD⟩ := B.dif k
  obtain ⟨ϖ, hϖ⟩ := GeneralLinearForms.Proofs₂.SchwartzBruhatMajorant.exUnif u₀
  have hb := B.bas k
  have hLv := GeneralLinearForms.Proofs₂.LocalAdditiveCharacterLevel.characterLevel_at hb D hD u₀ ϖ hϖ
  have hDn : ‖pv u₀ D.val‖ = 1 := by
    have := hUn.2 D hD u₀ (by simp)
    rw [map_one, map_one, norm_one] at this
    exact this.symm
  generalize hδ : Units.map (pv u₀ : Ad k →* u₀.adicCompletion k) D * ϖ⁻¹ = δ at hLv
  have hn : ‖δ.val‖ * ‖ϖ.val‖ = 1 := by
    rw [← hδ, ← norm_mul, ← Units.val_mul, inv_mul_cancel_right]
    exact hDn
  obtain ⟨J₀, χ₀, g, hT⟩ := hty k m u₀ δ ϖ hm hLv hϖ
  have hr : ∀ u, 0 < ‖pv u M.val‖ := fun u => norm_pos_iff.2 (Units.map (pv u : Ad k →* u.adicCompletion k) M).ne_zero
  obtain ⟨θ, hθ⟩ := loc_of B hf ht u₀ (hr u₀) J₀ χ₀ hT.top.1 (fun x hx y hy => (hT.mul x hx).2.2 y hy) (fun x hx => (hT.mul x hx).1)
    (hT.top.2.mem_nhds ⟨J₀.one_mem, chi_one hT⟩) hT.uni
  choose Jg cg hg using fun u => loc_gen (m := m) B hf ht u (hr u)
  obtain ⟨J, c, h, hJ, hcc⟩ : ∃ (J : ∀ v : Pl k, Subgroup (GL (Fin m) (v.adicCompletion k))) (c : ∀ v : Pl k, GL (Fin m) (v.adicCompletion k) → ℂ),
      (∀ u, Loc u ‖pv u M.val‖ (J u) (c u)) ∧ J u₀ = J₀ ∧ c u₀ = fun x => (θ (GeneralLinearGroup.det x) : ℂ) * χ₀ x := by
    refine ⟨Function.update Jg u₀ J₀, Function.update cg u₀ _, fun u => ?_, Function.update_self .., Function.update_self ..⟩
    rcases eq_or_ne u u₀ with rfl | hne
    · rw [Function.update_self, Function.update_self]; exact hθ
    · rw [Function.update_of_ne hne, Function.update_of_ne hne]; exact hg u
  obtain ⟨M₁, hmd, hlev⟩ := lev_ex B hM h
  refine ⟨δ, ϖ, XX S J, cc S c, M₁, hLv, hϖ, hn, ?_⟩
  exact
  { on := fun x hx => hx.1
    cpt := isCompact_XX B fun u => (h u).cpt
    mul := fun x hx y hy => by
      rw [cc, cc, cc, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun u hu => by rw [map_mul, (h u).mul _ (hx.2 u hu) _ (hy.2 u hu)]
    abs := fun x hx => by
      rw [cc, norm_prod]
      exact Finset.prod_eq_one fun u hu => (h u).abs _ (hx.2 u hu)
    md := hmd
    lev := hlev
    uni := fun y hy hU => by
      rw [← sup_dec B hy.1, psi_sum B.psi, cc]
      exact Finset.prod_congr rfl fun u hu => (h u).uni _ (hy.2 u hu) (uni_map (B.mat _ m) (B.mat _ m) (pv u) hU)
    ps1 := fun z h0 h1 _ => by
      rw [(B.psi k).2.2.2.2 z fun v => (h1 v).trans (hmd.1.2.1 v), h0]
      simp [ee]
    inj := fun e x hx => by
      have hxJ : x ∈ J u₀ := by rw [hJ]; exact (hT.mem x).2 ⟨e, hx⟩
      obtain ⟨h1, h2⟩ := cc_j B h hu x hxJ
      refine ⟨h1, fun hd => ?_⟩
      have h3 : GeneralLinearGroup.det x = 1 := Units.ext hd
      rw [h2, hcc]
      simp only [h3, map_one, Units.val_one, one_mul]
      exact hT.val e x hx
    par := fun u hu i i0 im => by
      obtain ⟨t, c', a1, a2, a3, a4⟩ := (h u).par i i0 im
      refine ⟨t, c', a1, a2, a3, fun o ho => ?_⟩
      obtain ⟨h1, h2⟩ := cc_j B h hu _ (a4 o ho).1
      exact ⟨h1, h2.trans (a4 o ho).2⟩ }

end GeneralLinearForms.Proofs₂.TestMeasureTypes
