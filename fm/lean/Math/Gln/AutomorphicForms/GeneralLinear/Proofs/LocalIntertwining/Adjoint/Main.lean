import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalIntertwining.Adjoint.LinearFunctional
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.InducedSections.BigCellSection
import Gln.AutomorphicForms.GeneralLinear.Proofs.ClassAdmissibility.InnerProductAdjoint

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalIntertwiningAdjoint
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.LocalIntertwining

theorem main : ReductionTheory.ReductionTheoryDef3 → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → LocalZetaFunction.IwahoriExponentsProperty → IwahoriForms.FunctionalInTranslateSpan → RieszRepresentationOnTranslates → PrincipalSeriesPairingInvariant → ExistsFlatFamily → LocalZetaFunction.SmoothPrincipalSeriesGeneration → LocalZetaFunction.St_e0 → LocalZetaFunction.UnipotentSubgroupsCompact → ClassAdmissibility.ClassInnerProductProperties → LocalZetaFunction.ClassClosedUnderSpan → ExistsModelInDualPrincipalSeries := by
  intro ho hb hc hexq hell hrz hpk hhb hgen he0 hnr hip hcl k _ _ _ _ v f α t₁ hα t0 t1
  have A : AdjointnessHypotheses v := ⟨ho, hb, hc, t₁, t0, t1⟩
  have hipA := GeneralLinearForms.Proofs₂.InnerProductAdjoint.main hip
  have h0 : (0 : ℂ) ∉ α := hα.2.1
  obtain ⟨g₀, hg₀, -⟩ := hα.2.2
  have hfin : {w : Pl k | ¬ ∃ a, Sat w f.φ a}.Finite :=
    (Filter.eventually_cofinite.1 hg₀).subset fun w hw ⟨a, ha, _⟩ => hw ⟨a, ha⟩
  have hPar : Par f (hfin.toFinset ∪ {v}) (fun w => if h : ∃ a, Sat w f.φ a then h.choose else 0) := by
    intro w hw
    have hex : ∃ a, Sat w f.φ a := by
      by_contra hn
      exact hw (Finset.mem_union_left _ (hfin.mem_toFinset.2 hn))
    simp only [dif_pos hex]
    exact hex.choose_spec
  obtain ⟨ψ₀, M, hψ, -, -, -, hiw, hue⟩ := hexq k v _ f α _ (Finset.mem_union_right _ (Finset.mem_singleton_self v)) hα hPar
  obtain ⟨ξ, hξ, F₀, hE⟩ := hell k v f α ψ₀ hψ hiw hue hα.1 h0
  have hF : IsSmoothInducedLocal v α F₀ := isSmoothInducedLocal_of_functional A hE
  have h0' : (0 : ℂ) ∉ α.map fun z => (conj z)⁻¹ := by
    intro h
    obtain ⟨z, hz, e⟩ := List.mem_map.1 h
    have : z = 0 := by simpa using e
    exact h0 (this ▸ hz)
  have hχ : chX v (fun _ => 1) (α.map fun z => (conj z)⁻¹) = IwahoriForms.chU v (α.map fun z => (conj z)⁻¹) := by
    funext i t; simp [chX]
  have hM : ChM v (IwahoriForms.chU v (α.map fun z => (conj z)⁻¹)) := hχ ▸ GeneralLinearForms.Proofs₂.LocalZetaTorusCharacter.torusChar_multiplicative v _ _ h0'
  have h1 : IsTrivialOnOneUnits v t₁ (IwahoriForms.chU v (α.map fun z => (conj z)⁻¹)) := hχ ▸ GeneralLinearForms.Proofs₂.LocalZetaTorusCharacter.torusChar_trivial_on_congruence hb v (fun _ => 1) _ t₁ t1 (fun _ _ _ => rfl)
  obtain ⟨⟨U, hU, hCT⟩, hLj⟩ := GeneralLinearForms.Proofs₂.LocalZetaTorusCharacter.e0Spec (n := f.n) hnr he0 v t₁ t0 t1 _ hM h1
  have hE0 : IsSmoothInducedLocal v (α.map fun z => (conj z)⁻¹) (E0 v t₁ (IwahoriForms.chU v (α.map fun z => (conj z)⁻¹))) := ⟨hCT.ind, IsRightSmoothLocal.of t0 hLj⟩
  set E := E0 (n := f.n) v t₁ (IwahoriForms.chU v (α.map fun z => (conj z)⁻¹)) with hEd
  obtain ⟨p, hp, hpe⟩ := hrz k v f ξ (ell ξ F₀ E) t₁ hE.cl t0
    (by
      intro u hu u' hu' c
      obtain ⟨m, rfl⟩ := exists_localMeasureAction_eq_of_mem_span hc hu
      obtain ⟨m', rfl⟩ := exists_localMeasureAction_eq_of_mem_span hc hu'
      have e : c • aJ v m ξ + aJ v m' ξ = aJ v (c • m + m') ξ := by
        rw [← localMeasureActionLinear_apply, ← localMeasureActionLinear_apply, ← localMeasureActionLinear_apply, map_add, map_smul]
      rw [e, ell_eq hE, ell_eq hE, ell_eq hE, act_add, act_smul, pairing_add_left₂ A (F := c • act m F₀) ((hF.act A m).smul c).2 (hF.act A m').2 hE0.2]
      exact congrArg (· + _) (pairing_const_mul_left c _ _))
    (by
      intro u hu κ hκ
      obtain ⟨m, rfl⟩ := exists_localMeasureAction_eq_of_mem_span hc hu
      rw [← aJ_tr_eq_comp_mul_jFin, ell_eq hE, ell_eq hE, act_tr]
      have := pk' A hpk h0 (hF.act A m) hE0 κ⁻¹
      rw [inv_inv] at this
      rw [this]
      congr 1
      funext g
      exact hLj κ⁻¹ (GeneralLinearForms.Proofs₂.GammaRecurrenceRelation.Kl_inv hb hc v hκ) g)
  have hmem2 : ∀ μ m, aJ v μ (aJ v m ξ) ∈ spn {v} ξ := fun μ m => by rw [← aJ_cv_eq_aJ_aJ]; exact aJ_mem_spn_singleton hc _ _
  have hpne : p ≠ 0 := by
    intro hp0
    have hz : ∀ u ∈ spn {v} ξ, ell ξ F₀ E u = 0 := fun u hu => by rw [← hpe u hu, hp0]; simp [ip]
    obtain ⟨t, ht0, ht1, hLt⟩ := hF.2
    have hl : List.ofFn (fun i : Fin f.n => α.getD i 1) = α :=
      List.ext_getElem (by simp [hα.1]) (fun i _ h2 => by simp [List.getElem?_eq_getElem h2])
    have hβ₀ : (fun i : Fin f.n => α.getD i 1) ∈ Tor f.n := fun i => GeneralLinearForms.Proofs₂.LocalZetaTorusCharacter.getD_ne α h0 i
    obtain ⟨fam, hFy, -, hK, -⟩ := hhb k v f.n t _ F₀ ht0 ht1 hβ₀ (by rw [hl]; exact ⟨hF.1, hLt⟩)
    have hβ : (fun i : Fin f.n => (conj (α.getD i 1))⁻¹) ∈ Tor f.n := fun i => inv_ne_zero ((_root_.map_ne_zero _).2 (hβ₀ i))
    have hl' : List.ofFn (fun i : Fin f.n => (conj (α.getD i 1))⁻¹) = α.map fun z => (conj z)⁻¹ := by
      conv_rhs => rw [← hl, List.map_ofFn]
      rfl
    have hIL := hFy.1 _ hβ
    rw [hl'] at hIL
    obtain ⟨μ, hμ⟩ := hgen k v f.n t₁ t _ _ t0 t1 ht0 hM h1 hIL.1 hIL.2
    have key := ell_key A hpk h0 hE hE0 μ (Finsupp.single 1 1)
    rw [hz _ (hmem2 _ _), ← hμ, act_single] at key
    have e1 : (fun g => (1 : ℂ) * F₀ (g * 1)) = F₀ := by funext g; simp
    rw [e1] at key
    refine compactMean_mul_conj_ne_zero ho hb hc hF.2 hE.ne ?_
    rw [key]
    exact GeneralLinearForms.Proofs₂.TorusLaurentExpansion.compactMean_congr hc v fun κ hκ => by rw [hK _ κ hκ]
  have hclp : InCuspidalClass f p := hcl k f ξ p {v} hE.cl hp hpne
  refine ⟨p, hclp, hCT.ind, ⟨t₁, t0, hLj⟩, fun μ hμ => ?_⟩
  by_contra hne
  obtain ⟨mp, hmp⟩ := exists_localMeasureAction_eq_of_mem_span hc hp
  have hw : aJ v μ p ∈ spn {v} ξ := by rw [← hmp]; exact hmem2 _ _
  have hclw : InCuspidalClass f (aJ v μ p) := hcl k f ξ _ {v} hE.cl hw hne
  have a1 := hipA k f (aJ v μ p) p (ClassAdmissibility.ad (μ.mapDomain (finitePlaceEmbedding v))) hclw hclp
  rw [ad_ad, ← map_ad] at a1
  have a2 : ip (aJ v (ClassAdmissibility.ad μ) (aJ v μ p)) p = 0 := by
    rw [← hmp, ← aJ_cv_eq_aJ_aJ μ mp ξ, hmp, hpe _ (hmem2 _ _), ell_key A hpk h0 hE hE0, hμ, pairing_zero_right₂]
  exact (hip k f _ _ hclw hclw).2.2 (a1.symm.trans a2)

end GeneralLinearForms.Proofs₂.LocalIntertwiningAdjoint
