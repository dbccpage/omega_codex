import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexGroupAction.ConstantExponent
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPTrees.VertexGroupAction.CuspClassExponent
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPTrees.VertexGroupAction.NormalisingSection

namespace AbsoluteGrothendieck.ProPTreeDecomposition.VertexGroupAction
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem edgeGroupsCyclotomicAction_of_existsNormalisingSection_atEveryPrime (hS : ExistsNormalisingSectionAtEveryPrime p) (hC : OpenKeepsVertexCuspClassesAtEveryPrime p) : EdgeGroupsCyclotomicActionAtEveryPrime p := by
  classical
  intro H0 F _ _ _ _ _ _ ρ g n α β x hM k r z D o t a a' gv nv α' β' y hG hz hD s0
  have hP : ProP p F := hM.1.2.2.1
  obtain ⟨hG1, hG2, hG3, hG4, hG5⟩ := hG
  choose H1 h f ρ1 hH1 hTw hA using fun v => hS H0 F ρ g n α β x hM (D v) (hG1 v).1 (hD v).1
  choose Hy hHyo hHy hky using fun v e => hC H0 F ρ g n α β x hM k z (D v) _ _ (α' v) (β' v) (y v) (hG1 v).1
    (hG1 v).2 hz (hG4 v) (hD v).2 (H1 v) (h v) (f v) (ρ1 v) (hH1 v) (hTw v) (hA v) e
  choose Hz hHzo hHz hkz using fun s => (hz s).2
  obtain ⟨e0, he0, overlapIso_one_tmul, -⟩ := exists_padicInt_hom_range_cyc p hP (z s0)
  refine ⟨e0, he0, overlapIso_one_tmul, (⨅ s, Hz s) ⊓ ⨅ v, (H1 v ⊓ ⨅ e, Hy v e), ?_,
    inf_le_left.trans ((iInf_le _ s0).trans (hHz s0)), fun σ hσ => ?_⟩
  · simp only [Subgroup.coe_inf, Subgroup.coe_iInf]
    exact (isOpen_iInter_of_finite hHzo).inter (isOpen_iInter_of_finite fun v =>
      (hH1 v).inter (isOpen_iInter_of_finite (hHyo v)))
  have hσc : Continuous (ρ σ) := hM.1.2.2.2.2.1.comp (continuous_const.prodMk continuous_id)
  choose u hu using fun s => exists_classExponent_of_conjCyc p hP (T := ρ σ) (hkz s σ (Subgroup.mem_iInf.1 hσ.1 s))
  have hymax : ∀ v e, MaxCyc (y v e : F) := fun v e => by
    obtain ⟨s, w, hw⟩ := hG4 v e
    exact maxCyc_of_cyc_eq hw (maxCyc_conj_of_maxCyc w (hz s).1)
  have hv : ∀ v, ∃ μ, ∀ e, ConjToPadicPower p (ρ σ) (y v e : F) μ := by
    intro v
    have : CompactSpace (D v) := isCompact_iff_compactSpace.1 (hG1 v).1.isCompact
    have hσv := Subgroup.mem_iInf.1 hσ.2 v
    let τ : H1 v := ⟨σ, hσv.1⟩
    choose μ hμ using fun e => exists_classExponent_of_conjCyc p (proP_subgroup_of_proP p hP (D v)) (T := ρ1 v τ)
      (hky v e τ (Subgroup.mem_iInf.1 hσv.2 e))
    have h1 := one_exp p (hG1 v).2 ((ρ1 v τ : MulAut (D v)) : D v →* D v)
      ((hA v).comp (continuous_const.prodMk continuous_id)) μ hμ
    refine ⟨μ ⟨0, (hG1 v).2.1⟩, fun e => ?_⟩
    rw [h1 _ e]
    obtain ⟨ε, hε, hε1, w, hw⟩ := hμ e
    refine ⟨(D v).subtype.comp ε, continuous_subtype_val.comp hε, congrArg Subtype.val hε1,
      (f v τ)⁻¹ * w, ?_⟩
    have h2 := (hTw v).2.2 τ (y v e)
    rw [hw] at h2
    change (w : F) * ε _ * (w : F)⁻¹ = f v τ * ρ σ (y v e) * (f v τ)⁻¹ at h2
    change _ = _ * (ε _ : F) * _
    calc ρ σ (y v e) = (f v τ)⁻¹ * (f v τ * ρ σ (y v e) * (f v τ)⁻¹) * f v τ := by group
      _ = _ := by rw [← h2]; group
  choose μ hμ using hv
  have hend : ∀ s v (w : F), Bdry (D v) (y v) (w⁻¹ * z s * w) → μ v = u s := by
    rintro s v w ⟨e, d, -, hd⟩
    refine classExponent_unique p hP hM.2.1 (hymax v e) (hμ v e) (classExponent_of_mem_cyc_conj p hσc (s := d⁻¹ * w⁻¹) ?_ (hu s))
    have := cyc_conj_eq_cyc_conj d⁻¹ hd
    rw [show d⁻¹ * (d * (y v e : F) * d⁻¹) * d⁻¹⁻¹ = y v e by group] at this
    rw [show d⁻¹ * w⁻¹ * z s * (d⁻¹ * w⁻¹)⁻¹ = d⁻¹ * (w⁻¹ * z s * w) * d⁻¹⁻¹ by group, this]
    exact grp_self _
  have hall := hG5 (fun v _ => if μ v = inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p) then 1 else 0)
    (fun v => IsLocallyConstant.const _) (fun _ _ _ _ => rfl)
    (fun s _ => by simp only [hend s _ _ (hG3 s).1, hend s _ _ (hG3 s).2])
  obtain ⟨s1, hs1⟩ := hG2 ⟨0, hM.2.1.1⟩
  have h3 : u s1 = inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p) := by
    obtain ⟨e, he, he1, hx⟩ := hM.2.2 ⟨0, hM.2.1.1⟩
    exact classExponent_unique p hP hM.2.1 (hz s1).1 (hu s1) ⟨e, he, he1.trans hs1.symm, by rw [hs1]; exact hx σ⟩
  have h4 := hall (o s0) (o s1) 1 1
  simp only [hend s0 _ _ (hG3 s0).1, hend s1 _ _ (hG3 s1).1, h3, if_true] at h4
  have h5 : u s0 = inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p) := by
    by_contra hne
    rw [if_neg hne] at h4
    exact zero_ne_one h4
  obtain ⟨e, he, he1, w, hw⟩ := hu s0
  exact ⟨w, by rw [hw, h5, padicInt_hom_ext_one p e e0 he he0 (he1.trans overlapIso_one_tmul.symm)]⟩

theorem edgeGroupsCyclotomicAction_holds_atEveryPrime : EdgeGroupsCyclotomicActionAtEveryPrime p := edgeGroupsCyclotomicAction_of_existsNormalisingSection_atEveryPrime p (sec_main_atEveryPrime p) (vertexCuspsPreserved_holds_atEveryPrime p)

end

end AbsoluteGrothendieck.ProPTreeDecomposition.VertexGroupAction
