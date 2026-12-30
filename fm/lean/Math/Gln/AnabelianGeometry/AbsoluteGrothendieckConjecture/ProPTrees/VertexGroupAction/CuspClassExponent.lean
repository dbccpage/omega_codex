import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexGroupAction.NormalisingSection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.Double.VertexGroupTransport
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.CuspidalElements.Main

namespace AbsoluteGrothendieck.ProPTreeDecomposition.VertexGroupAction
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

theorem conj_mem_cusp₂ {k : ℕ} {z : Fin k → F} {d : F} (h : d ∈ Cusp z) (f : F) : f * d * f⁻¹ ∈ Cusp z :=
  Top.mem_cusp_of_mem_cyc_conj h (grp_self _)

theorem proP_subgroup_of_proP (hP : ProP p F) (D : Subgroup F) : ProP p D :=
  InertiaProjectiveLifting.SectionConsequences.proP_ind p D.subtype Topology.IsInducing.subtypeVal hP

theorem maxCyc_of_cyc_eq {a b : F} (h : Cyc a = Cyc b) (hb : MaxCyc b) : MaxCyc a := by
  refine ⟨fun h1 => hb.1 ?_, fun c hc => h ▸ hb.2 c (h ▸ hc)⟩
  have hbot : Cyc (1 : F) ≤ ⊥ := Subgroup.topologicalClosure_minimal _ (by simp) (by simp)
  rw [h1] at h
  exact Subgroup.mem_bot.1 (hbot (h ▸ grp_self b))

def ConjToPadicPower (T : F → F) (w : F) (u : ℤ_[p]) : Prop :=
  ∃ e : Multiplicative ℤ_[p] →* F, Continuous e ∧ e (Multiplicative.ofAdd 1) = w ∧
    ∃ t, T w = t * e (Multiplicative.ofAdd u) * t⁻¹

theorem exists_classExponent_of_conjCyc (hP : ProP p F) {T : F → F} {w : F} (h : ConjCyc w (T w)) : ∃ u, ConjToPadicPower p T w u := by
  obtain ⟨e, he, rfl, -⟩ := exists_padicInt_hom_range_cyc p hP w
  obtain ⟨t, ht⟩ := h
  obtain ⟨u, hu⟩ := CuspWeights.cyc_range p e he t _ (ht ▸ grp_self _)
  exact ⟨u, e, he, rfl, t, hu⟩

theorem classExponent_unique {g n : ℕ} {α β : Fin g → F} {x : Fin n → F} (hP : ProP p F) (hM : MarkSys p α β x)
    {T : MulAut F} {w : F} (hw : MaxCyc w) {u u' : ℤ_[p]} (h : ConjToPadicPower p T w u) (h' : ConjToPadicPower p T w u') :
    u = u' := by
  obtain ⟨e, he, he1, t, ht⟩ := h
  obtain ⟨e', he', he1', t', ht'⟩ := h'
  obtain ⟨-, hmal, hinj⟩ := DoubleActionExtension.maximalProcyclicMalnormal_holds₂ p F g n α β x hP hM
  obtain ⟨e0, he0, overlapIso_one_tmul, -, hi⟩ := hinj w
  rw [padicInt_hom_ext_one p e e0 he he0 (he1.trans overlapIso_one_tmul.symm)] at ht
  rw [padicInt_hom_ext_one p e' e0 he' he0 (he1'.trans overlapIso_one_tmul.symm)] at ht'
  have hm : ∀ a, e0 a ∈ Cyc w := fun a => overlapIso_one_tmul ▸ padicInt_hom_mem_cyc p e0 he0 a
  have h1 : t'⁻¹ * t * e0 (Multiplicative.ofAdd u) * (t'⁻¹ * t)⁻¹ = e0 (Multiplicative.ofAdd u') := by
    calc _ = t'⁻¹ * (t * e0 (Multiplicative.ofAdd u) * t⁻¹) * t' := by group
      _ = _ := by rw [← ht, ht']; group
  have h2 := hmal w (t'⁻¹ * t) _ hw (fun h0 => hw.1 (T.injective (by
    rw [ht, h0, map_one]; group))) (hm (Multiplicative.ofAdd u)) (h1 ▸ hm _)
  rw [grp_cyc_comm (x := w) h2 (hm _), mul_inv_cancel_right] at h1
  exact Multiplicative.ofAdd.injective (hi hw.1 h1)

theorem classExponent_of_mem_cyc_conj {T : MulAut F} (hT : Continuous T) {w w' s : F} (hw : w' ∈ Cyc (s * w * s⁻¹))
    {u : ℤ_[p]} (h : ConjToPadicPower p T w u) : ConjToPadicPower p T w' u := by
  obtain ⟨e, he, rfl, t, ht⟩ := h
  obtain ⟨a, rfl⟩ := CuspWeights.cyc_range p e he s _ hw
  refine ⟨(MulAut.conj s).toMonoidHom.comp (e.comp (padicMulHom p a)),
    (continuous_const.mul (he.comp (padicMulHom_cont p a))).mul continuous_const, ?_, T s * t * s⁻¹, ?_⟩
  · change s * e (Multiplicative.ofAdd (a * 1)) * s⁻¹ = _
    rw [mul_one]
  · change _ = _ * (s * e (Multiplicative.ofAdd (a * u)) * s⁻¹) * _
    rw [map_mul, map_mul, map_inv, grp_loc_ext p T hT e he u t ht a, mul_comm u a]
    group
end

theorem vertexCuspsPreserved_holds : OpenKeepsVertexCuspClasses p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hM k z D g' n' α' β' y hD hM' hz hy hPer H1 h f ρ1 hH1 hTw hA e
  have : CompactSpace D := isCompact_iff_compactSpace.1 hD.isCompact
  obtain ⟨hmax, -, hmal⟩ := cuspDifferenceLowersWeight_holds₂ p hM.1.1 D g' n' α' β' y (proP_subgroup_of_proP p hM.1.2.2.1 D) hM'
  obtain ⟨s, u, hsu⟩ := hy e
  obtain ⟨Hs, hHo, -, hk⟩ := (hz s).2
  have hc : Continuous fun σ : H1 => ρ1 σ (y e) := hA.comp (continuous_id.prodMk continuous_const)
  obtain ⟨H, h1, h2, h3⟩ := exists_openSubgroup_inertia_subset p hH1
    (⋂ e' : {e' // e' ≠ e}, (fun σ : H1 => ρ1 σ (y e)) ⁻¹' (Cusp fun _ : Fin 1 => y e')ᶜ)
    (isOpen_iInter_of_finite fun e' => (GenusZeroAndOpenSubgroups.CuspidalElements.cusp_closed _).isOpen_compl.preimage hc)
    (Set.mem_iInter.2 fun e' => by
      rintro ⟨_, t, ht⟩
      simp only [map_one, MulAut.one_apply] at ht
      refine e'.2 (hmal e e' t⁻¹ (y e) (hmax e).1 (grp_self _) ?_).1.symm
      have := conj_mem_cyc_conj_of_mem₂ t⁻¹ ht
      rwa [show t⁻¹ * (t * y e' * t⁻¹) * t⁻¹⁻¹ = y e' by group] at this)
  refine ⟨H ⊓ Hs, by rw [Subgroup.coe_inf]; exact h1.inter hHo, inf_le_left.trans h2, fun σ hσ => ?_⟩
  have hρc : Continuous (ρ ⟨σ, h σ.2⟩) := hM.1.2.2.2.2.1.comp (continuous_const.prodMk continuous_id)
  have h4 : ((ρ1 σ (y e) : D) : F) ∈ Cusp z := by
    rw [hTw.2.2]
    refine conj_mem_cusp₂ (Top.mem_cusp_of_conjCyc (s := ρ ⟨σ, h σ.2⟩ u) s (hk ⟨σ, h σ.2⟩ hσ.2) ?_) _
    have := map_mem_cyc_map ((ρ ⟨σ, h σ.2⟩ : MulAut F) : F →* F) hρc (hsu ▸ grp_self (y e : F))
    simpa using this
  obtain ⟨e', t, ht⟩ := hPer _ h4
  have he : e' = e := by
    by_contra hne
    exact Set.mem_iInter.1 (h3 σ hσ.1) ⟨e', hne⟩ ⟨0, t, ht⟩
  subst he
  have hm : MaxCyc (ρ1 σ (y e')) := maxCyc_map_of_continuous_inverse ((ρ1 σ : MulAut D) : D →* D) ((ρ1 σ⁻¹ : MulAut D) : D →* D)
    (hA.comp (continuous_const.prodMk continuous_id)) (hA.comp (continuous_const.prodMk continuous_id))
    (fun w => by simp) (fun w => by simp) (hmax e')
  exact ⟨t, le_antisymm (grp_le_of_mem ht) (hm.2 _ (grp_le_of_mem ht))⟩
end
end AbsoluteGrothendieck.ProPTreeDecomposition.VertexGroupAction
