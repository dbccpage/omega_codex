import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.Irreducibility
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Descent

noncomputable section
namespace ProPGrothendieck.IR.LogKillsPowerClasses
open ProPGrothendieck.IR.J2
open ProPGrothendieck.MarkedExtensions₂ (HyperbolicMarkedExtension Up)
open ProPGrothendieck.CuspidalExtension (KernelConj continuous_kernelConj_apply kernelConj_j_eq_conj)

theorem exists_open_le_Sb_Ph_Ir_Nt_not_Va (uv : UV) (fk : LayerFreeFaithfulOnHomology) (vg : FreeLayerIrreducibilityStatement) : ForallStableOpenLayer fun p _ _ n X D O => n ≠ 0 → ActsIrreduciblyOnLayer p (kernelConjSet X D) O → DetectsOrderPTranslations p (kernelConjSet X D) O → ¬ HasCommutingPowersOnHomology p (kernelConjSet X D) O → ∀ V : OpenSubgroup X.F,
    ∃ O' ≤ V.toSubgroup, IsOpenStableSubgroup X O' ∧ LiesInFrattiniSubgroup p O' ∧ ActsIrreduciblyOnLayer p (kernelConjSet X D) O' ∧ DetectsOrderPTranslations p (kernelConjSet X D) O' ∧ ¬ HasCommutingPowersOnHomology p (kernelConjSet X D) O' := by
  intro p _ g n X D O hp g2 gm sb n0 ir nt va V
  obtain ⟨h, a, fe⟩ := (fk p g n X D O hp g2 gm sb).1 n0
  have : CompactSpace D := isCompact_iff_compactSpace.1 gm.2.1.isCompact
  let κ := (KernelConj X.M).comp D.subtype
  have e : kernelConjSet X D = cs κ.range := Set.ext fun k => ⟨by rintro ⟨d, m, rfl⟩; exact ⟨_, ⟨⟨d, m⟩, rfl⟩, rfl⟩, by rintro ⟨_, ⟨d, rfl⟩, rfl⟩; exact ⟨d, d.2, rfl⟩⟩
  have ct : ∀ d, Continuous (KernelConj X.M d) := fun d => continuous_kernelConj_apply X.M continuous_const continuous_id
  have pp : AbsoluteGrothendieck.SecondMomentDistributions.ProP p X.F := fun N o _ => X.M.S.pro ⟨N, o⟩
  have inn : MulAut.conj.range ≤ κ.range := by rintro _ ⟨q, rfl⟩; exact ⟨⟨_, gm.2.2.1 q⟩, kernelConj_j_eq_conj X.M q⟩
  have hG : ∀ k ∈ κ.range, Continuous k := by rintro _ ⟨d, rfl⟩; exact ct d
  have st : IsOpenAndStable (cs κ.range) O := ⟨sb.1, by rintro _ ⟨_, ⟨d, rfl⟩, rfl⟩; exact sb.2 d⟩
  obtain ⟨r, x, χ, u⟩ := uv p X.F h a _ hp pp fe inn hG O sb.1
  obtain ⟨M, hM⟩ := exists_subgroup_fixing_additive_homs (p := p) ((1 : D →* Matrix (Fin 0) (Fin 0) ℤ_[p]).ker.map κ) O
  rw [e] at ir nt va ⊢
  obtain ⟨O', l, -, s, t⟩ := vg p X.F h a _ hp pp fe inn hG D κ 0 1 M O O r x χ continuous_const (continuous_kernelConj_apply X.M (continuous_subtype_val.comp continuous_fst) continuous_snd) rfl st st le_rfl u hM ir nt va
    (Set.range (KernelConj X.M)) V (by rintro _ ⟨d, rfl⟩; exact ct d) ⟨sb.1, by rintro _ ⟨_, ⟨d, rfl⟩, rfl⟩; exact sb.2 d⟩
  exact ⟨O', l, ⟨s.1, fun d => s.2 _ ⟨_, ⟨d, rfl⟩, rfl⟩⟩, t⟩

theorem v1_of : UV → LayerFreeFaithfulOnHomology → FreeLayerIrreducibilityStatement → S1 → U0 → I1 → N1 → V1 := by
  intro uv fk vg s1 u0 i1 n1 p _ g n X D O hp g2 gm sb l ph U sg va
  obtain ⟨gm', sb', v⟩ := u0 p g n X D O hp g2 gm sb l ph U
  have ir := i1 p g n X D O hp g2 gm sb l ph U sg
  have k := exists_open_le_Sb_Ph_Ir_Nt_not_Va uv fk vg p g _ U.fo _ _ hp g2 gm' sb' n.succ_ne_zero ir (n1 p g n X D O hp g2 gm sb l ph U ir) (mt v va)
  refine ⟨(k ⊤).imp fun O' h => ⟨h.2.1, h.2.2.1, (s1 p g _ U.fo _ O' hp g2 gm' h.2.1 n.succ_ne_zero h.2.2.2.1).1, h.2.2.2.2.2⟩, fun V => (k V).imp fun O' h =>
    ⟨h.1, h.2.1, (s1 p g _ U.fo _ O' hp g2 gm' h.2.1 n.succ_ne_zero h.2.2.2.1).2 h.2.2.2.2.1⟩⟩
end ProPGrothendieck.IR.LogKillsPowerClasses
