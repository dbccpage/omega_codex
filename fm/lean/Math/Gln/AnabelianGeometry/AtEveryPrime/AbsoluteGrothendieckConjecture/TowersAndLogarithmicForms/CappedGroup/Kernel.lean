import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CappedGroup.Kernel
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CappedGroup.Defs

namespace AbsoluteGrothendieck.CrossedProductTowers.GM
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Pointwise

noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace GmDatAtEveryPrime
open AbsoluteGrothendieck.CrossedProductTowers.GM.GmDat
variable (D : GmDatAtEveryPrime p)

theorem gm_mem_S (b : Fin (D.m + 1)) : b ∈ D.gm_S ↔ b = Fin.last D.m := by
  constructor
  · intro hb
    by_contra hne
    exact hb ⟨b.castPred hne, Fin.castSucc_castPred b hne⟩
  · rintro rfl ⟨i, hi⟩
    exact Fin.castSucc_ne_last i hi

def cuspNormalClosure : Subgroup D.X.F := (Subgroup.closure {z | ∃ f ∈ D.U, z = f * D.y0 * f⁻¹}).topologicalClosure

theorem isClosed_cuspNormalClosure : IsClosed (D.cuspNormalClosure : Set D.X.F) := Subgroup.isClosed_topologicalClosure _

theorem cuspNormalClosure_le {W : Subgroup D.X.F} (hW : IsClosed (W : Set D.X.F)) (h : ∀ f ∈ D.U, f * D.y0 * f⁻¹ ∈ W) :
    D.cuspNormalClosure ≤ W :=
  Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 fun _ ⟨f, hf, e⟩ => e ▸ h f hf) hW

theorem conj_mem_cuspNormalClosure (f : D.X.F) (hf : f ∈ D.U) (k : D.X.F) (hk : k ∈ D.cuspNormalClosure) : f * k * f⁻¹ ∈ D.cuspNormalClosure := by
  let φ : D.X.F →* D.X.F := (MulAut.conj f).toMonoidHom
  have hφ : Continuous φ := (continuous_const.mul continuous_id).mul continuous_const
  let C := Subgroup.closure {z | ∃ f ∈ D.U, z = f * D.y0 * f⁻¹}
  have hC : C.map φ ≤ C := by
    rw [MonoidHom.map_closure]
    apply Subgroup.closure_mono
    rintro _ ⟨z, ⟨g, hg, rfl⟩, rfl⟩
    exact ⟨f * g, D.U.mul_mem hf hg, by simp [φ, MulAut.conj_apply, mul_assoc]⟩
  have hk' : k ∈ closure (C : Set D.X.F) := by
    have : k ∈ (C.topologicalClosure : Set D.X.F) := hk
    rwa [Subgroup.topologicalClosure_coe] at this
  have := map_mem_closure hφ hk' (fun z hz => hC ⟨z, hz, rfl⟩)
  show φ k ∈ (C.topologicalClosure : Set D.X.F)
  rw [Subgroup.topologicalClosure_coe]
  exact this

theorem last_cusp_mem_cuspNormalClosure : (D.y (Fin.last D.m) : D.X.F) ∈ D.cuspNormalClosure := by
  have h1 : (D.y (Fin.last D.m) : D.X.F) ∈ Cyc (D.v * D.y0 * D.v⁻¹) := D.hlast ▸ mem_procyclic_self₃ _
  refine procyclic_le_of_isClosed₂ D.isClosed_cuspNormalClosure ?_ h1
  exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨D.v, D.hv, rfl⟩)

theorem gm_ker (u : D.X.F) (hu : u ∈ D.U) : D.cappedProjection u = 1 ↔
    u ∈ (Subgroup.closure {z | ∃ f ∈ D.U, z = f * D.y0 * f⁻¹}).topologicalClosure := by
  have hUc : IsClosed (D.U : Set D.X.F) := Subgroup.isClosed_of_isOpen _ D.hU
  rw [show D.cappedProjection u = ((⟨u, hu⟩ : D.U) : D.gm_Q) from D.cappedProjection_coe ⟨u, hu⟩, QuotientGroup.eq_one_iff]
  show (⟨u, hu⟩ : D.U) ∈ AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient.quo_N D.y D.gm_S ↔ u ∈ D.cuspNormalClosure
  rw [AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient.quo_N_mem]
  constructor
  · intro h
    by_contra hnu
    let KU : Subgroup D.U := D.cuspNormalClosure.comap D.U.subtype
    have hKUc : IsClosed (KU : Set D.U) := D.isClosed_cuspNormalClosure.preimage continuous_subtype_val
    have hKUn : KU.Normal := ⟨fun k hk g => D.conj_mem_cuspNormalClosure g g.2 k hk⟩
    have hO : IsOpen {g : D.U | (⟨u, hu⟩ : D.U) * g ∉ (KU : Set D.U)} :=
      hKUc.isOpen_compl.preimage (continuous_const.mul continuous_id)
    have h1 : (1 : D.U) ∈ {g : D.U | (⟨u, hu⟩ : D.U) * g ∉ (KU : Set D.U)} := by
      show (⟨u, hu⟩ : D.U) * 1 ∉ KU
      rw [mul_one]
      exact hnu
    obtain ⟨M, hM⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO h1
    let W : Subgroup D.U := KU ⊔ M.toSubgroup
    have hMn : M.toSubgroup.Normal := M.isNormal'
    have hWo : IsOpen (W : Set D.U) := Subgroup.isOpen_mono le_sup_right M.isOpen'
    have hWn : W.Normal := Subgroup.sup_normal _ _
    have hWy : ∀ b ∈ D.gm_S, D.y b ∈ W := by
      intro b hb
      rw [D.gm_mem_S] at hb
      subst hb
      exact le_sup_left (a := KU) D.last_cusp_mem_cuspNormalClosure
    have hmem := h W hWo hWn hWy
    have : (⟨u, hu⟩ : D.U) ∈ ((KU : Set D.U) * (M.toSubgroup : Set D.U)) := by
      rw [← Subgroup.mul_normal]
      exact hmem
    obtain ⟨k, hk, n, hn, hkn⟩ := this
    have hn' : n⁻¹ ∈ M.toSubgroup := M.toSubgroup.inv_mem hn
    have := hM hn'
    apply this
    show (⟨u, hu⟩ : D.U) * n⁻¹ ∈ KU
    rw [← hkn, mul_inv_cancel_right]
    exact hk
  · intro h W hWo hWn hWy
    have hWc : IsClosed ((W.map D.U.subtype : Subgroup D.X.F) : Set D.X.F) := by
      rw [Subgroup.coe_map]
      have hWc0 : IsClosed (W : Set D.U) := Subgroup.isClosed_of_isOpen _ hWo
      exact hUc.isClosedEmbedding_subtypeVal.isClosedMap _ hWc0
    have hyl : (D.y (Fin.last D.m) : D.X.F) ∈ W.map D.U.subtype :=
      ⟨_, hWy _ ((D.gm_mem_S _).2 rfl), rfl⟩
    have hconj : ∀ f ∈ D.U, ∀ z ∈ W.map D.U.subtype, f * z * f⁻¹ ∈ W.map D.U.subtype := by
      rintro f hf _ ⟨w, hw, rfl⟩
      exact ⟨⟨f, hf⟩ * w * ⟨f, hf⟩⁻¹, hWn.conj_mem w hw _, rfl⟩
    have hvy : D.v * D.y0 * D.v⁻¹ ∈ W.map D.U.subtype := by
      have : D.v * D.y0 * D.v⁻¹ ∈ Cyc (D.y (Fin.last D.m) : D.X.F) := D.hlast ▸ mem_procyclic_self₃ _
      exact procyclic_le_of_isClosed₂ hWc hyl this
    have hy0 : D.y0 ∈ W.map D.U.subtype := by
      have := hconj D.v⁻¹ (D.U.inv_mem D.hv) _ hvy
      simpa [mul_assoc] using this
    have hle := D.cuspNormalClosure_le hWc fun f hf => hconj f hf _ hy0
    obtain ⟨w, hw, hwu⟩ := hle h
    have : w = ⟨u, hu⟩ := Subtype.ext hwu
    exact this ▸ hw

end GmDatAtEveryPrime

end

end AbsoluteGrothendieck.CrossedProductTowers.GM
