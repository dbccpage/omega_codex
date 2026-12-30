import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.VertexGaloisAction.CuspPreservingSection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.CuspConjugators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspWeights.EigenhomomorphismsKillCusps

namespace AbsoluteGrothendieck.ClosedSurfaceGroups.VertexGaloisAction
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProPTreeDecomposition
  AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem exists_open_inertia_subgroup_subset_nhds {H0 : Subgroup (padicInertiaSubgroup p)} (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p))) (U : Set H0)
    (hU : IsOpen U) (h1 : (1 : H0) ∈ U) : ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧
      H ≤ H0 ∧ ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → σ ∈ U := by
  have hV : IsOpen (Subtype.val '' U) := hH0.isOpenEmbedding_subtypeVal.isOpenMap _ hU
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hV ⟨1, h1, rfl⟩
  refine ⟨H.toSubgroup, H.isOpen', fun σ hσ => ?_, fun σ hσ => ?_⟩
  · obtain ⟨τ, -, rfl⟩ := hH hσ
    exact τ.2
  · obtain ⟨τ, hτ, h⟩ := hH hσ
    rwa [← Subtype.ext h]

theorem twistOn_comp_inclusion {H0 H1 H2 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    {ρ : H0 →* MulAut F} {D : Subgroup F} {h : H1 ≤ H0} {f : H1 → F} {ρ1 : H1 →* MulAut D}
    (hT : TwistOn p ρ D H1 h f ρ1) (h21 : H2 ≤ H1) :
    TwistOn p ρ D H2 (h21.trans h) (fun σ => f (Subgroup.inclusion h21 σ))
      (ρ1.comp (Subgroup.inclusion h21)) := by
  refine ⟨hT.1.comp (continuous_subtype_val.subtype_mk fun σ => h21 σ.2), fun σ τ => ?_,
    fun σ d => hT.2.2 _ d⟩
  show f (Subgroup.inclusion h21 (σ * τ)) = _
  rw [map_mul]
  exact hT.2.1 _ _

theorem cyc_padic_unit_pow_eq {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    (e : Multiplicative ℤ_[p] →* F) (he : Continuous e) (u : ℤ_[p]) (hu : IsUnit u) :
    Cyc (e (Multiplicative.ofAdd u)) = Cyc (e (Multiplicative.ofAdd 1)) := by
  obtain ⟨v, rfl⟩ := hu
  refine le_antisymm (grp_le_of_mem (padicInt_hom_mem_cyc p e he _)) (grp_le_of_mem ?_)
  have h := padicInt_hom_mem_cyc p (e.comp (padicMulHom p (v : ℤ_[p]))) (he.comp (padicMulHom_cont p _))
    (Multiplicative.ofAdd ((v⁻¹ : ℤ_[p]ˣ) : ℤ_[p]))
  simp only [MonoidHom.comp_apply, padicMulHom_apply₂, toAdd_ofAdd, mul_one, Units.mul_inv] at h
  exact h

theorem keep_chi {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] (ρ : H0 →* MulAut F) (c : F) (h : OpenActsByCyclotomicOnClass p ρ c) : OpenKeepsCyclicClass p ρ c := by
  obtain ⟨e, he, he1, H, hHo, hH, hχ⟩ := h
  refine ⟨H, hHo, hH, fun σ hσ => ?_⟩
  obtain ⟨s, hs⟩ := hχ σ hσ
  refine ⟨s, ?_⟩
  rw [hs, ← he1]
  exact cyc_conj_eq_cyc_conj s (cyc_padic_unit_pow_eq p e he _ (inertiaCyclotomicChar p (σ : padicInertiaSubgroup p)).isUnit)

theorem max_cyc {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [T2Space F]
    {a b : F} (h : Cyc a = Cyc b) (hb : MaxCyc b) : MaxCyc a := by
  refine ⟨fun ha => hb.1 ?_, fun c' hc' => ?_⟩
  · have hm : b ∈ Cyc a := h ▸ grp_self b
    have hc : Cyc (1 : F) ≤ ⊥ := Subgroup.topologicalClosure_minimal _ (by simp)
      (by rw [Subgroup.coe_bot]; exact isClosed_singleton)
    rw [ha] at hm
    exact Subgroup.mem_bot.1 (hc hm)
  · rw [h] at hc' ⊢
    exact hb.2 c' hc'

theorem hom_apply_conj_eq_of_mem {F : Type} [Group F] [TopologicalSpace F] {W : Subgroup F} {l : F → ℤ_[p]} (hl : IsHom p W l) {s y : F}
    (hs : s ∈ W) (hy : y ∈ W) : l (s * y * s⁻¹) = l y := by
  have h1 := hl.2 (s * y * s⁻¹) (W.mul_mem (W.mul_mem hs hy) (W.inv_mem hs)) s hs
  rw [inv_mul_cancel_right, hl.2 s hs y hy] at h1
  linear_combination -h1

theorem mulAut_mem_iff_of_inv_mul_mem₂ {F : Type} [Group F] {N V : Subgroup F} (hNV : N ≤ V) (T : MulAut F)
    (h : ∀ z, z⁻¹ * T z ∈ N) (u : F) : T u ∈ V ↔ u ∈ V := by
  have h1 := hNV (h u)
  constructor
  · intro h2
    have := V.mul_mem h2 (V.inv_mem h1)
    rwa [show T u * (u⁻¹ * T u)⁻¹ = u by group] at this
  · intro h2
    have := V.mul_mem h2 h1
    rwa [mul_inv_cancel_left] at this

theorem keeps_open {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p)))
    (hA : isJointlyContinuousAction p H0 F ρ) (V : Subgroup F) (hV : IsOpen (V : Set F)) :
    ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧ actionPreservesSubgroup p ρ H V := by
  have : Finite (F ⧸ V) := V.quotient_finite_of_isOpen hV
  have : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hNo : IsOpen (V.normalCore : Set F) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _ (V.normalCore_isClosed (V.isClosed_of_isOpen hV))
  obtain ⟨U, hUo, hU1, hU⟩ := grp_loc_triv p ρ hA V.normalCore hNo
  obtain ⟨H, hHo, hH, hHU⟩ := exists_open_inertia_subgroup_subset_nhds p hH0 U hUo hU1
  exact ⟨H, hHo, hH, fun σ hσ u => mulAut_mem_iff_of_inv_mul_mem₂ V.normalCore_le _ (hU σ (hHU σ hσ)) u⟩

end
end AbsoluteGrothendieck.ClosedSurfaceGroups.VertexGaloisAction
