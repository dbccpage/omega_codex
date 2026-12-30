import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.ProcyclicSubgroups.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.ProPAutomorphisms.FrattiniAutomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.ProcyclicCosets

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.SenOperatorClosedSurface.FrattiniAutomorphisms
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section Fin
variable {Q : Type} [Group Q] [Finite Q]

theorem le_zpowers_of_killed_by_zmod_homs (hQ : IsPGroup p Q) (S : Subgroup Q) (a : Q) (ha : a ∈ S) (X : Set Q)
    (hXS : X ⊆ S) (hS : S ≤ Subgroup.closure ({a} ∪ X))
    (hX : ∀ x (hx : x ∈ S), x ∈ X → ∀ χ : S →* Multiplicative (ZMod (p ^ 1)), χ ⟨x, hx⟩ = 1) :
    S ≤ Subgroup.zpowers a := by
  classical
  set a' : S := ⟨a, ha⟩ with ha'
  have hR : (pfR p S).Normal := by
    unfold pfR; exact Subgroup.normal_iInf_normal fun χ => χ.normal_ker
  have key : ∀ q (hq : q ∈ Subgroup.closure ({a} ∪ X)),
      ∃ h : q ∈ S, (⟨q, h⟩ : S) ∈ Subgroup.zpowers a' ⊔ pfR p S := by
    intro q hq
    induction hq using Subgroup.closure_induction with
    | mem q hq =>
      rcases hq with hq | hq
      · rw [Set.mem_singleton_iff] at hq
        subst hq
        exact ⟨ha, Subgroup.mem_sup_left (Subgroup.mem_zpowers _)⟩
      · refine ⟨hXS hq, Subgroup.mem_sup_right ?_⟩
        rw [mem_commonKernel_zmod_iff]
        intro χ
        exact hX q (hXS hq) hq χ
    | one => exact ⟨S.one_mem, one_mem _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨hx1, hx2⟩ := hx
      obtain ⟨hy1, hy2⟩ := hy
      exact ⟨S.mul_mem hx1 hy1, mul_mem hx2 hy2⟩
    | inv x _ hx =>
      obtain ⟨hx1, hx2⟩ := hx
      exact ⟨S.inv_mem hx1, inv_mem hx2⟩
  have hgen := closure_eq_top_of_generates_mod_commonKernel p (hQ.to_subgroup S) {a'} (fun s => by
    obtain ⟨h, hh⟩ := key s (hS s.2)
    have hs : s ∈ Subgroup.zpowers a' ⊔ pfR p S := by simpa using hh
    rw [← SetLike.mem_coe, Subgroup.mul_normal, Set.mem_mul] at hs
    obtain ⟨t, ht, r, hr, htr⟩ := hs
    refine ⟨t, by rwa [← Subgroup.zpowers_eq_closure], ?_⟩
    rw [← htr]
    simpa using hr)
  intro q hq
  have h1 : (⟨q, hq⟩ : S) ∈ Subgroup.zpowers a' := by
    rw [Subgroup.zpowers_eq_closure, hgen]; trivial
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 h1
  exact Subgroup.mem_zpowers_iff.2 ⟨k, by simpa [ha'] using congrArg Subtype.val hk⟩

end Fin

section Lev
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F]

theorem finite_and_isPGroup_quotient (hP : ProP p F) (N : Subgroup F) (hNo : IsOpen (N : Set F)) (hNn : N.Normal) :
    Finite (F ⧸ N) ∧ IsPGroup p (F ⧸ N) := by
  refine ⟨Subgroup.quotient_finite_of_isOpen N hNo, ?_⟩
  obtain ⟨n, hn⟩ := hP N hNo hNn
  exact IsPGroup.of_card (n := n) hn

theorem isLocallyConstant_comp_subgroupMap (N : Subgroup F) [N.Normal] (hNo : IsOpen (N : Set F)) (V : Subgroup F)
    {M : Type} [Monoid M] (χ : V.map (QuotientGroup.mk' N) →* M) :
    IsLocallyConstant (χ.comp ((QuotientGroup.mk' N).subgroupMap V)) := by
  classical
  have : DiscreteTopology (F ⧸ N) := QuotientGroup.discreteTopology hNo
  have hq : IsLocallyConstant (fun v : V => (QuotientGroup.mk (v : F) : F ⧸ N)) :=
    (IsLocallyConstant.iff_continuous _).2 (QuotientGroup.continuous_mk.comp continuous_subtype_val)
  have he : (χ.comp ((QuotientGroup.mk' N).subgroupMap V) : V → M) =
      (fun q : F ⧸ N => if h : q ∈ V.map (QuotientGroup.mk' N) then χ ⟨q, h⟩ else χ 1) ∘
        (fun v : V => (QuotientGroup.mk (v : F) : F ⧸ N)) := by
    funext v
    have hv : (QuotientGroup.mk (v : F) : F ⧸ N) ∈ V.map (QuotientGroup.mk' N) :=
      ⟨v, v.2, rfl⟩
    simp only [Function.comp_apply, dif_pos hv]
    rfl
  rw [he]
  exact hq.comp _

theorem hom_subgroupMap_eq_one_of_mem_level_one (N : Subgroup F) [N.Normal] (hNo : IsOpen (N : Set F)) {V : Subgroup F}
    (hAb : HasAbelianisationCoordinates p V) {v : F} (hv : v ∈ NN p 1 V)
    (χ : V.map (QuotientGroup.mk' N) →* Multiplicative (ZMod (p ^ 1))) :
    χ ((QuotientGroup.mk' N).subgroupMap V ⟨v, hv.1⟩) = 1 :=
  hAb.2 1 (χ.comp ((QuotientGroup.mk' N).subgroupMap V)) (isLocallyConstant_comp_subgroupMap N hNo V χ) ⟨v, hv.1⟩ hv

theorem exists_open_normal_not_mem_closure {x y : F} (hy : y ∉ Cyc x) :
    ∃ N : Subgroup F, IsOpen (N : Set F) ∧ N.Normal ∧ y ∉ Subgroup.closure ({x} ∪ (N : Set F)) := by
  have hC : IsClosed ((Cyc x : Subgroup F) : Set F) := Subgroup.isClosed_topologicalClosure _
  have hU : IsOpen {u : F | y * u ∉ (Cyc x : Set F)} :=
    hC.isOpen_compl.preimage (continuous_const.mul continuous_id)
  have h1 : (1 : F) ∈ {u : F | y * u ∉ (Cyc x : Set F)} := by simpa using hy
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU h1
  have : H.toSubgroup.Normal := H.isNormal'
  refine ⟨H.toSubgroup, H.isOpen', H.isNormal', fun hm => ?_⟩
  obtain ⟨k, hk⟩ := AbsoluteGrothendieck.SecondMomentDistributions.MM.exists_zpow_mk_eq_of_mem_closure H.toSubgroup x hm
  have hmem : (x ^ k)⁻¹ * y ∈ H.toSubgroup := QuotientGroup.eq.1 (by simpa using hk)
  have hu : y⁻¹ * x ^ k ∈ H.toSubgroup := by
    have := H.toSubgroup.inv_mem hmem
    rwa [mul_inv_rev, inv_inv] at this
  apply hH hu
  show y * (y⁻¹ * x ^ k) ∈ (Cyc x : Set F)
  rw [mul_inv_cancel_left]
  exact Subgroup.le_topologicalClosure _ (Subgroup.zpow_mem_zpowers x k)

theorem cyc_le_closure_singleton_union (N : Subgroup F) (hNo : IsOpen (N : Set F)) (x : F) :
    Cyc x ≤ Subgroup.closure ({x} ∪ (N : Set F)) := by
  apply Subgroup.topologicalClosure_minimal
  · rw [Subgroup.zpowers_le]; exact Subgroup.subset_closure (Or.inl rfl)
  · exact Subgroup.isClosed_of_isOpen _ (isOpen_closure_singleton_union N hNo x)

theorem commutator_mem_of_mem_closure (N : Subgroup F) [N.Normal] {x g : F}
    (hg : g ∈ Subgroup.closure ({x} ∪ (N : Set F))) : g * x * g⁻¹ * x⁻¹ ∈ N := by
  obtain ⟨k, hk⟩ := AbsoluteGrothendieck.SecondMomentDistributions.MM.exists_zpow_mk_eq_of_mem_closure N x hg
  rw [← QuotientGroup.eq_one_iff]
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, ← hk]
  group

theorem eq_one_of_mem_open_normal {w : F}
    (hw : ∀ N : Subgroup F, IsOpen (N : Set F) → N.Normal → w ∈ N) : w = 1 := by
  by_contra h
  obtain ⟨N, hNo, hNn, hwN⟩ := exists_open_normal_not_mem_of_ne_one h
  exact hwN (hw N hNo hNn)

theorem mem_cyc_self₃ (x : F) : x ∈ Cyc x :=
  Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers x)

theorem cyc_le_cyc_iff_mem₂ {x y : F} : Cyc x ≤ Cyc y ↔ x ∈ Cyc y := by
  refine ⟨fun h => h (mem_cyc_self₃ x), fun h => ?_⟩
  apply Subgroup.topologicalClosure_minimal
  · rwa [Subgroup.zpowers_le]
  · exact Subgroup.isClosed_topologicalClosure _

theorem comm_of_mem_cyc {x z : F} (hz : z ∈ Cyc x) : z * x = x * z := by
  have hC : IsClosed ((Subgroup.centralizer ({x} : Set F) : Subgroup F) : Set F) := by
    have : ((Subgroup.centralizer ({x} : Set F) : Subgroup F) : Set F) = {g | x * g = g * x} := by
      ext g; simp [Subgroup.mem_centralizer_iff]
    rw [this]
    exact isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
  have hle : Cyc x ≤ Subgroup.centralizer ({x} : Set F) := by
    apply Subgroup.topologicalClosure_minimal _ _ hC
    rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_iff]
    intro h hh; rw [Set.mem_singleton_iff] at hh; rw [hh]
  have := (Subgroup.mem_centralizer_iff.1 (hle hz)) x rfl
  exact this.symm

theorem conj_mem_cyc_conj₄ {x y : F} (t : F) (hy : y ∈ Cyc x) : t * y * t⁻¹ ∈ Cyc (t * x * t⁻¹) := by
  let φ : F →* F := MonoidHom.mk' (fun g => t * g * t⁻¹) (by intro a b; group)
  have hφ : Continuous φ := (continuous_const.mul continuous_id).mul continuous_const
  have hle : Cyc x ≤ (Cyc (t * x * t⁻¹)).comap φ := by
    apply Subgroup.topologicalClosure_minimal
    · rw [Subgroup.zpowers_le, Subgroup.mem_comap]
      exact mem_cyc_self₃ _
    · exact (Subgroup.isClosed_topologicalClosure _).preimage hφ
  exact hle hy

theorem maxCyc_conj₂ {c : F} (t : F) (hc : MaxCyc c) : MaxCyc (t * c * t⁻¹) := by
  refine ⟨fun h => hc.1 ?_, fun e he => ?_⟩
  · calc c = t⁻¹ * (t * c * t⁻¹) * t := by group
      _ = 1 := by rw [h]; group
  · have h1 : t * c * t⁻¹ ∈ Cyc e := cyc_le_cyc_iff_mem₂.1 he
    have h2 := conj_mem_cyc_conj₄ t⁻¹ h1
    have h3 : c ∈ Cyc (t⁻¹ * e * t⁻¹⁻¹) := by
      have : t⁻¹ * (t * c * t⁻¹) * t⁻¹⁻¹ = c := by group
      rwa [this] at h2
    have h4 := hc.2 _ (cyc_le_cyc_iff_mem₂.2 h3)
    have h5 := conj_mem_cyc_conj₄ t (cyc_le_cyc_iff_mem₂.1 h4)
    have h6 : t * (t⁻¹ * e * t⁻¹⁻¹) * t⁻¹ = e := by group
    rw [h6] at h5
    exact cyc_le_cyc_iff_mem₂.2 h5

end Lev
end
end AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic
