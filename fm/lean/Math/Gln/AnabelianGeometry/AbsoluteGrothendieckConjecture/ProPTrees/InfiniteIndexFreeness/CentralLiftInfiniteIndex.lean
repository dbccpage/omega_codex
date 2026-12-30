import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.InfiniteIndexFreeness.CentralLiftProperSubgroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.InfiniteIndexFreeness.FrattiniSeries
namespace AbsoluteGrothendieck.ProPTreeDecomposition.FreeFundamentalGroup
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.KX AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SharpEdgeCount
open scoped Pointwise
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F]

theorem proP_subgroup (hP : ProP p F) (H : Subgroup F) : ProP p H := by
  intro N hNo hNn
  obtain ⟨O, hO, hON⟩ := isOpen_induced_iff.1 hNo
  have h1 : (1 : F) ∈ O := by
    have : (1 : H) ∈ Subtype.val ⁻¹' O := by rw [hON]; exact N.one_mem
    exact this
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO h1
  have hle : W.toSubgroup.comap H.subtype ≤ N := by
    intro x hx
    have : x ∈ Subtype.val ⁻¹' O := hW hx
    rw [hON] at this
    exact this
  have : W.toSubgroup.Normal := W.isNormal'
  obtain ⟨n, hn⟩ := hP W.toSubgroup W.isOpen' W.isNormal'
  have hd1 : N.index ∣ (W.toSubgroup.comap H.subtype).index := Subgroup.index_dvd_of_le hle
  have hd2 : (W.toSubgroup.comap H.subtype).index ∣ W.toSubgroup.index := by
    rw [Subgroup.index_comap]
    exact Subgroup.relIndex_dvd_index_of_normal _ _
  rw [hn] at hd2
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).1 (hd1.trans hd2)
  exact ⟨m, hm⟩
end

theorem fr_surfTop {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    {U : Subgroup F} {g : ℕ} {a b : Fin g → U} (hS : SurfSys p U g a b) :
    SurfSys p (⊤ : Subgroup U) g (fun i => ⟨a i, trivial⟩) (fun i => ⟨b i, trivial⟩) := by
  refine ⟨hS.1, ?_, ?_⟩
  · apply (⊤ : Subgroup U).subtype_injective
    rw [map_list_prod, List.map_ofFn, map_one]
    exact hS.2.1
  · intro P _ _ hPp α β hrel
    obtain ⟨t, ⟨htl, hta, htb⟩, htu⟩ := hS.2.2 P hPp α β hrel
    refine ⟨t.comp (⊤ : Subgroup U).subtype,
      ⟨htl.comp_continuous continuous_subtype_val, hta, htb⟩, ?_⟩
    rintro t' ⟨ht'l, ht'a, ht'b⟩
    have hc : Continuous fun z : U => (⟨z, trivial⟩ : (⊤ : Subgroup U)) :=
      continuous_id.subtype_mk _
    have e : t'.comp (Subgroup.topEquiv (G := U)).symm.toMonoidHom = t :=
      htu _ ⟨ht'l.comp_continuous hc, ht'a, ht'b⟩
    ext z
    have hz := DFunLike.congr_fun e (z : U)
    have hz' : (Subgroup.topEquiv (G := U)).symm (z : U) = z := Subtype.ext rfl
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hz'] at hz
    exact hz

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F]

theorem exists_central_lift_of_infinite_index {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)} (hP : ProP p F) (hS : SurfSys p ⊤ g a b)
    (G : Subgroup F) (hGc : IsClosed (G : Set F)) (hGo : ¬ IsOpen (G : Set F))
    {P : Type} [Group P] [Finite P] (hPp : IsPGroup p P) (z : P) (hz : ∀ q : P, q * z = z * q)
    (hzp : z ^ p = 1) [(Subgroup.zpowers z).Normal]
    (tb : G →* P ⧸ Subgroup.zpowers z) (htb : IsLocallyConstant tb) :
    ∃ t : G →* P, IsLocallyConstant t ∧
      ∀ x, ((t x : P) : P ⧸ Subgroup.zpowers z) = tb x := by
  classical
  obtain ⟨O, hO, hON⟩ := isOpen_induced_iff.1 (htb.isOpen_fiber 1)
  have h1 : (1 : F) ∈ O := by
    have : (1 : G) ∈ Subtype.val ⁻¹' O := by rw [hON]; exact map_one tb
    exact this
  obtain ⟨Wn, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO h1
  have hWo : IsOpen (Wn.toSubgroup : Set F) := Wn.isOpen'
  have hWn : Wn.toSubgroup.Normal := Wn.isNormal'
  have hGW : ∀ x (hx : x ∈ G), x ∈ Wn.toSubgroup → tb ⟨x, hx⟩ = 1 := by
    intro x hx hxW
    have : (⟨x, hx⟩ : G) ∈ Subtype.val ⁻¹' O := hW hxW
    rw [hON] at this
    exact this
  let W := Wn.toSubgroup
  let U := G ⊔ W
  have hUo : IsOpen (U : Set F) := Subgroup.isOpen_mono le_sup_right hWo
  have hmemU : ∀ u ∈ U, ∃ x, ∃ _ : x ∈ G, ∃ w ∈ W, x * w = u := by
    intro u hu
    have : u ∈ ((G : Set F) * (W : Set F)) := by
      rw [← Subgroup.mul_normal]; exact hu
    obtain ⟨x, hx, w, hw, hxw⟩ := Set.mem_mul.1 this
    exact ⟨x, hx, w, hw, hxw⟩
  let uf : F → P ⧸ Subgroup.zpowers z := fun u =>
    if h : ∃ x, ∃ _ : x ∈ G, ∃ w ∈ W, x * w = u then tb ⟨h.choose, h.choose_spec.1⟩ else 1
  have hE : ∀ x (hx : x ∈ G) w, w ∈ W → uf (x * w) = tb ⟨x, hx⟩ := by
    intro x hx w hw
    have h : ∃ x', ∃ _ : x' ∈ G, ∃ w' ∈ W, x' * w' = x * w := ⟨x, hx, w, hw, rfl⟩
    simp only [uf, dif_pos h]
    obtain ⟨hx', w', hw', he⟩ := h.choose_spec
    have hm : x⁻¹ * h.choose ∈ G := G.mul_mem (G.inv_mem hx) hx'
    have hmW : x⁻¹ * h.choose ∈ W := by
      have e : x⁻¹ * h.choose = w * w'⁻¹ := by
        calc x⁻¹ * h.choose = x⁻¹ * (h.choose * w') * w'⁻¹ := by group
          _ = w * w'⁻¹ := by rw [he]; group
      rw [e]; exact W.mul_mem hw (W.inv_mem hw')
    have e2 : (⟨h.choose, hx'⟩ : G) = ⟨x, hx⟩ * ⟨x⁻¹ * h.choose, hm⟩ := Subtype.ext (by simp)
    rw [e2, map_mul, hGW _ hm hmW, mul_one]
  let ub : U →* P ⧸ Subgroup.zpowers z :=
    { toFun := fun u => uf u
      map_one' := by
        have := hE 1 G.one_mem 1 W.one_mem
        rw [mul_one] at this
        show uf 1 = 1
        rw [this]
        exact map_one tb
      map_mul' := fun u v => by
        obtain ⟨x, hx, w, hw, hxw⟩ := hmemU u u.2
        obtain ⟨x2, hx2, w2, hw2, hxw2⟩ := hmemU v v.2
        have e : (u : F) * v = (x * x2) * (x2⁻¹ * w * x2 * w2) := by
          rw [← hxw, ← hxw2]; group
        have hw3 : x2⁻¹ * w * x2 * w2 ∈ W := by
          refine W.mul_mem ?_ hw2
          have := hWn.conj_mem w hw x2⁻¹
          rw [inv_inv] at this
          exact this
        show uf ((u : F) * v) = uf u * uf v
        rw [e, hE _ (G.mul_mem hx hx2) _ hw3, ← hxw, ← hxw2, hE _ hx _ hw, hE _ hx2 _ hw2,
          ← map_mul]
        rfl }
  have hub : IsLocallyConstant ub := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro u0
    have hc : Continuous (fun u : U => (u0 : F)⁻¹ * u) :=
      continuous_const.mul continuous_subtype_val
    have hm : (u0 : F)⁻¹ * u0 ∈ (W : Set F) := by rw [inv_mul_cancel]; exact W.one_mem
    filter_upwards [hc.continuousAt.preimage_mem_nhds (hWo.mem_nhds hm)] with u hu
    obtain ⟨x, hx, w, hw, hxw⟩ := hmemU u0 u0.2
    have e : (u : F) = x * (w * ((u0 : F)⁻¹ * u)) := by rw [← mul_assoc, hxw]; group
    show uf u = uf u0
    rw [e, hE _ hx _ (W.mul_mem hw hu), ← hxw, hE _ hx _ hw]
  have hUc : IsClosed (U : Set F) := Subgroup.isClosed_of_isOpen U hUo
  have : CompactSpace U := isCompact_iff_compactSpace.1 hUc.isCompact
  have hPU : ProP p U := proP_subgroup p hP U
  obtain ⟨g', a', b', hS'⟩ := fr_surf p hP hS U hUo
  have hS'' := fr_surfTop p hS'
  let G' : Subgroup U := G.comap U.subtype
  have hG'c : IsClosed (G' : Set U) := hGc.preimage continuous_subtype_val
  have hy : ∃ y ∈ U, y ∉ G := by
    by_contra h
    push Not at h
    exact hGo (Subgroup.isOpen_mono (fun w hw => h w (le_sup_right (a := G) hw)) hWo)
  obtain ⟨y, hyU, hyG⟩ := hy
  have hy' : (⟨y, hyU⟩ : U) ∉ G' := hyG
  obtain ⟨φ, hφm, hφl, hφt⟩ := exists_central_lift_on_proper_subgroup p hPU hS'' G' hG'c hy' hPp z hz hzp ub hub
  have hGU : ∀ x ∈ G, x ∈ U := fun x hx => le_sup_left (b := W) hx
  have hφ1 : φ 1 = 1 := by
    have := hφm 1 G'.one_mem 1 G'.one_mem
    rw [mul_one] at this
    exact (mul_eq_left.1 this.symm)
  let t : G →* P :=
    { toFun := fun x => φ ⟨x, hGU x x.2⟩
      map_one' := hφ1
      map_mul' := fun x w => hφm ⟨x, hGU x x.2⟩ x.2 ⟨w, hGU w w.2⟩ w.2 }
  refine ⟨t, ?_, fun x => ?_⟩
  · have hc : Continuous (fun x : G => (⟨⟨x, hGU x x.2⟩, x.2⟩ : G')) :=
      ((continuous_subtype_val.subtype_mk _).subtype_mk _)
    exact hφl.comp_continuous hc
  · show ((φ ⟨x, hGU x x.2⟩ : P) : P ⧸ Subgroup.zpowers z) = tb x
    rw [hφt]
    show uf x = tb x
    have := hE x x.2 1 W.one_mem
    rw [mul_one] at this
    exact this
end
end
end AbsoluteGrothendieck.ProPTreeDecomposition.FreeFundamentalGroup
