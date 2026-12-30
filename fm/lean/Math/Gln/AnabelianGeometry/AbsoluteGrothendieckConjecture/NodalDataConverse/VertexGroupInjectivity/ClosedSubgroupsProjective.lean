import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.ProPGroups.ProjectiveLifts
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.ProPGroups.FreeFinitelyGenerated
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.ProPGroups.MarkedSystems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.Main

namespace AbsoluteGrothendieck.NodalDataConverse.VertexGroupInjectivity
open AbsoluteGrothendieck.SecondMomentDistributions
open scoped Pointwise
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F]

omit [T2Space F] in
theorem exists_open_extension_of_locallyConstant_hom (G : Subgroup F) {Q : Type} [Group Q] (tb : G →* Q) (htb : IsLocallyConstant tb) :
    ∃ (U : Subgroup F) (h : G ≤ U) (ub : U →* Q), IsOpen (U : Set F) ∧ IsLocallyConstant ub ∧
      ∀ x : G, ub ⟨x, h x.2⟩ = tb x := by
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
  let uf : F → Q := fun u =>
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
  let ub : U →* Q := MonoidHom.mk' (fun u => uf u) fun u v => by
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
    rfl
  refine ⟨U, le_sup_left, ub, hUo, PuncturedLineInertia.ProPGroups.isLocallyConstant_of_open_le_ker ub (W.subgroupOf U)
    (hWo.preimage continuous_subtype_val) fun w hw => ?_, fun x => ?_⟩
  · have := hE 1 G.one_mem w hw
    rw [one_mul] at this
    exact this.trans (map_one tb)
  · have := hE x x.2 1 W.one_mem
    rw [mul_one] at this
    exact this

theorem projective_subgroup_of_freeProP (hP : ProP p F) (hF : IsFreeProP p (⊤ : Subgroup F)) (G : Subgroup F) : PuncturedLineInertia.Proj p G := by
  intro P Q _ _ q hq t ht
  obtain ⟨hf, hp, hs, -, -⟩ := hq
  obtain ⟨U, h, ub, hU, hl, he⟩ := exists_open_extension_of_locallyConstant_hom G t ht
  obtain ⟨m, a, ha⟩ := OpenSubgroupsFreeSurfaceProP.Final.schreierFreeProP_holds p F hP hF U hU
  have : Finite Q := Finite.of_surjective q hs
  obtain ⟨s, ⟨hs1, hs2⟩, -⟩ := ha P hp fun i => Function.surjInv hs (ub (a i))
  have e := (ha Q (hp.of_surjective q hs) fun i => ub (a i)).unique (y₁ := q.comp s) (y₂ := ub)
    ⟨hs1.comp q, fun i => by rw [MonoidHom.comp_apply, hs2, Function.surjInv_eq hs]⟩ ⟨hl, fun _ => rfl⟩
  refine ⟨s.comp (Subgroup.inclusion h), hs1.comp_continuous (continuous_subtype_val.subtype_mk _), fun y => ?_⟩
  rw [← he y, ← e]
  rfl

end
end AbsoluteGrothendieck.NodalDataConverse.VertexGroupInjectivity
