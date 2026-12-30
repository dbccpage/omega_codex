import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.TowerTransport.Main

namespace AbsoluteGrothendieck.SurfaceGroupCrossedProduct.Tf
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
noncomputable section
variable {p : ℕ} [Fact p.Prime] {G G' : Subgroup (padicAbsGaloisGroup p)} {F F' : Type} [Group F] [Group F']

def intertwinesUpToInner (ρ : G → MulAut F) (ρ' : G' → MulAut F') (φ : F ≃* F') : Prop :=
  ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ (τ : G) (τ' : G'), (τ : padicAbsGaloisGroup p) ∈ U →
    (τ' : padicAbsGaloisGroup p) = τ → ∃ u : F', ∀ y : F, φ (ρ τ y) = u * ρ' τ' (φ y) * u⁻¹

theorem out_symm {ρ : G → MulAut F} {ρ' : G' → MulAut F'} {φ : F ≃* F'} (h : intertwinesUpToInner ρ ρ' φ) :
    intertwinesUpToInner ρ' ρ φ.symm := by
  obtain ⟨U, hU, h1⟩ := h
  refine ⟨U, hU, fun τ' τ ht he => ?_⟩
  obtain ⟨u, hu⟩ := h1 τ τ' (by rw [he]; exact ht) he.symm
  refine ⟨(φ.symm u)⁻¹, fun y => φ.injective ?_⟩
  rw [map_mul, map_mul, hu, inv_inv, map_inv, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply,
    MulEquiv.apply_symm_apply]
  group

variable [TopologicalSpace F] [TopologicalSpace F']
def intertwinesUpToInnerNearOne (ρ : G → MulAut F) (ρ' : G' → MulAut F') (φ : F ≃* F') : Prop :=
  ∀ N : Subgroup F', IsOpen (N : Set F') → ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
    ∀ τ : G, (τ : padicAbsGaloisGroup p) ∈ U → ∃ τ' : G', (τ' : padicAbsGaloisGroup p) = τ ∧
      ∃ u ∈ N, ∀ y : F, φ (ρ τ y) = u * ρ' τ' (φ y) * u⁻¹

theorem intertwinesUpToInnerNearOne_of_centerFree [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F'] {ρ : G → MulAut F} {ρ' : G' → MulAut F'}
    {φ : F ≃* F'} (hG : IsOpen (G : Set (padicAbsGaloisGroup p))) (hG' : IsOpen (G' : Set (padicAbsGaloisGroup p)))
    (c : Continuous fun q : G × F => ρ q.1 q.2) (c' : Continuous fun q : G' × F' => ρ' q.1 q.2)
    (o : ρ 1 = 1) (o' : ρ' 1 = 1) (c1 : Continuous φ) (z : ∀ f : F', (∀ y : F', f * y = y * f) → f = 1)
    (h : intertwinesUpToInner ρ ρ' φ) : intertwinesUpToInnerNearOne ρ ρ' φ := by
  obtain ⟨U, hU, h1⟩ := h
  intro N hN
  let H : Subgroup (padicAbsGaloisGroup p) := G ⊓ G'
  have hH : IsOpen (H : Set (padicAbsGaloisGroup p)) := hG.inter hG'
  let i1 : H → G := fun τ => ⟨τ.1, τ.2.1⟩
  let i2 : H → G' := fun τ => ⟨τ.1, τ.2.2⟩
  have k1 : Continuous i1 := continuous_subtype_val.subtype_mk _
  have k2 : Continuous i2 := continuous_subtype_val.subtype_mk _
  let C : Set (H × F') := {q | q.2 ∉ N} ∩ ⋂ y : F, {q | φ (ρ (i1 q.1) y) = q.2 * ρ' (i2 q.1) (φ y) * q.2⁻¹}
  have hC : IsClosed C := by
    refine IsClosed.inter (hN.isClosed_compl.preimage continuous_snd) (isClosed_iInter fun y => ?_)
    refine isClosed_eq (c1.comp (c.comp ((k1.comp continuous_fst).prodMk continuous_const))) ?_
    exact (continuous_snd.mul (c'.comp ((k2.comp continuous_fst).prodMk continuous_const))).mul continuous_snd.inv
  have hD : IsClosed (Prod.fst '' C) := isClosedMap_fst_of_compactSpace _ hC
  have hV : IsOpen (Subtype.val '' (Prod.fst '' C)ᶜ) := hH.isOpenEmbedding_subtypeVal.isOpenMap _ hD.isOpen_compl
  have h0 : (1 : H) ∉ Prod.fst '' C := by
    rintro ⟨⟨t, u⟩, ⟨a1, a2⟩, rfl⟩
    refine a1 ?_
    have e : u = 1 := z u fun y => by
      have k : φ (ρ 1 (φ.symm y)) = u * ρ' 1 (φ (φ.symm y)) * u⁻¹ := Set.mem_iInter.1 a2 (φ.symm y)
      rw [o, o', MulAut.one_apply, MulAut.one_apply, MulEquiv.apply_symm_apply] at k
      exact (eq_mul_inv_iff_mul_eq.1 k).symm
    show u ∈ N
    rw [e]; exact N.one_mem
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hV ⟨1, h0, rfl⟩
  refine ⟨U ⊓ W.toSubgroup, hU.inter W.isOpen, fun τ hτ => ?_⟩
  obtain ⟨t, ht, e⟩ := hW hτ.2
  obtain rfl : i1 t = τ := Subtype.ext e
  obtain ⟨u, hu⟩ := h1 (i1 t) (i2 t) hτ.1 rfl
  refine ⟨i2 t, rfl, u, ?_, hu⟩
  by_contra hn
  exact ht ⟨(t, u), ⟨hn, Set.mem_iInter.2 hu⟩, rfl⟩

structure outerActionIsoData (ρ : G → MulAut F) (ρ' : G' → MulAut F') (φ : F ≃* F') : Prop where
  c1 : Continuous φ
  c2 : Continuous φ.symm
  z1 : ∀ f : F, (∀ y : F, f * y = y * f) → f = 1
  z2 : ∀ f : F', (∀ y : F', f * y = y * f) → f = 1
  l1 : intertwinesUpToInnerNearOne ρ ρ' φ
  l2 : intertwinesUpToInnerNearOne ρ' ρ φ.symm

theorem outerActionIsoData_symm {ρ : G → MulAut F} {ρ' : G' → MulAut F'} {φ : F ≃* F'} (h : outerActionIsoData ρ ρ' φ) :
    outerActionIsoData ρ' ρ φ.symm := ⟨h.c2, h.c1, h.z2, h.z1, h.l2, h.l1⟩

end
end AbsoluteGrothendieck.SurfaceGroupCrossedProduct.Tf
