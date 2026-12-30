import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.QuotientComparison.ActionOnPlaces
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Malnormality.CuspGroupsModKernel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CompactGroupGalois.ArtinTheorem

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.QuotientComparison
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality
noncomputable section

structure FixedFieldActionHypotheses (k : Type) [Field k] {F : Type} [Group F] (U : Subgroup F) {F1 : Type} [Group F1]
    [TopologicalSpace F1] (q : U →* F1) {KK : Type} [Field KK] [Algebra k KK] (ac : F →* RingAut KK)
    (af : F1 →* RingAut KK) {M1 : Type} [Field M1] [Algebra k M1] (j1 : M1 →ₐ[k] KK) : Prop where
  hk : ∀ (f : F) (c : k), ac f (algebraMap k KK c) = algebraMap k KK c
  hac : ∀ u : U, ac u = af (q u)
  hq : Function.Surjective q
  hN : ∀ f : F, ac f = 1 ↔ f ∈ QuotientKernel q
  hUn : U.Normal
  hF1 : Fix af j1
  hO1 : ∀ z : KK, IsOpen {f : F1 | af f z = z}

section
variable {k : Type} [Field k] {F : Type} [Group F] {U : Subgroup F} {F1 : Type} [Group F1]
  [TopologicalSpace F1] {q : U →* F1} {KK : Type} [Field KK] [Algebra k KK] {ac : F →* RingAut KK}
  {af : F1 →* RingAut KK} {M1 : Type} [Field M1] [Algebra k M1] {j1 : M1 →ₐ[k] KK}
  (H : FixedFieldActionHypotheses k U q ac af j1)
include H

omit H in
theorem fixedFieldEmbedding_injective : Function.Injective j1 := j1.toRingHom.injective

theorem cm_inv1 (f : F) (m : M1) : ∃ m' : M1, j1 m' = ac f (j1 m) := by
  refine (H.hF1 _).1 fun f1 => ?_
  obtain ⟨u, rfl⟩ := H.hq f1
  let w : U := ⟨f⁻¹ * u * f, by simpa using H.hUn.conj_mem u u.2 f⁻¹⟩
  have e : ac (w : F) (j1 m) = j1 m := by rw [H.hac]; exact (H.hF1 _).2 ⟨m, rfl⟩ _
  calc af (q u) (ac f (j1 m)) = ac (u : F) (ac f (j1 m)) := by rw [H.hac]
    _ = ac f (ac (w : F) (j1 m)) := by
        rw [← cm_mul, ← cm_mul]; congr 2; show (u : F) * f = f * (f⁻¹ * u * f); group
    _ = ac f (j1 m) := by rw [e]

def cm_hf (f : F) (m : M1) : M1 := (cm_inv1 H f m).choose

theorem cm_hf_spec (f : F) (m : M1) : j1 (cm_hf H f m) = ac f (j1 m) := (cm_inv1 H f m).choose_spec

def cm_Phi : F →* RingAut M1 where
  toFun f :=
    { toFun := cm_hf H f
      invFun := cm_hf H f⁻¹
      left_inv := fun m => fixedFieldEmbedding_injective (j1 := j1) (by rw [cm_hf_spec, cm_hf_spec, cm_inv_app])
      right_inv := fun m => fixedFieldEmbedding_injective (j1 := j1) (by rw [cm_hf_spec, cm_hf_spec, cm_app_inv])
      map_mul' := fun a b => fixedFieldEmbedding_injective (j1 := j1) (by rw [map_mul, cm_hf_spec, cm_hf_spec, cm_hf_spec, map_mul, map_mul])
      map_add' := fun a b => fixedFieldEmbedding_injective (j1 := j1) (by rw [map_add, cm_hf_spec, cm_hf_spec, cm_hf_spec, map_add, map_add]) }
  map_one' := RingEquiv.ext fun m => fixedFieldEmbedding_injective (j1 := j1) (by
    show j1 (cm_hf H 1 m) = j1 m
    rw [cm_hf_spec, cm_one])
  map_mul' := fun f g => RingEquiv.ext fun m => fixedFieldEmbedding_injective (j1 := j1) (by
    show j1 (cm_hf H (f * g) m) = j1 (cm_hf H f (cm_hf H g m))
    rw [cm_hf_spec, cm_hf_spec, cm_hf_spec, cm_mul])

theorem cm_Phi_spec (f : F) (m : M1) : j1 (cm_Phi H f m) = ac f (j1 m) := by
  show j1 (cm_hf H f m) = _; exact cm_hf_spec H f m

theorem cm_Phi_U (u : U) : cm_Phi H u = 1 := RingEquiv.ext fun m => fixedFieldEmbedding_injective (j1 := j1) (by
  show j1 (cm_Phi H u m) = j1 m
  rw [cm_Phi_spec, H.hac]; exact (H.hF1 _).2 ⟨m, rfl⟩ _)

theorem Phi_faith [IsTopologicalGroup F1] [CompactSpace F1] (f : F) (hf : cm_Phi H f = 1) : f ∈ U := by
  let _ : Algebra M1 KK := j1.toRingHom.toAlgebra
  have hfix : ∀ m : M1, ac f (algebraMap M1 KK m) = algebraMap M1 KK m := fun m => by
    show ac f (j1 m) = j1 m
    rw [← cm_Phi_spec H, hf]; rfl
  obtain ⟨f1, h1⟩ := AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois.exists_group_element_eq_algEquiv (M := M1) (af := af) H.hO1
    (fun z hz => by obtain ⟨m, hm⟩ := (H.hF1 z).1 hz; exact ⟨m, hm⟩)
    (fun f1 m => (H.hF1 _).2 ⟨m, rfl⟩ f1) (AlgEquiv.ofRingEquiv (f := ac f) hfix)
  obtain ⟨u, rfl⟩ := H.hq f1
  have hk : ac ((u : F)⁻¹ * f) = 1 := RingEquiv.ext fun z => by
    show ac ((u : F)⁻¹ * f) z = z
    rw [cm_mul, ← show af (q u) z = ac f z from h1 z, ← H.hac, cm_inv_app]
  have h2 : (u : F)⁻¹ * f ∈ U := quotientKernel_le ((H.hN _).1 hk)
  have e : f = u * ((u : F)⁻¹ * f) := by group
  rw [e]; exact mul_mem u.2 h2

theorem cm_ker_eq [IsTopologicalGroup F1] [CompactSpace F1] : (cm_Phi H).ker = U :=
  le_antisymm (fun f hf => Phi_faith H f (MonoidHom.mem_ker.1 hf))
    (fun u hu => MonoidHom.mem_ker.2 (cm_Phi_U H ⟨u, hu⟩))

theorem cm_card [IsTopologicalGroup F1] [CompactSpace F1] : Nat.card (cm_Phi H).range = U.index := by
  rw [← Subgroup.index_ker, cm_ker_eq]

theorem range_fixedFieldAction_fixes_algebraMap : ∀ h ∈ (cm_Phi H).range, ∀ s : k, h (algebraMap k M1 s) = algebraMap k M1 s := by
  rintro _ ⟨f, rfl⟩ s
  apply fixedFieldEmbedding_injective (j1 := j1)
  rw [cm_Phi_spec, AlgHom.commutes, H.hk]

end

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.QuotientComparison
