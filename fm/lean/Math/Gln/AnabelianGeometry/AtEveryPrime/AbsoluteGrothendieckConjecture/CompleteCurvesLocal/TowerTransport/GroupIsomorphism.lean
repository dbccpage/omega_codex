import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.TowerTransport.GroupIsomorphism
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.SurfaceGroupTowers.Forms

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.Tr
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers
variable {p : ℕ} [Fact p.Prime] {X X' : BaseAtEveryPrime p} {A : ArithAtEveryPrime X} {A' : ArithAtEveryPrime X'}

def RelAtEveryPrime (σ : padicAbsGaloisGroup p) (φ : X.F ≃* X'.F) (e : ArithSemidirectProductAtEveryPrime A) (e' : ArithSemidirectProductAtEveryPrime A') : Prop :=
  ((e'.right : A'.G1) : padicAbsGaloisGroup p) = σ * (e.right : A.G1) * σ⁻¹ ∧
  ∀ y : X.F, φ (e.left * A.ρ1 e.right y * e.left⁻¹) = e'.left * A'.ρ1 e'.right (φ y) * e'.left⁻¹

end AbsoluteGrothendieck.ClosedSurfaceTowers.Tr

section

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.Tr
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X X' : BaseAtEveryPrime p} {A : ArithAtEveryPrime X} {A' : ArithAtEveryPrime X'} {σ : padicAbsGaloisGroup p} {φ : X.F ≃* X'.F}

theorem semidirectAction_mul_apply_atEveryPrime (e f : ArithSemidirectProductAtEveryPrime A) (y : X.F) : omKAtEveryPrime A (e * f) y = omKAtEveryPrime A e (omKAtEveryPrime A f y) := by
  apply semidirect_inl_injective₂_atEveryPrime A
  rw [← conj_inl_eq_inl_kernelConjEquiv₂_atEveryPrime, ← conj_inl_eq_inl_kernelConjEquiv₂_atEveryPrime, ← conj_inl_eq_inl_kernelConjEquiv₂_atEveryPrime]; group

theorem semidirectAction_inl_apply_atEveryPrime (d y : X.F) : omKAtEveryPrime A (SemidirectProduct.inl d) y = d * y * d⁻¹ := by
  rw [kernelConjEquiv_apply₂_atEveryPrime]; simp

theorem partnerRel_iff_atEveryPrime (e : ArithSemidirectProductAtEveryPrime A) (e' : ArithSemidirectProductAtEveryPrime A') : RelAtEveryPrime σ φ e e' ↔
    omSAtEveryPrime e' = σ * omSAtEveryPrime e * σ⁻¹ ∧ ∀ y, φ (omKAtEveryPrime A e y) = omKAtEveryPrime A' e' (φ y) := Iff.rfl

theorem partnerRel_inl_atEveryPrime (d : X.F) : RelAtEveryPrime (A := A) (A' := A') σ φ (SemidirectProduct.inl d) (SemidirectProduct.inl (φ d)) := by
  rw [partnerRel_iff_atEveryPrime]
  refine ⟨by simp [omSAtEveryPrime], fun y => ?_⟩
  rw [semidirectAction_inl_apply_atEveryPrime, semidirectAction_inl_apply_atEveryPrime, map_mul, map_mul, map_inv]

theorem towerTransport_rel_one_atEveryPrime : RelAtEveryPrime (A := A) (A' := A') σ φ 1 1 := by
  have h := partnerRel_inl_atEveryPrime (A := A) (A' := A') (σ := σ) (φ := φ) 1
  rwa [map_one φ, map_one, map_one] at h

theorem partnerRel_mul_atEveryPrime {e f : ArithSemidirectProductAtEveryPrime A} {e' f' : ArithSemidirectProductAtEveryPrime A'} (he : RelAtEveryPrime σ φ e e') (hf : RelAtEveryPrime σ φ f f') :
    RelAtEveryPrime σ φ (e * f) (e' * f') := by
  rw [partnerRel_iff_atEveryPrime] at he hf ⊢
  refine ⟨?_, fun y => by rw [semidirectAction_mul_apply_atEveryPrime, semidirectAction_mul_apply_atEveryPrime, he.2, hf.2]⟩
  have a1 : omSAtEveryPrime (e' * f') = omSAtEveryPrime e' * omSAtEveryPrime f' := by simp [omSAtEveryPrime]
  have a2 : omSAtEveryPrime (e * f) = omSAtEveryPrime e * omSAtEveryPrime f := by simp [omSAtEveryPrime]
  rw [a1, a2, he.1, hf.1]; group

theorem partnerRel_inv_atEveryPrime {e : ArithSemidirectProductAtEveryPrime A} {e' : ArithSemidirectProductAtEveryPrime A'} (he : RelAtEveryPrime σ φ e e') : RelAtEveryPrime σ φ e⁻¹ e'⁻¹ := by
  rw [partnerRel_iff_atEveryPrime] at he ⊢
  refine ⟨by rw [galoisComponent_inv_atEveryPrime, galoisComponent_inv_atEveryPrime, he.1]; group, fun y => ?_⟩
  rw [semidirectAction_inv_apply_atEveryPrime, semidirectAction_inv_apply_atEveryPrime]
  apply (omKAtEveryPrime A' e').injective
  rw [← he.2, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

theorem partnerRel_symm_atEveryPrime {e : ArithSemidirectProductAtEveryPrime A} {e' : ArithSemidirectProductAtEveryPrime A'} (he : RelAtEveryPrime σ φ e e') : RelAtEveryPrime σ⁻¹ φ.symm e' e := by
  rw [partnerRel_iff_atEveryPrime] at he ⊢
  refine ⟨by rw [he.1]; group, fun y => ?_⟩
  apply φ.injective
  rw [he.2, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

theorem partnerRel_of_symm_atEveryPrime {e : ArithSemidirectProductAtEveryPrime A} {e' : ArithSemidirectProductAtEveryPrime A'} (he : RelAtEveryPrime σ⁻¹ φ.symm e' e) : RelAtEveryPrime σ φ e e' := by
  have h := partnerRel_symm_atEveryPrime he
  rwa [inv_inv, MulEquiv.symm_symm] at h

theorem partnerRel_right_unique_atEveryPrime (hc : ∀ f : X'.F, (∀ y, f * y = y * f) → f = 1) {e : ArithSemidirectProductAtEveryPrime A} {e1 e2 : ArithSemidirectProductAtEveryPrime A'}
    (h1 : RelAtEveryPrime σ φ e e1) (h2 : RelAtEveryPrime σ φ e e2) : e1 = e2 := by
  have hr : e1.right = e2.right := Subtype.ext (h1.1.trans h2.1.symm)
  refine SemidirectProduct.ext ?_ hr
  have h3 : e2.left⁻¹ * e1.left = 1 := by
    refine hc _ fun y => ?_
    have k := (h1.2 (φ.symm (A'.ρ1 e2.right⁻¹ y))).symm.trans (h2.2 _)
    rw [hr, MulEquiv.apply_symm_apply, galoisAction_apply_inv_self₂_atEveryPrime] at k
    calc e2.left⁻¹ * e1.left * y = e2.left⁻¹ * (e1.left * y * e1.left⁻¹) * e1.left := by group
      _ = y * (e2.left⁻¹ * e1.left) := by rw [k]; group
  exact (inv_mul_eq_one.1 h3).symm

def hasLocalPartnersAtEveryPrime (A : ArithAtEveryPrime X) (A' : ArithAtEveryPrime X') (σ : padicAbsGaloisGroup p) (φ : X.F ≃* X'.F) : Prop :=
  ∀ N : Subgroup X'.F, IsOpen (N : Set X'.F) → ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
    ∀ e : ArithSemidirectProductAtEveryPrime A, omSAtEveryPrime e ∈ U → ∃ e' : ArithSemidirectProductAtEveryPrime A', RelAtEveryPrime σ φ e e' ∧ (φ e.left)⁻¹ * e'.left ∈ N

structure towerTransportDataAtEveryPrime (A : ArithAtEveryPrime X) (A' : ArithAtEveryPrime X') (σ : padicAbsGaloisGroup p) (φ : X.F ≃* X'.F) : Prop where
  c1 : Continuous φ
  c2 : Continuous φ.symm
  z1 : ∀ f : X.F, (∀ y, f * y = y * f) → f = 1
  z2 : ∀ f : X'.F, (∀ y, f * y = y * f) → f = 1
  l1 : hasLocalPartnersAtEveryPrime A A' σ φ
  l2 : hasLocalPartnersAtEveryPrime A' A σ⁻¹ φ.symm

theorem partnerRel_left_unique_atEveryPrime (h : towerTransportDataAtEveryPrime A A' σ φ) {e1 e2 : ArithSemidirectProductAtEveryPrime A} {e' : ArithSemidirectProductAtEveryPrime A'}
    (h1 : RelAtEveryPrime σ φ e1 e') (h2 : RelAtEveryPrime σ φ e2 e') : e1 = e2 := partnerRel_right_unique_atEveryPrime h.z1 (partnerRel_symm_atEveryPrime h1) (partnerRel_symm_atEveryPrime h2)

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.Tr

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.Tr
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X X' : BaseAtEveryPrime p} {A : ArithAtEveryPrime X} {A' : ArithAtEveryPrime X'} {σ : padicAbsGaloisGroup p} {φ : X.F ≃* X'.F}

theorem galoisMorphism_symm_atEveryPrime (h : IsOpenOuterEquivariant p σ A.ρ1 A'.ρ1 φ) : IsOpenOuterEquivariant p σ⁻¹ A'.ρ1 A.ρ1 φ.symm := by
  obtain ⟨U, hU, h1⟩ := h
  refine ⟨U.comap (MulAut.conj σ⁻¹).toMonoidHom, isOpen_comap_conj_padicAbsGaloisGroup _ hU, fun τ' τ ht he => ?_⟩
  have ht2 : σ⁻¹ * (τ' : padicAbsGaloisGroup p) * σ⁻¹⁻¹ ∈ U := ht
  obtain ⟨u, hu⟩ := h1 τ τ' (by rw [he]; exact ht2) (by rw [he]; group)
  refine ⟨(φ.symm u)⁻¹, fun y => φ.injective ?_⟩
  rw [map_mul, map_mul, hu, inv_inv, map_inv, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply,
    MulEquiv.apply_symm_apply]
  group

theorem hasLocalPartners_of_galoisMorphism_atEveryPrime (hI : CurveSurfaceGroup.Inn_Cut) (c1 : Continuous φ) (c2 : Continuous φ.symm)
    (h : IsOpenOuterEquivariant p σ A.ρ1 A'.ρ1 φ) : hasLocalPartnersAtEveryPrime A A' σ φ := by
  obtain ⟨U, hU, h1⟩ := h
  intro N hN
  let H : Subgroup (padicAbsGaloisGroup p) := U ⊓ (A.G1 ⊓ A'.G1.comap (MulAut.conj σ).toMonoidHom)
  have hH : IsOpen (H : Set (padicAbsGaloisGroup p)) := hU.inter (A.G1_open.inter (isOpen_comap_conj_padicAbsGaloisGroup σ A'.G1_open))
  let i1 : H →* A.G1 := H.subtype.codRestrict A.G1 fun τ => τ.2.2.1
  let i2 : H →* A'.G1 := ((MulAut.conj σ).toMonoidHom.comp H.subtype).codRestrict A'.G1 fun τ => τ.2.2.2
  have k1 : Continuous i1 := continuous_subtype_val.subtype_mk _
  have k2 : Continuous i2 :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  let ra : H →* MulAut X'.F := A'.ρ1.comp i2
  let rb : H →* MulAut X'.F := (MulAut.congr φ).toMonoidHom.comp (A.ρ1.comp i1)
  have ca : Continuous fun q : H × X'.F => ra q.1 q.2 :=
    A'.cont.comp ((k2.comp continuous_fst).prodMk continuous_snd)
  have cb : Continuous fun q : H × X'.F => rb q.1 q.2 :=
    c1.comp (A.cont.comp ((k1.comp continuous_fst).prodMk (c2.comp continuous_snd)))
  obtain ⟨W, hW, hW1⟩ := hI H X'.F ra rb N ca cb (fun τ => by
    obtain ⟨u, hu⟩ := h1 (i1 τ) (i2 τ) τ.2.1 rfl
    refine ⟨u, fun y => ?_⟩
    have k := hu (φ.symm y)
    rw [MulEquiv.apply_symm_apply] at k
    exact k) hN
  refine ⟨W.map H.subtype, hH.isOpenMap_subtype_val _ hW, fun e he => ?_⟩
  obtain ⟨τ, hτ, ht⟩ := he
  obtain ⟨u, hu, hu1⟩ := hW1 τ hτ
  have e1 : e.right = i1 τ := Subtype.ext ht.symm
  refine ⟨⟨φ e.left * u, i2 τ⟩, ⟨?_, fun y => ?_⟩, by simpa using hu⟩
  · rw [e1]; rfl
  · have k : φ (A.ρ1 (i1 τ) (φ.symm (φ y))) = u * A'.ρ1 (i2 τ) (φ y) * u⁻¹ := hu1 (φ y)
    rw [MulEquiv.symm_apply_apply] at k
    show _ = φ e.left * u * A'.ρ1 (i2 τ) (φ y) * (φ e.left * u)⁻¹
    rw [map_mul, map_mul, map_inv, e1, k]
    group

theorem tr_cen_atEveryPrime (X : BaseAtEveryPrime p) (f : X.F) (hf : ∀ y, f * y = y * f) : f = 1 := by
  by_contra h1
  obtain ⟨-, c, hc, -⟩ := AbsoluteGrothendieck.DeterminantFactorization.surfaceSubgroupFirstProperty_holds p X.F ⟨X.hyp.1.2.2.1, Or.inl X.hyp.1.2.2.2.1⟩ f h1
  have hall : ∀ y, y ∈ Cyc c := fun y => hc ▸ Subgroup.mem_centralizer_singleton_iff.2 (hf y).symm
  have hg := X.hyp.2.1.1
  obtain ⟨l, hl, h2⟩ := AbsoluteGrothendieck.SecondMomentModules.Mod.exists_hom_dual_surfaceGenerators p X.hyp.2.1 ⟨0, by omega⟩
  obtain ⟨l', hl', h3⟩ := AbsoluteGrothendieck.SecondMomentModules.Mod.exists_hom_dual_surfaceGenerators p X.hyp.2.1 ⟨1, by omega⟩
  have hm : IsHom p ⊤ fun v => l c * l' v - l' c * l v :=
    ⟨(continuousOn_const.mul hl'.1).sub (continuousOn_const.mul hl.1), fun u hu v hv => by
      simp only [hl.2 u hu v hv, hl'.2 u hu v hv]; ring⟩
  have h4 := tr_kill hm (c := c) (by ring) (hall (AbsoluteGrothendieck.SecondMomentModules.Mod.surfaceGenerators X.α X.β ⟨1, by omega⟩))
  simp [h2, h3] at h4
  have h5 := tr_kill hl h4 (hall (AbsoluteGrothendieck.SecondMomentModules.Mod.surfaceGenerators X.α X.β ⟨0, by omega⟩))
  simp [h2] at h5

theorem towerTransportData_of_galoisMorphism_atEveryPrime (hI : CurveSurfaceGroup.Inn_Cut) (c1 : Continuous φ) (h : IsOpenOuterEquivariant p σ A.ρ1 A'.ρ1 φ) :
    towerTransportDataAtEveryPrime A A' σ φ := by
  have c2 : Continuous φ.symm := Continuous.continuous_symm_of_equiv_compact_to_t2 (f := φ.toEquiv) c1
  exact ⟨c1, c2, tr_cen_atEveryPrime X, tr_cen_atEveryPrime X', hasLocalPartners_of_galoisMorphism_atEveryPrime hI c1 c2 h,
    hasLocalPartners_of_galoisMorphism_atEveryPrime hI c2 c1 (galoisMorphism_symm_atEveryPrime h)⟩

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.Tr

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.Tr
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X X' : BaseAtEveryPrime p} {A : ArithAtEveryPrime X} {A' : ArithAtEveryPrime X'} {σ : padicAbsGaloisGroup p} {φ : X.F ≃* X'.F}
  (h : towerTransportDataAtEveryPrime A A' σ φ) (T : Pre0AtEveryPrime A)

def partnerSubgroupAtEveryPrime (_h : towerTransportDataAtEveryPrime A A' σ φ) (T : Pre0AtEveryPrime A) : Subgroup (ArithSemidirectProductAtEveryPrime A') where
  carrier := {e' | ∃ e ∈ T.E, RelAtEveryPrime σ φ e e'}
  one_mem' := ⟨1, T.E.one_mem, towerTransport_rel_one_atEveryPrime⟩
  mul_mem' := fun ⟨e, he, h1⟩ ⟨f, hf, h2⟩ => ⟨e * f, T.E.mul_mem he hf, partnerRel_mul_atEveryPrime h1 h2⟩
  inv_mem' := fun ⟨e, he, h1⟩ => ⟨e⁻¹, T.E.inv_mem he, partnerRel_inv_atEveryPrime h1⟩

def partnerChoiceAtEveryPrime (e' : partnerSubgroupAtEveryPrime h T) : T.E :=
  ⟨Exists.choose (p := fun e => e ∈ T.E ∧ RelAtEveryPrime σ φ e (e' : ArithSemidirectProductAtEveryPrime A')) e'.2,
    (Exists.choose_spec (p := fun e => e ∈ T.E ∧ RelAtEveryPrime σ φ e (e' : ArithSemidirectProductAtEveryPrime A')) e'.2).1⟩

theorem partnerChoice_rel_atEveryPrime (e' : partnerSubgroupAtEveryPrime h T) : RelAtEveryPrime σ φ (partnerChoiceAtEveryPrime h T e' : ArithSemidirectProductAtEveryPrime A) (e' : ArithSemidirectProductAtEveryPrime A') :=
  (Exists.choose_spec (p := fun e => e ∈ T.E ∧ RelAtEveryPrime σ φ e (e' : ArithSemidirectProductAtEveryPrime A')) e'.2).2

def partnerHomAtEveryPrime : partnerSubgroupAtEveryPrime h T →* T.E := MonoidHom.mk' (partnerChoiceAtEveryPrime h T) fun a b =>
  Subtype.ext (partnerRel_left_unique_atEveryPrime h (partnerChoice_rel_atEveryPrime h T (a * b)) (partnerRel_mul_atEveryPrime (partnerChoice_rel_atEveryPrime h T a) (partnerChoice_rel_atEveryPrime h T b)))

theorem partnerHom_rel_atEveryPrime (e' : partnerSubgroupAtEveryPrime h T) : RelAtEveryPrime σ φ (partnerHomAtEveryPrime h T e' : ArithSemidirectProductAtEveryPrime A) (e' : ArithSemidirectProductAtEveryPrime A') := partnerChoice_rel_atEveryPrime h T e'

theorem partnerHom_eq_atEveryPrime {e : ArithSemidirectProductAtEveryPrime A} {e' : partnerSubgroupAtEveryPrime h T} (he : RelAtEveryPrime σ φ e (e' : ArithSemidirectProductAtEveryPrime A')) : (partnerHomAtEveryPrime h T e' : ArithSemidirectProductAtEveryPrime A) = e :=
  partnerRel_left_unique_atEveryPrime h (partnerHom_rel_atEveryPrime h T e') he

theorem partnerHom_inj_atEveryPrime : Function.Injective (partnerHomAtEveryPrime h T) := fun a b hab =>
  Subtype.ext (partnerRel_right_unique_atEveryPrime h.z2 (partnerHom_rel_atEveryPrime h T a) (hab ▸ partnerHom_rel_atEveryPrime h T b))

theorem partnerRel_inl_symm_atEveryPrime (d : X'.F) :
    RelAtEveryPrime (A := A) (A' := A') σ φ (SemidirectProduct.inl (φ.symm d)) (SemidirectProduct.inl d) := by
  have k := partnerRel_inl_atEveryPrime (A := A) (A' := A') (σ := σ) (φ := φ) (φ.symm d)
  rwa [MulEquiv.apply_symm_apply] at k

theorem eq_inl_left_of_right_eq_one_atEveryPrime {e : ArithSemidirectProductAtEveryPrime A} (he : e.right = 1) : e = SemidirectProduct.inl e.left :=
  SemidirectProduct.ext rfl he

theorem partnerHom_inl_atEveryPrime (e' : partnerSubgroupAtEveryPrime h T) (he : (e' : ArithSemidirectProductAtEveryPrime A').right = 1) :
    (partnerHomAtEveryPrime h T e' : ArithSemidirectProductAtEveryPrime A) = SemidirectProduct.inl (φ.symm (e' : ArithSemidirectProductAtEveryPrime A').left) :=
  partnerHom_eq_atEveryPrime h T (by
    have k := partnerRel_inl_symm_atEveryPrime (A := A) (A' := A') (σ := σ) (φ := φ) (e' : ArithSemidirectProductAtEveryPrime A').left
    rwa [← eq_inl_left_of_right_eq_one_atEveryPrime he] at k)

theorem inl_mem_partnerSubgroup_iff_atEveryPrime (d : X'.F) :
    SemidirectProduct.inl d ∈ partnerSubgroupAtEveryPrime h T ↔ SemidirectProduct.inl (φ.symm d) ∈ T.E :=
  ⟨fun ⟨_, he, h1⟩ => partnerRel_left_unique_atEveryPrime h h1 (partnerRel_inl_symm_atEveryPrime d) ▸ he, fun hd => ⟨_, hd, partnerRel_inl_symm_atEveryPrime d⟩⟩

theorem exists_partnerHom_eq_of_right_eq_one_atEveryPrime (e : T.E) (he : (e : ArithSemidirectProductAtEveryPrime A).right = 1) :
    ∃ e' : partnerSubgroupAtEveryPrime h T, (e' : ArithSemidirectProductAtEveryPrime A').right = 1 ∧ partnerHomAtEveryPrime h T e' = e := by
  have k := partnerRel_inl_atEveryPrime (A := A) (A' := A') (σ := σ) (φ := φ) (e : ArithSemidirectProductAtEveryPrime A).left
  rw [← eq_inl_left_of_right_eq_one_atEveryPrime he] at k
  exact ⟨⟨_, e, e.2, k⟩, rfl, Subtype.ext (partnerHom_eq_atEveryPrime h T k)⟩

def transportActionAtEveryPrime : partnerSubgroupAtEveryPrime h T →* RingAut (TwistedConstantsFieldAtEveryPrime T σ⁻¹) := T.act.comp (partnerHomAtEveryPrime h T)

theorem transportAction_apply_atEveryPrime (e' : partnerSubgroupAtEveryPrime h T) (z : T.KK) : transportActionAtEveryPrime h T e' z = T.act (partnerHomAtEveryPrime h T e') z := rfl

theorem transportAction_algebraMap_const_atEveryPrime (e' : partnerSubgroupAtEveryPrime h T) (s : Qb p) :
    transportActionAtEveryPrime h T e' (algebraMap (Qb p) (TwistedConstantsFieldAtEveryPrime T σ⁻¹) s) =
      algebraMap (Qb p) (TwistedConstantsFieldAtEveryPrime T σ⁻¹) ((((e' : ArithSemidirectProductAtEveryPrime A').right : A'.G1) : padicAbsGaloisGroup p) s) := by
  rw [algebraMap_twistedConstantsField_const₂_atEveryPrime, algebraMap_twistedConstantsField_const₂_atEveryPrime, transportAction_apply_atEveryPrime, T.semi, (partnerHom_rel_atEveryPrime h T e').1]
  congr 1
  rw [← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply]
  congr 1
  group

theorem transportAction_algebraMap_ratFunc_atEveryPrime (e' : partnerSubgroupAtEveryPrime h T) (he : (e' : ArithSemidirectProductAtEveryPrime A').right = 1) (r : RatFunc (Qb p)) :
    transportActionAtEveryPrime h T e' (algebraMap (RatFunc (Qb p)) (TwistedConstantsFieldAtEveryPrime T σ⁻¹) r) =
      algebraMap (RatFunc (Qb p)) (TwistedConstantsFieldAtEveryPrime T σ⁻¹) r := by
  rw [algebraMap_twistedConstantsField_ratFunc₂_atEveryPrime, transportAction_apply_atEveryPrime]
  refine T.fixX _ ?_ _
  rw [partnerHom_inl_atEveryPrime h T e' he]; rfl

theorem isClosed_transport_geometricGroup_atEveryPrime : IsClosed {d : X'.F | SemidirectProduct.inl d ∈ partnerSubgroupAtEveryPrime h T} := by
  have k : {d : X'.F | SemidirectProduct.inl d ∈ partnerSubgroupAtEveryPrime h T} =
      φ.symm ⁻¹' {d : X.F | SemidirectProduct.inl d ∈ T.E} := Set.ext fun d => inl_mem_partnerSubgroup_iff_atEveryPrime h T d
  rw [k]
  exact T.D_closed.preimage h.c2

theorem transportAction_fixed_mem_span_atEveryPrime : ∃ B : Finset (TwistedConstantsFieldAtEveryPrime T σ⁻¹), ∀ z : TwistedConstantsFieldAtEveryPrime T σ⁻¹,
    (∀ e : partnerSubgroupAtEveryPrime h T, (e : ArithSemidirectProductAtEveryPrime A').right = 1 → transportActionAtEveryPrime h T e z = z) →
    z ∈ Submodule.span (RatFunc (Qb p)) (B : Set (TwistedConstantsFieldAtEveryPrime T σ⁻¹)) := by
  obtain ⟨B, hB⟩ := T.fin
  refine ⟨B, fun z hz => ?_⟩
  have h1 := hB z fun e he => by
    obtain ⟨e', k1, k2⟩ := exists_partnerHom_eq_of_right_eq_one_atEveryPrime h T e he
    rw [← k2]
    exact hz e' k1
  exact mem_span_twistedConstantsField₂_atEveryPrime T _ B z h1

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.Tr

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.Tr
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X X' : BaseAtEveryPrime p} {A : ArithAtEveryPrime X} {A' : ArithAtEveryPrime X'} {σ : padicAbsGaloisGroup p} {φ : X.F ≃* X'.F}
  (h : towerTransportDataAtEveryPrime A A' σ φ)

theorem transportAction_exists_open_stabilizer_atEveryPrime (T : Pre0AtEveryPrime A) (z : T.KK) : ∃ (N : Subgroup X'.F) (U : Subgroup (padicAbsGaloisGroup p)),
    IsOpen (N : Set X'.F) ∧ IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ e : partnerSubgroupAtEveryPrime h T, (e : ArithSemidirectProductAtEveryPrime A').left ∈ N →
      (((e : ArithSemidirectProductAtEveryPrime A').right : A'.G1) : padicAbsGaloisGroup p) ∈ U → transportActionAtEveryPrime h T e z = z := by
  obtain ⟨N, U, hN, hU, hz⟩ := T.cont z
  obtain ⟨W, hW, hW1⟩ := h.l2 N hN
  refine ⟨N.comap φ.symm.toMonoidHom, W ⊓ U.comap (MulAut.conj σ⁻¹).toMonoidHom, hN.preimage h.c2,
    hW.inter (isOpen_comap_conj_padicAbsGaloisGroup _ hU), fun e' h1 h2 => ?_⟩
  obtain ⟨e, k1, k2⟩ := hW1 e' h2.1
  have k3 := partnerHom_eq_atEveryPrime h T (partnerRel_of_symm_atEveryPrime k1)
  rw [transportAction_apply_atEveryPrime]
  refine hz _ ?_ ?_
  · have k4 : φ.symm (e' : ArithSemidirectProductAtEveryPrime A').left ∈ N := h1
    rw [k3]
    simpa using N.mul_mem k4 k2
  · rw [k3, k1.1]; exact h2.2

theorem partnerSubgroup_image_contains_open_atEveryPrime (T : Pre0AtEveryPrime A) (N : Subgroup X'.F) (hN : IsOpen (N : Set X'.F)) :
    ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
      ∀ τ ∈ U, ∃ e : partnerSubgroupAtEveryPrime h T, (e : ArithSemidirectProductAtEveryPrime A').left ∈ N ∧ (((e : ArithSemidirectProductAtEveryPrime A').right : A'.G1) : padicAbsGaloisGroup p) = τ := by
  obtain ⟨U, hU, hU1⟩ := T.img (N.comap φ.toMonoidHom) (hN.preimage h.c1)
  obtain ⟨W, hW, hW1⟩ := h.l1 N hN
  refine ⟨(U ⊓ W).comap (MulAut.conj σ⁻¹).toMonoidHom, isOpen_comap_conj_padicAbsGaloisGroup _ (hU.inter hW), fun τ hτ => ?_⟩
  have ht : σ⁻¹ * τ * σ⁻¹⁻¹ ∈ U ⊓ W := hτ
  obtain ⟨e, k1, k2⟩ := hU1 _ ht.1
  obtain ⟨e', k3, k4⟩ := hW1 e (by show (((e : ArithSemidirectProductAtEveryPrime A).right : A.G1) : padicAbsGaloisGroup p) ∈ W; rw [k2]; exact ht.2)
  refine ⟨⟨e', e, e.2, k3⟩, ?_, ?_⟩
  · have k5 : φ (e : ArithSemidirectProductAtEveryPrime A).left ∈ N := k1
    simpa using N.mul_mem k5 k4
  · show ((e'.right : A'.G1) : padicAbsGaloisGroup p) = τ
    rw [k3.1, k2]; group

def transportBarePretowerAtEveryPrime (T : Pre0AtEveryPrime A) : Pre0AtEveryPrime A' where
  KK := TwistedConstantsFieldAtEveryPrime T σ⁻¹
  iF := inferInstance
  iR := twistedField_algebra_ratFunc_atEveryPrime T _
  iK := omAlgQAtEveryPrime T _
  iT := twistedField_isScalarTower_atEveryPrime T _
  E := partnerSubgroupAtEveryPrime h T
  act := transportActionAtEveryPrime h T
  faith := T.faith.comp (partnerHom_inj_atEveryPrime h T)
  semi := transportAction_algebraMap_const_atEveryPrime h T
  cont := transportAction_exists_open_stabilizer_atEveryPrime h T
  img := partnerSubgroup_image_contains_open_atEveryPrime h T
  D_closed := isClosed_transport_geometricGroup_atEveryPrime h T
  fixX := transportAction_algebraMap_ratFunc_atEveryPrime h T
  fin := transportAction_fixed_mem_span_atEveryPrime h T

def placeToTwistedAtEveryPrime (T : Pre0AtEveryPrime A) (σ : padicAbsGaloisGroup p) (O : Place (Qb p) T.KK) : Place (Qb p) (TwistedConstantsFieldAtEveryPrime T σ⁻¹) :=
  ⟨O.1, fun _ => O.2.1 _, O.2.2⟩

def placeOfTwistedAtEveryPrime (T : Pre0AtEveryPrime A) (σ : padicAbsGaloisGroup p) (O : Place (Qb p) (TwistedConstantsFieldAtEveryPrime T σ⁻¹)) : Place (Qb p) T.KK :=
  ⟨O.1, fun c => by
    have k := O.2.1 (σ c)
    rw [show algebraMap (Qb p) (TwistedConstantsFieldAtEveryPrime T σ⁻¹) (σ c) = (algebraMap (Qb p) T.KK (σ⁻¹ (σ c)) : T.KK) from rfl,
      ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply] at k
    exact k, O.2.2⟩
variable (T : PreAtEveryPrime A)

theorem transportAction_ramified_place_conj_atEveryPrime : ∃ S : Finset (Place (Qb p) (TwistedConstantsFieldAtEveryPrime T.toPre0AtEveryPrime σ⁻¹)),
    ∀ (O : Place (Qb p) (TwistedConstantsFieldAtEveryPrime T.toPre0AtEveryPrime σ⁻¹)) (e : partnerSubgroupAtEveryPrime h T.toPre0AtEveryPrime), (e : ArithSemidirectProductAtEveryPrime A').right = 1 → e ≠ 1 →
    (∀ z, z ∈ O.1 ↔ transportActionAtEveryPrime h T.toPre0AtEveryPrime e z ∈ O.1) → ∃ O0 ∈ S, ∃ d : partnerSubgroupAtEveryPrime h T.toPre0AtEveryPrime,
      (d : ArithSemidirectProductAtEveryPrime A').right = 1 ∧ ∀ z, z ∈ O0.1 ↔ transportActionAtEveryPrime h T.toPre0AtEveryPrime d z ∈ O.1 := by
  classical
  obtain ⟨S, hS⟩ := T.ram
  refine ⟨S.image (placeToTwistedAtEveryPrime T.toPre0AtEveryPrime σ), fun O e he1 he2 he3 => ?_⟩
  have k1 : (partnerHomAtEveryPrime h T.toPre0AtEveryPrime e : ArithSemidirectProductAtEveryPrime A).right = 1 := by rw [partnerHom_inl_atEveryPrime h _ e he1]; rfl
  have k2 : partnerHomAtEveryPrime h T.toPre0AtEveryPrime e ≠ 1 := fun k => he2 (partnerHom_inj_atEveryPrime h _ (k.trans (map_one _).symm))
  obtain ⟨O0, hO0, d, hd1, hd2⟩ := hS (placeOfTwistedAtEveryPrime T.toPre0AtEveryPrime σ O) _ k1 k2 he3
  obtain ⟨d', k3, k4⟩ := exists_partnerHom_eq_of_right_eq_one_atEveryPrime h T.toPre0AtEveryPrime d hd1
  subst k4
  exact ⟨placeToTwistedAtEveryPrime T.toPre0AtEveryPrime σ O0, Finset.mem_image_of_mem _ hO0, d', k3, hd2⟩

theorem eq_one_of_transportAction_stabilizes_place_atEveryPrime (O : Place (Qb p) (TwistedConstantsFieldAtEveryPrime T.toPre0AtEveryPrime σ⁻¹)) (e : partnerSubgroupAtEveryPrime h T.toPre0AtEveryPrime) (he1 : (e : ArithSemidirectProductAtEveryPrime A').right = 1)
    (he3 : ∀ z, z ∈ O.1 ↔ transportActionAtEveryPrime h T.toPre0AtEveryPrime e z ∈ O.1) : e = 1 := by
  have k1 : (partnerHomAtEveryPrime h T.toPre0AtEveryPrime e : ArithSemidirectProductAtEveryPrime A).right = 1 := by rw [partnerHom_inl_atEveryPrime h _ e he1]; rfl
  exact partnerHom_inj_atEveryPrime h _ ((T.cusp (placeOfTwistedAtEveryPrime T.toPre0AtEveryPrime σ O) _ k1 he3).trans (map_one _).symm)

def transportPretowerAtEveryPrime : PreAtEveryPrime A' where
  toPre0AtEveryPrime := transportBarePretowerAtEveryPrime h T.toPre0AtEveryPrime
  ram := transportAction_ramified_place_conj_atEveryPrime h T
  cusp := eq_one_of_transportAction_stabilizes_place_atEveryPrime h T

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.Tr

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.Tr
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X X' : BaseAtEveryPrime p} {A : ArithAtEveryPrime X} {A' : ArithAtEveryPrime X'} {σ : padicAbsGaloisGroup p} {φ : X.F ≃* X'.F}

def transportCharacterRelAtEveryPrime (σ : padicAbsGaloisGroup p) (φ : X.F ≃* X'.F) (V : Subgroup X.F) (V' : Subgroup X'.F) (w : X.F → ℂ_[p])
    (w' : X'.F → ℂ_[p]) : Prop := ∀ v, (φ v ∈ V' ↔ v ∈ V) ∧ w' (φ v) = chi p σ * σ • w v
variable {V : Subgroup X.F} {V' : Subgroup X'.F} {w : X.F → ℂ_[p]} {w' : X'.F → ℂ_[p]}

theorem transportCharacterRel_mem_atEveryPrime (hr : transportCharacterRelAtEveryPrime σ φ V V' w w') (v : X'.F) : v ∈ V' ↔ φ.symm v ∈ V := by
  rw [← (hr _).1, MulEquiv.apply_symm_apply]

theorem transportCharacterRel_val_atEveryPrime (hr : transportCharacterRelAtEveryPrime σ φ V V' w w') (v : X'.F) : w' v = chi p σ * σ • w (φ.symm v) := by
  rw [← (hr _).2, MulEquiv.apply_symm_apply]

theorem transportCharacterRel_open_atEveryPrime (h : towerTransportDataAtEveryPrime A A' σ φ) (hr : transportCharacterRelAtEveryPrime σ φ V V' w w') (hV : IsOpen (V : Set X.F)) :
    IsOpen (V' : Set X'.F) := by
  have e : (V' : Set X'.F) = φ.symm ⁻¹' (V : Set X.F) := Set.ext (transportCharacterRel_mem_atEveryPrime hr)
  rw [e]
  exact hV.preimage h.c2

theorem mem_weightOneHoms_of_transportCharacterRel_atEveryPrime (h : towerTransportDataAtEveryPrime A A' σ φ) (hr : transportCharacterRelAtEveryPrime σ φ V V' w w') (hVo : IsOpen (V : Set X.F))
    (hw : w ∈ SurfaceWeightOneHomsAtEveryPrime A V) : w' ∈ SurfaceWeightOneHomsAtEveryPrime A' V' := by
  have hV' := transportCharacterRel_mem_atEveryPrime hr
  have hw' := transportCharacterRel_val_atEveryPrime hr
  obtain ⟨hc, ha, U, hU, hU1⟩ := hw
  refine ⟨?_, fun v1 h1 v2 h2 => ?_, ?_⟩
  · have hg : Continuous fun y : ℂ_[p] => chi p σ * σ • y := continuous_const.mul (galoisExtendCompletion_continuous σ)
    refine ContinuousOn.congr (f := fun v' => chi p σ * σ • w (φ.symm v')) ?_ fun v' _ => hw' v'
    exact hg.comp_continuousOn (hc.comp h.c2.continuousOn fun v' hv' => (hV' v').1 hv')
  · rw [hw', hw', hw', map_mul, ha _ ((hV' _).1 h1) _ ((hV' _).1 h2), absGalois_smul_add, mul_add]
  · obtain ⟨W, hW, hW1⟩ := h.l2 V hVo
    refine ⟨W ⊓ U.comap (MulAut.conj σ⁻¹).toMonoidHom, hW.inter (isOpen_comap_conj_padicAbsGaloisGroup _ hU), fun u hu v' hv' => ?_⟩
    obtain ⟨e, k1, k2⟩ := hW1 ⟨1, u⟩ hu.1
    have hj : e.left ∈ V := by simpa using k2
    have e2 : ((e.right : A.G1) : padicAbsGaloisGroup p) = σ⁻¹ * u * σ := k1.1.trans (by rw [inv_inv])
    have hu0 : ((e.right : A.G1) : padicAbsGaloisGroup p) ∈ U := by rw [k1.1]; exact hu.2
    obtain ⟨k3, k4⟩ := hU1 _ hu0 _ ((hV' v').1 hv')
    have key : φ.symm (A'.ρ1 u v') = e.left * A.ρ1 e.right (φ.symm v') * e.left⁻¹ := by
      rw [← k1.2 v']; simp
    refine ⟨?_, ?_⟩
    · rw [hV', key]; exact V.mul_mem (V.mul_mem hj k3) (V.inv_mem hj)
    · rw [hw', key, additive_hom_conj_eq₂_atEveryPrime V w ha _ _ hj k3, k4, hw', absGalois_smul_mul, absGalois_smul_chi, absGalois_smul_smul,
        absGalois_smul_mul, absGalois_smul_chi, absGalois_smul_smul, e2, chi_inv_mul_mul_conj,
        show σ * (σ⁻¹ * (u : padicAbsGaloisGroup p) * σ) = u * σ by group]
      ring

theorem isHom_comp_transport_atEveryPrime (c : Continuous φ) (hV : ∀ v, v ∈ V → φ v ∈ V') (l : X'.F → ℤ_[p])
    (hl : IsHom p V' l) : IsHom p V fun v => l (φ v) :=
  ⟨hl.1.comp c.continuousOn hV, fun x hx y hy => by
    simp only [map_mul]; exact hl.2 _ (hV x hx) _ (hV y hy)⟩
variable (h : towerTransportDataAtEveryPrime A A' σ φ) (T : PreAtEveryPrime A)

theorem transport_coordinate_atEveryPrime : ((transportPretowerAtEveryPrime h T).x : T.KK) = T.x := by
  show algebraMap (RatFunc (Qb p)) T.KK (ratFuncCoeffAutomorphism _ RatFunc.X) = _
  rw [ratFuncCoeffAutomorphism_X]
  rfl

theorem mem_transport_geometricGroup_atEveryPrime (d : X'.F) : d ∈ (transportPretowerAtEveryPrime h T).D ↔ φ.symm d ∈ T.D := inl_mem_partnerSubgroup_iff_atEveryPrime h T.toPre0AtEveryPrime d

theorem transport_act_symm_atEveryPrime (d : X'.F) (z : T.KK) : (transportPretowerAtEveryPrime h T).a d z = T.a (φ.symm d) z := by
  by_cases k : SemidirectProduct.inl d ∈ partnerSubgroupAtEveryPrime h T.toPre0AtEveryPrime
  · have k' := (inl_mem_partnerSubgroup_iff_atEveryPrime h T.toPre0AtEveryPrime d).1 k
    have e1 : partnerHomAtEveryPrime h T.toPre0AtEveryPrime ⟨_, k⟩ = ⟨_, k'⟩ := Subtype.ext (partnerHom_eq_atEveryPrime h _ (partnerRel_inl_symm_atEveryPrime d))
    exact (deckAction_of_inl_mem₂_atEveryPrime (T := transportBarePretowerAtEveryPrime h T.toPre0AtEveryPrime) k z).trans
      ((congrArg (fun e : T.E => T.act e z) e1).trans (deckAction_of_inl_mem₂_atEveryPrime k' z).symm)
  · exact (deckAction_of_inl_notMem₂_atEveryPrime (T := transportBarePretowerAtEveryPrime h T.toPre0AtEveryPrime) k z).trans
      (deckAction_of_inl_notMem₂_atEveryPrime (fun k' => k ((inl_mem_partnerSubgroup_iff_atEveryPrime h T.toPre0AtEveryPrime d).2 k')) z).symm

theorem transport_act_apply_atEveryPrime (d : X.F) (z : T.KK) : (transportPretowerAtEveryPrime h T).a (φ d) z = T.a d z :=
  (transport_act_symm_atEveryPrime h T (φ d) z).trans (congrArg (fun y => T.a y z) (MulEquiv.symm_apply_apply φ d))

theorem transport_algebraMap_atEveryPrime (s : Qb p) : algebraMap (Qb p) T.KK s = algebraMap (Qb p) (transportPretowerAtEveryPrime h T).KK (σ s) := by
  show _ = algebraMap (Qb p) T.KK (σ⁻¹ (σ s))
  rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.Tr

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.Tr
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X X' : BaseAtEveryPrime p} {A : ArithAtEveryPrime X} {A' : ArithAtEveryPrime X'} {σ : padicAbsGaloisGroup p} {φ : X.F ≃* X'.F}
  {V : Subgroup X.F} {V' : Subgroup X'.F} {w : X.F → ℂ_[p]} {w' : X'.F → ℂ_[p]}
  (h : towerTransportDataAtEveryPrime A A' σ φ) (T : PreAtEveryPrime A)

theorem form_transportPretower_of_form_atEveryPrime (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) (hr : transportCharacterRelAtEveryPrime σ φ V V' w w') (g : T.KK)
    (hg : T.IsDifferentialFormOf V w g) : (transportPretowerAtEveryPrime h T).IsDifferentialFormOf V' w' g := by
  obtain ⟨m, c, P, hP, hw, hD⟩ := hg
  have hV' := transportCharacterRel_mem_atEveryPrime hr
  refine ⟨m, fun i => chi p σ * σ • c i, fun v' => P (φ.symm v'),
    fun i => isHom_comp_transport_atEveryPrime h.c2 (fun v' hv' => (hV' v').1 hv') _ (hP i), fun v' hv' => ?_, ?_⟩
  · rw [form_chi_mul_smul, ← hw _ ((hV' v').1 hv'), transportCharacterRel_val_atEveryPrime hr]
  · exact logFormPullbackAt_single_transport (KK' := (transportPretowerAtEveryPrime h T).KK) (iF' := (transportPretowerAtEveryPrime h T).iF) (iK' := (transportPretowerAtEveryPrime h T).iK)
      hE hN σ (RingEquiv.refl T.KK) (transport_algebraMap_atEveryPrime h T) T.x (transportPretowerAtEveryPrime h T).x (transport_coordinate_atEveryPrime h T).symm T.a
      (transportPretowerAtEveryPrime h T).a (T.D ⊓ V) ((transportPretowerAtEveryPrime h T).D ⊓ V') φ.symm
      (fun d hd => ⟨(mem_transport_geometricGroup_atEveryPrime h T d).1 hd.1, (hV' d).1 hd.2⟩) (fun d z => transport_act_symm_atEveryPrime h T d z) c _
      (fun i => rfl) P _ (fun d => rfl) g g rfl hD

theorem tower_transportPretower_atEveryPrime (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) (hT : T.Tower) : (transportPretowerAtEveryPrime h T).Tower := by
  intro z
  obtain ⟨V, hV, hz⟩ := hT z
  let V' : Subgroup X'.F := V.comap φ.symm.toMonoidHom
  have hr : ∀ w : X.F → ℂ_[p], transportCharacterRelAtEveryPrime σ φ V V' w fun v' => chi p σ * σ • w (φ.symm v') :=
    fun w v => ⟨by
      show φ.symm (φ v) ∈ V ↔ v ∈ V
      rw [MulEquiv.symm_apply_apply], by
      show chi p σ * σ • w (φ.symm (φ v)) = _
      rw [MulEquiv.symm_apply_apply]⟩
  refine ⟨V', transportCharacterRel_open_atEveryPrime h (hr 0) hV, ?_⟩
  have hsub : ∀ g, g ∈ T.Frm V → g ∈ (transportPretowerAtEveryPrime h T).Frm V' := fun g ⟨w, hw, hg⟩ =>
    ⟨_, mem_weightOneHoms_of_transportCharacterRel_atEveryPrime h (hr w) hV hw, form_transportPretower_of_form_atEveryPrime h T hE hN (hr w) g hg⟩
  have h1 : z ∈ Subfield.closure (Set.range (algebraMap (Qb p) T.KK) ∪
      {y | ∃ g ∈ T.Frm V, ∃ g' ∈ T.Frm V, y = g / g'}) := by
    rw [← IntermediateField.adjoin_toSubfield]; exact hz
  show z ∈ (IntermediateField.adjoin (Qb p) _).toSubfield
  rw [IntermediateField.adjoin_toSubfield]
  refine Subfield.closure_mono (K := T.KK) ?_ h1
  rintro y (⟨s, rfl⟩ | ⟨g, hg, g', hg', rfl⟩)
  · exact Or.inl ⟨σ s, (transport_algebraMap_atEveryPrime h T s).symm⟩
  · exact Or.inr ⟨g, hsub g hg, g', hsub g' hg', rfl⟩

theorem op_transportPretower_atEveryPrime (hT : T.HasOpenGroup) : (transportPretowerAtEveryPrime h T).HasOpenGroup := by
  have e : ((transportPretowerAtEveryPrime h T).D : Set X'.F) = φ.symm ⁻¹' (T.D : Set X.F) := Set.ext fun d => mem_transport_geometricGroup_atEveryPrime h T d
  show IsOpen ((transportPretowerAtEveryPrime h T).D : Set X'.F)
  rw [e]
  exact IsOpen.preimage h.c2 hT

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.Tr

end
