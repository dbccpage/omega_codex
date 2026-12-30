import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.SurfaceGroupTowers.Forms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.LocalEquivalence

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.Tr
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers
variable {p : ℕ} [Fact p.Prime] {X X' : Base p} {A : Arith X} {A' : Arith X'}
def Rel (σ : padicAbsGaloisGroup p) (φ : X.F ≃* X'.F) (e : ArithSemidirectProduct A) (e' : ArithSemidirectProduct A') : Prop :=
  ((e'.right : A'.G1) : padicAbsGaloisGroup p) = σ * (e.right : A.G1) * σ⁻¹ ∧
  ∀ y : X.F, φ (e.left * A.ρ1 e.right y * e.left⁻¹) = e'.left * A'.ρ1 e'.right (φ y) * e'.left⁻¹
export AbsoluteGrothendieck.ProPCurveIsomorphisms (IsOpenOuterEquivariant)
end AbsoluteGrothendieck.ClosedSurfaceTowers.Tr

section

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.Tr
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X X' : Base p} {A : Arith X} {A' : Arith X'} {σ : padicAbsGaloisGroup p} {φ : X.F ≃* X'.F}

theorem semidirectAction_mul_apply (e f : ArithSemidirectProduct A) (y : X.F) : omK A (e * f) y = omK A e (omK A f y) := by
  apply semidirect_inl_injective₂ A
  rw [← conj_inl_eq_inl_kernelConjEquiv₂, ← conj_inl_eq_inl_kernelConjEquiv₂, ← conj_inl_eq_inl_kernelConjEquiv₂]; group

theorem semidirectAction_inl_apply (d y : X.F) : omK A (SemidirectProduct.inl d) y = d * y * d⁻¹ := by
  rw [kernelConjEquiv_apply₂]; simp

theorem partnerRel_iff (e : ArithSemidirectProduct A) (e' : ArithSemidirectProduct A') : Rel σ φ e e' ↔
    omS e' = σ * omS e * σ⁻¹ ∧ ∀ y, φ (omK A e y) = omK A' e' (φ y) := Iff.rfl

theorem partnerRel_inl (d : X.F) : Rel (A := A) (A' := A') σ φ (SemidirectProduct.inl d) (SemidirectProduct.inl (φ d)) := by
  rw [partnerRel_iff]
  refine ⟨by simp [omS], fun y => ?_⟩
  rw [semidirectAction_inl_apply, semidirectAction_inl_apply, map_mul, map_mul, map_inv]

theorem towerTransport_rel_one : Rel (A := A) (A' := A') σ φ 1 1 := by
  have h := partnerRel_inl (A := A) (A' := A') (σ := σ) (φ := φ) 1
  rwa [map_one φ, map_one, map_one] at h

theorem partnerRel_mul {e f : ArithSemidirectProduct A} {e' f' : ArithSemidirectProduct A'} (he : Rel σ φ e e') (hf : Rel σ φ f f') :
    Rel σ φ (e * f) (e' * f') := by
  rw [partnerRel_iff] at he hf ⊢
  refine ⟨?_, fun y => by rw [semidirectAction_mul_apply, semidirectAction_mul_apply, he.2, hf.2]⟩
  have a1 : omS (e' * f') = omS e' * omS f' := by simp [omS]
  have a2 : omS (e * f) = omS e * omS f := by simp [omS]
  rw [a1, a2, he.1, hf.1]; group

theorem partnerRel_inv {e : ArithSemidirectProduct A} {e' : ArithSemidirectProduct A'} (he : Rel σ φ e e') : Rel σ φ e⁻¹ e'⁻¹ := by
  rw [partnerRel_iff] at he ⊢
  refine ⟨by rw [galoisComponent_inv, galoisComponent_inv, he.1]; group, fun y => ?_⟩
  rw [semidirectAction_inv_apply, semidirectAction_inv_apply]
  apply (omK A' e').injective
  rw [← he.2, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

theorem partnerRel_symm {e : ArithSemidirectProduct A} {e' : ArithSemidirectProduct A'} (he : Rel σ φ e e') : Rel σ⁻¹ φ.symm e' e := by
  rw [partnerRel_iff] at he ⊢
  refine ⟨by rw [he.1]; group, fun y => ?_⟩
  apply φ.injective
  rw [he.2, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

theorem partnerRel_of_symm {e : ArithSemidirectProduct A} {e' : ArithSemidirectProduct A'} (he : Rel σ⁻¹ φ.symm e' e) : Rel σ φ e e' := by
  have h := partnerRel_symm he
  rwa [inv_inv, MulEquiv.symm_symm] at h

theorem partnerRel_right_unique (hc : ∀ f : X'.F, (∀ y, f * y = y * f) → f = 1) {e : ArithSemidirectProduct A} {e1 e2 : ArithSemidirectProduct A'}
    (h1 : Rel σ φ e e1) (h2 : Rel σ φ e e2) : e1 = e2 := by
  have hr : e1.right = e2.right := Subtype.ext (h1.1.trans h2.1.symm)
  refine SemidirectProduct.ext ?_ hr
  have h3 : e2.left⁻¹ * e1.left = 1 := by
    refine hc _ fun y => ?_
    have k := (h1.2 (φ.symm (A'.ρ1 e2.right⁻¹ y))).symm.trans (h2.2 _)
    rw [hr, MulEquiv.apply_symm_apply, galoisAction_apply_inv_self₂] at k
    calc e2.left⁻¹ * e1.left * y = e2.left⁻¹ * (e1.left * y * e1.left⁻¹) * e1.left := by group
      _ = y * (e2.left⁻¹ * e1.left) := by rw [k]; group
  exact (inv_mul_eq_one.1 h3).symm

def hasLocalPartners (A : Arith X) (A' : Arith X') (σ : padicAbsGaloisGroup p) (φ : X.F ≃* X'.F) : Prop :=
  ∀ N : Subgroup X'.F, IsOpen (N : Set X'.F) → ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
    ∀ e : ArithSemidirectProduct A, omS e ∈ U → ∃ e' : ArithSemidirectProduct A', Rel σ φ e e' ∧ (φ e.left)⁻¹ * e'.left ∈ N

structure towerTransportData (A : Arith X) (A' : Arith X') (σ : padicAbsGaloisGroup p) (φ : X.F ≃* X'.F) : Prop where
  c1 : Continuous φ
  c2 : Continuous φ.symm
  z1 : ∀ f : X.F, (∀ y, f * y = y * f) → f = 1
  z2 : ∀ f : X'.F, (∀ y, f * y = y * f) → f = 1
  l1 : hasLocalPartners A A' σ φ
  l2 : hasLocalPartners A' A σ⁻¹ φ.symm

theorem towerTransportData_symm (h : towerTransportData A A' σ φ) : towerTransportData A' A σ⁻¹ φ.symm :=
  ⟨h.c2, h.c1, h.z2, h.z1, h.l2, by rw [inv_inv, MulEquiv.symm_symm]; exact h.l1⟩

theorem partnerRel_left_unique (h : towerTransportData A A' σ φ) {e1 e2 : ArithSemidirectProduct A} {e' : ArithSemidirectProduct A'}
    (h1 : Rel σ φ e1 e') (h2 : Rel σ φ e2 e') : e1 = e2 := partnerRel_right_unique h.z1 (partnerRel_symm h1) (partnerRel_symm h2)

theorem isOpen_comap_conj_padicAbsGaloisGroup (σ : padicAbsGaloisGroup p) {U : Subgroup (padicAbsGaloisGroup p)} (hU : IsOpen (U : Set (padicAbsGaloisGroup p))) :
    IsOpen ((U.comap (MulAut.conj σ).toMonoidHom : Subgroup (padicAbsGaloisGroup p)) : Set (padicAbsGaloisGroup p)) :=
  hU.preimage ((continuous_const.mul continuous_id).mul continuous_const)

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.Tr
end

section

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.Tr
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X X' : Base p} {A : Arith X} {A' : Arith X'} {σ : padicAbsGaloisGroup p} {φ : X.F ≃* X'.F}

theorem galoisMorphism_symm (h : IsOpenOuterEquivariant p σ A.ρ1 A'.ρ1 φ) : IsOpenOuterEquivariant p σ⁻¹ A'.ρ1 A.ρ1 φ.symm := by
  obtain ⟨U, hU, h1⟩ := h
  refine ⟨U.comap (MulAut.conj σ⁻¹).toMonoidHom, isOpen_comap_conj_padicAbsGaloisGroup _ hU, fun τ' τ ht he => ?_⟩
  have ht2 : σ⁻¹ * (τ' : padicAbsGaloisGroup p) * σ⁻¹⁻¹ ∈ U := ht
  obtain ⟨u, hu⟩ := h1 τ τ' (by rw [he]; exact ht2) (by rw [he]; group)
  refine ⟨(φ.symm u)⁻¹, fun y => φ.injective ?_⟩
  rw [map_mul, map_mul, hu, inv_inv, map_inv, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply,
    MulEquiv.apply_symm_apply]
  group

theorem hasLocalPartners_of_galoisMorphism (hI : CurveSurfaceGroup.Inn_Cut) (c1 : Continuous φ) (c2 : Continuous φ.symm)
    (h : IsOpenOuterEquivariant p σ A.ρ1 A'.ρ1 φ) : hasLocalPartners A A' σ φ := by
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

theorem tr_kill {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {l : F → ℤ_[p]} (hl : IsHom p ⊤ l)
    {c : F} (hc : l c = 0) {y : F} (hy : y ∈ Cyc c) : l y = 0 := by
  let L : F →* Multiplicative ℤ_[p] := MonoidHom.mk' (fun v => Multiplicative.ofAdd (l v)) fun u v => by
    rw [hl.2 u trivial v trivial, ofAdd_add]
  have h1 : Cyc c ≤ L.ker := Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 hc)
    (isClosed_eq (continuousOn_univ.1 hl.1) continuous_const : IsClosed {v : F | l v = 0})
  exact h1 hy

theorem tr_cen (X : Base p) (f : X.F) (hf : ∀ y, f * y = y * f) : f = 1 := by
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

theorem towerTransportData_of_galoisMorphism (hI : CurveSurfaceGroup.Inn_Cut) (c1 : Continuous φ) (h : IsOpenOuterEquivariant p σ A.ρ1 A'.ρ1 φ) :
    towerTransportData A A' σ φ := by
  have c2 : Continuous φ.symm := Continuous.continuous_symm_of_equiv_compact_to_t2 (f := φ.toEquiv) c1
  exact ⟨c1, c2, tr_cen X, tr_cen X', hasLocalPartners_of_galoisMorphism hI c1 c2 h,
    hasLocalPartners_of_galoisMorphism hI c2 c1 (galoisMorphism_symm h)⟩

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.Tr
end

section

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.Tr
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X X' : Base p} {A : Arith X} {A' : Arith X'} {σ : padicAbsGaloisGroup p} {φ : X.F ≃* X'.F}
  (h : towerTransportData A A' σ φ) (T : Pre0 A)

def partnerSubgroup (_h : towerTransportData A A' σ φ) (T : Pre0 A) : Subgroup (ArithSemidirectProduct A') where
  carrier := {e' | ∃ e ∈ T.E, Rel σ φ e e'}
  one_mem' := ⟨1, T.E.one_mem, towerTransport_rel_one⟩
  mul_mem' := fun ⟨e, he, h1⟩ ⟨f, hf, h2⟩ => ⟨e * f, T.E.mul_mem he hf, partnerRel_mul h1 h2⟩
  inv_mem' := fun ⟨e, he, h1⟩ => ⟨e⁻¹, T.E.inv_mem he, partnerRel_inv h1⟩

def partnerChoice (e' : partnerSubgroup h T) : T.E :=
  ⟨Exists.choose (p := fun e => e ∈ T.E ∧ Rel σ φ e (e' : ArithSemidirectProduct A')) e'.2,
    (Exists.choose_spec (p := fun e => e ∈ T.E ∧ Rel σ φ e (e' : ArithSemidirectProduct A')) e'.2).1⟩

theorem partnerChoice_rel (e' : partnerSubgroup h T) : Rel σ φ (partnerChoice h T e' : ArithSemidirectProduct A) (e' : ArithSemidirectProduct A') :=
  (Exists.choose_spec (p := fun e => e ∈ T.E ∧ Rel σ φ e (e' : ArithSemidirectProduct A')) e'.2).2

def partnerHom : partnerSubgroup h T →* T.E := MonoidHom.mk' (partnerChoice h T) fun a b =>
  Subtype.ext (partnerRel_left_unique h (partnerChoice_rel h T (a * b)) (partnerRel_mul (partnerChoice_rel h T a) (partnerChoice_rel h T b)))

theorem partnerHom_rel (e' : partnerSubgroup h T) : Rel σ φ (partnerHom h T e' : ArithSemidirectProduct A) (e' : ArithSemidirectProduct A') := partnerChoice_rel h T e'

theorem partnerHom_eq {e : ArithSemidirectProduct A} {e' : partnerSubgroup h T} (he : Rel σ φ e (e' : ArithSemidirectProduct A')) : (partnerHom h T e' : ArithSemidirectProduct A) = e :=
  partnerRel_left_unique h (partnerHom_rel h T e') he

theorem partnerHom_inj : Function.Injective (partnerHom h T) := fun a b hab =>
  Subtype.ext (partnerRel_right_unique h.z2 (partnerHom_rel h T a) (hab ▸ partnerHom_rel h T b))

theorem partnerRel_inl_symm (d : X'.F) :
    Rel (A := A) (A' := A') σ φ (SemidirectProduct.inl (φ.symm d)) (SemidirectProduct.inl d) := by
  have k := partnerRel_inl (A := A) (A' := A') (σ := σ) (φ := φ) (φ.symm d)
  rwa [MulEquiv.apply_symm_apply] at k

theorem eq_inl_left_of_right_eq_one {e : ArithSemidirectProduct A} (he : e.right = 1) : e = SemidirectProduct.inl e.left :=
  SemidirectProduct.ext rfl he

theorem partnerHom_inl (e' : partnerSubgroup h T) (he : (e' : ArithSemidirectProduct A').right = 1) :
    (partnerHom h T e' : ArithSemidirectProduct A) = SemidirectProduct.inl (φ.symm (e' : ArithSemidirectProduct A').left) :=
  partnerHom_eq h T (by
    have k := partnerRel_inl_symm (A := A) (A' := A') (σ := σ) (φ := φ) (e' : ArithSemidirectProduct A').left
    rwa [← eq_inl_left_of_right_eq_one he] at k)

theorem inl_mem_partnerSubgroup_iff (d : X'.F) :
    SemidirectProduct.inl d ∈ partnerSubgroup h T ↔ SemidirectProduct.inl (φ.symm d) ∈ T.E :=
  ⟨fun ⟨_, he, h1⟩ => partnerRel_left_unique h h1 (partnerRel_inl_symm d) ▸ he, fun hd => ⟨_, hd, partnerRel_inl_symm d⟩⟩

theorem exists_partnerHom_eq_of_right_eq_one (e : T.E) (he : (e : ArithSemidirectProduct A).right = 1) :
    ∃ e' : partnerSubgroup h T, (e' : ArithSemidirectProduct A').right = 1 ∧ partnerHom h T e' = e := by
  have k := partnerRel_inl (A := A) (A' := A') (σ := σ) (φ := φ) (e : ArithSemidirectProduct A).left
  rw [← eq_inl_left_of_right_eq_one he] at k
  exact ⟨⟨_, e, e.2, k⟩, rfl, Subtype.ext (partnerHom_eq h T k)⟩

def transportAction : partnerSubgroup h T →* RingAut (TwistedConstantsField T σ⁻¹) := T.act.comp (partnerHom h T)

theorem transportAction_apply (e' : partnerSubgroup h T) (z : T.KK) : transportAction h T e' z = T.act (partnerHom h T e') z := rfl

theorem transportAction_algebraMap_const (e' : partnerSubgroup h T) (s : Qb p) :
    transportAction h T e' (algebraMap (Qb p) (TwistedConstantsField T σ⁻¹) s) =
      algebraMap (Qb p) (TwistedConstantsField T σ⁻¹) ((((e' : ArithSemidirectProduct A').right : A'.G1) : padicAbsGaloisGroup p) s) := by
  rw [algebraMap_twistedConstantsField_const₂, algebraMap_twistedConstantsField_const₂, transportAction_apply, T.semi, (partnerHom_rel h T e').1]
  congr 1
  rw [← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply]
  congr 1
  group

theorem transportAction_algebraMap_ratFunc (e' : partnerSubgroup h T) (he : (e' : ArithSemidirectProduct A').right = 1) (r : RatFunc (Qb p)) :
    transportAction h T e' (algebraMap (RatFunc (Qb p)) (TwistedConstantsField T σ⁻¹) r) =
      algebraMap (RatFunc (Qb p)) (TwistedConstantsField T σ⁻¹) r := by
  rw [algebraMap_twistedConstantsField_ratFunc₂, transportAction_apply]
  refine T.fixX _ ?_ _
  rw [partnerHom_inl h T e' he]; rfl

theorem isClosed_transport_geometricGroup : IsClosed {d : X'.F | SemidirectProduct.inl d ∈ partnerSubgroup h T} := by
  have k : {d : X'.F | SemidirectProduct.inl d ∈ partnerSubgroup h T} =
      φ.symm ⁻¹' {d : X.F | SemidirectProduct.inl d ∈ T.E} := Set.ext fun d => inl_mem_partnerSubgroup_iff h T d
  rw [k]
  exact T.D_closed.preimage h.c2

theorem transportAction_fixed_mem_span : ∃ B : Finset (TwistedConstantsField T σ⁻¹), ∀ z : TwistedConstantsField T σ⁻¹,
    (∀ e : partnerSubgroup h T, (e : ArithSemidirectProduct A').right = 1 → transportAction h T e z = z) →
    z ∈ Submodule.span (RatFunc (Qb p)) (B : Set (TwistedConstantsField T σ⁻¹)) := by
  obtain ⟨B, hB⟩ := T.fin
  refine ⟨B, fun z hz => ?_⟩
  have h1 := hB z fun e he => by
    obtain ⟨e', k1, k2⟩ := exists_partnerHom_eq_of_right_eq_one h T e he
    rw [← k2]
    exact hz e' k1
  exact mem_span_twistedConstantsField₂ T _ B z h1

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.Tr
end

section

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.Tr
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X X' : Base p} {A : Arith X} {A' : Arith X'} {σ : padicAbsGaloisGroup p} {φ : X.F ≃* X'.F}
  (h : towerTransportData A A' σ φ)

theorem transportAction_exists_open_stabilizer (T : Pre0 A) (z : T.KK) : ∃ (N : Subgroup X'.F) (U : Subgroup (padicAbsGaloisGroup p)),
    IsOpen (N : Set X'.F) ∧ IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ e : partnerSubgroup h T, (e : ArithSemidirectProduct A').left ∈ N →
      (((e : ArithSemidirectProduct A').right : A'.G1) : padicAbsGaloisGroup p) ∈ U → transportAction h T e z = z := by
  obtain ⟨N, U, hN, hU, hz⟩ := T.cont z
  obtain ⟨W, hW, hW1⟩ := h.l2 N hN
  refine ⟨N.comap φ.symm.toMonoidHom, W ⊓ U.comap (MulAut.conj σ⁻¹).toMonoidHom, hN.preimage h.c2,
    hW.inter (isOpen_comap_conj_padicAbsGaloisGroup _ hU), fun e' h1 h2 => ?_⟩
  obtain ⟨e, k1, k2⟩ := hW1 e' h2.1
  have k3 := partnerHom_eq h T (partnerRel_of_symm k1)
  rw [transportAction_apply]
  refine hz _ ?_ ?_
  · have k4 : φ.symm (e' : ArithSemidirectProduct A').left ∈ N := h1
    rw [k3]
    simpa using N.mul_mem k4 k2
  · rw [k3, k1.1]; exact h2.2

theorem partnerSubgroup_image_contains_open (T : Pre0 A) (N : Subgroup X'.F) (hN : IsOpen (N : Set X'.F)) :
    ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
      ∀ τ ∈ U, ∃ e : partnerSubgroup h T, (e : ArithSemidirectProduct A').left ∈ N ∧ (((e : ArithSemidirectProduct A').right : A'.G1) : padicAbsGaloisGroup p) = τ := by
  obtain ⟨U, hU, hU1⟩ := T.img (N.comap φ.toMonoidHom) (hN.preimage h.c1)
  obtain ⟨W, hW, hW1⟩ := h.l1 N hN
  refine ⟨(U ⊓ W).comap (MulAut.conj σ⁻¹).toMonoidHom, isOpen_comap_conj_padicAbsGaloisGroup _ (hU.inter hW), fun τ hτ => ?_⟩
  have ht : σ⁻¹ * τ * σ⁻¹⁻¹ ∈ U ⊓ W := hτ
  obtain ⟨e, k1, k2⟩ := hU1 _ ht.1
  obtain ⟨e', k3, k4⟩ := hW1 e (by show (((e : ArithSemidirectProduct A).right : A.G1) : padicAbsGaloisGroup p) ∈ W; rw [k2]; exact ht.2)
  refine ⟨⟨e', e, e.2, k3⟩, ?_, ?_⟩
  · have k5 : φ (e : ArithSemidirectProduct A).left ∈ N := k1
    simpa using N.mul_mem k5 k4
  · show ((e'.right : A'.G1) : padicAbsGaloisGroup p) = τ
    rw [k3.1, k2]; group

def transportBarePretower (T : Pre0 A) : Pre0 A' where
  KK := TwistedConstantsField T σ⁻¹
  iF := inferInstance
  iR := twistedField_algebra_ratFunc T _
  iK := omAlgQ T _
  iT := twistedField_isScalarTower T _
  E := partnerSubgroup h T
  act := transportAction h T
  faith := T.faith.comp (partnerHom_inj h T)
  semi := transportAction_algebraMap_const h T
  cont := transportAction_exists_open_stabilizer h T
  img := partnerSubgroup_image_contains_open h T
  D_closed := isClosed_transport_geometricGroup h T
  fixX := transportAction_algebraMap_ratFunc h T
  fin := transportAction_fixed_mem_span h T

def placeToTwisted (T : Pre0 A) (σ : padicAbsGaloisGroup p) (O : Place (Qb p) T.KK) : Place (Qb p) (TwistedConstantsField T σ⁻¹) :=
  ⟨O.1, fun _ => O.2.1 _, O.2.2⟩

def placeOfTwisted (T : Pre0 A) (σ : padicAbsGaloisGroup p) (O : Place (Qb p) (TwistedConstantsField T σ⁻¹)) : Place (Qb p) T.KK :=
  ⟨O.1, fun c => by
    have k := O.2.1 (σ c)
    rw [show algebraMap (Qb p) (TwistedConstantsField T σ⁻¹) (σ c) = (algebraMap (Qb p) T.KK (σ⁻¹ (σ c)) : T.KK) from rfl,
      ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply] at k
    exact k, O.2.2⟩

variable (T : Pre A)

theorem transportAction_ramified_place_conj : ∃ S : Finset (Place (Qb p) (TwistedConstantsField T.toPre0 σ⁻¹)),
    ∀ (O : Place (Qb p) (TwistedConstantsField T.toPre0 σ⁻¹)) (e : partnerSubgroup h T.toPre0), (e : ArithSemidirectProduct A').right = 1 → e ≠ 1 →
    (∀ z, z ∈ O.1 ↔ transportAction h T.toPre0 e z ∈ O.1) → ∃ O0 ∈ S, ∃ d : partnerSubgroup h T.toPre0,
      (d : ArithSemidirectProduct A').right = 1 ∧ ∀ z, z ∈ O0.1 ↔ transportAction h T.toPre0 d z ∈ O.1 := by
  classical
  obtain ⟨S, hS⟩ := T.ram
  refine ⟨S.image (placeToTwisted T.toPre0 σ), fun O e he1 he2 he3 => ?_⟩
  have k1 : (partnerHom h T.toPre0 e : ArithSemidirectProduct A).right = 1 := by rw [partnerHom_inl h _ e he1]; rfl
  have k2 : partnerHom h T.toPre0 e ≠ 1 := fun k => he2 (partnerHom_inj h _ (k.trans (map_one _).symm))
  obtain ⟨O0, hO0, d, hd1, hd2⟩ := hS (placeOfTwisted T.toPre0 σ O) _ k1 k2 he3
  obtain ⟨d', k3, k4⟩ := exists_partnerHom_eq_of_right_eq_one h T.toPre0 d hd1
  subst k4
  exact ⟨placeToTwisted T.toPre0 σ O0, Finset.mem_image_of_mem _ hO0, d', k3, hd2⟩

theorem eq_one_of_transportAction_stabilizes_place (O : Place (Qb p) (TwistedConstantsField T.toPre0 σ⁻¹)) (e : partnerSubgroup h T.toPre0) (he1 : (e : ArithSemidirectProduct A').right = 1)
    (he3 : ∀ z, z ∈ O.1 ↔ transportAction h T.toPre0 e z ∈ O.1) : e = 1 := by
  have k1 : (partnerHom h T.toPre0 e : ArithSemidirectProduct A).right = 1 := by rw [partnerHom_inl h _ e he1]; rfl
  exact partnerHom_inj h _ ((T.cusp (placeOfTwisted T.toPre0 σ O) _ k1 he3).trans (map_one _).symm)

def transportPretower : Pre A' where
  toPre0 := transportBarePretower h T.toPre0
  ram := transportAction_ramified_place_conj h T
  cusp := eq_one_of_transportAction_stabilizes_place h T

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.Tr
end

section

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.Tr
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X X' : Base p} {A : Arith X} {A' : Arith X'} {σ : padicAbsGaloisGroup p} {φ : X.F ≃* X'.F}

def transportCharacterRel (σ : padicAbsGaloisGroup p) (φ : X.F ≃* X'.F) (V : Subgroup X.F) (V' : Subgroup X'.F) (w : X.F → ℂ_[p])
    (w' : X'.F → ℂ_[p]) : Prop := ∀ v, (φ v ∈ V' ↔ v ∈ V) ∧ w' (φ v) = chi p σ * σ • w v

variable {V : Subgroup X.F} {V' : Subgroup X'.F} {w : X.F → ℂ_[p]} {w' : X'.F → ℂ_[p]}

theorem transportCharacterRel_mem (hr : transportCharacterRel σ φ V V' w w') (v : X'.F) : v ∈ V' ↔ φ.symm v ∈ V := by
  rw [← (hr _).1, MulEquiv.apply_symm_apply]

theorem transportCharacterRel_val (hr : transportCharacterRel σ φ V V' w w') (v : X'.F) : w' v = chi p σ * σ • w (φ.symm v) := by
  rw [← (hr _).2, MulEquiv.apply_symm_apply]

theorem transportCharacterRel_symm (hr : transportCharacterRel σ φ V V' w w') : transportCharacterRel σ⁻¹ φ.symm V' V w' w := fun v =>
  ⟨(transportCharacterRel_mem hr v).symm, by rw [transportCharacterRel_val hr v, chi_inv_mul_inv_smul_chi_mul_smul]⟩

theorem transportCharacterRel_open (h : towerTransportData A A' σ φ) (hr : transportCharacterRel σ φ V V' w w') (hV : IsOpen (V : Set X.F)) :
    IsOpen (V' : Set X'.F) := by
  have e : (V' : Set X'.F) = φ.symm ⁻¹' (V : Set X.F) := Set.ext (transportCharacterRel_mem hr)
  rw [e]
  exact hV.preimage h.c2

theorem mem_weightOneHoms_of_transportCharacterRel (h : towerTransportData A A' σ φ) (hr : transportCharacterRel σ φ V V' w w') (hVo : IsOpen (V : Set X.F))
    (hw : w ∈ SurfaceWeightOneHoms A V) : w' ∈ SurfaceWeightOneHoms A' V' := by
  have hV' := transportCharacterRel_mem hr
  have hw' := transportCharacterRel_val hr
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
    · rw [hw', key, additive_hom_conj_eq₂ V w ha _ _ hj k3, k4, hw', absGalois_smul_mul, absGalois_smul_chi, absGalois_smul_smul,
        absGalois_smul_mul, absGalois_smul_chi, absGalois_smul_smul, e2, chi_inv_mul_mul_conj,
        show σ * (σ⁻¹ * (u : padicAbsGaloisGroup p) * σ) = u * σ by group]
      ring

theorem mem_weightOneHoms_iff_of_transportCharacterRel (h : towerTransportData A A' σ φ) (hr : transportCharacterRel σ φ V V' w w') (hV : IsOpen (V : Set X.F)) :
    w' ∈ SurfaceWeightOneHoms A' V' ↔ w ∈ SurfaceWeightOneHoms A V :=
  ⟨mem_weightOneHoms_of_transportCharacterRel (towerTransportData_symm h) (transportCharacterRel_symm hr) (transportCharacterRel_open h hr hV), mem_weightOneHoms_of_transportCharacterRel h hr hV⟩

theorem isHom_comp_transport (c : Continuous φ) (hV : ∀ v, v ∈ V → φ v ∈ V') (l : X'.F → ℤ_[p])
    (hl : IsHom p V' l) : IsHom p V fun v => l (φ v) :=
  ⟨hl.1.comp c.continuousOn hV, fun x hx y hy => by
    simp only [map_mul]; exact hl.2 _ (hV x hx) _ (hV y hy)⟩

variable (h : towerTransportData A A' σ φ) (T : Pre A)

theorem transport_coordinate : ((transportPretower h T).x : T.KK) = T.x := by
  show algebraMap (RatFunc (Qb p)) T.KK (ratFuncCoeffAutomorphism _ RatFunc.X) = _
  rw [ratFuncCoeffAutomorphism_X]
  rfl

theorem mem_transport_geometricGroup (d : X'.F) : d ∈ (transportPretower h T).D ↔ φ.symm d ∈ T.D := inl_mem_partnerSubgroup_iff h T.toPre0 d

theorem transport_act_symm (d : X'.F) (z : T.KK) : (transportPretower h T).a d z = T.a (φ.symm d) z := by
  by_cases k : SemidirectProduct.inl d ∈ partnerSubgroup h T.toPre0
  · have k' := (inl_mem_partnerSubgroup_iff h T.toPre0 d).1 k
    have e1 : partnerHom h T.toPre0 ⟨_, k⟩ = ⟨_, k'⟩ := Subtype.ext (partnerHom_eq h _ (partnerRel_inl_symm d))
    exact (deckAction_of_inl_mem₂ (T := transportBarePretower h T.toPre0) k z).trans
      ((congrArg (fun e : T.E => T.act e z) e1).trans (deckAction_of_inl_mem₂ k' z).symm)
  · exact (deckAction_of_inl_notMem₂ (T := transportBarePretower h T.toPre0) k z).trans
      (deckAction_of_inl_notMem₂ (fun k' => k ((inl_mem_partnerSubgroup_iff h T.toPre0 d).2 k')) z).symm

theorem transport_act_apply (d : X.F) (z : T.KK) : (transportPretower h T).a (φ d) z = T.a d z :=
  (transport_act_symm h T (φ d) z).trans (congrArg (fun y => T.a y z) (MulEquiv.symm_apply_apply φ d))

theorem transport_algebraMap (s : Qb p) : algebraMap (Qb p) T.KK s = algebraMap (Qb p) (transportPretower h T).KK (σ s) := by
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
variable {p : ℕ} [Fact p.Prime] {X X' : Base p} {A : Arith X} {A' : Arith X'} {σ : padicAbsGaloisGroup p} {φ : X.F ≃* X'.F}
  {V : Subgroup X.F} {V' : Subgroup X'.F} {w : X.F → ℂ_[p]} {w' : X'.F → ℂ_[p]}
  (h : towerTransportData A A' σ φ) (T : Pre A)

theorem form_transportPretower_of_form (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) (hr : transportCharacterRel σ φ V V' w w') (g : T.KK)
    (hg : T.IsDifferentialFormOf V w g) : (transportPretower h T).IsDifferentialFormOf V' w' g := by
  obtain ⟨m, c, P, hP, hw, hD⟩ := hg
  have hV' := transportCharacterRel_mem hr
  refine ⟨m, fun i => chi p σ * σ • c i, fun v' => P (φ.symm v'),
    fun i => isHom_comp_transport h.c2 (fun v' hv' => (hV' v').1 hv') _ (hP i), fun v' hv' => ?_, ?_⟩
  · rw [form_chi_mul_smul, ← hw _ ((hV' v').1 hv'), transportCharacterRel_val hr]
  · exact logFormPullbackAt_single_transport (KK' := (transportPretower h T).KK) (iF' := (transportPretower h T).iF) (iK' := (transportPretower h T).iK)
      hE hN σ (RingEquiv.refl T.KK) (transport_algebraMap h T) T.x (transportPretower h T).x (transport_coordinate h T).symm T.a
      (transportPretower h T).a (T.D ⊓ V) ((transportPretower h T).D ⊓ V') φ.symm
      (fun d hd => ⟨(mem_transport_geometricGroup h T d).1 hd.1, (hV' d).1 hd.2⟩) (fun d z => transport_act_symm h T d z) c _
      (fun i => rfl) P _ (fun d => rfl) g g rfl hD

theorem form_of_form_transportPretower (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) (hr : transportCharacterRel σ φ V V' w w') (g : T.KK)
    (hg : (transportPretower h T).IsDifferentialFormOf V' w' g) : T.IsDifferentialFormOf V w g := by
  obtain ⟨m, c, P, hP, hw, hD⟩ := hg
  refine ⟨m, fun i => chi p σ⁻¹ * σ⁻¹ • c i, fun v => P (φ v),
    fun i => isHom_comp_transport h.c1 (fun v hv => (hr v).1.2 hv) _ (hP i), fun v hv => ?_, ?_⟩
  · rw [form_chi_mul_smul, ← hw _ ((hr v).1.2 hv), (hr v).2, chi_inv_mul_inv_smul_chi_mul_smul]
  · exact logFormPullbackAt_single_transport (KK := (transportPretower h T).KK) (KK' := T.KK) (iF := (transportPretower h T).iF)
      (iK := (transportPretower h T).iK) hE hN σ⁻¹ (RingEquiv.refl T.KK) (fun s => rfl) (transportPretower h T).x T.x
      (transport_coordinate h T) (transportPretower h T).a T.a ((transportPretower h T).D ⊓ V') (T.D ⊓ V) φ
      (fun d hd => ⟨(mem_transport_geometricGroup h T _).2 (by rw [MulEquiv.symm_apply_apply]; exact hd.1), (hr d).1.2 hd.2⟩)
      (fun d z => (transport_act_apply h T d z).symm) c _ (fun i => rfl) P _ (fun d => rfl) g g rfl hD

theorem tower_transportPretower (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) (hT : T.Tower) : (transportPretower h T).Tower := by
  intro z
  obtain ⟨V, hV, hz⟩ := hT z
  let V' : Subgroup X'.F := V.comap φ.symm.toMonoidHom
  have hr : ∀ w : X.F → ℂ_[p], transportCharacterRel σ φ V V' w fun v' => chi p σ * σ • w (φ.symm v') :=
    fun w v => ⟨by
      show φ.symm (φ v) ∈ V ↔ v ∈ V
      rw [MulEquiv.symm_apply_apply], by
      show chi p σ * σ • w (φ.symm (φ v)) = _
      rw [MulEquiv.symm_apply_apply]⟩
  refine ⟨V', transportCharacterRel_open h (hr 0) hV, ?_⟩
  have hsub : ∀ g, g ∈ T.Frm V → g ∈ (transportPretower h T).Frm V' := fun g ⟨w, hw, hg⟩ =>
    ⟨_, mem_weightOneHoms_of_transportCharacterRel h (hr w) hV hw, form_transportPretower_of_form h T hE hN (hr w) g hg⟩
  have h1 : z ∈ Subfield.closure (Set.range (algebraMap (Qb p) T.KK) ∪
      {y | ∃ g ∈ T.Frm V, ∃ g' ∈ T.Frm V, y = g / g'}) := by
    rw [← IntermediateField.adjoin_toSubfield]; exact hz
  show z ∈ (IntermediateField.adjoin (Qb p) _).toSubfield
  rw [IntermediateField.adjoin_toSubfield]
  refine Subfield.closure_mono (K := T.KK) ?_ h1
  rintro y (⟨s, rfl⟩ | ⟨g, hg, g', hg', rfl⟩)
  · exact Or.inl ⟨σ s, (transport_algebraMap h T s).symm⟩
  · exact Or.inr ⟨g, hsub g hg, g', hsub g' hg', rfl⟩

theorem op_transportPretower (hT : T.HasOpenGroup) : (transportPretower h T).HasOpenGroup := by
  have e : ((transportPretower h T).D : Set X'.F) = φ.symm ⁻¹' (T.D : Set X.F) := Set.ext fun d => mem_transport_geometricGroup h T d
  show IsOpen ((transportPretower h T).D : Set X'.F)
  rw [e]
  exact IsOpen.preimage h.c2 hT

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.Tr
end
