import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.GroupData
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.KernelLemmas
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.VirtualCurves.ConjugateSubgroups

noncomputable section
open Pointwise
namespace PadicSections
namespace G
namespace NextLevelData
open B FrattiniFrame MultiplicityOne₂

structure In {l n : ℕ} [Fact l.Prime] {I : Type} {C : I → Cv l} {Qm G : Type} [Group Qm] [Group G]
    [TopologicalSpace G] (V : FramedCuspidalLevel C n Qm G) (X : VirtualCurveGroupData l) (e0 : X.DD) where
  ι : X.E ≃ₜ* V.E
  hn : X.n = n
  hF : ∀ z, z ∈ X.F ↔ ι z ∈ V.π.ker
  hD : ∀ i S lab Q al ph e, FrobeniusMarkingWitness V.π V.c (C i) S lab Q al ph e → ∀ y, y ∉ S →
      (∃ W, CurveTraceFormula.lies W y ∧ CurveTraceFormula.keeps ph 1 W) → ∃ d eb, ι (X.dE d) = e ∧ HasFullDatumAt (C i) S lab Q ph y (X.full d) eb ∧
        ∀ g, ι (X.mark d g : X.E) = (al (eb g) : V.E)
  E' : Type
  [gE : Group E']
  [tE : TopologicalSpace E']
  [tgE : IsTopologicalGroup E']
  [cE : CompactSpace E']
  [dE : TotallyDisconnectedSpace E']
  π' : E' →* X.E
  π'' : E' →* X.E
  iF : (X.full e0).D.E ≃ₜ* π'.ker
  pc : Continuous π'
  ps : Function.Surjective π'
  h7 : ∀ (y : E') (x y' : (X.full e0).D.E), ((iF y' : π'.ker) : E') = y * (iF x : E') * y⁻¹ →
      ((X.mark e0 (sdPi _ y') : X.F) : X.E) = π'' y * (X.mark e0 (sdPi _ x) : X.E) * (π'' y)⁻¹
  h8 : ∀ (y : E') (o : Option (Fin (X.full e0).D.r)), ∃ f : (X.full e0).D.E,
      ∀ x ∈ generatorClosedSubgroup (X.full e0).D o, ∃ x' ∈ generatorClosedSubgroup (X.full e0).D o,
        y * (iF x : E') * y⁻¹ = (iF (f * x' * f⁻¹) : E')
  h9 : ∀ d : X.DD, ∃ alp : (X.full d).D.E ≃ₜ* (X.full e0).D.E, vcOver X e0 d alp ∧
      (generatorClosedSubgroup (X.full d).D none).map alp.toMulEquiv.toMonoidHom = generatorClosedSubgroup (X.full e0).D none ∧
      ∃ e' : E', π' e' = X.dE d ∧ π'' e' = X.dE d ∧ ∀ x : (X.full e0).D.E,
        (iF (alp ((X.full d).rho 1 1 (alp.symm x))) : E') = e' * (iF x : E') * e'⁻¹

attribute [instance] In.gE In.tE In.tgE In.cE In.dE

variable {l n : ℕ} [Fact l.Prime] {I : Type} {C : I → Cv l} {Qm G : Type} [Group Qm] [Group G]
  [TopologicalSpace G] {V : FramedCuspidalLevel C n Qm G} {X : VirtualCurveGroupData l} {e0 : X.DD}

theorem In.of (hL : Link V X) (hO : vcGOut X e0) : Nonempty (In V X e0) := by
  obtain ⟨ι, hn, hF, -, -, hD⟩ := hL
  obtain ⟨E', gE, tE, tgE, cE, dE, π', π'', iF, pc, ps, -, -, -, -, h7, h8, h9⟩ := hO
  exact ⟨{ ι := ι, hn := hn, hF := hF, hD := hD, E' := E', π' := π', π'' := π'', iF := iF, pc := pc, ps := ps, h7 := h7, h8 := h8, h9 := h9 }⟩

namespace In
variable (J : In V X e0)

instance t2 : T2Space J.E' := KernelFrattiniClosed.t2

def π₁ : J.E' →* V.E := J.ι.toMulEquiv.toMonoidHom.comp J.π'

theorem π₁_apply (y : J.E') : J.π₁ y = J.ι (J.π' y) := rfl

theorem kE : J.π₁.ker = J.π'.ker := MonoidHom.ker_comp_of_injective _ _ J.ι.injective

def groupEquivNextLevelKernel : (X.full e0).D.E ≃ₜ* J.π₁.ker := J.iF.trans (KernelFrattiniClosed.kc J.kE.symm)

theorem coe_kernel_equiv_apply (x : (X.full e0).D.E) : ((J.groupEquivNextLevelKernel x : J.π₁.ker) : J.E') = (J.iF x : J.E') := rfl

theorem π₁_cont : Continuous J.π₁ := J.ι.continuous.comp J.pc

theorem π₁_surj : Function.Surjective J.π₁ := J.ι.surjective.comp J.ps

def c₁ : Fin (n + 1) → J.π₁.ker :=
  Fin.snoc (α := fun _ => J.π₁.ker)
    (fun i => J.groupEquivNextLevelKernel ((X.full e0).D.c (Fin.cast ((X.hr e0).trans J.hn).symm i))) (J.groupEquivNextLevelKernel (X.full e0).D.de)

def ιF : X.F →* V.π.ker where
  toFun z := ⟨J.ι z, (J.hF z).1 z.2⟩
  map_one' := by ext; simp
  map_mul' x y := by ext; simp

theorem ιF_val (z : X.F) : ((J.ιF z : V.π.ker) : V.E) = J.ι z := rfl

def nu₁ : J.π₁.ker →* Qm :=
  V.nu.comp (J.ιF.comp ((X.mark e0).toMulEquiv.toMonoidHom.comp
    ((QuotientGroup.mk' (sdJ (X.full e0).D)).comp J.groupEquivNextLevelKernel.symm.toMulEquiv.toMonoidHom)))

theorem nu₁_apply (x : J.π₁.ker) :
    J.nu₁ x = V.nu (J.ιF (X.mark e0 (sdPi _ (J.groupEquivNextLevelKernel.symm x)))) := rfl

theorem inn (e : J.E') : ∃ q : Qm, ∀ x, J.nu₁ (MulAut.conjNormal e x) = q * J.nu₁ x * q⁻¹ := by
  obtain ⟨q, hq⟩ := V.inn (J.ι (J.π'' e))
  refine ⟨q, fun x => ?_⟩
  rw [nu₁_apply, nu₁_apply, ← hq]
  congr 1
  apply Subtype.ext
  rw [MulAut.conjNormal_apply, ιF_val, ιF_val]
  have h1 : ((J.iF (J.groupEquivNextLevelKernel.symm (MulAut.conjNormal e x)) : J.π'.ker) : J.E') =
      e * (J.iF (J.groupEquivNextLevelKernel.symm x) : J.E') * e⁻¹ := by
    rw [← coe_kernel_equiv_apply, ← coe_kernel_equiv_apply, ContinuousMulEquiv.apply_symm_apply, ContinuousMulEquiv.apply_symm_apply,
      MulAut.conjNormal_apply]
  rw [J.h7 e _ _ h1]
  simp [map_mul, map_inv]

end In

namespace In
variable (J : In V X e0)

theorem c₁_eq (i : Fin (n + 1)) : ∃ o, J.c₁ i = J.groupEquivNextLevelKernel (sdGen (X.full e0).D o) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact ⟨none, by simp [c₁, sdGen]⟩
  · exact ⟨some (Fin.cast ((X.hr e0).trans J.hn).symm j), by simp [c₁, sdGen]⟩

def ψ : (X.full e0).D.E →* J.E' := J.π₁.ker.subtype.comp J.groupEquivNextLevelKernel.toMulEquiv.toMonoidHom

theorem ψ_apply (x : (X.full e0).D.E) : J.ψ x = (J.iF x : J.E') := rfl

theorem ψ_cont : Continuous J.ψ := continuous_subtype_val.comp J.groupEquivNextLevelKernel.continuous

theorem closure_zpowers_eq_map_generatorClosedSubgroup (o : Option (Fin (X.full e0).D.r)) :
    (Subgroup.zpowers (J.groupEquivNextLevelKernel (sdGen (X.full e0).D o))).topologicalClosure =
      (generatorClosedSubgroup (X.full e0).D o).map J.groupEquivNextLevelKernel.toMulEquiv.toMonoidHom := by
  rw [generatorClosedSubgroup, KernelFrattiniClosed.closure_map, MonoidHom.map_zpowers]
  rfl

theorem image_val_map_generatorClosedSubgroup (o : Option (Fin (X.full e0).D.r)) :
    Subtype.val '' ((generatorClosedSubgroup (X.full e0).D o).map J.groupEquivNextLevelKernel.toMulEquiv.toMonoidHom : Set J.π₁.ker) =
      ((Subgroup.zpowers (J.ψ (sdGen (X.full e0).D o))).topologicalClosure : Set J.E') := by
  rw [Subgroup.coe_map, Set.image_image, generatorClosedSubgroup, Subgroup.topologicalClosure_coe, Subgroup.topologicalClosure_coe]
  have hcl : IsClosedMap J.ψ := J.ψ_cont.isClosedMap
  have := hcl.closure_image_eq_of_continuous J.ψ_cont (Subgroup.zpowers (sdGen (X.full e0).D o) : Set _)
  rw [← Subgroup.coe_map, MonoidHom.map_zpowers] at this
  exact this.symm

theorem keeps : GenusZeroNumberField.Keeps J.π₁ J.c₁ := by
  intro e i
  obtain ⟨o, ho⟩ := J.c₁_eq i
  obtain ⟨f, hf⟩ := J.h8 e o
  let Z : Subgroup J.E' := (Subgroup.zpowers (J.ψ (sdGen (X.full e0).D o))).topologicalClosure
  have hZ : Subtype.val '' (GenusZeroNumberField.KernelMarkedClosure J.π₁.ker J.c₁ i : Set J.π₁.ker) = (Z : Set J.E') := by
    rw [GenusZeroNumberField.KernelMarkedClosure, ho, J.closure_zpowers_eq_map_generatorClosedSubgroup o, J.image_val_map_generatorClosedSubgroup o]
  have hZψ : ∀ y ∈ Z, ∃ x ∈ generatorClosedSubgroup (X.full e0).D o, y = J.ψ x := by
    intro y hy
    rw [← SetLike.mem_coe, ← J.image_val_map_generatorClosedSubgroup o] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    rw [SetLike.mem_coe, Subgroup.mem_map] at hw
    obtain ⟨x, hx, rfl⟩ := hw
    exact ⟨x, hx, rfl⟩
  have hψZ : ∀ x ∈ generatorClosedSubgroup (X.full e0).D o, J.ψ x ∈ Z := by
    intro x hx
    rw [← SetLike.mem_coe, ← J.image_val_map_generatorClosedSubgroup o]
    exact ⟨J.groupEquivNextLevelKernel x, ⟨x, hx, rfl⟩, rfl⟩
  let f' : J.E' := J.ψ f
  have ha : ∀ y ∈ (Z : Set J.E'), (f'⁻¹ * e) * y * (f'⁻¹ * e)⁻¹ ∈ (Z : Set J.E') := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hZψ y hy
    obtain ⟨x', hx', he⟩ := hf x hx
    have he' : e * J.ψ x * e⁻¹ = f' * J.ψ x' * f'⁻¹ := by
      rw [ψ_apply, he]; simp [f', ψ_apply, map_mul, map_inv]
    have : (f'⁻¹ * e) * J.ψ x * (f'⁻¹ * e)⁻¹ = J.ψ x' := by
      calc (f'⁻¹ * e) * J.ψ x * (f'⁻¹ * e)⁻¹ = f'⁻¹ * (e * J.ψ x * e⁻¹) * f' := by group
        _ = J.ψ x' := by rw [he']; group
    rw [this]; exact hψZ x' hx'
  have hv : ∀ k : ℤ, J.ψ (sdGen (X.full e0).D o) ^ k ∈ (Z : Set J.E') := fun k =>
    Subgroup.le_topologicalClosure _ (Subgroup.zpow_mem_zpowers _ k)
  have happ : ∀ y ∈ (Z : Set J.E'), ∀ U : OpenNormalSubgroup J.E', ∃ k : ℤ,
      y⁻¹ * J.ψ (sdGen (X.full e0).D o) ^ k ∈ U.toSubgroup := by
    intro y hy U
    exact ProfiniteConjugacyApprox.approx (MonoidHom.id J.E') continuous_id _ y hy U.toSubgroup U.isOpen'
  have hP := ProfiniteConjugacyApprox.conj_mem_topologicalClosure_zpowers (Z : Set J.E') (J.ψ (sdGen (X.full e0).D o)) (J.ψ (sdGen (X.full e0).D o)) (f'⁻¹ * e) hv happ (by simpa using hv 1) ha
  refine ⟨J.groupEquivNextLevelKernel f, ?_⟩
  have hI := ProfiniteConjugacyApprox.img Z e f' (fun x hx => (hP x hx).1) (fun x hx => (hP x hx).2)
  rw [← Set.image_image (fun z : J.E' => e * z * e⁻¹) Subtype.val,
    ← Set.image_image (fun z : J.E' => ((J.groupEquivNextLevelKernel f : J.π₁.ker) : J.E') * z * ((J.groupEquivNextLevelKernel f : J.π₁.ker) : J.E')⁻¹) Subtype.val, hZ]
  exact hI

end In
end NextLevelData
end G
end PadicSections
