import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionLemmas.Basic

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
namespace ProfiniteCocycle
def W (H X : Type) : Type := (X → ProfiniteInt₃) × H

section
variable (H X : Type) [Group H] [MulAction H X]
instance : Group (W H X) where
  mul a b := (fun v => a.1 (b.2 • v) * b.1 v, a.2 * b.2)
  one := (fun _ => 1, 1)
  inv a := (fun v => (a.1 (a.2⁻¹ • v))⁻¹, a.2⁻¹)
  mul_assoc a b c := Prod.ext (funext fun v => by
    change a.1 (b.2 • c.2 • v) * b.1 (c.2 • v) * c.1 v =
      a.1 ((b.2 * c.2) • v) * (b.1 (c.2 • v) * c.1 v)
    rw [mul_smul, mul_assoc]) (mul_assoc a.2 b.2 c.2)
  one_mul a := Prod.ext (funext fun v => one_mul (a.1 v)) (one_mul a.2)
  mul_one a := Prod.ext (funext fun v => by
    change a.1 ((1 : H) • v) * 1 = a.1 v
    rw [one_smul, mul_one]) (mul_one a.2)
  inv_mul_cancel a := Prod.ext (funext fun v => by
    change (a.1 (a.2⁻¹ • a.2 • v))⁻¹ * a.1 v = 1
    rw [inv_smul_smul, inv_mul_cancel]) (inv_mul_cancel a.2)

variable [TopologicalSpace H]
instance : TopologicalSpace (W H X) := inferInstanceAs (TopologicalSpace ((X → ProfiniteInt₃) × H))

theorem isProfiniteGroup_cocycleExtension [IsProfiniteGroup H] [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul H X] :
    IsProfiniteGroup (W H X) := by
  have ev : Continuous fun z : (X → ProfiniteInt₃) × X => z.1 z.2 :=
    continuous_prod_of_discrete_right.2 fun v => continuous_apply v
  have m : Continuous fun z : ((X → ProfiniteInt₃) × H) × ((X → ProfiniteInt₃) × H) =>
      ((fun v => z.1.1 (z.2.2 • v) * z.2.1 v, z.1.2 * z.2.2) : (X → ProfiniteInt₃) × H) := by
    refine Continuous.prodMk (continuous_pi fun v => Continuous.mul ?_ (by fun_prop)) (by fun_prop)
    exact ev.comp (f := fun z : ((X → ProfiniteInt₃) × H) × ((X → ProfiniteInt₃) × H) => (z.1.1, z.2.2 • v))
      (by fun_prop)
  have i : Continuous fun a : (X → ProfiniteInt₃) × H =>
      ((fun v => (a.1 (a.2⁻¹ • v))⁻¹, a.2⁻¹) : (X → ProfiniteInt₃) × H) := by
    refine Continuous.prodMk (continuous_pi fun v => Continuous.inv ?_) (by fun_prop)
    exact ev.comp (f := fun a : (X → ProfiniteInt₃) × H => (a.1, a.2⁻¹ • v)) (by fun_prop)
  have : IsTopologicalGroup (W H X) := { continuous_mul := m, continuous_inv := i }
  have : CompactSpace (W H X) := inferInstanceAs (CompactSpace ((X → ProfiniteInt₃) × H))
  have : TotallyDisconnectedSpace (W H X) :=
    inferInstanceAs (TotallyDisconnectedSpace ((X → ProfiniteInt₃) × H))
  exact {}

def snd : W H X →ₜ* H where
  toFun a := a.2
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_snd
end
end ProfiniteCocycle

namespace FreeProfiniteGroupLemmas
theorem cocycleExistence_of_all (h : P1.All) (hf : FreenessUniversalProperty₂) : CocycleExistence₂ := by
  intro P ι _ _ _ x U hx hU r
  have hc : IsClosed (cl (Set.range x) : Set P) := Subgroup.isClosed_topologicalClosure _
  have hm : ∀ i, x i ∈ cl (Set.range x) := fun i =>
    Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨i, rfl⟩)
  have : CompactSpace (cl (Set.range x)) := isCompact_iff_compactSpace.1 hc.isCompact
  have : IsProfiniteGroup (cl (Set.range x)) := {}
  obtain ⟨-, N, hN⟩ := hU
  have ho : IsOpen (U.subgroupOf (cl (Set.range x)) : Set (cl (Set.range x))) :=
    Subgroup.isOpen_mono (H₁ := N.toSubgroup.subgroupOf (cl (Set.range x)))
      (fun p hp => hN ⟨p.2, hp⟩) (N.isOpen'.preimage continuous_subtype_val)
  have := QuotientGroup.discreteTopology ho
  have := ProfiniteCocycle.isProfiniteGroup_cocycleExtension (cl (Set.range x)) (cl (Set.range x) ⧸ U.subgroupOf (cl (Set.range x)))
  let e : cl (Set.range x) ⧸ U.subgroupOf (cl (Set.range x)) → P ⧸ U := fun v =>
    Quotient.liftOn' v (fun p => (p.1 : P ⧸ U)) fun a b hab =>
      QuotientGroup.eq.2 (by have := QuotientGroup.leftRel_apply.1 hab; exact this)
  obtain ⟨f, hfx⟩ := (hf P (ProfiniteCocycle.W (cl (Set.range x))
    (cl (Set.range x) ⧸ U.subgroupOf (cl (Set.range x)))) ι x).2.1 hx
    fun i => (fun v => r i (e v), ⟨x i, hm i⟩)
  have h2 : ∀ p, (f p).2 = p := by
    intro p
    let j : cl (Set.range x) →ₜ* P := ⟨(cl (Set.range x)).subtype, continuous_subtype_val⟩
    have h1 := (h.cl (cl (Set.range x)) P).1 j (Set.range fun i => ⟨x i, hm i⟩)
    rw [← Set.range_comp] at h1
    have hp : p.1 ∈ j '' cl (Set.range fun i => (⟨x i, hm i⟩ : cl (Set.range x))) := by
      rw [h1]; exact p.2
    obtain ⟨q, hq, hqp⟩ := hp
    obtain rfl : q = p := Subtype.ext hqp
    have := (h.cl (cl (Set.range x)) (cl (Set.range x))).2.2.1
      ((ProfiniteCocycle.snd _ _).comp f) (ContinuousMonoidHom.id _) _ 1 (by
        rintro _ ⟨i, rfl⟩
        rw [one_mul, inv_one, mul_one]
        exact congrArg Prod.snd (hfx i (hm i))) q hq
    rw [one_mul, inv_one, mul_one] at this
    exact this
  refine ⟨fun p v => (f p).1 v, fun v => ?_, fun p q v => ?_, fun p v u hu => ?_, fun i hi v => ?_⟩
  · exact (continuous_apply _).comp (continuous_fst.comp f.continuous_toFun)
  · beta_reduce
    rw [map_mul]
    change (f p).1 ((f q).2 • _) * (f q).1 v = _
    rw [h2]; rfl
  · beta_reduce
    rw [QuotientGroup.mk_mul_of_mem v (show u ∈ U.subgroupOf _ from hu)]
  · beta_reduce
    rw [hfx]; rfl
end FreeProfiniteGroupLemmas
end PadicSections.GrothendieckTeichmullerTheory
end
