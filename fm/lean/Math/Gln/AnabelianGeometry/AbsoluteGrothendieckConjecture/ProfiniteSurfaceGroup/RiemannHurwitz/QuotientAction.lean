import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.RiemannHurwitz.UnramifiedOutside
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Malnormality.CuspGroupsModKernel

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.RiemannHurwitz₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
noncomputable section

variable {F : Type} [Group F] {U : Subgroup F} {F1 : Type} [Group F1] {q : U →* F1}
  {KK : Type} [Field KK] (ac : F →* RingAut KK)

theorem action_eq_of_quotient_eq (hN : ∀ u : U, q u = 1 → ac u = 1) (u v : U) (h : q u = q v) : ac u = ac v := by
  have h1 : q (u⁻¹ * v) = 1 := by rw [map_mul, map_inv, h, inv_mul_cancel]
  have h2 : (v : F) = (u : F) * ((u⁻¹ * v : U) : F) := by
    rw [← Subgroup.coe_mul]; congr 1; group
  rw [h2, map_mul, hN _ h1, mul_one]

def descendedQuotientAction (hq : Function.Surjective q) (hN : ∀ u : U, q u = 1 → ac u = 1) : F1 →* RingAut KK where
  toFun y := ac ((Function.surjInv hq y : U) : F)
  map_one' := hN _ (Function.surjInv_eq hq 1)
  map_mul' a b := by
    show ac _ = ac _ * ac _
    rw [← map_mul, ← Subgroup.coe_mul]
    exact action_eq_of_quotient_eq ac hN _ _ (by rw [map_mul, Function.surjInv_eq hq, Function.surjInv_eq hq, Function.surjInv_eq hq])

theorem quotientAction_apply_quotient (hq : Function.Surjective q) (hN : ∀ u : U, q u = 1 → ac u = 1) (u : U) : descendedQuotientAction ac hq hN (q u) = ac u :=
  action_eq_of_quotient_eq ac hN _ _ (Function.surjInv_eq hq _)

theorem quotientAction_eq_surjInv (hq : Function.Surjective q) (hN : ∀ u : U, q u = 1 → ac u = 1) (y : F1) :
    descendedQuotientAction ac hq hN y = ac ((Function.surjInv hq y : U) : F) := rfl

theorem eq_one_of_quotientAction_eq_one (hq : Function.Surjective q) (hN : ∀ u : U, q u = 1 → ac u = 1) (hN' : ∀ f : F, ac f = 1 → ∃ v : U, q v = 1 ∧ (v : F) = f) (y : F1) :
    descendedQuotientAction ac hq hN y = 1 → y = 1 := by
  intro h
  obtain ⟨v, hv, e⟩ := hN' _ h
  rw [← Function.surjInv_eq hq y, ← Subtype.ext e, hv]

variable {k : Type} [Field k] [Algebra k KK] [TopologicalSpace F] [IsTopologicalGroup F] [TopologicalSpace F1]

theorem lin_quotientAction [CompactSpace U] [T2Space F1] (hq : Function.Surjective q) (hN : ∀ u : U, q u = 1 → ac u = 1) (hqc : Continuous q) (hlin : Lin k ac) :
    Lin k (descendedQuotientAction ac hq hN) := by
  refine ⟨fun y c => hlin.1 _ c, fun z => ?_⟩
  have hQ := (hqc.isClosedMap).isQuotientMap hqc hq
  refine hQ.isOpen_preimage.1 ?_
  have e : q ⁻¹' {y : F1 | descendedQuotientAction ac hq hN y z = z} = Subtype.val ⁻¹' {f : F | ac f z = z} := by
    ext u
    simp only [Set.mem_preimage, Set.mem_setOf_eq, quotientAction_apply_quotient ac hq hN]
  rw [e]
  exact (hlin.2 z).preimage continuous_subtype_val

theorem fix_quotientAction {M : Type} [Field M] [Algebra k M] {j' : M →ₐ[k] KK} (hq : Function.Surjective q) (hN : ∀ u : U, q u = 1 → ac u = 1) (h : Fix (ac.comp U.subtype) j') :
    Fix (descendedQuotientAction ac hq hN) j' := fun z => by
  rw [← h z]
  constructor
  · intro hz u
    have := hz (q u)
    rwa [quotientAction_apply_quotient ac hq hN] at this
  · intro hz y
    exact hz _

end

end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.RiemannHurwitz₂
