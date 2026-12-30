import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerTrace.PicardTorsionEquivariant
import Gln.AnabelianGeometry.Foundations.Curves.KummerTrace.SplitSequenceTrace

noncomputable section

namespace PadicSections
namespace G
namespace SUnitsModPowers

open B PermutationTraceSumZero SplitExactTrace

variable {k F : Type} [Field k] [Field F] [Algebra k F]

instance picMod (n : ℕ) : Module (ZMod n) (Pic0Tors k F n) :=
  AddCommGroup.zmodModule (fun x => Subtype.ext (by rw [AddSubgroup.coe_nsmul]; exact x.2))

theorem card_fixed_places_perm_eq (s : ConstantPreservingAut₃ k F) {Sf : Finset (HPlace k F)} (hK : Keeps s Sf) :
    Nat.card {V : Sf // piS s hK V = V} = Nat.card {V : HPlace k F // V ∈ Sf ∧ HPlace.push s V = V} := by
  refine Nat.card_congr
    { toFun := fun V => ⟨V.1.1, V.1.2, ?_⟩
      invFun := fun V => ⟨⟨V.1, V.2.1⟩, ?_⟩
      left_inv := fun V => rfl
      right_inv := fun V => rfl }
  · have h := congrArg Subtype.val V.2
    change HPlace.push s.inv V.1.1 = V.1.1 at h
    conv_lhs => rw [← h]
    exact HPlace.push_inv s _
  · apply Subtype.ext
    change HPlace.push s.inv V.1 = V.1
    conv_lhs => rw [← V.2.2]
    exact HPlace.inv_push s _

variable [IsAlgClosed k]

theorem trace_X (hB : PadicSections.V.CurveBasicProperties.{0}) (hF : IsFunField k F) (hdeg : ∀ D ∈ Prin k F, HDiv.deg D = 0)
    (hd : PlaceDegreeAutInvariant.{0}) (n : ℕ) [hn1 : Fact (1 < n)]
    (hdiv : ∀ x : PicardZero k F, ∃ y : PicardZero k F, n • y = x) (s : ConstantPreservingAut₃ k F)
    {Sf : Finset (HPlace k F)} (hK : Keeps s Sf) (V0 : HPlace k F) (hV0 : V0 ∈ Sf)
    [Module.Free (ZMod n) (Pic0Tors k F n)] [Module.Finite (ZMod n) (Pic0Tors k F n)] :
    Module.Free (ZMod n) (Xq Sf n) ∧ Module.Finite (ZMod n) (Xq Sf n) ∧
      LinearMap.trace (ZMod n) (Xq Sf n) ((sX s hK n).toZModLinearMap n) =
        LinearMap.trace (ZMod n) (Pic0Tors k F n) ((Pic0Tors.push hd s n).toZModLinearMap n) +
          (Nat.card {V : HPlace k F // V ∈ Sf ∧ HPlace.push s V = V} : ZMod n) - 1 := by
  classical
  have hn : 0 < n := by have := hn1.out; omega
  haveI : NeZero n := ⟨hn.ne'⟩
  haveI : Nonempty Sf := ⟨⟨V0, hV0⟩⟩
  haveI := (sumZero_free_and_finite (R := ZMod n) (ι := Sf)).1
  haveI := (sumZero_free_and_finite (R := ZMod n) (ι := Sf)).2
  let rL : Xq Sf n →ₗ[ZMod n] sumZ Sf (ZMod n) :=
    LinearMap.codRestrict _ ((ordersOnPowerQuotient hB hF Sf n).toZModLinearMap n) (fun y => rQ_mem_sumZ hB hF hdeg Sf n y)
  have h := trace_add_of_shortExact ((iQ hB hF hdeg Sf n hn).toZModLinearMap n) rL (picardTorsionToUnitsModPowers_injective hB hF hdeg Sf n hn)
    (fun v => by
      obtain ⟨y, hy⟩ := exists_rQ_eq_of_mem_sumZ hB hF n hdiv Sf V0 hV0 v.1 v.2
      exact ⟨y, Subtype.ext hy⟩)
    (fun y => by
      have e := exact_mid hB hF hdeg Sf n hn y
      constructor
      · intro h0; exact e.1 (congrArg Subtype.val h0)
      · intro h0; exact Subtype.ext (e.2 h0))
    ((Pic0Tors.push hd s n).toZModLinearMap n) ((sX s hK n).toZModLinearMap n) (permOnSumZero (piS s hK))
    (fun x => (iQ_push_eq_sX hB hF hdeg hd s hK n hn x).symm)
    (fun y => Subtype.ext (rQ_sX_eq_funLeft hB hF s hK n y))
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, ?_⟩
  rw [h3, trace_permOnSumZero, Fintype.card_eq_nat_card, card_fixed_places_perm_eq]
  ring

end SUnitsModPowers
end G
end PadicSections
