import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PicardReduction.PushforwardCompatibility
import Gln.AnabelianGeometry.Foundations.Curves.PicardReduction.TorsionSurjective
import Gln.AnabelianGeometry.Foundations.Curves.PicardReduction.ChangeOfConstantsPicard
import Gln.AnabelianGeometry.Foundations.Curves.PicardReduction.LiftingClasses
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristic
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.ClosedRankOne

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem picTorsion_equiv_of_good_reduction {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F]
    [Algebra E F] {k0 Fb : Type} [Field k0] [Field Fb] [Algebra k0 Fb]
    [Algebra (IsLocalRing.ResidueField O) Fb]
    (hS : Set.range (algebraMap (IsLocalRing.ResidueField O) Fb) = Set.range (algebraMap k0 Fb))
    (hset : IsClosedEquicharRankOneValuedField E O) (G : GoodRed E O F Fb) (nd : G.NoDefect) (hall0 : AllDegOne k0 Fb)
    (l : ℕ) (hl : l.Prime) (hl0 : (l : IsLocalRing.ResidueField O) ≠ 0) (c : ℕ) :
    ∃ φ : Pic0Tors E F (l ^ c) ≃+ Pic0Tors k0 Fb (l ^ c),
      ∀ (s : ConstantPreservingAut₃ E F) (sb : ConstantPreservingAut₃ (IsLocalRing.ResidueField O) Fb) (s0 : ConstantPreservingAut₃ k0 Fb),
        AutReducesTo G s sb → s0.σ = sb.σ → ∀ x,
          φ (Pic0Tors.push placeDegreeAutInvariant_holds.{0} s (l ^ c) x) =
            Pic0Tors.push placeDegreeAutInvariant_holds.{0} s0 (l ^ c) (φ x) := by
  have hC : ClosedRk1G E O := closedRankOne_of_isClosedEquicharValuedField hset
  have : IsAlgClosed E := hset.1
  have : IsAlgClosed (IsLocalRing.ResidueField O) := hset.2.2.1
  have hperf : PerfectField (IsLocalRing.ResidueField O) := inferInstance
  have h := F0_holds.1 _ O F Fb hC hperf G nd
  have hall : AllDegOne E F := (CBaseT_base E F G.fun_F).2.2.2.2.2.1
  have hallb : AllDegOne (IsLocalRing.ResidueField O) Fb :=
    (CBaseT_base _ Fb G.isFunField_reduction).2.2.2.2.2.1
  have hallbB : ∀ V : HPlace (IsLocalRing.ResidueField O) Fb, V.deg = 1 := hallb
  have hall0B : ∀ V : HPlace k0 Fb, V.deg = 1 := hall0
  have hd := redDiv2_mem_div0 G h hall hallb
  have hp' := F0_holds.2.2.1 _ O F Fb hC hperf G nd h hall
  have hN : ((l ^ c : ℕ) : IsLocalRing.ResidueField O) ≠ 0 := by
    rw [Nat.cast_pow]; exact pow_ne_zero _ hl0
  have hinj := F0_holds.2.2.2.2.2.1 _ O F Fb hC hperf hall G nd h hd hp' (l ^ c) hN
  set B := PicZeroMapOfRangeEq hS hallbB hall0B with hB
  set r := G.pic0Red2 h hd hp' with hr
  let f : Pic0Tors E F (l ^ c) →+ Pic0Tors k0 Fb (l ^ c) :=
    ((B.comp r).comp (Pic0Tors E F (l ^ c)).subtype).codRestrict _ fun x => by
      have hx : (l ^ c) • (x : PicardZero E F) = 0 := x.2
      change (l ^ c) • B (r x) = 0
      rw [← map_nsmul, ← map_nsmul, hx, map_zero, map_zero]
  have hfinj : Function.Injective f := by
    intro a b hab
    have h1 : B (r a) = B (r b) := congrArg Subtype.val hab
    have h2 : r a = r b := by
      have := congrArg (PicZeroMapOfRangeEq hS.symm hall0B hallbB) h1
      rw [hB, picZeroMapOfRangeEq_inv, picZeroMapOfRangeEq_inv] at this
      exact this
    apply Subtype.ext
    apply sub_eq_zero.1
    apply hinj _ ((Pic0Tors _ _ _).sub_mem a.2 b.2)
    rw [map_sub, h2, sub_self]
  have hfsurj : Function.Surjective f := by
    intro yb
    have hy' : PicZeroMapOfRangeEq hS.symm hall0B hallbB yb ∈
        Pic0Tors (IsLocalRing.ResidueField O) Fb (l ^ c) := by
      have hy : (l ^ c) • (yb : PicardZero k0 Fb) = 0 := yb.2
      change (l ^ c) • _ = 0
      rw [← map_nsmul, hy, map_zero]
    obtain ⟨x, hx, hxr⟩ := pic0Reduction_torsion_surjective class_lifting_equal_characteristic F0_holds.2.2.2.2.1 hset hall G nd h hd
      hp' l hl hl0 c _ hy'
    refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
    change B (r x) = yb
    rw [hr, hxr, hB]
    exact picZeroMapOfRangeEq_inv hS.symm hall0B hallbB yb
  refine ⟨AddEquiv.ofBijective f ⟨hfinj, hfsurj⟩, fun s sb s0 hs hs0 x => ?_⟩
  apply Subtype.ext
  change B (r (PicardZero.push placeDegreeAutInvariant_holds.{0} s x)) =
    PicardZero.push placeDegreeAutInvariant_holds.{0} s0 (B (r x))
  rw [hr, pic0Reduction_push G h hd hp' hs, hB, picZeroMapOfRangeEq_push hS hallbB hall0B sb s0 hs0]

end G
end PadicSections
