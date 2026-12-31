import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierReduction.Statement
import Gln.AnabelianGeometry.Foundations.Valuations.RationalFunctionClosure.Statement
import Gln.AnabelianGeometry.Foundations.Curves.PicardReduction.PushforwardCompatibility
import Gln.AnabelianGeometry.Foundations.Curves.PicardReduction.TorsionSurjective
import Gln.AnabelianGeometry.Foundations.Curves.PicardReduction.ChangeOfConstantsAutomorphisms
import Gln.AnabelianGeometry.Foundations.Curves.PicardReduction.ChangeOfConstantsPicard
import Gln.AnabelianGeometry.Foundations.Curves.PicardReduction.LiftingClasses
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristic
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.ClosedRankOne

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem picTorsion_goodReduction_of_fibres (hGood : ArtinSchreierGoodReduction) (hFib : ArtinSchreierFibresExist)
    (hVal : RatFuncClosureValuationRings) : PicTorsionGoodReduction := by
  intro l p _ hp hp2 hlp F _ _ _ hF Y _ _ z y σ κ hG t₀
  obtain ⟨Y₀, _, _, z₀, y₀, κ₀, exists_place_above₆, hfrob⟩ :=
    hFib p hp hp2 F hF (algebraMap F (AlgebraicClosure F) t₀)
  obtain ⟨s, hs⟩ := hfrob t₀ rfl
  refine ⟨Y₀, inferInstance, inferInstance, z₀, y₀, κ₀, exists_place_above₆, (hVal F).2.1 t₀, ?_⟩
  intro w hw hwt c hc
  obtain ⟨hset, e, he⟩ := (hVal F).1 w hw
  have hq : 2 ≤ Fintype.card F := by rw [hF]; nlinarith [hp.two_le]
  have ht₀w : algebraMap F (RatFuncClosure F) t₀ ∈ w :=
    mem_valuationSubring_of_pow_eq_self₃ w hq (by rw [← map_pow, FiniteField.pow_card])
  have hzw : HE.ratFuncVariableInClosure (F := F) ∈ w := by
    have h1 : HE.ratFuncVariableInClosure (F := F) - algebraMap F (RatFuncClosure F) t₀ ∈ w :=
      (w.valuation_le_one_iff _).1 (le_of_lt hwt)
    simpa using w.add_mem _ _ h1 ht₀w
  have hint : ¬ 1 < w.valuation (HE.ratFuncVariableInClosure (F := F)) :=
    not_lt.2 ((w.valuation_le_one_iff _).2 hzw)
  have ht0 : ∀ ht : HE.ratFuncVariableInClosure (F := F) ∈ w,
      e (IsLocalRing.residue w ⟨_, ht⟩) = algebraMap F (AlgebraicClosure F) t₀ := fun ht => by
    rw [residue_eq_of_valuation_sub_lt_one₂ w ht ht₀w hwt, he]
  letI : Algebra (IsLocalRing.ResidueField w) Y₀ :=
    ((algebraMap (AlgebraicClosure F) Y₀).comp e.toRingHom).toAlgebra
  obtain ⟨G, nd, -, -, -, -, hκ, hσ⟩ :=
    hGood p hp hp2 F hF Y z y σ κ hG w hw hint e he _ ht0 Y₀ z₀ y₀ κ₀ exists_place_above₆
  have hC : ClosedRk1G (RatFuncClosure F) w := closedRankOne_of_isClosedEquicharValuedField hset
  haveI : IsAlgClosed (IsLocalRing.ResidueField w) := hset.2.2.1
  have hperf : PerfectField (IsLocalRing.ResidueField w) := inferInstance
  have h := F0_holds.1 _ w Y Y₀ hC hperf G nd
  have hall : AllDegOne (RatFuncClosure F) Y := (CBaseT_base (RatFuncClosure F) Y G.fun_F).2.2.2.2.2.1
  have hallb : AllDegOne (IsLocalRing.ResidueField w) Y₀ :=
    (CBaseT_base _ Y₀ G.isFunField_reduction).2.2.2.2.2.1
  have hall0 : AllDegOne (AlgebraicClosure F) Y₀ := (CBaseT_base _ Y₀ exists_place_above₆.1).2.2.2.2.2.1
  have hallbB : ∀ V : HPlace (IsLocalRing.ResidueField w) Y₀, V.deg = 1 := hallb
  have hall0B : ∀ V : HPlace (AlgebraicClosure F) Y₀, V.deg = 1 := hall0
  have hd := redDiv2_mem_div0 G h hall hallb
  have hp' := F0_holds.2.2.1 _ w Y Y₀ hC hperf G nd h hall
  have hS : Set.range (algebraMap (IsLocalRing.ResidueField w) Y₀) =
      Set.range (algebraMap (AlgebraicClosure F) Y₀) := by
    ext a
    constructor
    · rintro ⟨b, rfl⟩; exact ⟨e b, rfl⟩
    · rintro ⟨b, rfl⟩
      refine ⟨e.symm b, ?_⟩
      change algebraMap _ Y₀ (e (e.symm b)) = _
      rw [RingEquiv.apply_symm_apply]
  have hN : ((l ^ c : ℕ) : IsLocalRing.ResidueField w) ≠ 0 := by
    intro h0
    have h1 : ((l ^ c : ℕ) : AlgebraicClosure F) = 0 := by
      rw [← map_natCast e, h0, map_zero]
    rw [CharP.cast_eq_zero_iff (AlgebraicClosure F) p] at h1
    exact hlp ((Nat.prime_dvd_prime_iff_eq hp (Fact.out)).1 (hp.dvd_of_dvd_pow h1)).symm
  have hl0 : ((l : ℕ) : IsLocalRing.ResidueField w) ≠ 0 := by
    intro h0
    have h1 : ((l : ℕ) : AlgebraicClosure F) = 0 := by
      rw [← map_natCast e, h0, map_zero]
    rw [CharP.cast_eq_zero_iff (AlgebraicClosure F) p] at h1
    exact hlp ((Nat.prime_dvd_prime_iff_eq hp (Fact.out)).1 h1).symm
  have hinj := F0_holds.2.2.2.2.2.1 _ w Y Y₀ hC hperf hall G nd h hd hp' (l ^ c) hN
  set B := PicZeroMapOfRangeEq hS hallbB hall0B with hB
  set r := G.pic0Red2 h hd hp' with hr
  let f : Pic0Tors (RatFuncClosure F) Y (l ^ c) →+ Pic0Tors (AlgebraicClosure F) Y₀ (l ^ c) :=
    ((B.comp r).comp (Pic0Tors (RatFuncClosure F) Y (l ^ c)).subtype).codRestrict _ fun x => by
      have hx : (l ^ c) • (x : PicardZero (RatFuncClosure F) Y) = 0 := x.2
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
        Pic0Tors (IsLocalRing.ResidueField w) Y₀ (l ^ c) := by
      have hy : (l ^ c) • (yb : PicardZero (AlgebraicClosure F) Y₀) = 0 := yb.2
      change (l ^ c) • _ = 0
      rw [← map_nsmul, hy, map_zero]
    obtain ⟨x, hx, hxr⟩ := pic0Reduction_torsion_surjective class_lifting_equal_characteristic F0_holds.2.2.2.2.1 hset hall G nd h hd
      hp' l Fact.out hl0 c _ hy'
    refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
    change B (r x) = yb
    rw [hr, hxr, hB]
    exact picZeroMapOfRangeEq_inv hS.symm hall0B hallbB yb
  refine ⟨AddEquiv.ofBijective f ⟨hfinj, hfsurj⟩, fun h' x => ?_, fun g hg => ?_⟩
  · have hcommκ : AutReducesTo G (ConstAutOfAlgEquiv (κ h')) (ConstAutOfRangeEq hS (ConstAutOfAlgEquiv (κ₀ h'))) :=
      fun a ha => hκ h' a ha
    apply Subtype.ext
    change B (r (PicardZero.push placeDegreeAutInvariant_holds.{0} (ConstAutOfAlgEquiv (κ h')) x)) =
      PicardZero.push placeDegreeAutInvariant_holds.{0} (ConstAutOfAlgEquiv (κ₀ h')) (B (r x))
    rw [hr, pic0Reduction_push G h hd hp' hcommκ, hB,
      picZeroMapOfRangeEq_push hS hallbB hall0B _ (ConstAutOfAlgEquiv (κ₀ h')) rfl]
  · have hcard := (hVal F).2.2 w hw t₀ hwt
    have hcommF : AutReducesTo G (GenericCurveGaloisAut σ hG.2.2.2.2.1 g) (ConstAutOfRangeEq hS s) := by
      intro a ha
      refine hσ g hg.1 s.σ hs.2.1 hs.2.2 (fun c hc hgc => ?_) a ha
      rw [hs.1]
      congr 1
      have h3 := hg.2 c hc
      rw [hcard] at h3
      rw [residue_eq_of_valuation_sub_lt_one₂ w hgc (pow_mem hc _) h3, ← map_pow e]
      congr 1
    refine ⟨s, hs, fun x => ?_⟩
    apply Subtype.ext
    change B (r (PicardZero.push placeDegreeAutInvariant_holds.{0} (GenericCurveGaloisAut σ hG.2.2.2.2.1 g) x)) =
      PicardZero.push placeDegreeAutInvariant_holds.{0} s (B (r x))
    rw [hr, pic0Reduction_push G h hd hp' hcommF, hB, picZeroMapOfRangeEq_push hS hallbB hall0B _ s rfl]

end G
end PadicSections
