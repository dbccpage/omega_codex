import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierReduction.Statement
import Gln.AnabelianGeometry.Foundations.Valuations.RationalFunctionClosure.Statement
import Gln.AnabelianGeometry.Foundations.Curves.PicardReduction.PushforwardCompatibility
import Gln.AnabelianGeometry.Foundations.Curves.PicardReduction.TorsionSurjective
import Gln.AnabelianGeometry.Foundations.Curves.PicardReduction.ChangeOfConstantsAutomorphisms
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristic
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.ClosedRankOne

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem picTorsion_unramified_off_infinity_of_goodReduction (hGood : ArtinSchreierGoodReduction) (hFib : ArtinSchreierFibresExist)
    (hVal : RatFuncClosureValuationRings) : PicTorsionUnramifiedOffInfinity := by
  intro l p _ hp hp2 hlp F _ _ _ hF Y _ _ z y σ κ hG c w hw hint g hg x
  obtain ⟨hset, e, he⟩ := (hVal F).1 w hw
  have hzw : HE.ratFuncVariableInClosure (F := F) ∈ w := by
    rw [← w.valuation_le_one_iff]; exact not_lt.1 hint
  obtain ⟨Y₀, _, _, z₀, y₀, κ₀, exists_place_above₆, -⟩ :=
    hFib p hp hp2 F hF (e (IsLocalRing.residue w ⟨_, hzw⟩))
  letI : Algebra (IsLocalRing.ResidueField w) Y₀ :=
    ((algebraMap (AlgebraicClosure F) Y₀).comp e.toRingHom).toAlgebra
  obtain ⟨G, nd, -, -, -, -, -, hσ⟩ :=
    hGood p hp hp2 F hF Y z y σ κ hG w hw hint e he _ (fun _ => rfl) Y₀ z₀ y₀ κ₀ exists_place_above₆
  have hC : ClosedRk1G (RatFuncClosure F) w := closedRankOne_of_isClosedEquicharValuedField hset
  haveI : IsAlgClosed (IsLocalRing.ResidueField w) := hset.2.2.1
  have hperf : PerfectField (IsLocalRing.ResidueField w) := inferInstance
  have h := F0_holds.1 _ w Y Y₀ hC hperf G nd
  have hall : AllDegOne (RatFuncClosure F) Y := (CBaseT_base (RatFuncClosure F) Y G.fun_F).2.2.2.2.2.1
  have hallb : AllDegOne (IsLocalRing.ResidueField w) Y₀ :=
    (CBaseT_base _ Y₀ G.isFunField_reduction).2.2.2.2.2.1
  have hd := redDiv2_mem_div0 G h hall hallb
  have hp' := F0_holds.2.2.1 _ w Y Y₀ hC hperf G nd h hall
  have hcomm : AutReducesTo G (GenericCurveGaloisAut σ hG.2.2.2.2.1 g) ConstAutRefl := by
    intro a ha
    refine hσ g hg.1 (RingEquiv.refl Y₀) rfl rfl (fun c hc hgc => ?_) a ha
    rw [residue_eq_of_valuation_sub_lt_one₂ w hgc hc (hg.2 c hc)]
    rfl
  have hN : ((l ^ c : ℕ) : IsLocalRing.ResidueField w) ≠ 0 := by
    intro h0
    have h1 : ((l ^ c : ℕ) : AlgebraicClosure F) = 0 := by
      rw [← map_natCast e, h0, map_zero]
    rw [CharP.cast_eq_zero_iff (AlgebraicClosure F) p] at h1
    exact hlp ((Nat.prime_dvd_prime_iff_eq hp (Fact.out)).1 (hp.dvd_of_dvd_pow h1)).symm
  apply Subtype.ext
  have key := pic0Reduction_push G h hd hp' hcomm (x : PicardZero (RatFuncClosure F) Y)
  rw [pic0_push_constAutRefl] at key
  have hinj := F0_holds.2.2.2.2.2.1 _ w Y Y₀ hC hperf hall G nd h hd hp' (l ^ c) hN
  have hmem : PicardZero.push placeDegreeAutInvariant_holds.{0} (GenericCurveGaloisAut σ hG.2.2.2.2.1 g)
      (x : PicardZero (RatFuncClosure F) Y) - x ∈ Pic0Tors (RatFuncClosure F) Y (l ^ c) :=
    (Pic0Tors _ _ _).sub_mem (Pic0Tors.push placeDegreeAutInvariant_holds.{0} _ _ x).2 x.2
  have := hinj _ hmem (by rw [map_sub, key, sub_self])
  exact sub_eq_zero.1 this

end G
end PadicSections
