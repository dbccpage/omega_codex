import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.PlaceOverResidueField
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.GoodReduction02
import Gln.AnabelianGeometry.Foundations.Curves.DivisorDescent.AutomorphismAction
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section
variable {k L κ F : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [Field κ] [IsAlgClosed κ]
  [Field F] [Algebra k κ] [Algebra κ F] [Algebra L F]

theorem constantReduction_div (hF : B.IsFunField κ F) (hL : B.IsFunField k L) (htr : Algebra.trdeg k κ = 1)
    (hcomp : ∀ a, algebraMap L F (algebraMap k L a) = algebraMap κ F (algebraMap k κ a))
    (w : ValuationSubring κ) [Algebra (IsLocalRing.ResidueField w) L] (hw : w ≠ ⊤)
    (hk : ∀ c : k, algebraMap k κ c ∈ w)
    (hres : ∀ (c : k) (h : algebraMap k κ c ∈ w),
      algebraMap (IsLocalRing.ResidueField w) L (IsLocalRing.residue w ⟨_, h⟩) = algebraMap k L c)
    (G : PadicSections.V.GoodRed κ w F L) (hND : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique)
    (hxi : ∀ (xi : L →ₐ[k] κ) (P : B.HPlace κ F),
        (∀ a : L, P.1.valuation (algebraMap L F a - algebraMap κ F (xi a)) < 1) →
        ∀ W : B.HPlace (IsLocalRing.ResidueField w) L, W.1 = w.comap xi.toRingHom → G.RedAt P W)
    (hover : ∀ (P : B.HPlace κ F) (Q : B.HPlace (IsLocalRing.ResidueField w) L),
        P.1.comap (algebraMap L F) = Q.1 → G.RedAt P Q)
    (f : G.A) (hf : G.res f ≠ 0) :
    dvF k (G.res f) = Finsupp.mapDomain (reducedPlace hF hL htr hcomp w hw hk) (dvF κ (f : F)) := by
  have hset := isClosedEquicharValuedField_of_trdeg_one w hw hk htr
  haveI : IsAlgClosed (IsLocalRing.ResidueField w) := hset.2.2.1
  obtain ⟨-, -, hdivF, -, -, hdeg, -⟩ := PadicSections.V.CBaseT_base κ F hF
  have hval : G.A.valuation (f : F) = 1 := by
    by_contra hne
    exact hf ((G.res_eq_zero f).2 (lt_of_le_of_ne ((G.A.valuation_le_one_iff _).2 f.2) hne))
  have hf0 : (f : F) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hval
    exact zero_ne_one hval
  obtain ⟨D, hD⟩ := hdivF _ hf0
  have hdv : dvF κ (f : F) = D := by
    rw [dvF, dif_pos ⟨D, hD⟩]
    exact PadicSections.G.DivisorAutomorphismAction.isDivOf_unique hF (Exists.choose_spec _) hD
  have hRU := F0_holds.2.1 κ w F L (isClosedEquicharValuedField_iff_closedRankOne.1 hset) inferInstance G hND h f D f.2 hval hD
    (fun V _ => hdeg V)
  rw [PadicSections.V.Defs_red_mem G f.2] at hRU
  set rp := reducedPlace hF hL htr hcomp w hw hk with hrp
  set tR := placeOverConstantResidueField (L := L) w hw hk htr hres with htR
  have hpt : ∀ V hV, G.redPt2 h V hV = tR (rp V) := fun V hV =>
    (h V hV).2 _ _ (h V hV).1.choose_spec.1
      (constantReduction_redAt hF hL htr hcomp w hw hk hres G hxi hover V)
  have hrd : G.redDiv2 h D = Finsupp.mapDomain (tR ∘ rp) D := by
    rw [PadicSections.V.GoodRed.redDiv2, Finsupp.liftAddHom_apply, Finsupp.mapDomain]
    apply Finsupp.sum_congr
    intro V _
    rw [dif_pos (hdeg V), Finsupp.singleAddHom_apply, hpt]
    rfl
  have hinj : Function.Injective tR := by
    intro a b hab
    exact Subtype.ext (congrArg (fun V : B.HPlace (IsLocalRing.ResidueField w) L => V.1) hab)
  have hK : B.IsDivOf k L (G.res f) (Finsupp.mapDomain rp D) := by
    intro V t ht
    have := hRU (tR V) t ht
    rw [hrd, Finsupp.mapDomain_comp, Finsupp.mapDomain_apply_of_injective hinj] at this
    exact this
  have hne : G.res f ≠ 0 := hf
  rw [hdv, dvF, dif_pos ⟨_, hK⟩]
  exact PadicSections.G.DivisorAutomorphismAction.isDivOf_unique hL (Exists.choose_spec _) hK

end

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
