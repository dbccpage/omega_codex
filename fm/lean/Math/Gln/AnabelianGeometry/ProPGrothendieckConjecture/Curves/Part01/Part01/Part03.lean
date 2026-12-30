import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part04

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Polynomial IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G
open AbsoluteGrothendieck.L0 (Qb)
theorem a3_of (_ : P.OrdinaryDiscs) (hA : P.A1) : P.A3 := by
  intro p hp Y T v D x hF na vc xT Dx O gd ζ η G y z mG G1 e ur hη d hd a ha
  subst hη
  let _ : Algebra ℚ_[p] T.KK := ((algebraMap (Qb p) T.KK).comp (algebraMap ℚ_[p] (Qb p))).toAlgebra
  have : IsScalarTower ℚ_[p] (Qb p) T.KK := .of_algebraMap_eq fun _ => rfl
  have := tower_isGalois_fixedField_top T
  have := a3_alg T.curveCondition.choose_spec (part05_lemma2 (gauss_part05_lemma1 na gd.1.1).2.1)
  exact a3_main na vc (AdjoinSimple.algebraMap_gen ℚ_[p] x) (a3_top x) gd z (tower_mem_fixedField_iff T _) (by rw [e]; exact add_mem (one_mem _) (IntermediateField.smul_mem _ mG))
    (fun W h => ((hA p Y T v D x hF na vc xT Dx O gd ζ _ G y z mG G1 e ur).2 rfl W h).1) hd ha
end ProPGrothendieck.CurveTowers.A.P
