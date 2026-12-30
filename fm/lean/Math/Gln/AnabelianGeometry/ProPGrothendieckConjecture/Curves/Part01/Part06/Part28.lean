import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open ProPGrothendieck.CurveTowers.F Multiplicative
theorem ordinaryKummerRootsExist_of : ProPGrothendieck.CurveTowers.A.P.OrdinaryKummerRootsExist := by
  intro p _ Y T v D x fl _ _ _ _ ζ O _ _ a3 m
  have z (n) := (a3 n).1.pow_eq_one
  refine ⟨fun e ce => exists_ne_zero_resolvent_act_eq_smul T O ⟨⟨fun d => ζ m ^ (e d).toAdd.appr m, by rw [map_one, pow_appr_eq_pow_of_toZModPow_eq (a := 0) (z m) (by simp), pow_zero]⟩, fun a b => by
    rw [← pow_add]; exact pow_appr_eq_pow_of_toZModPow_eq (z m) (by rw [map_mul, toAdd_mul, map_add, Nat.cast_add]; rfl)⟩ ?_, fun N σ ⟨_, c, _⟩ => fl σ c _ m (by rw [← map_pow, z, map_one])⟩
  convert (((MeasureValuedCocycles.isLocallyConstant_toZModPow₉ m).comp_continuous (continuous_toAdd.comp ce)).comp fun a => ζ m ^ a.val).isOpen_fiber 1 using 1
  exact Set.ext fun d => Eq.congr_left (pow_appr_eq_pow_of_toZModPow_eq (z m) (ZMod.natCast_zmod_val _).symm)
theorem ordinaryKummerRootsExist_holds : ProPGrothendieck.CurveTowers.A.P.OrdinaryKummerRootsExist := ordinaryKummerRootsExist_of
end ProPGrothendieck.CurveTowers.A.P
