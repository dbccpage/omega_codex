import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.L
open Filter IntermediateField ProPGrothendieck.CurveTowers.F Multiplicative
open AbsoluteGrothendieck.L0 (Qb)

theorem localKummerFormExists_holds : ProPGrothendieck.CurveTowers.T.L.LocalKummerFormExists := by
  intro p _ Y T v D x ζ O _ _ _ _ _ _ a3 e s m ce sm
  have z (n) := (a3 n).1.pow_eq_one
  refine ⟨section12_lemma22 T O ⟨⟨fun d => ζ m ^ (e d).toAdd.appr m, by rw [map_one, pow_appr_eq_pow_of_toZModPow_eq (a := 0) (z m) (by simp), pow_zero]⟩, fun a b => by
    rw [← pow_add]; exact pow_appr_eq_pow_of_toZModPow_eq (z m) (by rw [map_mul, toAdd_mul, map_add, Nat.cast_add]; rfl)⟩ ?_, fun r y hy l => ⟨ce, (eventually_ge_atTop m).mono fun n le w hw => ?_⟩⟩
  · convert (((MeasureValuedCocycles.isLocallyConstant_toZModPow₉ m).comp_continuous (continuous_toAdd.comp ce)).comp fun a => ζ m ^ a.val).isOpen_fiber 1 using 1
    exact Set.ext fun d => Eq.congr_left (pow_appr_eq_pow_of_toZModPow_eq (z m) (ZMod.natCast_zmod_val _).symm)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
    have c : ζ (m + j) ^ p ^ j = ζ m := by
      clear le hw
      induction j with
      | zero => simp
      | succ j i => rw [pow_succ', pow_mul, ← add_assoc, (a3 _).2, i]
    have y0 := hy.1
    have w0 := hw.1
    have f : w ^ p ^ j / y ∈ fx _ T.af O := (section12_lemma19 T _ _).2 fun d o => by
      rw [map_div₀, map_pow, hy.2 ⟨d, o⟩, hw.2 ⟨d, o⟩, smul_pow, pow_right_comm, c, ← pow_appr_eq_pow_of_toZModPow_eq (z m) ((PadicInt.cast_toZModPow m _ le _).symm.trans (ZMod.cast_natCast (pow_dvd_pow p le) _)),
        Algebra.smul_def, Algebra.smul_def, mul_div_mul_left _ _ ((map_ne_zero _).2 (pow_ne_zero _ ((a3 m).1.ne_zero (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))))]
    refine (Eq.trans_le (congrArg v ?_) (kummerBound_le sm f (div_ne_zero (pow_ne_zero _ w0) y0) _)).trans_lt l
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_one.2 (pow_pos (Fact.out : p.Prime).pos j)
    rw [D.leibniz_div, D.leibniz_pow, pow_add (p : T.KK), ← Nat.cast_pow p j, hq]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    field_simp
    ring
end ProPGrothendieck.CurveTowers.T.L
