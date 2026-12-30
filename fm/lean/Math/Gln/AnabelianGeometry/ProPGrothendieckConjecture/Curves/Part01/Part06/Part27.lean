import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Filter IntermediateField ProPGrothendieck.CurveTowers.F Multiplicative
open AbsoluteGrothendieck.L0 (Qb)

theorem ordinaryKummerFormExists_of (ls : ProPGrothendieck.CurveTowers.A.P.LayersAreSmooth) : ProPGrothendieck.CurveTowers.A.P.OrdinaryKummerFormExists := by
  intro p _ Y T v D ζ t x a1 a2 a3 a4 a5 a6 a7 a8 O e s m ce sm
  have z (n) := (a3 n).1.pow_eq_one
  refine ⟨exists_ne_zero_resolvent_act_eq_smul T O ⟨⟨fun d => ζ m ^ (e d).toAdd.appr m, by rw [map_one, pow_appr_eq_pow_of_toZModPow_eq (a := 0) (z m) (by simp), pow_zero]⟩, fun a b => by
    rw [← pow_add]; exact pow_appr_eq_pow_of_toZModPow_eq (z m) (by rw [map_mul, toAdd_mul, map_add, Nat.cast_add]; rfl)⟩ ?_, fun r => ⟨fun y hy l => ⟨ce, (eventually_ge_atTop m).mono fun n le w hw => ?_⟩, fun h r0 => ⟨ce, ?_⟩⟩⟩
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
    have f : w ^ p ^ j / y ∈ fx _ T.af O := (tower_mem_fixedField_iff T _ _).2 fun d o => by
      rw [map_div₀, map_pow, hy.2 ⟨d, o⟩, hw.2 ⟨d, o⟩, smul_pow, pow_right_comm, c, ← pow_appr_eq_pow_of_toZModPow_eq (z m) ((PadicInt.cast_toZModPow m _ le _).symm.trans (ZMod.cast_natCast (pow_dvd_pow p le) _)),
        Algebra.smul_def, Algebra.smul_def, mul_div_mul_left _ _ ((map_ne_zero _).2 (pow_ne_zero _ ((a3 m).1.ne_zero (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))))]
    refine (Eq.trans_le (congrArg v ?_) (kummerBound_le sm f (div_ne_zero (pow_ne_zero _ w0) y0) _)).trans_lt l
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_one.2 (pow_pos (Fact.out : p.Prime).pos j)
    rw [D.leibniz_div, D.leibniz_pow, pow_add (p : T.KK), ← Nat.cast_pow p j, hq]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    field_simp
    ring
  · have hp : v p < 1 := by
      rw [← map_natCast (algebraMap (Qb p) _), a2, ← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap']
      exact Padic.norm_p_lt_one
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (v.nonneg p) hp).mul_const (v (D s))
    rw [zero_mul] at this
    refine (this.eventually_lt_const r0).mono fun n l y hy => ?_
    let U : OpenSubgroup Y.Q := ⟨(MulAction.stabilizer _ y).comap T.af, T.lin.2 y⟩
    have := ((ls p Y T v D ζ t x a1 a2 a3 a4 a5 a6 a7 a8).2 O).2 (O ⊓ U) inf_le_left (fun d o => ⟨o.1, (hy.2 ⟨d, o.1⟩).trans (by
      rw [h ⟨d, o.1⟩ o.2, pow_appr_eq_pow_of_toZModPow_eq (a := 0) (z n) (by simp), pow_zero, one_smul])⟩) s sm
    rw [sub_zero]
    exact (kummerBound_le this ((tower_mem_fixedField_iff T _ _).2 fun d o => o.2) hy.1 _).trans_lt (by rwa [map_mul, map_pow])
end ProPGrothendieck.CurveTowers.A.P
