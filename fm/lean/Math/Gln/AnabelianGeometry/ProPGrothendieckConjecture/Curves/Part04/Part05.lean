import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.Towers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.CurveTowers.F
open Filter IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
section
variable {k G : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group G] [TopologicalSpace G] (T : BranchedGaloisCover k G)
theorem fieldAction_smul (d : G) (c : k) (z : T.KK) : T.af d (c • z) = c • T.af d z := by
  rw [Algebra.smul_def, map_mul, (tower_mem_fixedField_iff T ⊤ _).1 (IntermediateField.algebraMap_mem _ c) d trivial, Algebra.smul_def]
theorem exists_ne_zero_resolvent_act_eq_smul [IsTopologicalGroup G] [CompactSpace G] (O : OpenSubgroup G) (ψ : O.toSubgroup →* k) (o : IsOpen (ψ.ker : Set O.toSubgroup)) : ∃ y ≠ 0, ∀ d : O.toSubgroup, T.af d y = ψ d • y := by
  have : CompactSpace O.toSubgroup := isCompact_iff_compactSpace.1 O.isClosed.isCompact
  have : Finite (_ ⧸ ψ.ker) := Subgroup.quotient_finite_of_isOpen _ o
  have := Fintype.ofFinite (_ ⧸ ψ.ker)
  let N := ψ.ker.map O.toSubgroup.subtype
  let E := fx k T.af N
  have h : ∀ s t : O.toSubgroup, (s : _ ⧸ ψ.ker) = t ↔ ∀ x : E, T.af s x = T.af t x := fun s t => by
    rw [QuotientGroup.eq, ← Subgroup.mem_map_iff_mem (f := O.toSubgroup.subtype) Subtype.val_injective]
    have e (x : T.KK) : T.af (s.1⁻¹ * t.1) x = x ↔ T.af s x = T.af t x := by
      rw [map_mul, map_inv]
      exact ((T.af s).symm_apply_eq (x := T.af t x) (y := x)).trans eq_comm
    exact ⟨fun m x => (e x).1 ((tower_mem_fixedField_iff T N _).1 x.2 _ m), fun m => MetabelianQuotients.tw_m T (V := N) (O.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ (ψ.ker.isClosed_of_isOpen o)) fun x => (e x).2 (m x)⟩
  let χ : _ ⧸ ψ.ker → E →* T.KK := fun q => (T.af q.out : T.KK →* T.KK).comp (E.val : E →* T.KK)
  have li := (linearIndependent_monoidHom E T.KK).comp χ fun q q' e => by
    rw [← q.out_eq', ← q'.out_eq']
    exact (h _ _).2 fun x => DFunLike.congr_fun e x
  obtain ⟨x, hx⟩ := Function.ne_iff.1 fun e => (((Group.isUnit _).map ψ).map (algebraMap k T.KK)).ne_zero (Fintype.linearIndependent_iff.1 li (fun q => algebraMap k _ (ψ q.out⁻¹)) e 1)
  rw [Finset.sum_apply] at hx
  refine ⟨_, hx, fun g => ?_⟩
  rw [map_sum, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft (g : _ ⧸ ψ.ker)) _ _ fun q => ?_
  have e : ((g * q.out : O.toSubgroup) : _ ⧸ ψ.ker) = ((g : _ ⧸ ψ.ker) * q).out := by rw [QuotientGroup.mk_mul, QuotientGroup.out_eq', QuotientGroup.out_eq']
  have e' : ψ g * ψ ((g : _ ⧸ ψ.ker) * q).out⁻¹ = ψ q.out⁻¹ := by
    have : ψ _ = 1 := QuotientGroup.eq.1 e.symm
    rw [← one_mul (ψ q.out⁻¹), ← this, ← map_mul ψ _ q.out⁻¹, ← mul_assoc, mul_inv_cancel_right, map_mul, mul_comm]
  change T.af g (algebraMap k _ (ψ q.out⁻¹) * T.af q.out x) = ψ g • (algebraMap k _ (ψ ((g : _ ⧸ ψ.ker) * q).out⁻¹) * T.af ((g : _ ⧸ ψ.ker) * q).out x)
  rw [← (h _ _).1 e, ← Algebra.smul_def, ← Algebra.smul_def, fieldAction_smul, smul_smul, e', Subgroup.coe_mul, map_mul]
  rfl
end
variable {p : ℕ} [Fact p.Prime]
theorem pow_appr_eq_pow_of_toZModPow_eq {M : Type} [Monoid M] {ζ : M} {m a : ℕ} (h : ζ ^ p ^ m = 1) {z : ℤ_[p]} (e : PadicInt.toZModPow m z = a) : ζ ^ z.appr m = ζ ^ a := by
  rw [pow_eq_pow_mod _ h, pow_eq_pow_mod a h, (ZMod.natCast_eq_natCast_iff' _ _ _).1 e]
theorem kummerBound_le {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D L} {s a : F} (h : IsSmoothWithCoordinate (p := p) v D L s) (m : a ∈ L) (n : a ≠ 0) (c : F) : v (c * D a / a) ≤ v (c * D s) := by
  rw [mul_div_assoc, map_mul, map_mul, map_div₀]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀' (v.pos n)).2 (h.2.2.2.2 a m).2) (v.nonneg c)
theorem kummerFormExists_of (ls : AllLayersSmoothWithCoordinate) : KummerFormExists := by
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
end ProPGrothendieck.CurveTowers.F
