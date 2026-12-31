import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part26
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section23.Part24
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.U.W ProPGrothendieck.CurveTowers.U.M Multiplicative
open ProPGrothendieck.CurveTowers.A.P (Su cu DistinguishedElements)
open ProPGrothendieck.CurveTowers.T.B (Lw mem_Lk_iff isOpen_Lk abv_p_eq_inv conj_mem_normal_closure_powers lt_cl)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {r : ℕ} {S : CuspidalExtension.ProPSurfaceGroup p 1 (r + 1) Y.Q} {V : Fin (r + 1) → ValuationSubring T.KK} {y : T.KK} {ζ : ℕ → Qb p}
theorem unramified_iff_cusp_generator_fixes (c : M.EllipticCuspCondition T S V) (i q) : IsUnramifiedAtPlace T y (mv T q (V i)) ↔ T.af (cu S i q) y = y := by
  refine ⟨fun h => h _ (by rw [cu, ← translate_mul_eq_translate_translate, inv_mul_cancel_right, translate_mul_eq_translate_translate, ((c.1 i).2 _).2 ⟨_, rfl⟩]), fun h d o => ?_⟩
  obtain ⟨t, e⟩ := ((c.1 i).2 (q⁻¹ * d * q)).1 (by rw [translate_mul_eq_translate_translate, translate_mul_eq_translate_translate, o, ← translate_mul_eq_translate_translate, inv_mul_cancel, w2_m1])
  have : q * S.c i (ofAdd t.toAdd) * q⁻¹ ∈ (MulAction.stabilizer (RingAut T.KK) y).comap T.af :=
    PadicInt.denseRange_natCast.induction_on (p := fun τ => q * S.c i (ofAdd τ) * q⁻¹ ∈ (MulAction.stabilizer (RingAut T.KK) y).comap T.af) _
      ((Subgroup.isClosed_of_isOpen _ (T.lin.2 y)).preimage (f := fun τ : ℤ_[p] => q * S.c i (ofAdd τ) * q⁻¹) (by fun_prop)) fun k => by
        rw [← nsmul_one, ofAdd_nsmul, map_pow, ← conj_pow]; exact pow_mem h k
  rw [ofAdd_toAdd, e, show q * (q⁻¹ * d * q) * q⁻¹ = d by group] at this
  exact this
theorem unramified_or_conjugatePlaces (c : M.EllipticCuspCondition T S V) (l : Lw S) (g0 : l.G 0 = (0, 1)) {n b : ℕ} (h : y ∈ fx (Qb p) T.af (l.CuspPowerSubgroup n b)) {W} (pl : IsPlaceTrivialOnConstants (Qb p) W) :
    IsUnramifiedAtPlace T y W ∨ PlaceRelationOverLayer T l.U (V 0) W ∨ b ≠ 0 ∧ ∃ m ∈ l.𝓜, PlaceRelationOverLayer T l.U (mv T (l.G m.succ).2 (V (l.G m.succ).1)) W := by
  refine or_iff_not_imp_left.2 fun o => ?_
  obtain ⟨d, o'⟩ := not_forall.1 o
  obtain ⟨d1, d2⟩ := Classical.not_imp.1 o'
  obtain ⟨i, q, rfl⟩ := c.2 W d pl (by rintro rfl; exact d2 (tower_action_one y)) d1
  obtain ⟨m, ⟨u1, u2⟩, -⟩ := l.cs.2.1 (i, q)
  have cw : PlaceRelationOverLayer T l.U (mv T (l.G m).2 (V (l.G m).1)) (mv T q (V i)) := ⟨_, u2, by rw [← translate_mul_eq_translate_translate, inv_mul_cancel_right, ← u1]⟩
  rcases m.eq_zero_or_eq_succ with rfl | ⟨m, rfl⟩
  · exact .inl (by rwa [g0, w2_m1] at cw)
  refine .inr (by_contra fun z => o ((unramified_iff_cusp_generator_fixes c i q).2 (tower_mem_fixedField_iff₂.1 h _ ?_)))
  have e : (if m ∈ l.𝓜 then p ^ b else 1) = 1 := by
    split_ifs with j
    · rw [show b = 0 from by_contra fun b0 => z ⟨b0, m, j, cw⟩, pow_zero]
    · rfl
  have := conj_mem_normal_closure_powers l.x _ u2 (show _ ∈ l.CuspPowerSubgroup n b from Subgroup.le_topologicalClosure _ ⟨_, Subgroup.subset_normalClosure (Set.mem_range_self m.succ.succ), rfl⟩)
  simp only [Fin.cons_succ, e, pow_one, Subgroup.coe_subtype, l.cs.1 m] at this
  rw [show cu S i q = q * (l.G m.succ).2⁻¹ * cu S i (l.G m.succ).2 * (q * (l.G m.succ).2⁻¹)⁻¹ by simp only [cu]; group]
  rw [← u1] at this
  exact this
theorem mc_le (l : Lw S) : l.N ≤ CurveTowers.T.B.CharacterLevelSubgroup₂ l.s l.k := by
  refine Subgroup.topologicalClosure_minimal _ (Subgroup.map_mono (Subgroup.normalClosure_le_normal (Set.range_subset_iff.2 (Fin.cases (by simp) (Fin.cases ?_ fun m => pow_mem ?_ _))))) (Subgroup.isClosed_of_isOpen _ (isOpen_Lk l.cl.2.1 _))
  · refine Ideal.mem_span_singleton.2 ?_
    show _ ∣ (l.s (l.x 1 ^ p ^ l.k)).toAdd
    simp [l.cl.2.2.2.2.2.1]
  · obtain ⟨d, e, -, o⟩ := l.cl.2.2.2.2.2.2 (l.G m.succ).1 (l.G m.succ).2
    rw [show l.x m.succ.succ = d from Subtype.ext ((l.cs.1 m).trans e.symm)]
    exact Subgroup.mem_comap.2 (o ▸ one_mem _)
theorem abv_div_sub_one_lt_one {F : Type} [Field F] {v : AbsoluteValue F ℝ} (na : IsNonarchimedean v) {a b : F} (h : v (a - 1) < 1) (h' : v (b - 1) < 1) : v (a / b - 1) < 1 := by
  have := g2_one na h' v.map_one
  rw [div_sub_one (fun o => by simp [o] at this), map_div₀, this, div_one, ← sub_add_sub_cancel _ 1]
  exact (na _ _).trans_lt (max_lt h (by rwa [v.map_sub]))
section
variable (hζ : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m)
include hζ
theorem exists_kummerRoot_of_continuous (O : OpenSubgroup Y.Q) (e : O.toSubgroup →* Multiplicative ℤ_[p]) (ce : Continuous e) (m : ℕ) : ∃ y, Km T ζ e m y := by
  have z (n) := (hζ n).1.pow_eq_one
  refine exists_ne_zero_resolvent_act_eq_smul T O ⟨⟨fun d => ζ m ^ (e d).toAdd.appr m, by rw [map_one, pow_appr_eq_pow_of_toZModPow_eq (a := 0) (z m) (by simp), pow_zero]⟩, fun a b => by
    rw [← pow_add]; exact pow_appr_eq_pow_of_toZModPow_eq (z m) (by rw [map_mul, toAdd_mul, map_add, Nat.cast_add]; rfl)⟩ ?_
  convert (((MeasureValuedCocycles.isLocallyConstant_toZModPow₉ m).comp_continuous (continuous_toAdd.comp ce)).comp fun a => ζ m ^ a.val).isOpen_fiber 1 using 1
  exact Set.ext fun d => Eq.congr_left (pow_appr_eq_pow_of_toZModPow_eq (z m) (ZMod.natCast_zmod_val _).symm)
theorem rootOfUnity_succ_pow_appr (a : ℕ) (x : ℤ_[p]) : ζ (a + 1) ^ ((p : ℤ_[p]) ^ a * x).appr (a + 1) = ζ 1 ^ x.appr 1 := by
  have c : ζ (a + 1) ^ p ^ a = ζ 1 := by
    induction a with
    | zero => simp
    | succ j i => rw [pow_succ', pow_mul, (hζ _).2, i]
  rw [← c, ← pow_mul]
  refine pow_appr_eq_pow_of_toZModPow_eq (hζ _).1.pow_eq_one ?_
  rw [← map_natCast (PadicInt.toZModPow (a + 1)), ← RingHom.sub_mem_ker_iff, PadicInt.ker_toZModPow, Ideal.mem_span_singleton, pow_add, Nat.cast_mul, Nat.cast_pow, ← mul_sub]
  exact mul_dvd_mul_left _ (Ideal.mem_span_singleton.1 (PadicInt.appr_spec 1 x))
variable {O : Subgroup Y.Q} {e : O →* Multiplicative ℤ_[p]} {m : ℕ} (h : Km T ζ e m y)
include h
theorem pow_prime_pow_mem_fixedField₂ : y ^ p ^ m ∈ fx (Qb p) T.af O := tower_mem_fixedField_iff₂.2 fun d o => by rw [map_pow, h.2 ⟨d, o⟩, smul_pow, pow_right_comm, (hζ m).1.pow_eq_one, one_pow, one_smul]
theorem mc_one (d : O) (o : (e d).toAdd = 0) : T.af d y = y := by rw [h.2, o, pow_appr_eq_pow_of_toZModPow_eq (a := 0) (hζ m).1.pow_eq_one (by simp), pow_zero, one_smul]
end
theorem mc_two {v : AbsoluteValue T.KK ℝ} (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) {D : Derivation (Qb p) T.KK T.KK} {U U' R} {θ : Qb p} (hθ : IsPrimitiveRoot θ p) {c : Y.Q} {z : T.KK}
    (h : ∀ y, M.HasRootsUnramifiedOffOrbits T U U' R y → ∃ m : ℤ, v (z * (p * D y / y) - m) < 1 ∧ ((p : ℤ) ∣ m ↔ T.af c y = y)) : ∃ u : ℤ, ∀ y, M.HasRootsUnramifiedOffOrbits T U U' R y → T.af c y = θ ^ u • y → v (z * (p * D y / y) - 1) < 1 := by
  have θ0 := hθ.ne_zero hp.1.ne_zero
  have vi : ∀ n : ℤ, v n ≤ 1 := fun n => by rw [← map_intCast (algebraMap (Qb p) T.KK), vc]; exact IsUltrametricDist.norm_intCast_le_one _ n
  have vm : ∀ n : ℤ, v (p * n) < 1 := fun n => by
    rw [map_mul, abv_p_eq_inv vc]; exact (mul_le_of_le_one_right (by positivity) (vi n)).trans_lt (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.1.one_lt))
  by_cases H : ∃ (u : ℤ) (x : T.KK), M.HasRootsUnramifiedOffOrbits T U U' R x ∧ T.af c x = θ ^ u • x ∧ v (z * (p * D x / x) - 1) < 1
  · obtain ⟨u, x, x1, x2, x3⟩ := H
    refine ⟨u, fun y y1 y2 => ?_⟩
    obtain ⟨m, m1, m2⟩ := h _ (y1.mul (x1.zpow (-1)))
    obtain ⟨n, rfl⟩ := m2.2 (by rw [zpow_neg_one, map_mul, map_inv₀, y2, x2, smul_inv₀, smul_mul_smul_comm, mul_inv_cancel₀ (zpow_ne_zero u θ0), one_smul])
    have x0 := x1.1
    have y0 := y1.1
    refine lt_of_eq_of_lt (congrArg v ?_) ((na _ _).trans_lt (max_lt ((na _ _).trans_lt (max_lt m1 (vm n))) x3))
    rw [zpow_neg_one, ← div_eq_mul_inv, D.leibniz_div]
    simp only [smul_eq_mul]
    push_cast
    field_simp
    ring
  refine ⟨1, fun y y1 y2 => (H ?_).elim⟩
  obtain ⟨m, m1, m2⟩ := h y y1
  have y0 := y1.1
  obtain ⟨a, b, e⟩ := (Nat.prime_iff_prime_int.1 hp.1).irreducible.coprime_iff_not_dvd.2 fun o => hθ.ne_one hp.1.one_lt (smul_left_injective _ y0 (by simpa [y2] using m2.1 o))
  refine ⟨b, _, y1.zpow b, by rw [map_zpow₀, y2, zpow_one, Algebra.smul_def, Algebra.smul_def, mul_zpow, map_zpow₀], ?_⟩
  refine lt_of_eq_of_lt (congrArg v ?_) ((na (b * _) _).trans_lt (max_lt (((map_mul v _ _).trans_le (mul_le_of_le_one_left (v.nonneg _) (vi b))).trans_lt m1) (vm (-a))))
  have e' := congrArg (Int.cast : ℤ → T.KK) e
  have := zpow_ne_zero b y0
  push_cast at e' ⊢
  rw [D.leibniz_zpow, ← e']
  simp only [smul_eq_mul, zsmul_eq_mul, zpow_sub_one₀ y0]
  field_simp
  ring
end ProPGrothendieck.CurveTowers.U
