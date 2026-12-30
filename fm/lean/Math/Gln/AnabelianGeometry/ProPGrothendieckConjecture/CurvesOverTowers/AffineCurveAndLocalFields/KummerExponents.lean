import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.PrincipalIdeals
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.Exponential
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.SenOperator.FixedRing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.ResidueField.FiniteResidues

namespace ProPGrothendieck.CurvesOverTowers
open ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Res NormedSpace PadicInt
variable {p r : ℕ} [Fact p.Prime] [Fact r.Prime] {ζ : ℕ → Qb p} {σ : padicAbsGaloisGroup p} {x : ℂ_[p]}
theorem padicComplex_galois_smul_mul₂ (σ : padicAbsGaloisGroup p) (a b : ℂ_[p]) : σ • (a * b) = σ • a * σ • b := map_mul (galoisExtendCompletion σ) a b
theorem padicComplex_galois_smul_pow (σ : padicAbsGaloisGroup p) (a : ℂ_[p]) (n : ℕ) : σ • a ^ n = (σ • a) ^ n := map_pow (galoisExtendCompletion σ) a n
theorem padicGalois_mul_smul (σ τ : padicAbsGaloisGroup p) (a : ℂ_[p]) : (σ * τ) • a = σ • τ • a := instMulSemiringActionAbsGaloisPadicComplex.mul_smul σ τ a
omit [Fact r.Prime] in
theorem isPrimitiveRoot_of_Zs (z : IsCompatibleRootsOfUnity₃ r ζ) (m : ℕ) : IsPrimitiveRoot (ζ m : ℂ_[p]) (r ^ m) := (z m).1.map_of_injective (algebraMap (Qb p) ℂ_[p]).injective
theorem padicComplex_exists_pow_pow_eq (x : ℂ_[p]) (m : ℕ) : ∃ y, y ^ r ^ m = x := IsAlgClosed.exists_pow_nat_eq x (pow_pos (Fact.out : r.Prime).pos m)
theorem ne_zero_of_pow_pow_eq_of_ne_zero {y : ℂ_[p]} {m : ℕ} (h : x ≠ 0) (e : y ^ r ^ m = x) : y ≠ 0 := fun z => h (by rw [← e, z, zero_pow (pow_pos (Fact.out : r.Prime).pos m).ne'])
theorem zmod_eq_of_compatibleRoot_pow_val_eq (z : IsCompatibleRootsOfUnity₃ r ζ) {m : ℕ} {a b : ZMod (r ^ m)} (h : (ζ m : ℂ_[p]) ^ a.val = (ζ m : ℂ_[p]) ^ b.val) : a = b :=
  ZMod.val_injective _ ((isPrimitiveRoot_of_Zs z m).pow_inj a.val_lt b.val_lt h)
theorem compatibleRoot_pow_toZModPow_add (z : IsCompatibleRootsOfUnity₃ r ζ) (m : ℕ) (a b : ℤ_[r]) : (ζ m : ℂ_[p]) ^ (toZModPow m (a + b)).val = (ζ m : ℂ_[p]) ^ (toZModPow m a).val * (ζ m : ℂ_[p]) ^ (toZModPow m b).val := by
  rw [map_add, ZMod.val_add, ← pow_eq_pow_mod _ (isPrimitiveRoot_of_Zs z m).pow_eq_one, pow_add]
theorem smul_eq_self_of_Ka (z : IsCompatibleRootsOfUnity₃ r ζ) {a : ℤ_[r]} (h : HasKummerExponent ζ σ x a) : σ • x = x ∧ ∀ m, σ • (ζ m : ℂ_[p]) = ζ m := by
  refine ⟨?_, fun m => ?_⟩
  · have := (isPrimitiveRoot_of_Zs z 0).pow_eq_one
    rw [pow_zero, pow_one] at this
    simpa [this] using h.2 0 x (by simp)
  obtain ⟨y, e⟩ := padicComplex_exists_pow_pow_eq (r := r) x m
  have := h.2 m (ζ m * y) (by rw [mul_pow, (isPrimitiveRoot_of_Zs z m).pow_eq_one, one_mul, e])
  rw [padicComplex_galois_smul_mul₂, h.2 m y e, mul_left_comm _ (ζ m : ℂ_[p])] at this
  exact mul_right_cancel₀ (mul_ne_zero (pow_ne_zero _ ((isPrimitiveRoot_of_Zs z m).ne_zero (NeZero.ne _))) (ne_zero_of_pow_pow_eq_of_ne_zero h.1 e)) this
theorem toZModPow_eq_zero_of_hasKummerExponent_of_smul_eq (z : IsCompatibleRootsOfUnity₃ r ζ) {a : ℤ_[r]} (h : HasKummerExponent ζ σ x a) {m : ℕ} {y : ℂ_[p]} (e : y ^ r ^ m = x) (f : σ • y = y) : toZModPow m a = 0 :=
  zmod_eq_of_compatibleRoot_pow_val_eq z (by simpa [f, ne_zero_of_pow_pow_eq_of_ne_zero h.1 e] using (h.2 m y e).symm)
theorem norm_smul_sub_lt_one_of_mem_padicInertiaSubgroup (h : σ ∈ padicInertiaSubgroup p) {y : ℂ_[p]} (n : ‖y‖ ≤ 1) : ‖σ • y - y‖ < 1 := by
  obtain ⟨a, ha⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt y one_pos
  have na : ‖a‖ ≤ 1 := by
    rw [← norm_algebraMap' ℂ_[p] a, ← dist_zero_right]
    exact (IsUltrametricDist.dist_triangle_max _ y _).trans (max_le (dist_comm y _ ▸ ha.le) (by rwa [dist_zero_right]))
  obtain ⟨u, hu, -, d⟩ := teich_of residuesInFiniteFields_holds a na
  have e : dist y (u : ℂ_[p]) < 1 := (IsUltrametricDist.dist_triangle_max _ (a : ℂ_[p]) _).trans_lt (max_lt ha (by rwa [← norm_algebraMap' ℂ_[p], map_sub, ← dist_eq_norm] at d))
  rw [← dist_eq_norm]
  refine (IsUltrametricDist.dist_triangle_max _ (u : ℂ_[p]) _).trans_lt (max_lt ?_ (dist_comm y _ ▸ e))
  rwa [← dist_padicAbsGalois_smul σ, padicAbsGalois_smul_coe, padicInertiaSubgroup_fix_K0 ⟨σ, h⟩ u hu] at e
theorem eq_one_of_pow_eq_one_of_norm_sub_one_lt_one₂ {n : ℕ} (nd : ¬ p ∣ n) {w : ℂ_[p]} (e : w ^ n = 1) (h : ‖w - 1‖ < 1) : w = 1 := by
  by_contra ne
  have n0 : n ≠ 0 := fun h => nd (h ▸ dvd_zero p)
  have s := (mul_eq_zero.1 ((geom_sum_mul w n).trans (sub_eq_zero.2 e))).resolve_right (sub_ne_zero.2 ne)
  have nw : ‖w‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg w) n0).1 (by rw [← norm_pow, e, norm_one])
  have b : ‖∑ i ∈ Finset.range n, (w ^ i - 1 ^ i)‖ ≤ ‖w - 1‖ := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => norm_pow_sub_pow_le_of_norm_le_one nw.le norm_one.le i
  have c : ‖(n : ℂ_[p])‖ = 1 := by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_natCast_eq_one_iff.2 ((Fact.out : p.Prime).coprime_iff_not_dvd.2 nd)]
  simp [s, c] at b; linarith
theorem padicComplex_exp_pow_eq_exp_nsmul (p2 : p ≠ 2) {l : ℂ_[p]} (h : ‖l‖ ≤ (p : ℝ)⁻¹) (k : ℕ) : exp l ^ k = exp (k • l) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, succ_nsmul, ((ex_holds₂ p ℂ_[p] p2 norm_one.le).1 _ _ ((IsUltrametricDist.norm_nsmul_le l k).trans h) h).2.2 (.all _ _)]
theorem kummerExponentsExist_holds : KummerExponentsExist := by
  intro p _ p2 r _
  have hr : r.Prime := Fact.out
  refine ⟨?_, fun ζ z σ x => ⟨fun f x0 fx => ?_, fun a b h => ⟨fun y k => ⟨mul_ne_zero h.1 k.1, fun m w e => ?_⟩, fun τ k => ⟨h.1, fun m w e => ?_⟩, ?_, fun ne hσ n => ?_⟩⟩⟩
  · have st (m : ℕ) (a : {a : Qb p // IsPrimitiveRoot a (r ^ m)}) : ∃ b : {a : Qb p // IsPrimitiveRoot a (r ^ (m + 1))}, b.1 ^ r = a.1 := by
      have : NeZero ((r ^ (m + 1) : ℕ) : ℚ_[p]) := ⟨Nat.cast_ne_zero.2 (NeZero.ne _)⟩
      obtain ⟨c, hc⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure ℚ_[p]) (r ^ (m + 1))
      obtain ⟨i, -, co, e⟩ := (hc.pow (NeZero.pos _) (pow_succ' r m)).isPrimitiveRoot_iff.1 a.2
      rcases m with _ | m
      · exact ⟨⟨c, hc⟩, by simpa using (by simpa using hc.pow_eq_one : c ^ r = 1).trans (by simpa using a.2.pow_eq_one.symm)⟩
      · exact ⟨⟨c ^ i, hc.pow_of_coprime i (((Nat.coprime_pow_right_iff m.succ_pos _ _).1 co).pow_right _)⟩, (pow_right_comm c i r).trans e⟩
    choose F hF using st
    let s : ∀ m, {a : Qb p // IsPrimitiveRoot a (r ^ m)} := Nat.rec ⟨1, by simp⟩ F
    exact ⟨fun m => (s m).1, fun m => ⟨(s m).2, hF m _⟩⟩
  · have ex m : ∃ k : ℕ, ∀ y, y ^ r ^ m = x → σ • y = (ζ m : ℂ_[p]) ^ k * y := by
      obtain ⟨y, e⟩ := padicComplex_exists_pow_pow_eq (r := r) x m
      have y0 := ne_zero_of_pow_pow_eq_of_ne_zero x0 e
      have q w (h : w ^ r ^ m = x) : ∃ i : ℕ, w = (ζ m : ℂ_[p]) ^ i * y := by
        obtain ⟨i, -, hi⟩ := (isPrimitiveRoot_of_Zs z m).eq_pow_of_pow_eq_one (ξ := w / y) (by rw [div_pow, h, e, div_self x0])
        exact ⟨i, by rw [hi, div_mul_cancel₀ _ y0]⟩
      obtain ⟨k, hk⟩ := q (σ • y) (by rw [← padicComplex_galois_smul_pow, e, fx])
      refine ⟨k, fun w h => ?_⟩
      obtain ⟨i, rfl⟩ := q w h
      rw [padicComplex_galois_smul_mul₂, padicComplex_galois_smul_pow, padicAbsGalois_smul_coe, f, hk, mul_left_comm]
    choose k hk using ex
    have cp m : (r : ℤ) ^ m ∣ k (m + 1) - k m := by
      obtain ⟨y, e⟩ := padicComplex_exists_pow_pow_eq (r := r) x (m + 1)
      have e' : (y ^ r) ^ r ^ m = x := by rw [← pow_mul, ← pow_succ', e]
      have h := hk m _ e'
      have zz : (ζ (m + 1) : ℂ_[p]) ^ r = ζ m := (map_pow (algebraMap (Qb p) ℂ_[p]) _ _).symm.trans (congrArg _ (z m).2)
      rw [padicComplex_galois_smul_pow, hk _ y e, mul_pow, pow_right_comm, zz] at h
      have := ((isPrimitiveRoot_of_Zs z m).zpow_eq_one_iff_dvd (k (m + 1) - k m)).1 (by
        rw [zpow_sub₀ ((isPrimitiveRoot_of_Zs z m).ne_zero (NeZero.ne _)), zpow_natCast, zpow_natCast, mul_right_cancel₀ (ne_zero_of_pow_pow_eq_of_ne_zero x0 e') h, div_self (pow_ne_zero _ ((isPrimitiveRoot_of_Zs z m).ne_zero (NeZero.ne _)))])
      exact_mod_cast this
    refine existsUnique_of_exists_of_unique ⟨_, x0, fun m y e => by
      rw [toZModPow_ofIntSeq_of_pow_dvd_sub (fun m => k m) r cp m, Int.cast_natCast, ZMod.val_natCast, ← pow_eq_pow_mod _ (isPrimitiveRoot_of_Zs z m).pow_eq_one]; exact hk m y e⟩ fun a b h h' => ext_of_toZModPow.1 fun m => ?_
    obtain ⟨y, e⟩ := padicComplex_exists_pow_pow_eq (r := r) x m
    exact zmod_eq_of_compatibleRoot_pow_val_eq z (mul_right_cancel₀ (ne_zero_of_pow_pow_eq_of_ne_zero x0 e) ((h.2 m y e).symm.trans (h'.2 m y e)))
  · obtain ⟨v, ev⟩ := padicComplex_exists_pow_pow_eq (r := r) x m
    obtain ⟨u, rfl⟩ : ∃ u, w = v * u := ⟨w / v, (mul_div_cancel₀ _ (ne_zero_of_pow_pow_eq_of_ne_zero h.1 ev)).symm⟩
    rw [mul_pow, ev] at e
    rw [padicComplex_galois_smul_mul₂, h.2 m v ev, k.2 m u (mul_left_cancel₀ h.1 e), compatibleRoot_pow_toZModPow_add z]; ring
  · rw [padicGalois_mul_smul, k.2 m w e, padicComplex_galois_smul_mul₂, padicComplex_galois_smul_pow, (smul_eq_self_of_Ka z h).2, h.2 m w e, compatibleRoot_pow_toZModPow_add z]; ring
  · rintro rfl n hn
    have p1 : (1 : ℝ) ≤ r := by exact_mod_cast hr.pos
    have E := ex_holds₂ r ℂ_[r] p2 norm_one.le
    have b : ‖x - 1‖ * r ^ n ≤ (r : ℝ)⁻¹ := by rw [← one_div, le_div_iff₀ (by positivity), mul_assoc, ← pow_succ]; exact hn
    obtain ⟨l, nl, rfl⟩ := E.2 x ((le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ p1)).trans b)
    have A {y : ℂ_[r]} (h : ‖y‖ ≤ (r : ℝ)⁻¹) : σ • exp y = exp (σ • y) := act_exp ex_holds₂ p2 norm_one.le norm_padicAbsGalois_smul σ h
    have fl : σ • l = l := sub_eq_zero.1 (norm_eq_zero.1 (by rw [← (E.1 _ _ (by rwa [norm_padicAbsGalois_smul]) nl).2.1, ← A nl, (smul_eq_self_of_Ka z h).1, sub_self, norm_zero]))
    have c : ‖l / (r ^ n : ℕ)‖ ≤ (r : ℝ)⁻¹ := by rwa [norm_div, Nat.cast_pow, norm_pow, padicComplex_norm_prime₄, inv_pow, div_inv_eq_mul, ← exp_norm ex_holds₂ p2 norm_one.le nl]
    refine Ideal.mem_span_singleton.1 ((ker_toZModPow n).le (toZModPow_eq_zero_of_hasKummerExponent_of_smul_eq z h (y := exp (l / (r ^ n : ℕ))) ?_ ?_))
    · rw [padicComplex_exp_pow_eq_exp_nsmul p2 c, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (NeZero.ne _))]
    · rw [A c, padicAbsGalois_smul_def, map_div₀, map_natCast, ← padicAbsGalois_smul_def, fl]
  · refine ext_of_toZModPow.1 fun m => ?_
    obtain ⟨y, e⟩ := padicComplex_exists_pow_pow_eq (r := r) x m
    have ny : ‖y‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg y) (NeZero.ne (r ^ m))).1 (by rw [← norm_pow, e, n])
    have := norm_smul_sub_lt_one_of_mem_padicInertiaSubgroup hσ ny.le
    rw [h.2 m y e, ← sub_one_mul, norm_mul, ny, mul_one] at this
    rw [map_zero]
    refine toZModPow_eq_zero_of_hasKummerExponent_of_smul_eq z h e ?_
    rw [h.2 m y e, eq_one_of_pow_eq_one_of_norm_sub_one_lt_one₂ (n := r ^ m) (fun d => ne ((Nat.prime_dvd_prime_iff_eq Fact.out hr).1 ((Fact.out : p.Prime).dvd_of_dvd_pow d)).symm) (by rw [pow_right_comm, (isPrimitiveRoot_of_Zs z m).pow_eq_one, one_pow]) this, one_mul]
end ProPGrothendieck.CurvesOverTowers
