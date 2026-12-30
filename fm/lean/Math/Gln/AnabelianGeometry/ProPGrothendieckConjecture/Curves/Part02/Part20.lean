import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part21
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasEighteen.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasEighteen.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part03

noncomputable section
namespace ProPGrothendieck.CurveTowers.C
open Filter Polynomial ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.O ProPGrothendieck.CurveTowers.R AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime]
theorem exists_approx_root_with_teichmuller_leading_term {K₁ K : IntermediateField ℚ_[p] (Qb p)} {e k M : ℕ} {ϖ a : Qb p} (ro : LocalFieldPairCondition K₁ K e k ϖ) (m : a ∈ K₁) (h : ValuationAtLeast₂ a (-(M / e))) : ∃ a' ∈ K, ∃ t, ‖a' ^ p ^ k - a‖ ≤ ‖a‖ / p ∧ ValuationAtLeast₂ a' (-(M / e / p ^ k)) ∧
    PadicElementCondition t ∧ ValuationAtLeast₂ (ϖ ^ M * a' - t) (1 / (e * p ^ k)) ∧ ‖t ^ p ^ k - ϖ ^ (M * p ^ k) * a‖ < 1 := by
  obtain ⟨a', m', e1⟩ := (ro.2.2.2 a m).2
  obtain ⟨-, E0, te, w1, w2, di⟩ := ro.2.1
  have p0 := one_pos.trans (cl_p (p := p))
  have e0 : (0 : ℝ) < e := Nat.cast_pos.2 (Nat.pos_of_ne_zero (left_ne_zero_of_mul E0))
  push_cast at w2 di
  have e2 : ValuationAtLeast₂ (a' ^ p ^ k - a) (-(M / e) + 1) := e1.trans (by rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← hasValuationEq_prime_one, ← norm_mul]; exact cl_mul h hasValuationEq_prime_one.le)
  have e3 : ValuationAtLeast₂ a' (-(M / e / p ^ k)) := cl_root (NeZero.ne (p ^ k)) (by
    convert cl_add (cl_mono e2 (le_add_of_nonneg_right zero_le_one)) h using 1
    · ring
    · push_cast; field_simp)
  have e4 : ValuationAtLeast₂ (ϖ ^ M * a') 0 := by
    convert cl_mul (cl_pow w2.le M) e3 using 1
    field_simp; ring
  obtain ⟨t, t1, t2⟩ : ∃ t, PadicElementCondition t ∧ ‖ϖ ^ M * a' - t‖ < 1 := by
    rcases (cl_0.1 e4).eq_or_lt with h | h
    · obtain ⟨N, ω, a, b, c⟩ := AbsoluteGenusZero.exists_teichmuller_rootOfUnity_near h
      exact ⟨ω, Te_of_pow_eq_one a b, c⟩
    · exact ⟨0, ⟨1, one_ne_zero, by simp [hp.out.ne_zero]⟩, by simpa only [sub_zero]⟩
  have e5 : ValuationAtLeast₂ (ϖ ^ M * a' - t) (1 / (e * p ^ k)) := by
    obtain o | o := eq_or_ne (ϖ ^ M * a' - t) 0
    · exact o ▸ cl_z _
    obtain ⟨n, i⟩ := di _ (sub_mem (mul_mem (pow_mem w1 M) m') (te t t1)) o
    rw [i, Real.rpow_lt_one_iff_of_pos p0, or_iff_left (fun h => h.1.not_gt cl_p), neg_lt_zero, div_pos_iff_of_pos_right (by positivity), Int.cast_pos] at t2
    exact cl_mono i.le (div_le_div_of_nonneg_right (by exact_mod_cast t2.2) (by positivity))
  refine ⟨a', m', t, e1, e3, t1, e5, ?_⟩
  have e6 := norm_lt_one_of_valuation_ge_pos (cl_lip (f := X ^ p ^ k) (s := 0) (fun i => by rw [coeff_X_pow]; split_ifs <;> simp [cl_0]) e4 (cl_te' t1) e5) (by positivity)
  have e7 := norm_lt_one_of_valuation_ge_pos (cl_mul (cl_pow w2.le (M * p ^ k)) e2) (by push_cast; field_simp; simpa using e0)
  refine lt_of_eq_of_lt (congrArg norm ?_) ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt e7 ((norm_neg _).trans_lt e6)))
  simp only [eval_pow, eval_X]
  ring
theorem exists_padicAlgCl_norm_sub_lt (x : ℂ_[p]) {ε : ℝ} (h : 0 < ε) : ∃ a : Qb p, ‖x - a‖ < ε := (UniformSpace.Completion.denseRange_coe.exists_dist_lt x h).imp fun _ h => by rwa [dist_eq_norm] at h
theorem norm_sub_sub_natCast_lt_one_of_primitiveRoot {ζ A : ℂ_[p]} (h : IsPrimitiveRoot ζ p) (a : ‖A‖ ^ p < p) (n : ℕ) : ‖ζ - 1‖ ≤ 1 ∧ ‖(ζ - 1) * A‖ < 1 ∧ ∀ A', 1 + (ζ - 1) * A' = ζ ^ n * (1 + (ζ - 1) * A) → ‖A' - A - n‖ < 1 := by
  have z1 := (norm_eq_one_of_pow_eq_one_of_ne_zero₂ hp.out.ne_zero h.1).le
  have l1 := norm_sub_le_of_norm_le_of_norm_le z1 norm_one.le
  have e : ‖ζ - 1‖ ^ (p - 1) = ‖(p : ℂ_[p])‖ := abv_primitiveRoot_sub_one_pow_eq_abv_prime (v := NormedField.toAbsoluteValue ℂ_[p]) (PadicComplex.isNonarchimedean p) h
  have k {A : ℂ_[p]} (a : ‖A‖ ^ p < p) : ‖(ζ - 1) * A‖ < 1 := lt_of_pow_lt_pow_left₀ p zero_le_one (by
    rw [norm_mul, mul_pow, one_pow]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (norm_nonneg _) l1 (Nat.sub_le p 1)) (by positivity)).trans_lt ?_
    rw [e, padicComplex_norm_prime₄, ← div_eq_inv_mul]
    exact div_prime_lt_one a)
  refine ⟨l1, k a, fun A' q => ?_⟩
  have l0 := sub_ne_zero.2 (h.ne_one hp.out.one_lt)
  have i : ‖∑ i ∈ Finset.range n, (ζ ^ i - 1 ^ i)‖ < 1 := (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => norm_pow_sub_pow_le_norm_sub₇ z1 norm_one.le i).trans_lt (by simpa using k (A := 1) (by simpa using hp.out.one_lt))
  have j : ‖∑ i ∈ Finset.range n, ζ ^ i‖ ≤ 1 := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => norm_pow_le_one_of_norm_le_one₃ z1 i
  convert ultrametric_norm_add_lt₇ i ((norm_mul_le_right_of_norm_le_one j).trans_lt (k a)) using 2
  simp only [Finset.sum_sub_distrib, one_pow, Finset.sum_const, Finset.card_range, nsmul_one]
  refine mul_left_cancel₀ l0 ?_
  linear_combination q - (1 + (ζ - 1) * A) * geom_sum_mul ζ n
theorem act_mul_inv_pow_eq_self {Y : ClosedProPSurfaceGroup p} {T : BranchedGaloisCover (Qb p) Y.Q} {ζ : ℕ → Qb p} {τ : Y.Q →* Multiplicative ℤ_[p]} (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) {j k : ℕ} {u U : T.KK}
    (a : Km T ζ (τ.comp (⊤ : Subgroup _).subtype) j u) (b : Km T ζ (τ.comp (⊤ : Subgroup _).subtype) (j + k) U) (d : Y.Q) : T.af d (u * U⁻¹ ^ p ^ k) = u * U⁻¹ ^ p ^ k ∧ (d ∈ CyclicTowerLevel τ (j + k) → T.af d u = u) := by
  have c : ζ (j + k) ^ p ^ k = ζ j := by
    clear b
    induction k with
    | zero => simp
    | succ j i => rw [pow_succ', pow_mul, ← add_assoc, (z _).2, i]
  have le := Nat.le_add_right j k
  refine ⟨?_, fun m => ?_⟩
  · rw [inv_pow, ← div_eq_mul_inv, map_div₀, map_pow, a.2 ⟨d, trivial⟩, b.2 ⟨d, trivial⟩, _root_.smul_pow, pow_right_comm, c,
      ← pow_appr_eq_pow_of_toZModPow_eq (z j).1.1 ((PadicInt.cast_toZModPow j _ le _).symm.trans (ZMod.cast_natCast (pow_dvd_pow p le) _)),
      Algebra.smul_def, Algebra.smul_def, mul_div_mul_left _ _ ((_root_.map_ne_zero _).2 (pow_ne_zero _ ((z j).1.ne_zero (NeZero.ne _))))]
  · rw [a.2 ⟨d, trivial⟩, pow_appr_eq_pow_of_toZModPow_eq (a := 0) (z j).1.1, pow_zero, one_smul]
    rw [Nat.cast_zero, ← RingHom.mem_ker, PadicInt.ker_toZModPow]
    exact Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ le) m
theorem prime_rpow_neg_le_rpow_neg {a b : ℝ} (h : b ≤ a) : (p : ℝ) ^ (-a) ≤ (p : ℝ) ^ (-b) := Real.rpow_le_rpow_of_exponent_le cl_p.le (neg_le_neg h)
theorem norm_pow_pow_le_rpow_neg_div {x : ℂ_[p]} {a : ℝ} {j k : ℕ} (h : ‖x‖ ≤ (p : ℝ) ^ (-(a / p ^ (j + k)))) : ‖x ^ p ^ k‖ ≤ (p : ℝ) ^ (-(a / p ^ j)) := by
  have p0 := one_pos.trans (cl_p (p := p))
  refine (norm_pow _ _).trans_le ((pow_le_pow_left₀ (norm_nonneg _) h _).trans_eq ?_)
  rw [← Real.rpow_mul_natCast p0.le]
  congr 1
  push_cast
  field_simp
  ring
theorem norm_coord_sub_le_on_sheet (pt : DiscPointsLemma) (c3 : C3) : ForAllCyclicDiscData fun p _ _ T v _ x ζ τ _ _ W _ => ∀ (j k n : ℕ) u U z z', IsLevelParameter T x ζ τ W j u → IsLevelParameter T x ζ τ W (j + k) U → IsPointOverUnramifiedPoint T v x W z → IsPointOverUnramifiedPoint T v x W z' → n ≠ 0 → (n / p ^ j : ℝ) ≤ 1 / p →
    ‖z U - z' U‖ ≤ (p : ℝ) ^ (-(n / p ^ (j + k) : ℝ)) → ‖z u - z' u‖ ≤ (p : ℝ) ^ (-(n / p ^ j : ℝ)) := by
  intro p hp Y T v D x auxiliaryFullCondition hv hc hx Dx ζ O gd iv hζ τ T₀ m oy lg ld t0 tt W s co wv j k n u U z z' uj ub pz pz' n0 nl h
  obtain ⟨-, -, rw, q⟩ := pt p Y T v D x auxiliaryFullCondition hv hc hx Dx ζ O gd iv hζ W s co
  have c := (c3 p Y T v D x auxiliaryFullCondition hv hc hx Dx ζ O gd iv hζ τ T₀ m oy lg ld t0 tt W s co wv).2
  obtain ⟨⟨u₁, h₁⟩, c₁⟩ := c 1 one_ne_zero
  obtain ⟨v₁, -, -, -, d₁, s₁⟩ := c₁ u₁ h₁
  obtain ⟨vU, -, -, -, dU, -⟩ := (c _ ub.1).2 U ub
  have rp {a} (m : a ∈ DiscRegularFunctions₂ T x W) (n : ℕ) : a ^ n ∈ DiscRegularFunctions₂ T x W := (rw _).2 fun V i => pow_mem ((rw _).1 m V i) n
  have fm : u * U⁻¹ ^ p ^ k ∈ DiscRegularFunctions₂ T x W := (rw _).2 fun V i => mul_mem ((rw _).1 uj.2.2.1 V i) ((rw _).1 (rp ub.2.2.2.1 _) V i)
  have vf : v (u * U⁻¹ ^ p ^ k) = 1 := by simp [vU, ((c _ uj.1).2 u uj).1]
  have e {z} (i : IsPointOverUnramifiedPoint T v x W z) : z u = z (u * U⁻¹ ^ p ^ k) * z U ^ p ^ k := by
    have (n : ℕ) : z (U ^ n) = z U ^ n := by
      induction n with
      | zero => simpa [PadicComplex.coe_eq] using i.1.1 1
      | succ n l => rw [pow_succ, (i.1.2.1 _ (rp ub.2.2.1 n) _ ub.2.2.1).2, l, pow_succ]
    rw [← this, ← (i.1.2.1 _ fm _ (rp ub.2.2.1 _)).2, inv_pow, inv_mul_cancel_right₀ (pow_ne_zero _ ub.2.1.1)]
  have b {z a} (i : IsPointOverUnramifiedPoint T v x W z) (m : a ∈ DiscRegularFunctions₂ T x W) (e : v a = 1) : ‖z a‖ ≤ 1 := ((q z i.1).1 a m).trans_eq e
  obtain ⟨c, -, g, -, hs⟩ := s₁ _ fm fun d _ => (act_mul_inv_pow_eq_self hζ uj.2.1 ub.2.1 d).1
  have p1 := cl_p (p := p)
  have fr {x y : ℂ_[p]} (i : ‖x‖ ≤ 1) (j : ‖y‖ ≤ 1) (e : ℕ) : ‖x ^ p ^ e - y ^ p ^ e - (x - y) ^ p ^ e‖ ≤ (p : ℝ) ^ (-1 : ℝ) := by
    simpa [sub_right_comm, Real.rpow_neg_one] using norm_pow_sub_sub_pow_sub_pow_le i j e
  have U1 := b pz ub.2.2.1 vU
  have U2 := b pz' ub.2.2.1 vU
  have k1 := ultrametric_norm_add_le₃ (fr U1 U2 (j + k)) ((norm_pow_pow_le_rpow_neg_div (j := 0) (by rwa [zero_add])).trans (prime_rpow_neg_le_rpow_neg (by simpa using n0.bot_lt.nat_succ_le)))
  rw [sub_add_cancel, ← (dU z z' pz pz').1, (d₁ z z' pz pz').1] at k1
  have k2 := norm_sub_le_of_norm_le_of_norm_le k1 (fr (b pz h₁.2.2.1 v₁) (b pz' h₁.2.2.1 v₁) 1)
  rw [sub_sub_cancel, norm_pow, pow_one] at k2
  have k3 := lipschitz_norm_powerSeries_sum_sub_le_mul (B := 1) (fun n => (PadicComplex.norm_extends p _).trans_le ((g.2 ⟨n, rfl⟩).trans_eq vf)) (norm_sub_le_of_norm_le_of_norm_le (b pz h₁.2.2.1 v₁) norm_one.le) (norm_sub_le_of_norm_le_of_norm_le (b pz' h₁.2.2.1 v₁) norm_one.le) (hs z pz).1 (hs z' pz').1
  rw [one_mul, sub_sub_sub_cancel_right] at k3
  have k4 := ultrametric_norm_add_le₃ ((fr U1 U2 k).trans (prime_rpow_neg_le_rpow_neg (nl.trans ((div_le_one (by positivity)).2 p1.le)))) (norm_pow_pow_le_rpow_neg_div h)
  convert ultrametric_norm_add_le₃ ((norm_mul_le_right_of_norm_le_one (norm_pow_le_one_of_norm_le_one₃ U1 (p ^ k))).trans (k3.trans ((le_of_pow_le_pow_left₀ hp.out.ne_zero (cl_ps _).le (k2.trans_eq ?_)).trans (prime_rpow_neg_le_rpow_neg nl)))) ((norm_mul_le_right_of_norm_le_one (b pz' fm vf)).trans k4) using 2
  · rw [e pz, e pz']; ring
  · rw [← Real.rpow_mul_natCast (by positivity)]; congr 1; field_simp
theorem coe_padicAlgCl_eq_algebraMap (a : Qb p) : (a : ℂ_[p]) = algebraMap (Qb p) ℂ_[p] a := rfl
theorem norm_coe_padicAlgCl (a : Qb p) : ‖(a : ℂ_[p])‖ = ‖a‖ := PadicComplex.norm_extends p a
theorem norm_galoisExtendCompletion_sub_lt_one {K : IntermediateField ℚ_[p] (Qb p)} (γ : padicAbsGaloisGroup p) (h : Qb p ≃ₐ[K] Qb p) (te : ∀ a, PadicElementCondition a → a ∈ K) (e : ∀ c : Qb p, galoisExtendCompletion γ c = h c) (X : ℂ_[p]) (i : ‖X ^ p - X‖ < 1) : ‖galoisExtendCompletion γ X - X‖ < 1 := by
  obtain ⟨X', o⟩ := exists_padicAlgCl_norm_sub_lt X one_pos
  have x1 := (norm_pow_le_of_norm_pow_sub_self_le i.le le_rfl).2
  have := cl_fix h te (x := X') (by
    rw [← norm_coe_padicAlgCl]
    refine lt_of_eq_of_lt (congrArg norm ?_) (ultrametric_norm_add_lt₇ (ultrametric_norm_sub_lt₄ i ((norm_pow_sub_pow_le_norm_sub₇ x1 (sub_sub_cancel X X' ▸ norm_sub_le_of_norm_le_of_norm_le x1 o.le) p).trans_lt o)) o)
    simp only [coe_padicAlgCl_eq_algebraMap, map_sub, map_pow]; ring)
  rw [← norm_coe_padicAlgCl] at this
  refine lt_of_eq_of_lt (congrArg norm ?_) (ultrametric_norm_sub_lt₄ (ultrametric_norm_add_lt₇ ((galoisExtendCompletion_norm γ _).trans_lt o) this) o)
  rw [map_sub, e]
  simp only [coe_padicAlgCl_eq_algebraMap, map_sub]; ring
theorem norm_sub_coe_pow_le_rpow_neg {ω : ℂ_[p]} {w : Qb p} {j k n : ℕ} (w1 : ‖(w : ℂ_[p])‖ ≤ 1) (θ2 : (p : ℝ)⁻¹ ≤ (p : ℝ) ^ (-(n / p ^ j : ℝ))) (h : ∀ ρ : Qb p, ‖(ρ : ℂ_[p]) ^ p ^ k - ω‖ ≤ (p : ℝ)⁻¹ → ValuationAtLeast₂ (ρ - w) ((n + 1) / p ^ (j + k))) :
    ‖ω - (w : ℂ_[p]) ^ p ^ k‖ ≤ (p : ℝ) ^ (-(n / p ^ j : ℝ)) := by
  have p1 := cl_p (p := p)
  obtain ⟨ω', o⟩ := exists_padicAlgCl_norm_sub_lt ω (inv_pos.2 (one_pos.trans p1))
  obtain ⟨ρ, rfl⟩ := IsAlgClosed.exists_pow_nat_eq ω' (NeZero.pos (p ^ k))
  rw [coe_padicAlgCl_eq_algebraMap, map_pow] at o
  have r1 := (norm_coe_padicAlgCl _).trans_le (h ρ ((norm_sub_rev _ _).trans_le o.le))
  have r2 := norm_add_pow_sub_pow_sub_pow_le (r1.trans (Real.rpow_le_one_of_one_le_of_nonpos p1.le (neg_nonpos.2 (by positivity)))) w1 k
  rw [one_pow, one_div] at r2
  refine le_of_eq_of_le (congrArg norm ?_) (ultrametric_norm_add_le₃ (ultrametric_norm_add_le₃ (o.le.trans θ2) (r2.trans θ2)) ((norm_pow_pow_le_rpow_neg_div r1).trans (prime_rpow_neg_le_rpow_neg (by gcongr; linarith))))
  simp only [coe_padicAlgCl_eq_algebraMap, map_sub, sub_add_cancel]; ring
theorem norm_sub_partial_sum_pow_lt_one {a a' : ℕ → Qb p} {w : Qb p} {X : ℂ_[p]} {B β μ : ℝ} {I k : ℕ} (ag : ∀ i, ‖a i‖ ≤ B) (a2 : ∀ i, ‖a' i ^ p ^ k - a i‖ ≤ ‖a i‖ / p) (β2 : ∀ i, ‖(a' i : ℂ_[p]) * w ^ i‖ ≤ β) (β1 : β ^ p ^ k = B) (cp : B < p)
    (wμ : ValuationAtLeast₂ w μ) (μ0 : 0 ≤ μ) (w3 : ‖(w : ℂ_[p]) ^ p ^ k‖ < 1) (I1 : ∀ i, I ≤ i → 1 < i * μ) (r3 : ‖X - ∑' n, a n * ((w : ℂ_[p]) ^ p ^ k) ^ n‖ < 1) : ‖X - (∑ i ∈ Finset.range I, (a' i : ℂ_[p]) * w ^ i) ^ p ^ k‖ < 1 := by
  have b1 (n) := (norm_coe_padicAlgCl _).trans_le (ag n)
  have B0 := (norm_nonneg _).trans (ag 0)
  have r4 := (norm_sub_sum_range_le_of_hasSum (hasSum_mul_pow_of_norm_le b1 w3) I fun i l => (norm_mul _ _).trans_le (mul_le_mul (b1 i) (show _ ≤ (p : ℝ)⁻¹ by
    rw [pow_right_comm, norm_pow, norm_pow, norm_coe_padicAlgCl, ← norm_pow, ← Real.rpow_neg_one]
    exact (pow_le_of_le_one (norm_nonneg _) (cl_0.1 (cl_mono (cl_pow wμ i) (by positivity))) (NeZero.ne _)).trans (cl_mono (cl_pow wμ i) (I1 i l).le)) (norm_nonneg _) B0)).trans_lt (div_prime_lt_one cp)
  have r5 := (norm_sum_pow_sub_sum_pow_le β2 k I).trans_lt (div_prime_lt_one (β1 ▸ cp))
  have r6 := (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (s := Finset.range I) (by positivity) fun i _ => (norm_mul_le_right_of_norm_le_one (norm_pow_le_one_of_norm_le_one₃ w3.le i)).trans ((norm_coe_padicAlgCl _).trans_le ((a2 i).trans (div_le_div_of_nonneg_right (ag i) p.cast_nonneg)))).trans_lt (div_prime_lt_one cp)
  refine lt_of_eq_of_lt (congrArg norm ?_) (ultrametric_norm_sub_lt₄ (ultrametric_norm_sub_lt₄ (ultrametric_norm_add_lt₇ r3 r4) r5) r6)
  rw [Finset.sum_congr rfl (f := fun i => ((w : ℂ_[p]) ^ p ^ k) ^ i * _) (g := fun i => ((a' i : ℂ_[p]) * w ^ i) ^ p ^ k - a i * ((w : ℂ_[p]) ^ p ^ k) ^ i) fun i _ => by
    simp only [coe_padicAlgCl_eq_algebraMap, map_sub, map_pow]; ring, Finset.sum_sub_distrib]
  ring
theorem characterReadAtRoot_of (_ : ResidueDiscLemma) (_ : TowerFrameLemma) (_ : G.A1) (pt : DiscPointsLemma) (_ : O.SheetsOfOneRadius₂) (_ : PoleRemovalLemma) (ky : KummerRootsExist₂) (_ : DiscEquivariance) (_ : C2) (c3 : C3) : CharacterReadAtRoot := by
  intro p hp Y T v D x auxiliaryFullCondition hv hc hx Dx ζ O gd iv hζ τ T₀ m oy lg ld t0 tt W s co wv N P j b n e M u U r K₁ K ϖ ε y g a c μ jb uj ub sv ro sa pe ga vc mn np μ0
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le jb
  simp only [Nat.add_sub_cancel_left] at ro ⊢
  obtain ⟨ym, yd, c1, ag, g0, -, ae⟩ := sa
  choose a' a1 t a2 a3 a4 a5 a6 using fun i => exists_approx_root_with_teichmuller_leading_term (M := M) ro (ga i).2 ((ag i).1.trans vc.le)
  obtain ⟨I, hI⟩ := exists_nat_gt (1 / μ)
  have I1 (i) (h : I ≤ i) : 1 < i * μ := (div_lt_iff₀ μ0).1 (hI.trans_le (Nat.cast_le.2 h))
  refine ⟨∑ i ∈ Finset.range I, monomial i (a' i), fun i => if i < I then t i else 0, fun i => ?_, fun σ zg h z w κ Y' sc su sy wμ nr hw ⟨κm, z', pz', ⟨γ, γ1, γ2⟩, rz⟩ hY => ?_⟩
  · simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with l
    · exact ⟨a1 i, a4 i, a5 i, fun _ => a6 i⟩
    · exact ⟨zero_mem _, ⟨1, one_ne_zero, by simp [hp.out.ne_zero]⟩, by simpa using cl_z _, fun o => absurd o (I1 i (not_lt.1 l)).not_ge⟩
  have p1 := cl_p (p := p)
  have p0 := one_pos.trans p1
  have ne := norm_coe_padicAlgCl (p := p)
  have e0 : (0 : ℝ) < e := Nat.cast_pos.2 (Nat.pos_of_ne_zero fun o => by simp [o] at mn)
  have nl : (n / p ^ j : ℝ) ≤ 1 / p := by
    rw [div_le_div_iff₀ (by positivity) p0, one_mul]
    exact_mod_cast (Nat.mul_le_mul_right p (Nat.le_add_right n 3)).trans np.le
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = (p : ℝ) ^ (-(n / p ^ j : ℝ)) := ⟨_, rfl⟩
  have θ1 : ‖c‖ * θ < 1 := by
    rw [vc, hθ, ← Real.rpow_add p0]
    exact Real.rpow_lt_one_of_one_lt_of_neg p1 (by rw [neg_neg, add_neg_lt_iff_lt_add, zero_add, div_lt_div_iff₀ e0 (by positivity)]; exact_mod_cast mn)
  have θ2 : (p : ℝ)⁻¹ ≤ θ := by rw [hθ, ← Real.rpow_neg_one]; exact prime_rpow_neg_le_rpow_neg (nl.trans ((div_le_one p0).2 p1.le))
  have θ3 {r} (h : r ≤ θ) : ‖c‖ * r < 1 := (mul_le_mul_of_nonneg_left h (norm_nonneg c)).trans_lt θ1
  have θ4 : θ < 1 := (le_mul_of_one_le_left (hθ ▸ (cl_ps _).le) c1.le).trans_lt θ1
  have cp : ‖c‖ < p := (div_lt_one p0).1 (θ3 θ2)
  have ζ0 : IsPrimitiveRoot (ζ 1) p := by simpa only [pow_one] using (hζ 1).1
  have ζ1 : IsPrimitiveRoot (ζ 1 : ℂ_[p]) p := ζ0.map_of_injective (f := algebraMap (Qb p) ℂ_[p]) (RingHom.injective _)
  have l0 := sub_ne_zero.2 (ζ1.ne_one hp.out.one_lt)
  have g1 (n) : ‖(g n : ℂ_[p])‖ ≤ 1 := (ne _).trans_le (ag n).2
  have b1 (n) : ‖(a n : ℂ_[p])‖ ≤ ‖c‖ := (ne _).trans_le (ag n).1
  have w1 {z} (i : IsPointOverUnramifiedPoint T v x W z) : ‖z u - 1‖ < 1 := ((((c3 p Y T v D x auxiliaryFullCondition hv hc hx Dx ζ O gd iv hζ τ T₀ m oy lg ld t0 tt W s co wv).2 j uj.1).2 u uj).2.2.2.1 _).2 ⟨z, i, rfl⟩
  have G0 {z} (i : IsPointOverUnramifiedPoint T v x W z) : ∑' n, (g n : ℂ_[p]) * (z u - 1) ^ n ≠ 0 := fun o => by simpa [o, ne, g0] using norm_tsum_sub_coeff_zero_lt_one g1 (w1 i)
  obtain ⟨A, hA⟩ : ∃ A : (T.KK → ℂ_[p]) → ℂ_[p], ∀ z, IsPointOverUnramifiedPoint T v x W z → z y = (∑' n, g n * (z u - 1) ^ n) * (1 + (ζ 1 - 1) * A z) :=
    ⟨fun z => (z y / (∑' n, g n * (z u - 1) ^ n) - 1) / (ζ 1 - 1), fun z i => by rw [mul_div_cancel₀ _ l0, add_sub_cancel, mul_div_cancel₀ _ (G0 i)]⟩
  have S1 {x : ℂ_[p]} (i : ‖x‖ < 1) : ‖∑' n, a n * x ^ n‖ ≤ ‖c‖ := norm_le_of_hasSum_of_forall_le (hasSum_mul_pow_of_norm_le b1 i) fun n => mul_comm (x ^ n) _ ▸ (norm_mul_le_right_of_norm_le_one (norm_pow_le_one_of_norm_le_one₃ i.le n)).trans (b1 n)
  have S2 {z} (i : IsPointOverUnramifiedPoint T v x W z) {x : ℂ_[p]} (o : ‖x‖ < 1) (l : ‖z u - 1 - x‖ ≤ θ) : ‖A z ^ p - A z - ∑' n, a n * x ^ n‖ < 1 := by
    simpa using ultrametric_norm_add_lt₇ (ae z _ i (hA z i)) ((lipschitz_norm_powerSeries_sum_sub_le_mul b1 (w1 i).le o.le (hasSum_mul_pow_of_norm_le b1 (w1 i)) (hasSum_mul_pow_of_norm_le b1 o)).trans_lt (θ3 l))
  have L {z} (i : IsPointOverUnramifiedPoint T v x W z) := norm_sub_sub_natCast_lt_one_of_primitiveRoot ζ1 ((norm_pow_le_of_norm_pow_sub_self_le (x := A z) (by simpa using ultrametric_norm_add_le₃ ((ae z _ i (hA z i)).le.trans c1.le) (S1 (w1 i))) c1.le).1.trans_lt cp) (ε κ)
  have fu (d) := (act_mul_inv_pow_eq_self hζ uj.2.1 ub.2.1 d).2
  obtain ⟨s1, s2, -, s4, s5⟩ := sv z' pz'
  obtain ⟨c₁, -, c2, c4⟩ := s4 y ym fun d i o => by
    obtain ⟨q, hq⟩ := pe d i o
    rw [yd d ⟨i.1, Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ jb) i.2⟩, hq, pow_mul, ζ0.1, one_pow, one_smul]
  obtain ⟨d₁, -, d2, d4⟩ := s4 u uj.2.2.1 fun d i _ => fu d i.2
  simp only [Real.rpow_mul_natCast p0.le] at c2 d2
  have cl (s : {z // r z' z}) : ‖s.1 u - 1 - (z' u - 1)‖ ≤ θ := by
    rw [sub_sub_sub_cancel_right, hθ]
    exact norm_coord_sub_le_on_sheet pt c3 p Y T v D x auxiliaryFullCondition hv hc hx Dx ζ O gd iv hζ τ T₀ m oy lg ld t0 tt W _ co wv j k n u U _ _ uj ub (s5 _ s.2).1 pz' (fun o => by simp [o] at mn) nl (s5 _ s.2).2.2.2.1
  have k1 := norm_sub_lt_one_on_sheet (S := {z // r z' z}) (T := fun s => s.1 U - z' U) (A := fun s => A s.1) (o := ⟨z', s1 z' pz' fun _ _ => rfl⟩)
    (fun t i => (s2 (t + z' U) (by simpa using i)).elim fun z o => ⟨⟨z, o.1⟩, sub_eq_of_eq_add o.2⟩) (fun s => (s5 _ s.2).2.2.2.1) (sub_self _)
    (Real.rpow_lt_rpow_of_exponent_lt p1 (neg_lt_neg (sub_lt_self _ (by positivity)))) c2 (fun s => c4 _ s.2) d2 (fun s => d4 _ s.2)
    (fun s => sub_add_cancel (s.1 u - 1) (z' u - 1) ▸ ultrametric_norm_add_le₃ ((cl s).trans (le_max_left _ _)) (le_max_right θ _)) (max_lt θ4 (w1 pz')) g1 ((ne _).trans g0) l0 (L pz').1 (L pz').2.1.le (fun s => hA _ (s5 _ s.2).1)
    (fun s => norm_sub_pow_sub_sub_lt_one_of_artinSchreier (S2 (s5 _ s.2).1 (w1 pz') (cl s)) (ae _ _ pz' (hA _ pz')) (S1 (w1 pz')) c1.le cp) ⟨_, rz⟩
  have pz := nr.1
  have k2 := (L pz).2.2 (A (z ∘ T.af κ)) (mul_left_cancel₀ (G0 pz) (by
    have := hA _ (s5 _ rz).1
    rw [Function.comp_apply, Function.comp_apply, fu κ κm.2, yd κ ⟨κm.1, Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ jb) κm.2⟩, Algebra.smul_def,
      (pz.1.2.1 _ (((pt p Y T v D x auxiliaryFullCondition hv hc hx Dx ζ O gd iv hζ W s co).2.2.1 _).2 fun V i => i.1.2 _ (isAlgebraic_algebraMap _)) _ ym).2, pz.1.1, hA z pz, coe_padicAlgCl_eq_algebraMap, map_pow] at this
    rw [← this, mul_left_comm]
    rfl))
  have γ3 (c : Qb p) : galoisExtendCompletion γ c = h c := (galoisExtendCompletion_coe γ c).trans (congrArg _ ((algebraMap (Qb p) T.KK).injective ((γ1 c).symm.trans (sc c))))
  have k3 : galoisExtendCompletion γ (A z) = A z' := by
    have i := γ2 u uj.2.2.1
    have j := γ2 y ym
    have o := ((hasSum_mul_pow_of_norm_le g1 (w1 pz)).map (galoisExtendCompletion γ) (galoisExtendCompletion_continuous γ)).tsum_eq
    simp only [Function.comp_apply, map_mul, map_pow, map_sub, map_one, γ3, fun n => cl_K h (ro.1 (ga n).1)] at o
    rw [su, padicAbsGalois_smul_def] at i
    rw [sy, padicAbsGalois_smul_def, hA z pz, hA z' pz', map_mul, ← o, ← i, map_add, map_mul, map_sub, map_one, γ3,
      (algebraMap (Qb p) T.KK).injective ((sc _).symm.trans ((ky p Y T v D x auxiliaryFullCondition hv hc hx Dx ζ O gd iv hζ 1).2 N σ zg))] at j
    exact (mul_left_cancel₀ l0 (add_left_cancel (mul_left_cancel₀ (G0 pz') j))).symm
  have w2 : ‖(w : ℂ_[p])‖ < 1 := (ne w).trans_lt (norm_lt_one_of_valuation_ge_pos wμ μ0)
  have w3 : ‖(w : ℂ_[p]) ^ p ^ k‖ < 1 := (norm_pow _ _).trans_lt (pow_lt_one₀ (norm_nonneg _) w2 (NeZero.ne _))
  have β1 : ((p : ℝ) ^ (- -(M / e / p ^ k : ℝ))) ^ p ^ k = ‖c‖ := by
    rw [← Real.rpow_mul_natCast p0.le, vc]; congr 1; push_cast; field_simp
  have β2 (i) : ‖(a' i : ℂ_[p]) * w ^ i‖ ≤ (p : ℝ) ^ (- -(M / e / p ^ k : ℝ)) := mul_comm ((w : ℂ_[p]) ^ i) _ ▸ (norm_mul_le_right_of_norm_le_one (norm_pow_le_one_of_norm_le_one₃ w2.le i)).trans ((ne _).trans_le (a3 i))
  have k4 := norm_artinSchreier_cocycle_sub_lt_one (galoisExtendCompletion γ) (x := A z) (y := Y') (α := ∑ i ∈ Finset.range I, a' i * w ^ i) (e := k) (norm_galoisExtendCompletion_sub_lt_one γ h ro.2.1.2.2.1 γ3)
    (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (cl_ps _).le fun i _ => β2 i) (Real.one_le_rpow p1.le (by rw [neg_neg]; positivity)) (β1 ▸ cp)
    (by simp only [map_sum, map_mul, map_pow, γ3, hw, fun i => cl_K h (a1 i)]) 
    (norm_sub_partial_sum_pow_lt_one (fun i => (ag i).1) a2 β2 β1 cp wμ μ0.le w3 I1 (S2 pz w3 (hθ ▸ norm_sub_coe_pow_le_rpow_neg w2.le (hθ ▸ θ2) nr.2)))
    (by simpa [coe_padicAlgCl_eq_algebraMap, eval_finsetSum] using congrArg (algebraMap (Qb p) ℂ_[p]) hY)
  rw [k3, γ3] at k4
  rw [← ne]
  refine lt_of_eq_of_lt (congrArg norm ?_) (ultrametric_norm_sub_lt₄ (ultrametric_norm_sub_lt₄ k2 k1) k4)
  simp only [coe_padicAlgCl_eq_algebraMap, map_sub, map_natCast]
  ring
end ProPGrothendieck.CurveTowers.C
