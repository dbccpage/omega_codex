import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part20
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Kita

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.L
open Filter Polynomial ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.O ProPGrothendieck.CurveTowers.R ProPGrothendieck.CurveTowers.C AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime]
theorem action_fixes_mul_inv_pow_kummerRoot {Y : Su p} {T : LocalGaloisTower (Qb p) Y.Q} {ζ : ℕ → Qb p} {τ : Y.Q →* Multiplicative ℤ_[p]} (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) {j k : ℕ} {u U : T.KK}
    (a : Km T ζ (τ.comp (⊤ : Subgroup _).subtype) j u) (b : Km T ζ (τ.comp (⊤ : Subgroup _).subtype) (j + k) U) (d : Y.Q) : T.af d (u * U⁻¹ ^ p ^ k) = u * U⁻¹ ^ p ^ k ∧ (d ∈ CyclicTowerLevel₂ τ (j + k) → T.af d u = u) := by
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
theorem af_fixed_of_one_add_smul_sub_one_fixed {Y : Su p} {T : LocalGaloisTower (Qb p) Y.Q} {c : Qb p} {u : T.KK} {d : Y.Q} (h : c ≠ 0) (e : T.af d (1 + c • (u - 1)) = 1 + c • (u - 1)) : T.af d u = u := by
  rw [map_add, map_one, section12_lemma23, map_sub, map_one, add_right_inj] at e
  exact sub_left_injective (smul_right_injective _ h e)
theorem compatible_roots_pow_eq_and_norm_bounds {ϱ : ℕ → Qb p} (r0 : ‖ϱ 0‖ ≤ 1) (r1 : (p : ℝ)⁻¹ ≤ ‖ϱ 0‖ ^ p ^ 2) (rk : ∀ k, ϱ (k + 1) ^ p = ϱ k) (j k : ℕ) :
    ϱ (j + k) ^ p ^ k = ϱ j ∧ (p : ℝ) ^ (-(1 / p ^ 2 : ℝ)) ≤ ‖ϱ j‖ ∧ ‖ϱ j‖ ≤ 1 := by
  have c (j k) : ϱ (j + k) ^ p ^ k = ϱ j := by
    induction k with
    | zero => simp
    | succ j i => rw [pow_succ', pow_mul, ← add_assoc, rk, i]
  have p0 := one_pos.trans (cl_p (p := p))
  have e := congrArg norm (c 0 j)
  rw [zero_add, norm_pow] at e
  have l := (pow_le_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne _)).1 (e.trans_le r0)
  refine ⟨c j k, (le_of_pow_le_pow_left₀ (NeZero.ne (p ^ 2)) (norm_nonneg _) (le_of_eq_of_le ?_ r1)).trans (e.ge.trans (pow_le_of_le_one (norm_nonneg _) l (NeZero.ne _))), l⟩
  rw [← Real.rpow_mul_natCast p0.le, ← Real.rpow_neg_one]
  congr 1
  push_cast
  field_simp
theorem norm_coordinate_sub_le_on_sheet (pt : LocalDiscPointsLemma) (c3 : C3) : ForAllLocalCyclicData fun p _ _ T v _ ζ ϱ τ _ _ W _ => ∀ (j k n : ℕ) u U z z', IsLocalLevelParameter T ζ ϱ τ W j u → IsLocalLevelParameter T ζ ϱ τ W (j + k) U → IsPointOverUnramifiedTower T v W z → IsPointOverUnramifiedTower T v W z' → n ≠ 0 → (n / p ^ j : ℝ) ≤ 1 / p ^ 2 →
    ‖z U - z' U‖ ≤ (p : ℝ) ^ (-(n / p ^ (j + k) : ℝ)) → ‖z u - z' u‖ ≤ (p : ℝ) ^ (-(n / p ^ j : ℝ)) := by
  intro p hp Y T v D x ζ O hv hc hx Dx gd iv hζ ϱ τ T₀ m r0 r1 rk mf vm ld tt W s co wv j k n u U z z' uj ub pz pz' n0 nl h
  obtain ⟨-, -, rw, q⟩ := pt p Y T v D x ζ O hv hc hx Dx gd iv hζ W s co
  have c := (c3 p Y T v D x ζ O hv hc hx Dx gd iv hζ ϱ τ T₀ m r0 r1 rk mf vm ld tt W s co wv).2
  have ro := compatible_roots_pow_eq_and_norm_bounds r0 r1 fun k => (rk k).1
  obtain ⟨⟨u₁, h₁⟩, c₁⟩ := c 1 one_ne_zero
  obtain ⟨v₁, -, -, -, d₁, s₁⟩ := c₁ u₁ h₁
  obtain ⟨-, -, -, -, dU, -⟩ := (c _ ub.1).2 U ub
  have rp {a} (m : a ∈ LocalDiscRegularFunctions T W) (n : ℕ) : a ^ n ∈ LocalDiscRegularFunctions T W := (rw _).2 fun V i => pow_mem ((rw _).1 m V i) n
  have rm {a b} (m : a ∈ LocalDiscRegularFunctions T W) (m' : b ∈ LocalDiscRegularFunctions T W) : a * b ∈ LocalDiscRegularFunctions T W := (rw _).2 fun V i => mul_mem ((rw _).1 m V i) ((rw _).1 m' V i)
  have rc (c : Qb p) : algebraMap _ T.KK c ∈ LocalDiscRegularFunctions T W := (rw _).2 fun V i => i.1.2 _ (isAlgebraic_algebraMap _)
  have zp {z a} (i : IsPointOverUnramifiedTower T v W z) (m : a ∈ LocalDiscRegularFunctions T W) (n : ℕ) : z (a ^ n) = z a ^ n := by
    induction n with
    | zero => simpa [PadicComplex.coe_eq] using i.1.1 1
    | succ n l => rw [pow_succ, (i.1.2.1 _ (rp m n) _ m).2, l, pow_succ]
  have ry {i u} (a : IsLocalLevelParameter T ζ ϱ τ W i u) : 1 + ϱ i • (u - 1) ∈ LocalDiscRegularFunctions T W ∧ v (1 + ϱ i • (u - 1)) ≤ 1 ∧ ∀ z, IsPointOverUnramifiedTower T v W z → z (1 + ϱ i • (u - 1)) = 1 + ϱ i * (z u - 1) ∧ ‖1 + ϱ i * (z u - 1)‖ = 1 := by
    obtain ⟨vu, -, -, w, -⟩ := (c _ a.1).2 u a
    have e : 1 + ϱ i • (u - 1) = algebraMap _ T.KK (1 - ϱ i) + algebraMap _ T.KK (ϱ i) * u := by rw [Algebra.smul_def, map_sub, map_one]; ring
    refine ⟨e ▸ (rw _).2 fun V o => add_mem ((rw _).1 (rc _) V o) ((rw _).1 (rm (rc _) a.2.2.1) V o), ?_, fun z o => ⟨?_, ?_⟩⟩
    · rw [Algebra.smul_def]
      exact add_mem (one_mem (abvIntegerSubring hv)) (mul_mem ((hc _).trans_le (ro i 0).2.2) (sub_mem vu.le (one_mem _)))
    · rw [e, (o.1.2.1 _ (rc _) _ (rm (rc _) a.2.2.1)).1, (o.1.2.1 _ (rc _) _ a.2.2.1).2, o.1.1, o.1.1]
      simp only [coe_padicAlgCl_eq_algebraMap, map_sub, map_one]
      ring
    · exact (norm_eq_of_norm_sub_lt_norm₂ (y := 1) (by simpa only [add_sub_cancel_left, norm_one] using (norm_mul_le_right_of_norm_le_one ((norm_coe_padicAlgCl _).trans_le (ro i 0).2.2)).trans_lt ((w _).2 ⟨z, o, rfl⟩))).trans norm_one
  have km := fun d => (action_fixes_mul_inv_pow_kummerRoot hζ uj.2.1 ub.2.1 d).1
  obtain ⟨B0, kb⟩ := ub.2.1
  obtain ⟨y1, y2, y3⟩ := ry uj
  obtain ⟨B1, B2, B3⟩ := ry ub
  generalize 1 + ϱ j • (u - 1) = y at km y1 y2 y3
  generalize 1 + ϱ (j + k) • (U - 1) = B at km B0 kb B1 B2 B3
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le (Nat.pow_le_pow_right hp.out.pos (Nat.le_add_left k j))
  have fm := rm y1 (rp B1 i)
  have vf : v (y * B ^ i) ≤ 1 := mul_mem (show y ∈ abvIntegerSubring hv from y2) (pow_mem B2 i)
  obtain ⟨c, -, g, -, hs⟩ := s₁ _ fm fun d _ => by
    rw [show y * B ^ i = y * B⁻¹ ^ p ^ k * B ^ p ^ (j + k) by rw [hi, pow_add, inv_pow]; field_simp, map_mul, km, map_pow, kb ⟨d, trivial⟩, _root_.smul_pow, pow_right_comm, (hζ _).1.1, one_pow, one_smul]
  have e {z} (o : IsPointOverUnramifiedTower T v W z) : z (y * B ^ i) = (1 + ϱ j * (z u - 1)) * (1 + ϱ (j + k) * (z U - 1)) ^ i := by rw [(o.1.2.1 _ y1 _ (rp B1 i)).2, zp o B1, (y3 z o).1, (B3 z o).1]
  have b {z a} (i : IsPointOverUnramifiedTower T v W z) (m : a ∈ LocalDiscRegularFunctions T W) (e : v a ≤ 1) : ‖z a‖ ≤ 1 := ((q z i.1).1 a m).trans e
  have p1 := cl_p (p := p)
  have p0 := one_pos.trans p1
  have p3 : (3 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le.lt_of_ne' Y.odd
  have fr {x y : ℂ_[p]} (i : ‖x‖ ≤ 1) (j : ‖y‖ ≤ 1) (e : ℕ) : ‖x ^ p ^ e - y ^ p ^ e - (x - y) ^ p ^ e‖ ≤ (p : ℝ) ^ (-1 : ℝ) := by
    simpa [sub_right_comm, Real.rpow_neg_one] using norm_pow_sub_sub_pow_sub_pow_le i j e
  have df (c x y : ℂ_[p]) : 1 + c * (x - 1) - (1 + c * (y - 1)) = c * (x - y) := by ring
  have U1 := (B3 z pz).2
  have U2 := (B3 z' pz').2
  have h' := (norm_mul_le_right_of_norm_le_one ((norm_coe_padicAlgCl _).trans_le (ro (j + k) 0).2.2)).trans h
  rw [← df] at h'
  have k0 := ultrametric_norm_add_le₃ (fr U1.le U2.le (j + k)) ((norm_pow_pow_le_rpow_neg_div (j := 0) (by rw [zero_add]; exact h')).trans (prime_rpow_neg_le_rpow_neg (by simpa using n0.bot_lt.nat_succ_le)))
  rw [sub_add_cancel] at k0
  have k1 := k0
  rw [← (dU z z' pz pz').1, (d₁ z z' pz pz').1] at k1
  have k2 := norm_sub_le_of_norm_le_of_norm_le k1 (fr ((ry h₁).2.2 z pz).2.le ((ry h₁).2.2 z' pz').2.le 1)
  rw [sub_sub_cancel, norm_pow, pow_one, df, norm_mul, norm_coe_padicAlgCl] at k2
  have k3 := lipschitz_norm_powerSeries_sum_sub_le_mul (B := 1) (fun n => (PadicComplex.norm_extends p _).trans_le ((g.2 ⟨n, rfl⟩).trans vf)) (norm_sub_le_of_norm_le_of_norm_le (b pz h₁.2.2.1 v₁.le) norm_one.le) (norm_sub_le_of_norm_le_of_norm_le (b pz' h₁.2.2.1 v₁.le) norm_one.le) (hs z pz).1 (hs z' pz').1
  rw [one_mul, sub_sub_sub_cancel_right] at k3
  have δ2 : (p : ℝ) ^ (-(2 / p ^ 2 : ℝ)) ≤ ‖ϱ j‖ * (p : ℝ) ^ (-(n / p ^ j : ℝ)) := by
    refine le_of_eq_of_le ?_ (mul_le_mul (ro j 0).2.1 (prime_rpow_neg_le_rpow_neg nl) (cl_ps _).le (norm_nonneg _))
    rw [← Real.rpow_add p0]; congr 1; ring
  have δ1 := (prime_rpow_neg_le_rpow_neg (p := p) (a := 1) ((div_le_one (by positivity)).2 (by nlinarith))).trans δ2
  have k5 : ‖z u₁ - z' u₁‖ ≤ (p : ℝ) ^ (-(2 / p ^ 2 : ℝ)) := by
    refine le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right (ro 1 0).2.1 (norm_nonneg _)).trans (le_of_pow_le_pow_left₀ hp.out.ne_zero (by positivity) (k2.trans ?_))) (cl_ps _)
    rw [← Real.rpow_add p0, ← Real.rpow_mul_natCast p0.le, ← neg_add, neg_mul]
    refine prime_rpow_neg_le_rpow_neg ?_
    field_simp
    linarith
  have k4 := ultrametric_norm_add_le₃ ((fr U1.le U2.le k).trans δ1) (show ‖((ϱ (j + k) : ℂ_[p]) * (z U - z' U)) ^ p ^ k‖ ≤ _ by
    rw [mul_pow, norm_mul, norm_pow, norm_coe_padicAlgCl, ← norm_pow, (ro j k).1]
    exact mul_le_mul_of_nonneg_left (norm_pow_pow_le_rpow_neg_div h) (norm_nonneg _))
  rw [df, sub_add_cancel] at k4
  have k6 := norm_sub_le_of_norm_le_of_norm_le (ultrametric_norm_add_le₃ ((norm_mul_le_right_of_norm_le_one (norm_pow_le_one_of_norm_le_one₃ U1.le (p ^ k))).trans (k3.trans (k5.trans δ2))) ((norm_mul_le_right_of_norm_le_one (b pz' fm vf)).trans k4)) ((norm_mul_le_right_of_norm_le_one (y3 z' pz').2.le).trans (k0.trans δ1))
  refine le_of_mul_le_mul_left (le_of_eq_of_le ?_ k6) ((cl_ps _).trans_le (ro j 0).2.1)
  have n1 : 1 = ‖(1 + ϱ (j + k) * (z U - 1)) ^ p ^ (j + k)‖ := by rw [norm_pow, U1, one_pow]
  refine (mul_one _).symm.trans ((congrArg _ n1).trans ?_)
  rw [← norm_coe_padicAlgCl, ← norm_mul, ← norm_mul, e pz, e pz', hi]
  congr 1
  ring
theorem characterReadAtRoot_of₂ (_ : AllLocalLayersSmooth) (_ : LocalKummerFormExists) (pt : LocalDiscPointsLemma) (_ : LocalSheetsOfOneRadius) (_ : LocalPoleRemovalLemma) (ky : LocalKummerRootsExist) (_ : LocalDiscEquivariance) (_ : C2) (c3 : C3) : CharacterReadAtRoot₂ := by
  intro p hp Y T v D x ζ O hv hc hx Dx gd iv hζ ϱ τ T₀ m r0 r1 rk mf vm ld tt W s co wv N P j b n e M u U r K₁ K ϖ ε y g a c μ jb uj ub sv ro sa pe ga vc mn np μ0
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
  have nl : (n / p ^ j : ℝ) ≤ 1 / p ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast (Nat.mul_le_mul_right (p ^ 2) (Nat.le_add_right n 3)).trans np.le
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = (p : ℝ) ^ (-(n / p ^ j : ℝ)) := ⟨_, rfl⟩
  have θ1 : ‖c‖ * θ < 1 := by
    rw [vc, hθ, ← Real.rpow_add p0]
    exact Real.rpow_lt_one_of_one_lt_of_neg p1 (by rw [neg_neg, add_neg_lt_iff_lt_add, zero_add, div_lt_div_iff₀ e0 (by positivity)]; exact_mod_cast mn)
  have θ2 : (p : ℝ)⁻¹ ≤ θ := by rw [hθ, ← Real.rpow_neg_one]; exact prime_rpow_neg_le_rpow_neg (nl.trans ((div_le_one (by positivity)).2 (one_le_pow₀ p1.le)))
  have θ3 {r} (h : r ≤ θ) : ‖c‖ * r < 1 := (mul_le_mul_of_nonneg_left h (norm_nonneg c)).trans_lt θ1
  have θ4 : θ < 1 := (le_mul_of_one_le_left (hθ ▸ (cl_ps _).le) c1.le).trans_lt θ1
  have cp : ‖c‖ < p := (div_lt_one p0).1 (θ3 θ2)
  have ζ0 : IsPrimitiveRoot (ζ 1) p := by simpa only [pow_one] using (hζ 1).1
  have ζ1 : IsPrimitiveRoot (ζ 1 : ℂ_[p]) p := ζ0.map_of_injective (f := algebraMap (Qb p) ℂ_[p]) (RingHom.injective _)
  have l0 := sub_ne_zero.2 (ζ1.ne_one hp.out.one_lt)
  have g1 (n) : ‖(g n : ℂ_[p])‖ ≤ 1 := (ne _).trans_le (ag n).2
  have b1 (n) : ‖(a n : ℂ_[p])‖ ≤ ‖c‖ := (ne _).trans_le (ag n).1
  have w1 {z} (i : IsPointOverUnramifiedTower T v W z) : ‖z u - 1‖ < 1 := ((((c3 p Y T v D x ζ O hv hc hx Dx gd iv hζ ϱ τ T₀ m r0 r1 rk mf vm ld tt W s co wv).2 j uj.1).2 u uj).2.2.2.1 _).2 ⟨z, i, rfl⟩
  have G0 {z} (i : IsPointOverUnramifiedTower T v W z) : ∑' n, (g n : ℂ_[p]) * (z u - 1) ^ n ≠ 0 := fun o => by simpa [o, ne, g0] using norm_tsum_sub_coeff_zero_lt_one g1 (w1 i)
  obtain ⟨A, hA⟩ : ∃ A : (T.KK → ℂ_[p]) → ℂ_[p], ∀ z, IsPointOverUnramifiedTower T v W z → z y = (∑' n, g n * (z u - 1) ^ n) * (1 + (ζ 1 - 1) * A z) :=
    ⟨fun z => (z y / (∑' n, g n * (z u - 1) ^ n) - 1) / (ζ 1 - 1), fun z i => by rw [mul_div_cancel₀ _ l0, add_sub_cancel, mul_div_cancel₀ _ (G0 i)]⟩
  have S1 {x : ℂ_[p]} (i : ‖x‖ < 1) : ‖∑' n, a n * x ^ n‖ ≤ ‖c‖ := norm_le_of_hasSum_of_forall_le (hasSum_mul_pow_of_norm_le b1 i) fun n => mul_comm (x ^ n) _ ▸ (norm_mul_le_right_of_norm_le_one (norm_pow_le_one_of_norm_le_one₃ i.le n)).trans (b1 n)
  have S2 {z} (i : IsPointOverUnramifiedTower T v W z) {x : ℂ_[p]} (o : ‖x‖ < 1) (l : ‖z u - 1 - x‖ ≤ θ) : ‖A z ^ p - A z - ∑' n, a n * x ^ n‖ < 1 := by
    simpa using ultrametric_norm_add_lt₇ (ae z _ i (hA z i)) ((lipschitz_norm_powerSeries_sum_sub_le_mul b1 (w1 i).le o.le (hasSum_mul_pow_of_norm_le b1 (w1 i)) (hasSum_mul_pow_of_norm_le b1 o)).trans_lt (θ3 l))
  have L {z} (i : IsPointOverUnramifiedTower T v W z) := norm_sub_sub_natCast_lt_one_of_primitiveRoot ζ1 ((norm_pow_le_of_norm_pow_sub_self_le (x := A z) (by simpa using ultrametric_norm_add_le₃ ((ae z _ i (hA z i)).le.trans c1.le) (S1 (w1 i))) c1.le).1.trans_lt cp) (ε κ)
  have fu (d) (i : d ∈ CyclicTowerLevel₂ τ (j + k)) := af_fixed_of_one_add_smul_sub_one_fixed (norm_pos_iff.1 ((cl_ps _).trans_le (compatible_roots_pow_eq_and_norm_bounds r0 r1 (fun k => (rk k).1) j 0).2.1)) ((action_fixes_mul_inv_pow_kummerRoot hζ uj.2.1 ub.2.1 d).2 i)
  obtain ⟨s1, s2, -, s4, s5⟩ := sv z' pz'
  obtain ⟨c₁, -, c2, c4⟩ := s4 y ym fun d i o => by
    obtain ⟨q, hq⟩ := pe d i o
    rw [yd d ⟨i.1, Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ jb) i.2⟩, hq, pow_mul, ζ0.1, one_pow, one_smul]
  obtain ⟨d₁, -, d2, d4⟩ := s4 u uj.2.2.1 fun d i _ => fu d i.2
  simp only [Real.rpow_mul_natCast p0.le] at c2 d2
  have cl (s : {z // r z' z}) : ‖s.1 u - 1 - (z' u - 1)‖ ≤ θ := by
    rw [sub_sub_sub_cancel_right, hθ]
    exact norm_coordinate_sub_le_on_sheet pt c3 p Y T v D x ζ O hv hc hx Dx gd iv hζ ϱ τ T₀ m r0 r1 rk mf vm ld tt W _ co wv j k n u U _ _ uj ub (s5 _ s.2).1 pz' (fun o => by simp [o] at mn) nl (s5 _ s.2).2.2.2.1
  have k1 := norm_sub_lt_one_on_sheet (S := {z // r z' z}) (T := fun s => s.1 U - z' U) (A := fun s => A s.1) (o := ⟨z', s1 z' pz' fun _ _ => rfl⟩)
    (fun t i => (s2 (t + z' U) (by simpa using i)).elim fun z o => ⟨⟨z, o.1⟩, sub_eq_of_eq_add o.2⟩) (fun s => (s5 _ s.2).2.2.2.1) (sub_self _)
    (Real.rpow_lt_rpow_of_exponent_lt p1 (neg_lt_neg (sub_lt_self _ (by positivity)))) c2 (fun s => c4 _ s.2) d2 (fun s => d4 _ s.2)
    (fun s => sub_add_cancel (s.1 u - 1) (z' u - 1) ▸ ultrametric_norm_add_le₃ ((cl s).trans (le_max_left _ _)) (le_max_right θ _)) (max_lt θ4 (w1 pz')) g1 ((ne _).trans g0) l0 (L pz').1 (L pz').2.1.le (fun s => hA _ (s5 _ s.2).1)
    (fun s => norm_sub_pow_sub_sub_lt_one_of_artinSchreier (S2 (s5 _ s.2).1 (w1 pz') (cl s)) (ae _ _ pz' (hA _ pz')) (S1 (w1 pz')) c1.le cp) ⟨_, rz⟩
  have pz := nr.1
  have k2 := (L pz).2.2 (A (z ∘ T.af κ)) (mul_left_cancel₀ (G0 pz) (by
    have := hA _ (s5 _ rz).1
    rw [Function.comp_apply, Function.comp_apply, fu κ κm.2, yd κ ⟨κm.1, Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ jb) κm.2⟩, Algebra.smul_def,
      (pz.1.2.1 _ (((pt p Y T v D x ζ O hv hc hx Dx gd iv hζ W s co).2.2.1 _).2 fun V i => i.1.2 _ (isAlgebraic_algebraMap _)) _ ym).2, pz.1.1, hA z pz, coe_padicAlgCl_eq_algebraMap, map_pow] at this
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
      (algebraMap (Qb p) T.KK).injective ((sc _).symm.trans ((ky p Y T v D x ζ O hv hc hx Dx gd iv hζ 1).2 N σ zg))] at j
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
end ProPGrothendieck.CurveTowers.T.L
