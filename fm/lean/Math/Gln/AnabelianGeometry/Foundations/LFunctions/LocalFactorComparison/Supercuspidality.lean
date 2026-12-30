import Gln.AnabelianGeometry.Foundations.LFunctions.LocalFactorComparison.TwoCharacters
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterTwists.ChangeOfChart
noncomputable section
open Classical Polynomial Filter
namespace PadicSections.G.FunctionFieldLanglands.Supercuspidality
open ConverseTheoremTwists Cv TwoCharacters Cv.GodementJacquetCoefficient B2
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ}
theorem pigeon {I X : Type} [SemilatticeSup I] [OrderBot I] {s : Set X} (hs : s.Finite) (Q : I → X → Prop) (mono : ∀ i j x, i ≤ j → Q j x → Q i x) (h : ∀ i, ∃ x ∈ s, Q i x) : ∃ x, ∀ i, Q i x := by
  by_contra n
  push Not at n
  choose f hf using n
  obtain ⟨x, a, b⟩ := h (hs.toFinset.sup f)
  exact hf x (mono _ _ _ (Finset.le_sup (hs.mem_toFinset.2 a)) b)
theorem isLFunction_congr {A A' : Sat ka K Om} {Z Z' : ValuationSubringSet K} {B B'} (h : A.IsPartialLFunction₄ Z B B') (e : ∀ V : P ka K, V.1 ∈ Z ↔ V.1 ∈ Z') (e' : ∀ V : P ka K, V.1 ∉ Z' → A V = A' V) : A'.IsPartialLFunction₄ Z' B B' :=
  ⟨h.1, fun n hn => Eq.trans (finsum_congr fun V => finsum_congr_Prop (by rw [e]) fun a => by rw [e' V ((e V).not.1 a.1)]) (h.2 n hn)⟩
theorem powerSum_map_mul₂ (c : Om) (B : Multiset Om) (n : ℕ) : psm (B.map (c * ·)) n = c ^ n * psm B n := by simp [psm, mul_pow, Multiset.sum_map_mul_left]
theorem isLFunction_twist {A : Sat ka K Om} {Z : ValuationSubringSet K} {B} (h : A.IsPartialLFunction₄ Z B 0) {u : Om} (u0 : u ≠ 0) : (A.tw u).IsPartialLFunction₄ Z (B.map (u * ·)) 0 := by
  refine ⟨by simpa [u0] using h.1, fun n hn => ?_⟩
  have : (A.tw u).sn Z n = u ^ n * A.sn Z n := by
    rw [Sat.sn, Sat.sn, mul_finsum]
    refine finsum_congr fun V => ?_
    simp only [finsum_eq_if, mul_ite, mul_zero]
    refine if_ctx_congr Iff.rfl (fun a => ?_) fun _ => rfl
    rw [Sat.tw, powerSum_map_mul₂, ← pow_mul, Nat.mul_div_cancel' a.2, mul_left_comm]
  rw [this, h.2 n hn, powerSum_map_mul₂]; simp [psm]
variable {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om} {pi : P ka K → Kˣ}
theorem mk_LS_mul_one_eq_Lp (E : HeckeEigenvalueFrame gen K0 om ψ pi) {T : Finset (P ka K)} {A : Sat ka K Om} {B} (h : A.IsPartialLFunction₄ (pl T) B 0) : PowerSeries.mk (PartialLSeriesCoeff T A) * ((1 : Om[X]) : PowerSeries Om) = InverseRootPolynomial 1 B := by
  ext i; rw [coe_one, mul_one, ← zc_natCast_eq_coeff, ← zc_natCast_eq_coeff, E.zc_LS_eq_Lc_of_isL h, zc_coe_Lp_eq_pow_mul_Lc]; simp
theorem isLFunction_unique (E : HeckeEigenvalueFrame gen K0 om ψ pi) {T : Finset (P ka K)} {A : Sat ka K Om} {B B'} (h : A.IsPartialLFunction₄ (pl T) B 0) (h' : A.IsPartialLFunction₄ (pl T) B' 0) : B = B' := by
  have e := coe_inj.1 ((mk_LS_mul_one_eq_Lp E h).symm.trans (mk_LS_mul_one_eq_Lp E h'))
  have a := lp_roots (Z := B.map (·⁻¹)) (by simpa using h.1)
  have b := lp_roots (Z := B'.map (·⁻¹)) (by simpa using h'.1)
  simp only [Multiset.map_map, Function.comp_def, inv_inv, Multiset.map_id'] at a b
  exact Multiset.map_injective inv_injective (by rw [← a, e, b])
theorem inverseRootProduct_satake_mul (Y w : Sat ka K Om) (x) (t : Om) : InverseRootProduct (Y.mul w x) t = ((w x).map fun y => InverseRootProduct (Y x) (y * t)).prod := by
  simp only [InverseRootProduct, Sat.mul, Multiset.map_bind, Multiset.prod_bind, Multiset.map_map, Function.comp_def, mul_assoc]
  exact Multiset.prod_map_prod_map _ _
theorem localFactor_satake_mul (Y w : Sat ka K Om) (x) (t : Om) : InverseLocalEulerFactorValue (Y.mul w x) t = ((w x).map fun y => InverseLocalEulerFactorValue (Y x) (y * t)).prod := by
  simp only [InverseLocalEulerFactorValue, Sat.mul, Multiset.map_bind, Multiset.prod_bind, Multiset.map_map, Function.comp_def, mul_assoc]
  exact Multiset.prod_map_prod_map _ _
theorem mul_ne {Y w : Sat ka K Om} {x} (h : 0 ∉ Y x) (h' : 0 ∉ w x) : 0 ∉ Y.mul w x := by
  simp only [Sat.mul, Multiset.mem_bind, Multiset.mem_map, mul_eq_zero]
  rintro ⟨a, b, c, d, rfl | rfl⟩
  exacts [h b, h' d]
theorem character_smul_divisor_eq_prod (ch : FunctionFieldLFunctionRoots.Ide ka K →* Omˣ) (r : ℕ) (D : B.HDiv ka K) : (ch (FunctionFieldLFunctionRoots.piE pi (r • D)) : Om) = D.prod fun V n => (ch (FunctionFieldLFunctionRoots.piE pi (Finsupp.single V 1)) : Om) ^ (r * n) := by
  induction D using Finsupp.induction_linear with
  | zero => simp [piE_zero]
  | add a b h h' => rw [smul_add, piE_add, map_mul, Units.val_mul, h, h', Finsupp.prod_add_index' (by simp) fun _ _ _ => by rw [mul_add, zpow_add₀ (Units.ne_zero _)]]
  | single V n => rw [Finsupp.smul_single, piE_single, Finsupp.prod_single_index (by simp)]; simp
theorem exists_numerator_denominator_localFactor {Y Y' : Multiset Om} (h : 0 ∉ Y) (h' : 0 ∉ Y') {ρ : Om} (ρ0 : ρ ≠ 0) (a : ℤ) : ∃ (n d : Om[X]) (κ : Om) (i : ℕ), n ≠ 0 ∧ d ≠ 0 ∧ κ ≠ 0 ∧ (∀ t, n.eval t = κ * t ^ i * InverseLocalEulerFactorValue Y t) ∧
    ∀ t, t ≠ 0 → ∃ s, d.eval t = s * InverseRootProduct Y' t ∧ n.eval t = s * (ρ * t ^ a * InverseRootProduct Y t) := by
  have y := Multiset.prod_ne_zero h
  have y' := Multiset.prod_ne_zero h'
  obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a + a.natAbs by omega)
  have κ0 : ρ * Y'.prod * (-1) ^ Y'.card / (Y.prod * (-1) ^ Y.card) ≠ 0 := by simp [ρ0, h, h']
  refine ⟨C _ * X ^ (i + Y'.card) * InverseRootPolynomial 1 Y, X ^ (a.natAbs + Y.card) * InverseRootPolynomial 1 Y', _, _, mul_ne_zero (mul_ne_zero (C_ne_zero.2 κ0) (pow_ne_zero _ X_ne_zero)) (Lp_ne _ _),
    mul_ne_zero (pow_ne_zero _ X_ne_zero) (Lp_ne _ _), κ0, fun t => by rw [eval_mul, eval_mul, eval_C, eval_pow, eval_X, Lp_eval, one_mul],
    fun t ht => ⟨t ^ (a.natAbs + Y.card) * (Y'.prod * (-t) ^ Y'.card), ?_, ?_⟩⟩
  · rw [eval_mul, eval_pow, eval_X, Lp_eval, one_mul, Lv_eq_prod_mul_pow_mul_Rv h' ht, mul_assoc (t ^ _)]
  · have : t ^ i = t ^ a * t ^ a.natAbs := by rw [← zpow_natCast, ← hi, zpow_add₀ ht, zpow_natCast]
    rw [eval_mul, eval_mul, eval_C, eval_pow, eval_X, Lp_eval, one_mul, Lv_eq_prod_mul_pow_mul_Rv h ht, pow_add, this, neg_pow t, neg_pow t]
    field_simp; ring
theorem functional_equation_prod_eval {Y Y' w B : Multiset Om} (w0 : 0 ∉ w) {n d Q : Om[X]} {κ ρ c η : Om} {i dx N : ℕ} {a ax : ℤ} (κ0 : κ ≠ 0) (hn : ∀ t, n.eval t = κ * t ^ i * InverseLocalEulerFactorValue Y t)
    (hs : ∀ t, t ≠ 0 → ∃ s, d.eval t = s * InverseRootProduct Y' t ∧ n.eval t = s * (ρ * t ^ ax * InverseRootProduct Y t)) (hQ : ∀ T, InverseLocalEulerFactorValue B T = Q.eval T * (w.map fun y => InverseLocalEulerFactorValue Y (y * T ^ dx)).prod) {L : Om → Om}
    (he : ∀ T, T ≠ 0 → InverseLocalEulerFactorValue B T * (w.map fun y => InverseRootProduct Y' (y * T ^ dx)).prod = B.prod * (-T) ^ (w.card * N) * (w.map fun y => InverseRootProduct Y (y * T ^ dx)).prod * L T)
    (hN : (N : ℤ) = a + ax * dx) (hc : B.prod * ((-1) ^ N) ^ w.card = c * (η * ρ) ^ w.card * w.prod ^ ax) :
    (∃ (e : ℕ) (Q : Om[X]), ∀ T, T ^ e * InverseLocalEulerFactorValue B T = Q.eval T * (w.map fun y => n.eval (y * T ^ dx)).prod) ∧
    ∀ T, T ≠ 0 → InverseLocalEulerFactorValue B T * (w.map fun y => d.eval (y * T ^ dx)).prod = c * (η * T ^ a) ^ w.card * (w.map fun y => n.eval (y * T ^ dx)).prod * L T := by
  have p0 := Multiset.prod_ne_zero w0
  refine ⟨⟨dx * i * w.card, Q * C (κ ^ w.card * w.prod ^ i)⁻¹, fun T => ?_⟩, fun T hT => ?_⟩
  · simp only [hn, hQ, mul_pow, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, Multiset.prod_map_pow, Multiset.map_id', eval_mul, eval_C, ← pow_mul]
    generalize (w.map fun y => InverseLocalEulerFactorValue Y (y * T ^ dx)).prod = P
    field_simp
  · choose! s h1 h2 using hs
    have z : ∀ y ∈ w, y * T ^ dx ≠ 0 := fun y a => mul_ne_zero (ne_of_mem_of_not_mem a w0) (pow_ne_zero _ hT)
    have e : T ^ N = T ^ a * (T ^ dx) ^ ax := by rw [← zpow_natCast, hN, zpow_add₀ hT, mul_comm ax, zpow_mul, zpow_natCast]
    have := he T hT
    rw [pow_mul', neg_pow T, e, mul_pow, mul_pow, ← mul_assoc, hc] at this
    rw [Multiset.map_congr rfl fun y a => h1 _ (z y a), Multiset.map_congr rfl fun y a => h2 _ (z y a)]
    simp only [mul_pow, mul_zpow, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, Multiset.prod_map_zpow, Multiset.map_id'] at this ⊢
    linear_combination (w.map fun y => s (y * T ^ dx)).prod * this
theorem s_ne (E : HeckeEigenvalueFrame gen K0 om ψ pi) {C : CoordinateChart K} {S : ValuationSubringSet K} (ok : IsAdmissibleCurveCoordinates C ka S) (v : P ka K) : ∃ V : P ka K, V.1 ∈ S := by
  by_contra n
  push Not at n
  obtain ⟨b, hb, c, -, c1, e⟩ := (ok.2.2.2.2.2.1 v.1 (n v)).2 (pi v) ((v.1.valuation_le_one_iff _).1 (E.hp v).1.le)
  have bi : ∀ V : P ka K, b ∈ V.1 := fun V => Algebra.adjoin_induction (p := fun x _ => x ∈ V.1) (by rintro _ ⟨i, rfl⟩; exact (ok.2.2.2.2.2.1 V.1 (n V)).1 i) V.2.1
    (fun _ _ _ _ => add_mem) (fun _ _ _ _ => mul_mem) hb
  have c0 : c ≠ 0 := fun a => by simp [a] at c1
  let γ : GL (Fin 1) K := Lo.pw (pi v * Units.mk0 c c0) 1
  have G := (E.g0 1).2.1 γ
  have := E.degree_nonneg_of_forall_integral (adelic_mul G.1 (ad_single v (Lo.pw (pi v) (-1)))) fun V i j => by
    by_cases a : V = v
    · subst a
      simpa [γ, cst, WhittakerUnfolding.uniformizerDiagonal_val₃, Subsingleton.elim i j, mul_comm (pi V : K) c] using (V.1.valuation_le_one_iff _).1 c1.le
    · simpa [γ, cst, WhittakerUnfolding.uniformizerDiagonal_val₃, Subsingleton.elim i j, a, e] using bi V
  rw [E.dg_mul_of_isAdelicFamily G.1 (ad_single _ _), (E.isDeg_iff_dg_eq G.1).1 G.2, E.dg_mulSingle_of_valuation_det (m := -1) (by rw [WhittakerUnfolding.det_pw_eq_zpow_sum]; simp)] at this
  have := E.deg_ne v
  omega
variable {F F' : AdditiveCharacterFrame ka K Om}
theorem ell_eq (E : IsTwistedFormulaFrame F) {h : GL (Fin (k + 1)) K} {V} (a : Lo.InProUnipotentIwahori V.1 (F.pi V) h) : ∃ o ∈ V.1, o = Lo.sd h + (h.val - 1) (Fin.last k) 0 / F.pi V ∧ ((h.val - 1) * bt (F.pi V) k).trace = o / F.pi V := by
  refine ⟨_, add_mem (sum_mem fun i _ => (WhittakerUnfolding.mem_Kg_iff_integral_and_inv_integral.1 (WhittakerUnfolding.mem_Kg_of_iwahori (E.un V) a)).1 _ _) (by simpa [Lo.IsDivisibleByUniformizerPow] using a (Fin.last k) 0), rfl, ?_⟩
  rw [trace_sub_one_mul_bt, add_div, div_div, sq]; rfl
theorem sc_of (E : IsTwistedFormulaFrame F) (ok : F.IsAdmissibleAdditiveCharacterFrame) {R A η} {φ : Fam ka K (k + 1) → Om} (h : Dat F R A η φ) : ScAt F.v φ := by
  obtain ⟨-, ψ', ⟨-, -, -, -, h1, o, ho, h2⟩, h3⟩ := E.loc F.v
  simp only [HeckeRootBoundMain.k0 ok.2.2.2.2.1 ok.2.2.2.2.2.1, zpow_zero, div_one] at h3
  have e : ∀ x, ψ'.mulShift (-(F.pi F.v : K)⁻¹) x = ψ' (-(x / F.pi F.v)) := fun x => by rw [AddChar.mulShift_apply, neg_mul, inv_mul_eq_div]
  refine ⟨_, ψ'.mulShift (-(F.pi F.v : K)⁻¹), E.hp _, fun x a => by rw [e, h1 _ (neg_mem ((E.un _ x).2 a))], ⟨-o, neg_mem ho, by rwa [e, neg_div, neg_neg]⟩, fun g ag u hu a => ?_⟩
  have iw : Lo.InProUnipotentIwahori F.v.1 (F.pi F.v) u := fun i j => by
    split_ifs with b
    · exact (E.cong_iff.1 (cong_zero_of_mem_Kx hu)).2 i j
    · simpa [Lo.IsDivisibleByUniformizerPow] using (E.un _ _).2 (a i j (not_lt.1 b))
  obtain ⟨_, -, rfl, b⟩ := ell_eq E iw
  rw [e, ← (hasLatticeTypeAtPlace_of_dat E h).2 u iw g ag, b, ps, ← h3, mul_left_comm, ← ψ'.map_add_eq_mul]
  simp [Lo.sd]
end PadicSections.G.FunctionFieldLanglands.Supercuspidality
