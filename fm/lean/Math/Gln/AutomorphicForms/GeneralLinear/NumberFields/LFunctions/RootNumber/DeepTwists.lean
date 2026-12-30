import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.DeepTwistZetaIntegral

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology ComplexConjugate

noncomputable section
namespace GeneralLinearForms.EpsilonFactors₂
open GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top Loc
open GeneralLinearForms.Proofs₂.DeepTwistGaussSums (det_exp det_near psi_ev idele_component_ne_zero_twist)
open GeneralLinearForms.Proofs₂.IwahoriTwistedForm (det_finiteEmbedding_eq_det_finiteEmbedding_det)
namespace DeepTwists
variable {K : Type} [Field K] [NumberField K] {θ : (Ad K)ˣ →* ℂ} {f : Form K} {v : Pl K}

abbrev twistForm (f : Form K) (h : IsChar θ) : Form K := ⟨f.n, f.pos, fun g => f.φ g * θ (GeneralLinearGroup.det g), (s_IwahoriForms_St_twF K _ _ θ h).1 f.cusp⟩
theorem isTwist_twistForm (h : IsChar θ) (hf : Eigen f) : LabelledPrincipalSeries.Twf f θ (twistForm f h) := by
  filter_upwards [hf, (s_IwahoriForms_St_chU K θ h).1] with u ⟨a, ha⟩ ⟨e, he, _⟩ using ⟨a, e, ha, he, (s_IwahoriForms_St_twF K _ _ θ h).2 u a e ha he⟩
theorem eigen_twistForm (h : IsChar θ) (hf : Eigen f) : Eigen (twistForm f h) := (isTwist_twistForm h hf).mono fun _ ⟨_, _, _, _, h⟩ => ⟨_, h⟩
theorem class_twistForm (h : IsChar θ) (hf : Eigen f) {φ} (c : InCuspidalClass f φ) : InCuspidalClass (twistForm f h) fun g => φ g * θ (GeneralLinearGroup.det g) :=
  s_IwahoriForms_St_clT K _ f.pos _ _ f.cusp _ θ φ h (isTwist_twistForm h hf) c
theorem level (v : Pl K) {φ} (c : InCuspidalClass f φ) : ∃ t ≠ 0, HasLevelAlong v (finitePlaceEmbedding v) t φ :=
  let ⟨_, _, M, _, h⟩ := c; ⟨_, idele_component_ne_zero_twist v M, (s_LocalZetaFunction_levelIffLocalLevel K v _ M φ).1 fun y g n => h y g ⟨n.1, fun _ m => (m trivial).elim, n.2.2⟩⟩
theorem exists_valuation_exponent_and_norm_eq {x : v.adicCompletion K} (h : x ≠ 0) : ∃ j : ℤ, Valued.v x = WithZero.exp (-j) ∧ ‖x‖ = q v ^ (-j) :=
  have : Valued.v x = WithZero.exp (- -WithZero.log (Valued.v x)) := by rw [neg_neg, WithZero.exp_log (by simpa)]
  ⟨_, this, (((adelic_analysis_basis_statement K).nrm v x).2.1 _).1 this⟩

theorem mono {β : Multiset ℂ} {C r : ℂ} {J : ℤ} {σ : ℝ} (hβ : ∀ z ∈ β, z ≠ 0 ∧ ‖z‖ ≤ 1) (hr : r ≠ 0) (h : ∀ s : ℂ, σ < s.re → C * qs v s ^ J * eulerFactorPolynomial β (qs v s) = r * eul' v β (qs v s)) : β = 0 ∧ J = 0 := by
  have h := eq_of_eq_on_residueCpow (A := fun X => C * X ^ J * eulerFactorPolynomial β X) (B := fun X => r * eul' v β X) (fun X hX => ((differentiableAt_zpow.2 (.inl hX)).const_mul C).mul (eul_diff β X))
    (fun X hX => by simp only [eul'_eq]; exact ((eul_diff _ _).comp X ((differentiableAt_inv hX).const_mul _)).const_mul r) h
  obtain rfl : β = 0 := Multiset.eq_zero_of_forall_notMem fun z m => by
    have := h z⁻¹ (inv_ne_zero (hβ z m).1)
    rw [show eulerFactorPolynomial β z⁻¹ = 0 from Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨z, m, by simp [(hβ z m).1]⟩), mul_zero, eq_comm, mul_eq_zero_iff_left hr, eul'_eq, eulerFactorPolynomial, Multiset.prod_eq_zero_iff] at this
    simp only [Multiset.map_map, Multiset.mem_map, sub_eq_zero, Function.comp] at this
    obtain ⟨y, my, e⟩ := this
    have := congrArg norm e
    rw [norm_one, norm_mul, norm_conj, inv_inv, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg (one_pos.trans (q1 v)).le] at this
    exact this.not_gt (mul_lt_one_of_nonneg_of_lt_one_right (hβ y my).2 (by have := q1 v; positivity)
      (mul_lt_one_of_nonneg_of_lt_one_left (by have := q1 v; positivity) (inv_lt_one_of_one_lt₀ (q1 v)) (hβ z m).2))
  have h1 := h 1 one_ne_zero
  have h2 := h 2 two_ne_zero
  simp only [eul', eulerFactorPolynomial, Multiset.map_zero, Multiset.prod_zero, map_one, mul_one, _root_.one_zpow] at h1 h2
  rw [h1, mul_eq_left₀ hr] at h2
  exact ⟨rfl, zpow_right_injective₀ (a := (2 : ℝ)) two_pos (by norm_num) (by simpa using congrArg norm h2)⟩

variable [AdeleTopologyProperties K] (L : LocalDataRules K) (hf : Eigen f)
include L hf
theorem off (h : IsChar θ) {e : ℂ} (he : IsUnramifiedWithValueAt θ v e) (e1 : ‖e‖ = 1) : (epsilonExponentAndRootNumber v (twistForm f h)).1 = (epsilonExponentAndRootNumber v f).1 ∧ (lr (FunctorialLifts₂.sat (twistForm f h)) v).card = (lr (FunctorialLifts₂.sat f) v).card := by
  obtain ⟨hβ, hw, H⟩ := (L.loc f v hf _ (epsilonExponentAndRootNumber v f).1 (epsilonExponentAndRootNumber v f).2).2 ⟨rfl, rfl⟩
  obtain ⟨μ, _⟩ := (s_GodementJacquet_St_lcF K v).2.1
  obtain ⟨D, hD⟩ := adelic_analysis_aux_one K
  obtain ⟨φ, c⟩ := s_LocalZetaFunction_eigenformClassNonempty K f hf
  obtain ⟨r, r0, H⟩ := H μ D hD
  have l := (Real.log_pos (q1 v)).ne'
  obtain ⟨τ, rfl⟩ : ∃ τ : ℝ, e = qs v (τ * I) := ⟨-arg e / Real.log (q v), by
    rw [residueCpow_eq_exp, ← neg_mul, ← mul_assoc, ← ofReal_neg, ← ofReal_mul, neg_div, neg_neg, mul_div_cancel₀ _ l]; simpa [e1] using (norm_mul_exp_arg_mul_I e).symm⟩
  have eu : ∀ (β : Multiset ℂ) s, eulerFactorPolynomial (β.map (· * qs v (τ * I))) (qs v s) = eulerFactorPolynomial β (qs v (s + τ * I)) := fun β s => by
    simp [eulerFactorPolynomial, qs, cpow_add _ _ (q0 v), mul_assoc]
  have N0 : 0 < q v ^ (epsilonExponentAndRootNumber v f).1 * ‖pv v D.val‖ ^ f.n := by have := q1 v; have := norm_pos_iff.2 (idele_component_ne_zero_twist v D); positivity
  obtain ⟨h1, h2⟩ := (L.loc _ v (eigen_twistForm h hf) _ _ _).1 (L.one (twistForm f h) v ((lr (FunctorialLifts₂.sat f) v).map (· * qs v (τ * I))) (epsilonExponentAndRootNumber v f).1
    ((epsilonExponentAndRootNumber v f).2 * ((q v ^ (epsilonExponentAndRootNumber v f).1 * ‖pv v D.val‖ ^ f.n : ℝ) : ℂ) ^ (-(τ * I))) μ D _ r
    (fun z m => by obtain ⟨y, m', rfl⟩ := Multiset.mem_map.1 m; simpa [e1, residueCpow_ne_zero] using hβ y m') (by rw [norm_mul, hw, norm_cpow_eq_rpow_re_of_pos N0]; simp) hD (class_twistForm h hf c) r0
    ((H φ c).mono fun R ⟨σ, H⟩ => ⟨σ, fun s hs (g : G K f.n) => by
      have := H (s + τ * I) (by simpa) g
      have z : LocalGodementJacquetZeta μ (finitePlaceEmbedding v) (fun x => TruncatedTraceCharacter₂ v f.n R (-x)) (fun g => φ g * θ (GeneralLinearGroup.det g)) s g = LocalGodementJacquetZeta μ (finitePlaceEmbedding v) (fun x => TruncatedTraceCharacter₂ v f.n R (-x)) φ (s + τ * I) g * θ (GeneralLinearGroup.det g) := by
        rw [LocalGodementJacquetZeta, LocalGodementJacquetZeta, ← integral_mul_const]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        beta_reduce
        split_ifs with u
        swap; · simp
        obtain ⟨j, j1, j2⟩ := exists_valuation_exponent_and_norm_eq (GeneralLinearGroup.det u.unit).ne_zero
        rw [map_mul, map_mul, det_finiteEmbedding_eq_det_finiteEmbedding_det (adelic_analysis_basis_statement K) (adelicAnalysis_aux_three_holds K), he _ j j1, show ‖(of x).det‖ = _ from j2, residueCpow_eq_exp, ← exp_int_mul, Real.log_zpow, add_sub_right_comm, add_mul _ (τ * I), exp_add]
        push_cast; ring_nf
      rw [neg_add, cpow_add _ _ (ofReal_ne_zero.2 N0.ne'), show 1 - conj (s + τ * I) = 1 - conj s + τ * I by simp; ring] at this
      rw [eu, eu]
      exact (congrArg _ z).trans (by dsimp only; linear_combination θ (GeneralLinearGroup.det g) * this)⟩))
  exact ⟨(congrArg Prod.fst h2).symm, by rw [← h1, Multiset.card_map]⟩

theorem on (v : Pl K) {d} (hd : Dif d) {c : ℝ} (c0 : 0 < c) (c1 : c ≤ 1) : ∃ ε > (0 : ℝ), ∀ θ t b (j : ℤ) (h : IsChar θ), IsLocallyAdditiveCharacter θ v t b → ‖t‖ < ε → ‖b‖ * ‖t‖ ^ 2 = c → ‖b‖ = q v ^ j →
    lr (FunctorialLifts₂.sat (twistForm f h)) v = 0 ∧ (epsilonExponentAndRootNumber v (twistForm f h)).1 = f.n * (j - d v) := by
  obtain ⟨μ, _⟩ := (s_GodementJacquet_St_lcF K v).2.1
  obtain ⟨D, hD⟩ := adelic_analysis_aux_one K
  obtain ⟨φ, cl⟩ := s_LocalZetaFunction_eigenformClassNonempty K f hf
  obtain ⟨ρ, hρ⟩ := s_LocalZetaFunction_St_chr K v
  obtain ⟨t₀, t₀0, h₀⟩ := level v cl
  obtain ⟨ϖ, hϖ⟩ := Proofs₂.RecurrencesAndSeparation_Lib_loc.unif_ex v
  have ϖ1 : ‖ϖ.val‖ < 1 := by rw [(((adelic_analysis_basis_statement K).nrm v _).2.1 1).1 hϖ]; exact zpow_lt_one_of_neg₀ (q1 v) (by simp)
  refine ⟨min (min 1 ‖t₀‖) (c * ‖ϖ.val‖ / ρ), by have := hρ.pos; have := ϖ.ne_zero; positivity, fun θ t b j h dc ht e bj => ?_⟩
  simp only [lt_min_iff, lt_div_iff₀ hρ.pos] at ht
  have t0 : t ≠ 0 := by rintro rfl; simp [c0.ne] at e
  have tp := norm_pos_iff.2 t0
  obtain ⟨hβ, hw, H⟩ := (L.loc _ v (eigen_twistForm h hf) _ (epsilonExponentAndRootNumber v (twistForm f h)).1 (epsilonExponentAndRootNumber v (twistForm f h)).2).2 ⟨rfl, rfl⟩
  obtain ⟨r, r0, H⟩ := H μ D hD
  have cl' := class_twistForm h hf cl
  obtain ⟨R, ⟨σ, H⟩, hR⟩ := ((H _ cl').and (eventually_ge_atTop (ρ / ‖t‖))).exists
  obtain ⟨t', t'0, h'⟩ := level v cl'
  obtain ⟨C, hC⟩ := cl'.1.bdd
  obtain ⟨g, hg⟩ := Function.ne_iff.1 cl'.1.ne
  obtain ⟨A, hA⟩ := zt (n := f.n) μ hρ t0 ht.1.1 hC t'0 h' ϖ1 (b := b) (le_of_mul_le_mul_left (by nlinarith [ht.2]) tp) ((div_le_iff₀' tp).1 hR) (fun z κ hκ ez (g : G K f.n) => by
    obtain ⟨y, y1, ey⟩ := det_exp (adelic_analysis_basis_statement K) v t t0 ht.1.1.le κ.val hκ.2
    have := dc (GeneralLinearGroup.det κ) (det_near (adelic_analysis_basis_statement K) v t t0 ht.1.1.le κ.val hκ.2)
    rw [show b * ((GeneralLinearGroup.det κ).val - 1) = b * (of z).trace + b * t ^ 2 * y by rw [show (GeneralLinearGroup.det κ).val = _ from ey, ez]; simp [trace]; ring, hρ.add,
      psi_ev adelic_analysis_basis_statement adelic_analysis_additive_character v (_ * y) (by rw [norm_mul, norm_mul, norm_pow, e]; exact mul_le_one₀ c1 (norm_nonneg _) y1), mul_one] at this
    rw [h₀ κ ⟨hκ.1, fun i j => (hκ.2 i j).trans ht.1.2.le⟩, map_mul, map_mul, det_finiteEmbedding_eq_det_finiteEmbedding_det (adelic_analysis_basis_statement K) (adelicAnalysis_aux_three_holds K), ← this, mul_assoc]; rfl) g
  obtain ⟨h1, h2⟩ := mono (v := v) (C := (epsilonExponentAndRootNumber v (twistForm f h)).2 * A * exp (-((f.n + 1) / 2) * Real.log (‖b‖ ^ f.n))) (J := (epsilonExponentAndRootNumber v (twistForm f h)).1 + d v * f.n - j * f.n) (σ := max σ ((f.n + 1) / 2)) hβ
    (mul_ne_zero (ofReal_ne_zero.2 r0.ne') hg) fun s hs => by
    have := H s (max_lt_iff.1 hs).1 g
    rw [hA s (max_lt_iff.1 hs).2, conj_euler_residueCpow_reflect, hd D hD, ← pow_mul, ← zpow_natCast, ← zpow_add₀ (one_pos.trans (q1 v)).ne', cpow_neg_eq_residueCpow_zpow, sub_eq_add_neg, add_mul, exp_add,
      show exp (s * _) = qs v s ^ (-(j * f.n)) by rw [residueCpow_eq_exp, ← exp_int_mul, bj, Real.log_pow, Real.log_zpow]; congr 1; simp [twistForm]; ring] at this
    rw [sub_eq_add_neg, zpow_add₀ (residueCpow_ne_zero s)]
    simp only [show (twistForm f h).n = f.n from rfl, Nat.cast_mul] at this
    linear_combination this
  exact ⟨h1, by linear_combination h2⟩
end DeepTwists
open DeepTwists

theorem s_deep : St_deep := fun hl K _ _ _ L f v B hf => by
  obtain ⟨o, o1, ho, -⟩ := s_GammaMultiplicativity_St_triv K
  have eo : Eigen o := Eventually.of_forall fun u => ⟨_, ho u⟩
  obtain ⟨d, hd, -⟩ := L.dif
  obtain ⟨c, c0, c1, H⟩ := chars hl v
  obtain ⟨ε, ε0, hε⟩ := on L hf v hd c0 c1
  obtain ⟨δ, δ0, hδ⟩ := on L eo v hd c0 c1
  have q0 := zpow_pos (one_pos.trans (q1 v)) (B + d v)
  obtain ⟨θ, t, b, h, hu, dc, ht, e⟩ := H (min (min ε δ) (min 1 (c / q v ^ (B + d v)))) (by positivity)
  simp only [lt_min_iff, lt_div_iff₀ q0] at ht
  obtain ⟨j, -, hj⟩ := exists_valuation_exponent_and_norm_eq (x := b) (by rintro rfl; simp [c0.ne] at e)
  obtain ⟨h1, h2⟩ := hε θ t b _ h dc ht.1.1 e hj
  obtain ⟨h3, h4⟩ := hδ θ t b _ h dc ht.1.2 e hj
  rw [o1, Nat.cast_one, one_mul] at h4
  choose! x hx using hu
  refine ⟨twistForm o h, twistForm f h, x, rfl, fun u n => by simpa using (s_IwahoriForms_St_twF K _ _ θ h).2 u _ _ (ho u) (hx u n).1, ?_, ?_, h4 ▸ h2, h3, h1, fun u n => off L hf h (hx u n).1 (hx u n).2⟩
  · filter_upwards [hf, (Set.finite_singleton v).compl_mem_cofinite] with u m n using (s_IwahoriForms_St_twF K _ _ θ h).2 u _ _ (FunctorialLifts₂.HasSatakeParameterAt.sat m) (hx u n).1
  · have : B + d v < -j := (zpow_lt_zpow_iff_right₀ (q1 v)).1 (hj ▸ lt_of_mul_lt_mul_right (a := ‖t‖ ^ 2) (by nlinarith [mul_nonneg (norm_nonneg t) q0.le]) (sq_nonneg _))
    omega

end GeneralLinearForms.EpsilonFactors₂
