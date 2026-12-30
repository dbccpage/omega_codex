import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.LocalMean.PolynomialOnRays
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.LocalMean.EntireFunction
noncomputable section
open MeasureTheory Filter Topology Finset ArtinGaloisProofs.MatchedMeanOne ArtinGalois.AutomorphicHeckeAnalysis.Lc
open ArtinGalois.AW (grp)
open scoped Classical ComplexConjugate ArtinSoluble.X.Mom
namespace ArtinSoluble.X.Fr.LocalMeanFunction
variable {sp : Prop} {n K : ℕ}

theorem exists_interp (D : ℕ) : ∃ (x : Fin (D + 1) → ℂ) (w : ℕ → Fin (D + 1) → ℂ), (∀ j, x j ≠ 0 ∧ ‖x j‖ ≤ 1) ∧ ∀ P : Polynomial ℂ, P.natDegree ≤ D →
    ∀ τ : ℂ, τ ≠ 0 → P.eval 1 = ∑ k ∈ range (D + 1), ∑ j, w k j / τ ^ k * P.eval (x j * τ) := by
  obtain ⟨x, inj, h⟩ : ∃ x : Fin (D + 1) → ℂ, x.Injective ∧ ∀ j, x j ≠ 0 ∧ ‖x j‖ ≤ 1 := ⟨fun j => ((j.1 + 1 : ℕ) : ℂ)⁻¹, fun _ _ e => Fin.ext (by simpa using e),
    fun j => ⟨inv_ne_zero (NeZero.ne _), by rw [norm_inv, Complex.norm_natCast]; exact Nat.cast_inv_le_one _⟩⟩
  refine ⟨x, fun k j => (Lagrange.basis univ x j).coeff k, h, fun P le τ ne => (Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le le) _).trans (sum_congr rfl fun k _ => ?_)⟩
  have := congrArg (·.coeff k / τ ^ k) (Lagrange.eq_interpolate (s := univ) (f := P.comp (.C τ * .X)) inj.injOn ((Polynomial.degree_lt_iff_coeff_zero _ _).2
    fun k h => by rw [card_fin] at h; rw [Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]))
  simp [ne, sum_div] at this
  rw [one_pow, mul_one, this]; exact sum_congr rfl fun _ _ => by rw [mul_comm τ]; ring

variable (su : ArtinGalois.BaseChangeLemmaOfInputs.WeylSU) (sy : ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic)
section
include su sy

theorem ray (le : K ≤ n) (ζ : Circle) (μ : Measure (grp n sp)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {a : PlaceSide sp → Fin K → ℂ} (ha : Small a)
    (b : PlaceSide sp → Fin K → ℂ) : PolyOn (K * (2 * K) + K * (2 * K)) (fun t => Small (t • b)) fun t => RootPairProduct a (t • b) * H ζ μ (dat (t • b) - dat a) := by
  obtain ⟨pd, few, hom, lt, pw⟩ : ∃ pd : (Fin K → ℂ) → Fin n → ℂ, (∀ x, VanishesFrom K (pd x)) ∧ (∀ (t : ℂ) x i, pd (t • x) i = t * pd x i) ∧
      (∀ {x : Fin K → ℂ}, (∀ i, ‖x i‖ < 1) → ∀ i, ‖pd x i‖ < 1) ∧ ∀ (x : Fin K → ℂ) (k : ℕ), 1 ≤ k → ((univ.1.map x).map (· ^ k)).sum = ∑ i, pd x i ^ k := by
    refine ⟨fun x i => if h : i.1 < K then x ⟨i, h⟩ else 0, fun _ _ h => dif_neg h.not_gt, by simp, fun h i => by dsimp only; split <;> simp [h], fun x k h => ?_⟩
    obtain ⟨e, rfl⟩ := exists_add_of_le le
    rw [Multiset.map_map, sum_map_val, Fin.sum_univ_add]; simp [Nat.ne_of_gt h]
  have few' (z : ℂ) x : VanishesFrom K (z * pd x ·) := fun i h => mul_eq_zero_of_right _ (few x i h)
  have bd (c : L1 sp) := ContinuousMap.norm_coe_le_norm ⟨_, cont_V (n := n) ζ c⟩
  have key {m} {φ : (Fin m → ℝ) → grp n sp} {w : _ → ℂ} {κ : ℂ} (h : ∀ c, H ζ μ c = κ * ∫ θ, V ζ c (φ θ) * w θ ∂nu m) (A : ℂ) {D} {P : Polynomial ℂ}
      (le : P.natDegree ≤ D) (e : ∀ t : ℂ, t ≠ 0 → Small (t • b) → ∫ θ, V ζ (dat (t • b)) (φ θ) / V ζ (dat a) (φ θ) * w θ ∂nu m = P.eval t / A) :
      PolyOn D (fun t => Small (t • b)) fun t => RootPairProduct a (t • b) * H ζ μ (dat (t • b) - dat a) := by
    refine ⟨(κ * Complex.exp (-bil (dat a) (dat a)) / A) • P, (Polynomial.natDegree_smul_le _ _).trans le, fun t ne hb => ?_⟩
    beta_reduce
    rw [h, mul_left_comm, ← integral_const_mul]
    simp only [← mul_assoc, V_sub ζ ha hb]
    simp only [mul_assoc, integral_const_mul, e t ne hb, Polynomial.eval_smul, smul_eq_mul]; ring
  by_cases h : sp
  · obtain ⟨c, hc⟩ := (few' ζ (a sF)).exists_prod_eq_laurentSum (few' (conj (ζ : ℂ)) (a ⟨true, fun _ => h⟩))
    obtain ⟨P, d, e⟩ := polynomialOnRay_specialUnitary c (few' ζ (b sF)) (few' (conj (ζ : ℂ)) (b ⟨true, fun _ => h⟩))
    refine key (fun c => weyl_ext μ _ _ (continuous_mk_diagonal_snocInvProd h) _ (continuous_normSq_alternant_snocInvProd n) _ norm_normSq_alternant_snocInvProd_le (fun P m => (su n sp h μ ‹_› ‹_› P m).trans (congrArg _ (torusMean_eq _)))
      _ (cont_V ζ c) (appr_V ζ c) _ (bd c)) (∏ i, ∏ j, (1 - ζ * pd (a sF) i * (conj (ζ : ℂ) * pd (a ⟨true, fun _ => h⟩) j))) d fun t ne hb => ?_
    rw [← e t ne ⟨by simpa [hom, ζ.norm_coe] using lt (hb sF), by simpa [hom, ζ.norm_coe] using lt (hb ⟨true, fun _ => h⟩)⟩, ← integral_div]
    refine congrArg _ (funext fun θ => ?_)
    rw [ha.V, unitary_torus_product_formula h _ ζ.norm_coe _ _ _ (pw _) (pw _) (lt (ha _)) (lt (ha _)), hb.V, unitary_torus_product_formula h _ ζ.norm_coe _ _ _ (pw _) (pw _) (lt (hb _)) (lt (hb _))]
    simp only [wSU, ← hc _ (snocInvProd_torusExp_ne_zero θ _), prod_mul_distrib, Pi.smul_apply, hom, mul_left_comm t, div_div_eq_mul_div]; ring
  · obtain ⟨c, hc⟩ := (few (a sF)).exists_prod_eq_laurentSum (few (a sF))
    obtain ⟨P, d, e⟩ := polynomialOnRay_symplectic c (few (b sF))
    refine key (fun c => weyl_ext μ _ _ (continuous_mk_diagonal_symplecticTorus h) (fun θ => (‖ArtinGalois.AutomorphicAnalyticInputs.weylNumeratorSp 0 (ep θ)‖ ^ 2 : ℝ)) (Complex.continuous_ofReal.comp ((continuous_alternantC_zero n).norm.pow 2)) _
      (fun θ => (Complex.norm_of_nonneg (sq_nonneg _)).trans_le (pow_le_pow_left₀ (norm_nonneg _) (norm_alternantC_zero_le θ) 2))
      (fun P m => (sy n sp h μ ‹_› ‹_› P m).trans (congrArg _ (torusMean_eq _))) _ (cont_V ζ c) (appr_V ζ c) _ (bd c))
      (∏ i, ∏ j ∈ Ioi i, (1 - pd (a sF) i * pd (a sF) j)) (d.trans (by linarith [(K * K).zero_le])) fun t ne hb => ?_
    rw [← e t ne (by simpa [hom] using lt (hb sF)), ← integral_div]
    refine congrArg _ (funext fun θ => ?_)
    rw [ha.V, symplectic_torus_product_formula h _ _ _ (pw _) (lt (ha _)), hb.V, symplectic_torus_product_formula h _ _ _ (pw _) (lt (hb _))]
    simp only [wSp, ← hc _ (torusExp_ne_zero θ _), prod_mul_distrib, Pi.smul_apply, hom, div_div_eq_mul_div, Fintype.prod_sum_type, symplecticEigenvalues_zU, Sum.elim_inl, Sum.elim_inr]; ring

theorem exists_poly (sp) (K : ℕ) : ∃ D, ∀ n ≥ K, ∀ ζ (μ : Measure (grp n sp)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (a b : PlaceSide sp → Fin K → ℂ),
    Small a → PolyOn D (fun t => Small (t • b)) fun t => RootPairProduct a (t • b) * (H ζ μ (dat (t • b) - dat a) - 1) := by
  refine ⟨max (K * (2 * K) + K * (2 * K)) (∑ _ : PlaceSide sp × Fin K × Fin K, 1), fun n le ζ μ _ _ a b h => ?_⟩
  obtain ⟨P, d, e⟩ := ray su sy le ζ μ h b
  refine ⟨P - ∏ p : PlaceSide sp × Fin K × Fin K, (1 - .C (a p.1 p.2.1) * (.X * .C (b (ConjugateSide p.1) p.2.2))),
    Polynomial.natDegree_sub_le_of_le d ((Polynomial.natDegree_prod_le _ _).trans (sum_le_sum fun _ _ => by compute_degree)), fun t ne k => ?_⟩
  simp [← e t ne k, Polynomial.eval_prod, RootPairProduct, mul_sub, mul_comm t]

theorem core (sp) (K E : ℕ) {r : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) : ∀ᶠ n in atTop, ∀ ζ (μ : Measure (grp n sp)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant],
    ∃ h : (PlaceSide sp → Fin K → ℂ) × (PlaceSide sp → Fin K → ℂ) → ℂ, (∀ a b, Small a → Small b → h (a, b) = H ζ μ (dat b - dat a) - 1) ∧
      ∀ (a b : PlaceSide sp → Fin K → ℂ) (ρ : ℝ), 0 < ρ → ρ ≤ r → (∀ s i, ‖a s i‖ ≤ ρ ^ 3) → (∀ s i, ρ ^ 3 * ‖b s i‖ ≤ r) →
        DifferentiableAt ℂ h (a, b) ∧ ‖h (a, b)‖ ≤ ρ ^ E := by
  obtain ⟨D, pol⟩ := exists_poly su sy sp K
  obtain ⟨x, w, hx, lag⟩ := exists_interp D
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ x : ℝ, ∏ _ : PlaceSide sp × Fin K × Fin K, x = x ^ N := ⟨_, prod_const⟩
  have pos := pow_pos (sub_pos.2 r1) N
  obtain ⟨ε, ε0, hε⟩ := exists_pos_mul_lt pos ((∑ k ∈ range (D + 1), ∑ j, ‖w k j‖) * 2 ^ N)
  have size {a b : PlaceSide sp → Fin K → ℂ} (h : ∀ s i t j, ‖a s i * b t j‖ ≤ r) : (1 - r) ^ N ≤ ‖RootPairProduct a b‖ ∧ ‖RootPairProduct a b‖ ≤ 2 ^ N := by
    simp only [← hN, RootPairProduct, norm_prod]
    exact ⟨prod_le_prod₀ (fun _ _ => by linarith) fun _ _ => by grw [← norm_sub_norm_le, h, norm_one],
      prod_le_prod₀ (by simp) fun _ _ => by grw [norm_sub_le, h, norm_one]; linarith⟩
  filter_upwards [near su sy sp K (3 * D + E) r0 r1 ε0, eventually_ge_atTop K] with n nr le ζ μ _ _
  choose! P deg eq using pol n le ζ μ
  refine ⟨fun z => (P z.1 z.2).eval 1 * (RootPairProduct z.1 z.2)⁻¹, fun a b ha hb => ?_, fun a b ρ ρ0 ρr ha hb => ?_⟩
  · have : RootPairProduct a b ≠ 0 := prod_ne_zero_iff.2 fun p _ => (isUnit_one_sub_of_norm_lt_one (by
      rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (ha _ _) (hb _ _).le)).ne_zero
    simp only [← eq a b ha 1 one_ne_zero (by simpa), one_smul]; field_simp
  have ρ1 := pow_lt_one₀ ρ0.le (ρr.trans_lt r1) three_ne_zero
  have sa : Small a := fun s i => (ha s i).trans_lt ρ1
  obtain ⟨τ, hτ⟩ := exists_norm_eq ℂ (pow_pos ρ0 3).le
  have τ0 : τ ≠ 0 := norm_pos_iff.1 (hτ ▸ pow_pos ρ0 3)
  have br j s i : ‖((x j * τ) • b) s i‖ ≤ r := by
    show ‖x j * τ * b s i‖ ≤ r
    grw [norm_mul, norm_mul, (hx j).2, one_mul, hτ, hb]
  have op {c : PlaceSide sp → Fin K → ℂ} (h : Small c) : ∀ᶠ c in 𝓝 c, Small c :=
    eventually_all.2 fun s => eventually_all.2 fun i => ((continuous_apply_apply s i).tendsto c).norm.eventually_lt_const (h s i)
  have ev : ∀ᶠ z in 𝓝 (a, b), (P z.1 z.2).eval 1 =
      ∑ k ∈ range (D + 1), ∑ j, w k j / τ ^ k * (RootPairProduct z.1 ((x j * τ) • z.2) * (H ζ μ (dat ((x j * τ) • z.2) - dat z.1) - 1)) := by
    filter_upwards [(op sa).prod_nhds (eventually_all.2 fun j => ((continuous_const_smul (x j * τ)).tendsto b).eventually
      (op fun s i => (br j s i).trans_lt r1))] with z h
    exact (lag _ (deg _ _ h.1) τ τ0).trans (sum_congr rfl fun k _ => sum_congr rfl fun j _ => congrArg _ (eq _ _ h.1 _ (mul_ne_zero (hx j).1 τ0) (h.2 j)).symm)
  have lo := (size fun s i t j => (norm_mul_le_of_le (ha s i) le_rfl).trans (hb t j)).1
  constructor
  · refine .fun_mul (.congr_of_eventuallyEq ?_ ev) (.fun_inv (by unfold RootPairProduct; fun_prop) (norm_pos_iff.1 (pos.trans_le lo)))
    refine .fun_sum fun k _ => .fun_sum fun j _ => .const_mul (.fun_mul (by unfold RootPairProduct; fun_prop) (.sub_const ((diff_H ζ μ _).comp _ (.fun_sub ?_ ?_)) _)) _
    · have d := Small.diff (a := (x j * τ) • b) fun s i => (br j s i).trans_lt r1
      exact d.comp (g := dat) (a, b) (differentiableAt_snd.fun_const_smul (x j * τ))
    · exact sa.diff.comp (g := dat) (a, b) differentiableAt_fst
  beta_reduce
  rw [ev.self_of_nhds, norm_mul, norm_inv, mul_inv_le_iff₀' (pos.trans_le lo)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hε.le.trans lo) (by positivity))
  simp only [sum_mul]
  refine norm_sum_le_of_le _ fun k m => norm_sum_le_of_le _ fun j _ => (norm_mul_le_of_le le_rfl (norm_mul_le_of_le
    (size fun s i t l => (norm_mul_le_of_le (sa s i).le (br j t l)).trans (one_mul r).le).2 (nr ζ μ ρ0.le ρr ha (br j)))).trans ?_
  rw [norm_div, norm_pow, hτ]
  grw [← pow_le_pow_of_le_one (pow_pos ρ0 3).le ρ1.le (mem_range_succ_iff.1 m)]
  apply le_of_eq; field_simp; ring
end

theorem exists_roots {m q : ℕ} (q1 : 1 < q) {A : Fin m → Multiset ℂ} (le : ∑ j, (A j).card ≤ K) {θ : ℝ} (h : ∀ j, ∀ α ∈ A j, ‖α‖ ≤ (q : ℝ) ^ θ) :
    ∃ f : (Fin m → ℂ) → Fin K → ℂ, Differentiable ℂ f ∧ (∀ (z : Fin m → ℂ) (u : ℝ), (∀ j, θ - (z j).re ≤ u) → ∀ i, ‖f z i‖ ≤ (q : ℝ) ^ u) ∧
      ∀ z (k : ℕ+), ∑ i, f z i ^ (k : ℕ) = ∑ j, ((A j).map fun α => (α * (q : ℂ) ^ (-z j)) ^ (k : ℕ)).sum := by
  obtain ⟨d, e⟩ := exists_add_of_le le
  have v : Fin K ≃ (Σ j, A j) ⊕ Fin d := Fintype.equivOfCardEq (by simpa)
  let f (z : Fin m → ℂ) : (Σ j, A j) ⊕ Fin d → ℂ := Sum.elim (fun p => p.2.1 * (q : ℂ) ^ (-z p.1)) fun _ => 0
  refine ⟨fun z i => f z (v i), differentiable_pi.2 fun i => ?_, fun z u k i => ?_, fun z k => ?_⟩
  · obtain p | p := v i
    exacts [((differentiable_apply p.1).fun_neg.const_cpow (.inl (Nat.cast_ne_zero.2 q1.ne_bot))).const_mul _, differentiable_const 0]
  · beta_reduce
    obtain p | p := v i; swap
    · exact norm_zero.trans_le (by positivity)
    exact (norm_mul_le_of_le (h _ _ Multiset.coe_mem) (Complex.norm_natCast_cpow_of_pos q1.le _).le).trans
      ((Real.rpow_add (by positivity) _ _).ge.trans (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 q1.le) (k p.1)))
  · rw [v.sum_comp (f z · ^ (k : ℕ)), Fintype.sum_sum_type, sum_eq_zero (ι := Fin d) fun _ _ => by exact zero_pow k.ne_zero, add_zero, Fintype.sum_sigma]
    exact sum_congr rfl fun j _ => by rw [← Multiset.map_univ (A j)]; rfl
end LocalMeanFunction

open LocalMeanFunction ArtinGalois.AsaiFamilyMasses in
theorem localFactorMeanBound_holds : LocalFactorMeanBound := fun su sy R => by
  have θ0 : 0 < th R := by unfold th; positivity
  have θ2 : th R ≤ 4 * th (2 * R) := by unfold th; push_cast; field_simp; linarith
  generalize th R = θ, th (2 * R) = θ' at *
  obtain ⟨E, hE⟩ := exists_nat_ge (max 3 (12 / θ))
  rw [max_le_iff, div_le_iff₀ θ0] at hE
  obtain ⟨n₀, h⟩ := eventually_atTop.1 (eventually_all.2 fun sp => core su sy sp (2 * R) E (r := 2 ^ (-θ / 6)) (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)))
  refine ⟨n₀, 1, fun n le sp μ _ _ ζ q q2 m m' A B cA cB lA lB => ?_⟩
  obtain ⟨f, eq, bd⟩ := h n le sp ζ μ
  choose a da na sa using fun s => exists_roots (K := 2 * R) q2 ((cA s).trans (by omega)) (lA · s)
  choose b db nb sb using fun s => exists_roots q2 (cB s) (lB · s)
  have q1 : (1 : ℝ) < q := Nat.one_lt_cast.2 q2
  have two {u : ℝ} (h : u ≤ -θ / 6) : (q : ℝ) ^ u ≤ 2 ^ (-θ / 6) :=
    (Real.rpow_le_rpow_of_exponent_le q1.le h).trans (Real.rpow_le_rpow_of_nonpos two_pos (mod_cast q2) (by linarith))
  replace bd (σ : ℝ) (z : (Fin m → ℂ) × (Fin m' → ℂ)) (σ0 : 0 ≤ σ) (h : Reg θ σ z) :=
    bd (a · z.1) (b · z.2) (q ^ (-σ / 3 - θ / 6)) (by positivity) (two (by linarith))
      (fun s => by rw [← Real.rpow_mul_natCast q.cast_nonneg]; exact na s _ _ fun j => by push_cast; linarith [(abs_lt.1 (h.1 j)).1]) fun s i => by
        grw [nb s z.2 (σ + θ / 8) fun j => by linarith [h.2 j]]
        rw [← Real.rpow_mul_natCast q.cast_nonneg, ← Real.rpow_add (by positivity)]; exact two (by push_cast; linarith)
  refine ⟨fun z => f ((a · z.1), (b · z.2)) + 1, fun z ⟨σ, σ0, h⟩ => ?_, fun z h => ?_, fun σ z σ0 h => ?_⟩
  · exact (((bd σ z σ0 h).1.comp z ((differentiable_pi.2 fun s => (da s).fun_comp differentiable_fst).prodMk
      (differentiable_pi.2 fun s => (db s).fun_comp differentiable_snd) z)).add_const 1).differentiableWithinAt
  · have lt := Real.rpow_lt_one_of_one_lt_of_neg q1 (show -θ / 8 < 0 by linarith)
    have x : LocalMeanFunction.Small (a · z.1) := fun s i => (na s _ _ (fun j => by linarith [(abs_lt.1 (h.1 j)).1]) i).trans_lt lt
    have y : LocalMeanFunction.Small (b · z.2) := fun s i => (nb s _ _ (fun j => by linarith [h.2 j]) i).trans_lt lt
    refine (eq_sub_iff_add_eq.1 (eq _ _ x y)).trans (congrArg (integral μ) (funext (V_eq ζ fun s k => ?_)))
    rw [lp.coeFn_sub, Pi.sub_apply, x.eq, y.eq, sa, sb, ← sub_div]; rfl
  rw [add_sub_cancel_right, one_mul]
  refine (bd σ z σ0 h).2.trans ?_
  rw [← Real.rpow_mul_natCast q.cast_nonneg]
  exact Real.rpow_le_rpow_of_exponent_le q1.le (by linarith [hE.2, mul_le_mul_of_nonneg_left hE.1 σ0])

end ArtinSoluble.X.Fr
