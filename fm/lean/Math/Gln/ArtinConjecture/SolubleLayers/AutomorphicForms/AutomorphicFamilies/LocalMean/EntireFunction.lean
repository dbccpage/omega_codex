import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.WeylIntegralMean.LocalMeanOne
import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialSeries.BoundedMeasurableNorms
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.GaussianMoments.LoopEquations.ClassicalGroups
noncomputable section
open MeasureTheory Filter Topology Finset ArtinGaloisProofs.MatchedMeanOne ArtinGalois.AutomorphicHeckeAnalysis.Lc
open ArtinGalois.AW (grp)
open scoped Classical ComplexConjugate ArtinSoluble.X.Mom
namespace ArtinSoluble.X.Fr.LocalMeanFunction
variable {sp : Prop} {n : ℕ} {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [Fintype ι]

abbrev SideDegreeIndex (sp : Prop) := PlaceSide sp × ℕ+
abbrev L1 (sp : Prop) : Type := lp (fun _ : SideDegreeIndex sp => ℂ) 1

theorem hasSum_norm (c : L1 sp) : HasSum (‖c ·‖) ‖c‖ := by simpa using lp.hasSum_norm (by simp) c

theorem exists_clm (u : SideDegreeIndex sp → E) (K : ℝ) (h : ∀ i, ‖u i‖ ≤ K) : ∃ T : L1 sp →L[ℂ] E, ∀ c : L1 sp, HasSum (fun i => c i • u i) (T c) ∧ ‖T c‖ ≤ K * ‖c‖ := by
  have le (c : L1 sp) i : ‖c i • u i‖ ≤ K * ‖c i‖ := by grw [norm_smul, h, mul_comm]
  choose T s using fun c : L1 sp => ((hasSum_norm c).mul_left K).summable.of_norm_bounded (le c)
  have bd c := (s c).norm_le_of_bounded ((hasSum_norm c).mul_left K) (le c)
  exact ⟨LinearMap.mkContinuous ⟨⟨T, fun a b => (s _).unique (((s a).add (s b)).congr_fun fun _ => add_smul ..)⟩,
    fun a b => (s _).unique (((s b).const_smul a).congr_fun fun _ => mul_smul a ..)⟩ K bd, fun c => ⟨s c, bd c⟩⟩

theorem bar_bar (s : PlaceSide sp) : ConjugateSide (ConjugateSide s) = s := by unfold ConjugateSide; split_ifs <;> simp

def flip : Equiv.Perm (SideDegreeIndex sp) := .prodCongr ⟨ConjugateSide, ConjugateSide, bar_bar, bar_bar⟩ (.refl _)

def co (i : SideDegreeIndex sp) : L1 sp →L[ℂ] ℂ := LinearMap.mkContinuous ⟨⟨(· i), fun _ _ => rfl⟩, fun _ _ => rfl⟩ 1 fun c =>
  (lp.norm_apply_le_norm one_ne_zero c i).trans (one_mul _).ge

theorem exists_bil (sp) : ∃ B : L1 sp →L[ℂ] L1 sp →L[ℂ] ℂ, ∀ c d : L1 sp, HasSum (fun i => c i * d (ConjugateSide i.1, i.2)) (B c d) ∧ ‖B c d‖ ≤ ‖c‖ * ‖d‖ :=
  (exists_clm (fun i : SideDegreeIndex sp => co (flip i)) 1 fun _ => LinearMap.mkContinuous_norm_le _ zero_le_one _).imp fun B h c d =>
    ⟨(h c).1.mapL (.apply ℂ ℂ d), (B c).le_of_opNorm_le ((h c).2.trans (one_mul _).le) d⟩

def bil : L1 sp →L[ℂ] L1 sp →L[ℂ] ℂ := (exists_bil sp).choose
theorem sum_bil (c d : L1 sp) : HasSum (fun i => c i * d (ConjugateSide i.1, i.2)) (bil c d) := ((exists_bil sp).choose_spec c d).1
theorem norm_bil (c d : L1 sp) : ‖bil c d‖ ≤ ‖c‖ * ‖d‖ := ((exists_bil sp).choose_spec c d).2
theorem bil_comm (c d : L1 sp) : bil c d = bil d c :=
  (sum_bil c d).unique ((flip.hasSum_iff.2 (sum_bil d c)).congr_fun fun ⟨_, _⟩ => by simp [flip, bar_bar, mul_comm])

variable (ζ : Circle)

theorem exists_lin (n sp) : ∃ T : L1 sp →L[ℂ] C(grp n sp, ℂ), ∀ (c : L1 sp) g,
    HasSum (fun i => c i * LocalSideVariable n sp ζ i.1 i.2 g) (T c g) ∧ ‖T c g‖ ≤ (2 * n + 2) * ‖c‖ := by
  choose u hu using fun i : SideDegreeIndex sp => show ∃ u : C(grp n sp, ℂ), ⇑u = LocalSideVariable n sp ζ i.1 i.2 from ⟨⟨_, ArtinGaloisProofs.LocalTraceVariables.continuous_PLX₂ n sp ζ i.1 i.2⟩, rfl⟩
  obtain ⟨T, h⟩ := exists_clm u (2 * n + 2) fun i => by
    rw [ContinuousMap.norm_le_of_nonempty, hu]; exact ArtinGaloisProofs.LocalTraceVariables.norm_PLX_le n sp ζ ζ.norm_coe i.1 i.2
  refine ⟨T, fun c g => ⟨?_, ((T c).norm_coe_le_norm g).trans (h c).2⟩⟩
  simpa only [ContinuousMap.smul_apply, hu, smul_eq_mul] using ContinuousMap.hasSum_apply (h c).1 g

def lin : L1 sp →L[ℂ] C(grp n sp, ℂ) := (exists_lin ζ n sp).choose
theorem sum_lin (c : L1 sp) (g) : HasSum (fun i => c i * LocalSideVariable n sp ζ i.1 i.2 g) (lin ζ c g) := ((exists_lin ζ n sp).choose_spec c g).1
theorem norm_lin (c : L1 sp) (g : grp n sp) : ‖lin ζ c g‖ ≤ (2 * n + 2) * ‖c‖ := ((exists_lin ζ n sp).choose_spec c g).2

def V (c : L1 sp) (g : grp n sp) : ℂ := Complex.exp (lin ζ c g - bil c c / 2)

theorem cont_V (c : L1 sp) : Continuous (V (n := n) ζ c) := ((lin ζ c).2.sub continuous_const).cexp

theorem V_eq {c : L1 sp} {d} (e : ∀ s k, c (s, k) = (d : _ → _ → ℂ) s k) (g) : V ζ c g = LocalFactorOnLocalGroup n sp ζ d g := by
  simp only [LocalFactorOnLocalGroup, ← e]; rw [V, ← (sum_lin ζ c g).tsum_eq, ← (sum_bil c c).tsum_eq]

theorem V_add (c d : L1 sp) (g : grp n sp) : V ζ c g * V ζ d g = V ζ (c + d) g * Complex.exp (bil c d) := by
  simp only [V, ← Complex.exp_add, map_add, ContinuousMap.add_apply, ContinuousLinearMap.add_apply, bil_comm d c]
  exact congrArg _ (by ring)

theorem appr_V (c : L1 sp) : Appr (V (n := n) ζ c) := by
  refine appr_exp (appr_sub_const ?_ _) _ fun g => norm_sub_le_of_le (norm_lin ζ c g) le_rfl
  simpa only [(sum_lin ζ c _).tsum_eq] using appr_tsum _ (fun i : SideDegreeIndex sp => const_mul_localTerm_mem_tracePolynomials (n := n) ζ i.1 i.2 (c i)) _ ((hasSum_norm c).summable.mul_right _)
    fun i g => norm_mul_le_of_le le_rfl (ArtinGaloisProofs.LocalTraceVariables.norm_PLX_le n sp ζ ζ.norm_coe _ _ g)

theorem V_conj {c d : L1 sp} (e : ∀ i, d i = conj (c (flip i))) (g : grp n sp) : V ζ d g = conj (V ζ c g) := by
  have k {f h : SideDegreeIndex sp → ℂ} {x y} (a : HasSum f x) (b : HasSum h y) (e : ∀ i, f i = conj (h (flip i))) : x = conj y :=
    a.unique ((flip.hasSum_iff.2 b).star.congr_fun e)
  rw [V, V, ← Complex.exp_conj, map_sub, map_div₀, map_ofNat, k (sum_bil d d) (sum_bil c c) fun i => by rw [e, e, map_mul]; rfl,
    k (sum_lin ζ d g) (sum_lin ζ c g) fun ⟨s, k⟩ => ?_]
  rw [e, map_mul]
  refine congrArg _ (show _ = conj (LocalSideVariable n sp ζ (ConjugateSide s) k g) from ?_)
  by_cases h : sp
  · cases b : s.1 <;> simp [LocalSideVariable, ConjugateSide, h, b]
  have : conj (g.1.1 ^ (k : ℕ)).trace = (g.1.1 ^ (k : ℕ)).trace := ArtinGaloisProofs.A6Poly.trace_real h (g ^ (k : ℕ))
  simp [LocalSideVariable, h, this]

variable (μ : Measure (grp n sp)) [IsProbabilityMeasure μ]

def H (c : L1 sp) : ℂ := ∫ g, V ζ c g ∂μ

theorem diff_H : Differentiable ℂ (H ζ μ) := by
  have e (f : C(grp n sp, ℂ)) h : NormedSpace.exp f h = Complex.exp (f h) :=
    Complex.exp_eq_exp_ℂ ▸ NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ ℂ h) (continuous_eval_const h) f
  rw [show H ζ μ = fun c => Mom.mean μ (NormedSpace.exp (lin ζ c - (bil c c * 2⁻¹) • 1)) by ext; simp [H, V, Mom.mean_apply, e, div_eq_mul_inv]]
  exact (Mom.mean μ).differentiable.comp (Differentiable.comp (fun _ => (NormedSpace.exp_analytic _).differentiableAt)
    ((lin ζ).differentiable.sub (((bil.differentiable.clm_apply differentiable_id).mul_const _).smul_const _)))

theorem div_sqrt (x : ℂ) (k : ℕ+) : ‖x / (√(k : ℕ) : ℝ)‖ ≤ ‖x‖ := by
  rw [norm_div, Complex.norm_of_nonneg (by positivity)]; exact div_le_self (norm_nonneg _) (Real.one_le_sqrt.2 (Nat.one_le_cast.2 k.2))

theorem geom {r : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) : Summable fun k : ℕ+ => r ^ (k : ℕ) := (summable_geometric_of_lt_one r0 r1).comp_injective PNat.coe_injective

def term (s : PlaceSide sp) (k : ℕ+) (α : ℂ) : L1 sp := (α ^ (k : ℕ) / (√(k : ℕ) : ℝ)) • lp.single 1 (s, k) 1

theorem norm_term (s : PlaceSide sp) (α k) : ‖term s k α‖ ≤ ‖α‖ ^ (k : ℕ) := by grw [term, norm_smul, div_sqrt]; simp

def dat (a : PlaceSide sp → ι → ℂ) : L1 sp := ∑ s, ∑ i, ∑' k, term s k (a s i)

def Small (a : PlaceSide sp → ι → ℂ) : Prop := ∀ s i, ‖a s i‖ < 1

variable {a b : PlaceSide sp → ι → ℂ}

theorem Small.eq (h : Small a) (s k) : dat a (s, k) = (∑ i, a s i ^ (k : ℕ)) / (√(k : ℕ) : ℝ) := by
  have e t l α : co (s, k) (term t l α) = if l = k then if t = s then α ^ (l : ℕ) / (√(l : ℕ) : ℝ) else 0 else 0 := by
    show _ * Pi.single (M := fun _ => ℂ) (t, l) 1 (s, k) = _
    rw [Pi.single_apply]; grind
  show co (s, k) _ = _
  simp only [dat, map_sum, fun t i => (co (s, k)).map_tsum ((geom (norm_nonneg _) (h t i)).of_norm_bounded (norm_term t _)), e]
  simp [sum_div]

theorem Small.V (h : Small a) (g) : V ζ (dat a) g = LocalFactorOnLocalGroup n sp ζ (cR fun s => univ.1.map (a s)) g := V_eq ζ (fun s k => by simp [h.eq, cR]) g

theorem Small.diff (h : Small a) : DifferentiableAt ℂ dat a := .fun_sum fun s _ => .fun_sum fun i _ => by
  obtain ⟨r, lt, r1⟩ := exists_between (h s i)
  exact ((Complex.differentiableOn_tsum_of_summable_norm (F := term s) (geom ((norm_nonneg _).trans lt.le) r1)
    (fun k => ((differentiableOn_pow _).div_const _).smul_const _) Metric.isOpen_ball fun k α m => (norm_term s α k).trans
    (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.1 m).le _)).differentiableAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 lt))).comp
    (f := fun a : PlaceSide sp → ι → ℂ => a s i) a (by fun_prop)

def RootPairProduct (a b : PlaceSide sp → ι → ℂ) : ℂ := ∏ p : PlaceSide sp × ι × ι, (1 - a p.1 p.2.1 * b (ConjugateSide p.1) p.2.2)

theorem V_sub (h : Small a) (k : Small b) (g : grp n sp) :
    RootPairProduct a b * V ζ (dat b - dat a) g = Complex.exp (-bil (dat a) (dat a)) * (V ζ (dat b) g / V ζ (dat a) g) := by
  have lt s i j : ‖a s i * b (ConjugateSide s) j‖ < 1 := by rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (h _ _) (k _ _).le
  have : RootPairProduct a b = Complex.exp (-bil (dat a) (dat b)) := by
    rw [← (sum_bil _ _).tsum_eq, tsum_sides' _ _ fun s => (hasSum_double' _ (lt s)).congr_fun fun l => by
      simp only [h.eq, k.eq, div_mul_div_comm, sqrt_mul_sqrt_k, sum_mul_sum, mul_pow], Complex.exp_neg, Complex.exp_sum]
    simp [exp_double' _ (lt _), RootPairProduct, Fintype.prod_prod_type]
  simp only [this, V, ← Complex.exp_add, ← Complex.exp_sub, map_sub, ContinuousMap.sub_apply, ContinuousLinearMap.sub_apply, bil_comm (dat b) (dat a)]
  exact congrArg _ (by ring)

theorem exists_bound (sp) {r : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) : ∃ C, ∀ {c : L1 sp} (A : ℝ), (∀ s k, ‖c (s, k)‖ ≤ A * r ^ (k : ℕ)) → ‖c‖ ≤ A * C := by
  obtain ⟨C, hC⟩ : Summable fun i : SideDegreeIndex sp => r ^ (i.2 : ℕ) := by
    rw [summable_prod_of_nonneg fun _ => by dsimp; positivity]; dsimp only; exact ⟨fun _ => geom r0 r1, .of_finite⟩
  refine ⟨C, fun {c} A h => hasSum_le ?_ (hasSum_norm c) (hC.mul_left A)⟩
  exact fun i => h i.1 i.2

theorem exists_root (m : ℕ) : ∃ ω : ℂ, ‖ω‖ = 1 ∧ ∀ k : ℕ+, k < m + 1 → ∑ j : Fin (m + 1), (ω ^ j.1) ^ (k : ℕ) = 0 := by
  obtain ⟨ω, prim⟩ : ∃ ω : ℂ, IsPrimitiveRoot ω (m + 1) := ⟨_, Complex.isPrimitiveRoot_exp _ m.add_one_ne_zero⟩
  refine ⟨ω, prim.norm'_eq_one m.add_one_ne_zero, fun k lt => ?_⟩
  simp only [pow_right_comm ω _ k]
  rw [← sum_range ((ω ^ (k : ℕ)) ^ ·), geom_sum_eq (prim.pow_ne_one_of_pos_of_lt k.ne_zero lt), pow_right_comm, prim.pow_eq_one]; simp

theorem exists_swap (h : Small a) (k : Small b) (m : ℕ) {ω : ℂ} (ω1 : ‖ω‖ = 1) : ∃ e : PlaceSide sp → ι ⊕ ι × Fin m → ℂ, Small e ∧ ∀ s (k : ℕ+),
    ‖(dat e - (dat b - dat a)) (s, k)‖ ≤ ‖(∑ i, a s i ^ (k : ℕ)) * ∑ j : Fin (m + 1), (ω ^ j.1) ^ (k : ℕ)‖ := by
  have sa : Small fun s (p : ι × Fin (m + 1)) => a s p.1 * ω ^ p.2.1 := fun s p => by simpa [ω1] using h s _
  obtain ⟨e, se, q⟩ : ∃ e : PlaceSide sp → ι ⊕ ι × Fin m → ℂ, Small e ∧ dat e - (dat b - dat a) = dat fun s (p : ι × Fin (m + 1)) => a s p.1 * ω ^ p.2.1 := by
    refine ⟨fun s => Sum.elim (b s) fun p => a s p.1 * ω ^ p.2.succ.1, fun s => Sum.rec (k s) fun p => sa s (p.1, p.2.succ), ?_⟩
    simp only [dat, Fintype.sum_prod_type, Fin.sum_univ_succ, sum_add_distrib, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fin.val_zero, pow_zero, mul_one]
    rw [add_sub_sub_cancel, add_comm]
  refine ⟨e, se, fun s k => ?_⟩
  rw [q, sa.eq]
  simp only [Fintype.sum_prod_type, mul_pow, ← sum_mul_sum, div_sqrt]

variable (su : ArtinGalois.BaseChangeLemmaOfInputs.WeylSU) (sy : ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic)
include su sy

theorem Small.one [μ.IsMulLeftInvariant] (h : Small a) (le : Fintype.card ι ≤ n) : ∫ g, LocalMeanFunction.V ζ (dat a) g ∂μ = 1 := by
  simp only [h.V]; exact locOne_holds su sy n sp μ ‹_› ‹_› ζ _ (fun _ => by simpa) fun s => Multiset.forall_mem_map_iff.2 fun i _ => h s i

theorem close [μ.IsMulLeftInvariant] (h : Small a) (le : 2 * Fintype.card ι ≤ n) {c : L1 sp} {A δ : ℝ} (hc : ‖c‖ + 1 ≤ A)
    (hd : (2 * n + 2 + A) * ‖c - dat a‖ ≤ δ) (δ1 : δ ≤ 1) : ‖H ζ μ c - 1‖ ≤ 2 * δ * (1 + Real.exp (A * A)) := by
  have A0 : 0 ≤ A := le_trans (by positivity) hc
  have δ0 : 0 ≤ δ := le_trans (by positivity) hd
  have ha : ‖dat a‖ ≤ A := by
    have : 0 ≤ (2 * n + 1 + A) * ‖c - dat a‖ := by positivity
    linarith [norm_le_insert c (dat a)]
  have sq : ∫ g, ‖V ζ (dat a) g‖ ^ 2 ∂μ ≤ Real.exp (A * A) := by
    obtain ⟨b, hb⟩ : ∃ b : _ → _ → ℂ, ∀ s i, b s i = conj (a (ConjugateSide s) i) := ⟨_, fun _ _ => rfl⟩
    have k : Small b := fun s i => by simpa [hb] using h _ i
    have e : ∀ i, dat b i = conj (dat a (flip i)) := fun ⟨s, l⟩ => by simp [flip, h.eq, k.eq, hb]
    have nb := (hasSum_norm (dat b)).unique ((flip.hasSum_iff.2 (hasSum_norm (dat a))).congr_fun (by simp [e]))
    have one := Small.one ζ μ su sy (a := fun s => Sum.elim (a s) (b s)) (fun s => Sum.rec (h s) (k s)) (by simpa [← two_mul])
    rw [show dat (fun s => Sum.elim (a s) (b s)) = dat a + dat b by simp [dat, sum_add_distrib]] at one
    have := congrArg (integral μ) (funext (V_add ζ (dat a) (dat b)))
    simp only [V_conj ζ e, Complex.mul_conj', integral_mul_const, one, one_mul, ← Complex.ofReal_pow, integral_complex_ofReal] at this
    refine (congrArg Complex.re this).trans_le ?_
    grw [Complex.re_le_norm, Complex.norm_exp_le_exp_norm, norm_bil, nb, ha, ha]
  rw [← h.one ζ μ su sy (by omega), H, ← integral_sub (Mom.integ μ (cont_V ζ _)) (Mom.integ μ (cont_V ζ _))]
  generalize dat a = d at *
  have int : Integrable (fun g => ‖V ζ d g‖ ^ 2) μ := ((cont_V ζ d).norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine (norm_integral_le_of_norm_le (((integrable_const 1).fun_add int).const_mul (2 * δ)) (.of_forall fun g => ?_)).trans ?_; swap
  · grw [integral_const_mul, integral_add (integrable_const 1) int, sq]; simp
  obtain ⟨x, e, le⟩ : ∃ x, V ζ c g = Complex.exp x * V ζ d g ∧ ‖x‖ ≤ δ := by
    refine ⟨lin ζ (c - d) g - bil (c + d) (c - d) / 2, ?_, (norm_sub_le _ _).trans ?_⟩
    · simp only [V, ← Complex.exp_add, map_add, map_sub, ContinuousMap.sub_apply, ContinuousLinearMap.add_apply, bil_comm d c]
      exact congrArg _ (by ring)
    grw [norm_div, Complex.norm_two, norm_bil, norm_lin, norm_add_le, ha, show ‖c‖ ≤ A by linarith]; linarith
  rw [e, ← sub_one_mul]
  exact norm_mul_le_of_le ((Complex.norm_exp_sub_one_le (le.trans δ1)).trans (by gcongr)) (by nlinarith)

theorem near (sp) (K D : ℕ) {r ε : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) (ε0 : 0 < ε) : ∀ᶠ n in atTop, ∀ ζ (μ : Measure (grp n sp)) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] {ρ : ℝ} {a b : PlaceSide sp → Fin K → ℂ}, 0 ≤ ρ → ρ ≤ r → (∀ s i, ‖a s i‖ ≤ ρ ^ 3) → (∀ s i, ‖b s i‖ ≤ r) →
    ‖H ζ μ (dat b - dat a) - 1‖ ≤ ε * ρ ^ D := by
  obtain ⟨C, bd⟩ := exists_bound sp r0 r1
  have sm {K} {x : Fin K → ℂ} {r} (h : ∀ i, ‖x i‖ ≤ r) (k : ℕ) : ‖∑ i, x i ^ k‖ ≤ K * r ^ k :=
    (norm_sum_le_of_le _ fun i _ => (norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) (h i) k)).trans (by simp)
  have nd {a : PlaceSide sp → Fin K → ℂ} (h : ∀ s i, ‖a s i‖ ≤ r) : ‖dat a‖ ≤ K * C :=
    bd _ fun s k => by grw [Small.eq (a := a) fun s i => (h s i).trans_lt r1, div_sqrt, sm (h s)]
  obtain ⟨A, hA⟩ := exists_nat_ge (K * C + K * C + 1)
  have t : Tendsto (fun M : ℕ => (2 * ((2 * K + 1) * (M + 1) : ℕ) + 2 + A) * (K * r ^ M * M * C)) atTop (𝓝 0) := by
    convert (((tendsto_pow_const_mul_const_pow_of_lt_one 2 r0 r1).const_mul (4 * K + 2 : ℝ)).add
      ((tendsto_pow_const_mul_const_pow_of_lt_one 1 r0 r1).const_mul (4 * K + 4 + A : ℝ))).mul_const (K * C) using 2 <;> (push_cast; ring)
  obtain ⟨δ, δ0, δ1, δε⟩ : ∃ δ > 0, δ ≤ 1 ∧ δ ≤ ε / (2 * (1 + Real.exp (A * A))) := ⟨_, by positivity, inf_le_left, inf_le_right⟩
  filter_upwards [(Nat.tendsto_div_const_atTop (2 * K).add_one_ne_zero).eventually ((t.eventually_le_const δ0).and (eventually_gt_atTop D))]
  intro n ⟨le, DM⟩ ζ μ _ _ ρ a b ρ0 ρr ha hb
  have lo := Nat.mul_div_le n (2 * K + 1); have hi := (Nat.lt_mul_div_succ n (2 * K).add_one_pos).le
  generalize n / (2 * K + 1) = M at *
  obtain _ | m := M; · omega
  have ρ1 := ρr.trans r1.le
  have ar s i := (ha s i).trans ((pow_le_of_le_one ρ0 ρ1 three_ne_zero).trans ρr)
  obtain ⟨ω, ω1, zero⟩ : ∃ ω : ℂ, ‖ω‖ = 1 ∧ ∀ k : ℕ+, k < m + 1 → ∑ j : Fin (m + 1), (ω ^ j.1) ^ (k : ℕ) = 0 := exists_root m
  obtain ⟨e, se, he⟩ := exists_swap (a := a) (b := b) (fun s i => (ar s i).trans_lt r1) (fun s i => (hb s i).trans_lt r1) m ω1
  have d : ‖dat e - (dat b - dat a)‖ ≤ K * r ^ (m + 1) * (m + 1 : ℕ) * ρ ^ D * C := bd _ fun s k => by
    refine (he s k).trans ?_
    obtain lt | ge := lt_or_ge (k : ℕ) (m + 1)
    · rw [zero k lt, mul_zero, norm_zero]; positivity
    have : (ρ ^ 3) ^ (k : ℕ) ≤ ρ ^ (m + 1 + k) * ρ ^ D := by rw [← pow_mul, ← pow_add]; exact pow_le_pow_of_le_one ρ0 ρ1 (by omega)
    refine (norm_mul_le_of_le (sm (ha s) k) (sm (r := 1) (by simp [ω1]) k)).trans ?_
    grw [this, pow_le_pow_left₀ ρ0 ρr (m + 1 + k)]
    apply le_of_eq; ring
  rw [norm_sub_rev] at d
  have nc := norm_sub_le_of_le (nd hb) (nd ar)
  generalize dat b - dat a = c at d nc ⊢
  refine (close ζ μ su sy (A := A) (δ := δ * ρ ^ D) se (le_trans (by simp; linarith only [m.zero_le]) lo)
    (by linarith only [nc, hA]) ?_ (mul_le_one₀ δ1 (by positivity) (pow_le_one₀ ρ0 ρ1))).trans (by grw [δε]; apply le_of_eq; field_simp)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right le (by positivity))
  have : (2 * n + 2 + A : ℝ) ≤ 2 * ((2 * K + 1) * (m + 1 + 1) : ℕ) + 2 + A := by gcongr
  exact (mul_le_mul this d (norm_nonneg _) (by positivity)).trans_eq (by ring)

end ArtinSoluble.X.Fr.LocalMeanFunction
