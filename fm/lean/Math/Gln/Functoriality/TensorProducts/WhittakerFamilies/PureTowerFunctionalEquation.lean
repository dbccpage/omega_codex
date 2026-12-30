import Gln.Functoriality.TensorProducts.WhittakerFamilies.MellinForm
import Gln.Functoriality.TensorProducts.WhittakerFamilies.TowerClosure
import Gln.Functoriality.SmallRank.Analysis.VerticalStrips.CauchyContinuation
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FontaineMazurTheory.Z.F
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections
open SymplecticTransfer (rt)
open UnitaryWhittaker.ArchimedeanZetaAssembly
variable {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}
open ArchimedeanLocalAssembly (cS cG)
variable {C : CF 𝕜} (L : LF C)
def ms (i : ℕ → C.I) (μ : ℕ → ℂ) (N : ℕ) : Multiset (PP C) := (Multiset.range N).map fun a => (i a, μ a)
theorem aa_ms_eq_prod_iL (i μ i' μ') (p q : ℕ) (s : ℂ) : L.aa (ms i μ p) (ms i' μ' q) s =
    ∏ a ∈ Finset.range p, ∏ b ∈ Finset.range q, L.iL (i a + i' b) (s + μ a + μ' b) := by
  simp only [LF.aa, ms, Multiset.map_map, Function.comp]; rfl
theorem bb_ms_eq_prod_iL (i μ i' μ') (p q : ℕ) (s : ℂ) : L.bb (ms i μ p) (ms i' μ' q) s =
    ∏ a ∈ Finset.range p, ∏ b ∈ Finset.range q, L.iL (L.ng (i a) + L.ng (i' b)) (1 - s + -μ a + -μ' b) := by
  simp only [LF.bb, LF.aa, ms, Multiset.map_map, Function.comp, LF.du]; rfl
def eps (i j : C.I) : ℂ := (L.gam i j).choose
def kap (M M' : Multiset (PP C)) (e : ℕ) : ℂ :=
  ((M'.map fun q => C.ch q.1 0 (-1)).prod ^ e * (M.map fun p => (M'.map fun q => eps L p.1 q.1).prod).prod)⁻¹
theorem kap_ne (M M' : Multiset (PP C)) (e : ℕ) : kap L M M' e ≠ 0 := by
  refine inv_ne_zero (mul_ne_zero (pow_ne_zero _ (Multiset.prod_ne_zero ?_)) (Multiset.prod_ne_zero ?_))
  · intro h
    obtain ⟨q, -, e⟩ := Multiset.mem_map.1 h
    have := C.nm q.1 (-1) (by simp)
    rw [e] at this; simp at this
  · intro h
    obtain ⟨p, -, e⟩ := Multiset.mem_map.1 h
    refine Multiset.prod_ne_zero (fun h => ?_) e
    obtain ⟨q, -, e⟩ := Multiset.mem_map.1 h
    exact (L.gam p.1 q.1).choose_spec.1 e
theorem towerConstant_eq_inv_prod_epsilon (i μ i' μ') (p q e : ℕ) : kap L (ms i μ p) (ms i' μ' q) e =
    (cS C i' q ^ e * ∏ a ∈ Finset.range p, ∏ b ∈ Finset.range q, eps L (i a) (i' b))⁻¹ := by
  simp only [kap, ms, Multiset.map_map, Function.comp]; rfl
theorem gam_id (i μ i' μ') (p q e : ℕ) (s : ℂ) (h : ∀ a < p, ∀ b < q, 0 < (s + μ a + μ' b).re ∧ (s + μ a + μ' b).re < 1) :
    cS C i' q ^ e * cG C i μ i' μ' s p q * (kap L (ms i μ p) (ms i' μ' q) e * L.bb (ms i μ p) (ms i' μ' q) s) =
      L.aa (ms i μ p) (ms i' μ' q) s := by
  have k := kap_ne L (ms i μ p) (ms i' μ' q) e
  rw [towerConstant_eq_inv_prod_epsilon] at k ⊢
  have e1 : cG C i μ i' μ' s p q * L.bb (ms i μ p) (ms i' μ' q) s =
      (∏ a ∈ Finset.range p, ∏ b ∈ Finset.range q, eps L (i a) (i' b)) * L.aa (ms i μ p) (ms i' μ' q) s := by
    rw [bb_ms_eq_prod_iL, aa_ms_eq_prod_iL, cG, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a ha => ?_
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun b hb => ?_
    have := h a (Finset.mem_range.1 ha) b (Finset.mem_range.1 hb)
    rw [show 1 - s + -μ a + -μ' b = 1 - (s + μ a + μ' b) by ring]
    exact (L.gam (i a) (i' b)).choose_spec.2 _ this.1 this.2
  have k' := (inv_ne_zero k)
  rw [inv_inv] at k'
  calc _ = (cS C i' q ^ e * ∏ a ∈ Finset.range p, ∏ b ∈ Finset.range q, eps L (i a) (i' b))⁻¹ * cS C i' q ^ e *
        (cG C i μ i' μ' s p q * L.bb (ms i μ p) (ms i' μ' q) s) := by ring
    _ = _ := by rw [e1, mul_assoc, ← mul_assoc (cS C i' q ^ e), ← mul_assoc, inv_mul_cancel₀ k', one_mul]
def ln (N : ℕ) (μ : ℕ → ℂ) (τ : ℂ) (a : ℕ) : ℂ := μ a + τ * (((a / (16 * (N + 1)) : ℝ) : ℂ) - μ a)
theorem line_zero₃ (N μ) : ln N μ 0 = μ := funext fun a => by simp [ln]
theorem differentiable_ln (N μ a) : Differentiable ℂ fun τ => ln N μ τ a := by unfold ln; fun_prop
def Good (N : ℕ) (μ : ℕ → ℂ) : Prop := ∀ a < N, |(μ a).re| < 1 / 16 ∧ ∀ b < N, a < b → (μ a).re < (μ b).re
theorem Good.sh {N μ} (h : Good N μ) : Sh μ N := fun a b hab hb => ⟨(h a (by omega)).2 b hb hab, by
  have := abs_lt.1 (h a (by omega)).1
  have := abs_lt.1 (h b hb).1
  linarith⟩
theorem good_ev (N : ℕ) (μ : ℕ → ℂ) : ∀ᶠ τ in 𝓝 (1 : ℂ), Good N (ln N μ τ) := by
  have c : ∀ a, Continuous fun τ => (ln N μ τ a).re := fun a => Complex.continuous_re.comp (differentiable_ln N μ a).continuous
  have v : ∀ a, (ln N μ 1 a).re = a / (16 * (N + 1)) := fun a => by
    rw [ln, one_mul, add_sub_cancel, Complex.ofReal_re]
  have D : (0 : ℝ) < 16 * (N + 1) := by positivity
  have : ∀ᶠ τ in 𝓝 (1 : ℂ), ∀ a ∈ Finset.range N, |(ln N μ τ a).re| < 1 / 16 ∧
      ∀ b ∈ Finset.range N, a < b → (ln N μ τ a).re < (ln N μ τ b).re := by
    refine (eventually_all_finset _).2 fun a ha => Eventually.and ?_ ((eventually_all_finset _).2 fun b hb => ?_)
    · refine ((c a).abs.tendsto 1).eventually (gt_mem_nhds ?_)
      have : (a : ℝ) < N := by exact_mod_cast Finset.mem_range.1 ha
      rw [v, abs_of_nonneg (by positivity), div_lt_iff₀ D]; linarith
    · by_cases h : a < b
      · refine ((c a).continuousAt.eventually_lt (c b).continuousAt ?_).mono fun τ e _ => e
        have : (a : ℝ) < b := by exact_mod_cast h
        show (ln N μ 1 a).re < (ln N μ 1 b).re
        rw [v, v]; exact div_lt_div_of_pos_right this D
      · exact .of_forall fun τ e => absurd e h
  exact this.mono fun τ h a ha => ⟨(h a (Finset.mem_range.2 ha)).1, fun b hb => (h a (Finset.mem_range.2 ha)).2 b (Finset.mem_range.2 hb)⟩
theorem bd_ball {u : ℂ → ℂ} (h : Continuous u) : ∃ K, ∀ τ ∈ Metric.ball (0 : ℂ) 2, ‖u τ‖ ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn h.continuousOn
  exact ⟨K, fun τ a => hK τ (Metric.ball_subset_closedBall a)⟩
theorem prod_iL_regularity_and_Gr (p q : ℕ) (j : ℕ → ℕ → C.I) (u : ℕ → ℕ → ℂ → ℂ) (hu : ∀ a b, Differentiable ℂ (u a b)) :
    (∀ τ, Differentiable ℂ fun s => ∏ a ∈ Finset.range p, ∏ b ∈ Finset.range q, L.iL (j a b) (s + u a b τ)) ∧
    (∀ s, Differentiable ℂ fun τ => ∏ a ∈ Finset.range p, ∏ b ∈ Finset.range q, L.iL (j a b) (s + u a b τ)) ∧
    UniformExponentialTypeOnStrips (Metric.ball 0 2) fun s τ => ∏ a ∈ Finset.range p, ∏ b ∈ Finset.range q, L.iL (j a b) (s + u a b τ) := by
  refine ⟨fun τ => ArchimedeanWhittakerTheory.HolomorphicParameterIntegrals.diff_prod _ _ fun a _ => ArchimedeanWhittakerTheory.HolomorphicParameterIntegrals.diff_prod _ _ fun b _ => (L.ent _).comp (by fun_prop),
    fun s => ArchimedeanWhittakerTheory.HolomorphicParameterIntegrals.diff_prod _ _ fun a _ => ArchimedeanWhittakerTheory.HolomorphicParameterIntegrals.diff_prod _ _ fun b _ => (L.ent _).comp ((differentiable_const s).add (hu a b)),
    UniformExponentialTypeOnStrips.prod _ fun a _ => UniformExponentialTypeOnStrips.prod _ fun b _ => ?_⟩
  obtain ⟨K, hK⟩ := bd_ball (hu a b).continuous
  exact uniformExponentialType_invL_shift L _ hK
theorem line {X : Type} [MeasurableSpace X] {ν : Measure X} {d : X → ℝ} (ha : ∀ h, 0 < d h) (hm : Measurable d) (p q : ℕ) (i μ i' μ') (κ : ℂ)
    {P Q : ℂ → X → ℂ} {x : ℝ} (x0 : 0 ≤ x) (Pm : ∀ τ, Measurable (P τ)) (Qm : ∀ τ, Measurable (Q τ))
    (Pd : ∀ h, Differentiable ℂ (P · h)) (Qd : ∀ h, Differentiable ℂ (Q · h))
    (DP : IsUniformlyDominatedFamily ν d P (Metric.ball 0 2) x) (DQ : IsUniformlyDominatedFamily ν d Q (Metric.ball 0 2) x)
    (sm : ∀ τ, Good p (ln p μ τ) → Good q (ln q μ' τ) → IsUniformlyDominatedFamily ν d (fun _ => P τ) univ (1 / 4) ∧ IsUniformlyDominatedFamily ν d (fun _ => Q τ) univ (1 / 4) ∧
      ∀ s : ℂ, 1 / 4 < s.re → s.re < 1 - 1 / 4 → MellinIntegral₂ ν d (P τ) s * L.aa (ms i (ln p μ τ) p) (ms i' (ln q μ' τ) q) s =
        MellinIntegral₂ ν d (Q τ) (1 - s) * (κ * L.bb (ms i (ln p μ τ) p) (ms i' (ln q μ' τ) q) s)) :
    ∃ x' E, IsEntireGluing x' (fun s => MellinIntegral₂ ν d (P 0) s * L.aa (ms i μ p) (ms i' μ' q) s)
      (fun s => MellinIntegral₂ ν d (Q 0) (1 - s) * (κ * L.bb (ms i μ p) (ms i' μ' q) s)) E := by
  obtain ⟨a1, a2, a3⟩ := prod_iL_regularity_and_Gr L p q (fun a b => i a + i' b) (fun a b τ => ln p μ τ a + ln q μ' τ b)
    fun a b => (differentiable_ln p μ a).add (differentiable_ln q μ' b)
  obtain ⟨b1, b2, b3⟩ := prod_iL_regularity_and_Gr L p q (fun a b => L.ng (i a) + L.ng (i' b)) (fun a b τ => -ln p μ τ a + -ln q μ' τ b)
    fun a b => (differentiable_ln p μ a).neg.add (differentiable_ln q μ' b).neg
  simp only [← add_assoc, ← aa_ms_eq_prod_iL] at a1 a2 a3
  have b1' : ∀ τ, Differentiable ℂ fun s => κ * L.bb (ms i (ln p μ τ) p) (ms i' (ln q μ' τ) q) s := fun τ => by
    simp only [bb_ms_eq_prod_iL, add_assoc]
    exact (differentiable_const κ).mul ((b1 τ).comp (by fun_prop : Differentiable ℂ fun s : ℂ => 1 - s))
  have b2' : ∀ s, Differentiable ℂ fun τ => κ * L.bb (ms i (ln p μ τ) p) (ms i' (ln q μ' τ) q) s := fun s => by
    simp only [bb_ms_eq_prod_iL, add_assoc]
    exact (differentiable_const κ).mul (b2 (1 - s))
  have b3' : UniformExponentialTypeOnStrips (Metric.ball 0 2) fun s τ => κ * L.bb (ms i (ln p μ τ) p) (ms i' (ln q μ' τ) q) s := by
    simp only [bb_ms_eq_prod_iL, add_assoc]
    exact (UniformExponentialTypeOnStrips.const _ κ).mul b3.refl
  obtain ⟨V, hV, oV, m1⟩ := mem_nhds_iff.1 (((good_ev p μ).and (good_ev q μ')).and (Metric.isOpen_ball.mem_nhds
    (show (1 : ℂ) ∈ Metric.ball 0 2 by simp)))
  have mono : ∀ {R : ℂ → X → ℂ}, IsUniformlyDominatedFamily ν d R (Metric.ball 0 2) x → IsUniformlyDominatedFamily ν d R (Metric.ball 0 2) (max x (1 / 4)) :=
    fun h a b xa => h a b ((le_max_left _ _).trans_lt xa)
  obtain ⟨E, hE⟩ := link_line UnitaryWhittaker.continuation_link_holds ha hm (aa := fun s τ => L.aa (ms i (ln p μ τ) p) (ms i' (ln q μ' τ) q) s)
    (bb := fun s τ => κ * L.bb (ms i (ln p μ τ) p) (ms i' (ln q μ' τ) q) s) Metric.isOpen_ball (convex_ball 0 2) oV ⟨1, m1⟩
    (fun τ h => (hV h).2) (x0.trans (le_max_left _ _)) Pm Qm (fun h => (Pd h).differentiableOn) (fun h => (Qd h).differentiableOn)
    (mono DP) (mono DQ) (fun τ _ => a1 τ) (fun τ _ => b1' τ) (fun s => (a2 s).differentiableOn) (fun s => (b2' s).differentiableOn)
    (a3.both b3') (fun τ hτ => by
      obtain ⟨d1, d2, e⟩ := sm τ (hV hτ).1.1 (hV hτ).1.2
      refine glue (a' := 1 / 4) (by norm_num) (le_max_right _ _) (mellin_differentiableOn_halfPlane ha hm d1 (fun _ => Pm τ) (mem_univ 0))
        (mellin_differentiableOn_halfPlane ha hm d2 (fun _ => Qm τ) (mem_univ 0)) (fun a b xa => ?_) (fun a b xa => ?_) (a1 τ) (b1' τ) (fun R => ?_) e
      · obtain ⟨C, h⟩ := mellin_bounded_on_vertical_strip ha d1 (fun _ => Pm τ) a b xa
        exact ⟨C, h 0 (mem_univ 0)⟩
      · obtain ⟨C, h⟩ := mellin_bounded_on_vertical_strip ha d2 (fun _ => Qm τ) a b xa
        exact ⟨C, h 0 (mem_univ 0)⟩
      · obtain ⟨C, h⟩ := a3.both b3' R
        exact ⟨C, fun s hs => h s hs τ (hV hτ).2⟩) 0 (by simp)
  simp only [line_zero₃] at hE
  exact ⟨_, E, hE⟩
theorem fam_gt (hF : FamilyClosure) (b : Bool) (Φ : Tw 𝕜) (i : ℕ → C.I) (u : ℂ → ℕ → ℂ) (hu : ∀ a, Differentiable ℂ (u · a)) (n : ℕ) :
    Fam b (fun τ => GodementTower C b Φ i (u τ) n) ∧ ∀ g, Differentiable ℂ fun τ => GodementTower C b Φ i (u τ) n g := by
  induction n with
  | zero => exact ⟨⟨fun _ => (TowerClosure₃.whittaker_const (b := b) (α := 0) 1).ne, continuous_const, fun S _ => ⟨0, le_rfl, fun N => ⟨1, fun y _ g => by
      simp [GodementTower, TowerClosure₃.gg_rank_zero]⟩⟩⟩, fun g => differentiable_const _⟩
  | succ n ih =>
    obtain ⟨h1, -, -, h4, -⟩ := hF 𝕜 C n b ℂ _ ih.1
    exact ⟨h1 (i n) (u · n) (Φ n) (hu n).continuous, h4 (i n) (Φ n) id (u · n) continuous_id (hu n) ih.2⟩
theorem Fam.ub {b} {V : ℂ → Fn 𝕜 n} (h : Fam b V) : ∃ β, 0 ≤ β ∧ HasUniformGaugeBound β (Metric.ball 0 2) V := by
  obtain ⟨β, b0, h⟩ := h.bd _ (isCompact_closedBall (0 : ℂ) 2)
  exact ⟨β, b0, fun N => let ⟨B, h⟩ := h N; ⟨B, fun τ a => h τ (Metric.ball_subset_closedBall a)⟩⟩
theorem Fam.c1 {b} {V : ℂ → Fn 𝕜 n} (h : Fam b V) (τ) : Continuous (V τ) := h.cont.comp (Continuous.prodMk_right τ)
theorem dom_mono {X : Type} [MeasurableSpace X] {ν : Measure X} {d : X → ℝ} {P U} {x x' : ℝ} (h : IsUniformlyDominatedFamily ν d P U x) (e : x ≤ x') :
    IsUniformlyDominatedFamily ν d P U x' := fun a b xa => h a b (e.trans_lt xa)
theorem whittaker_godementTower {b Φ i μ N} (h : Good N μ) : WhittakerWithSharpGauge b (1 / 16) (GodementTower C b Φ i μ N) := ArchimedeanLocalAssembly.whittakerWithSharpGauge_godementTower C ArchimedeanWhittakerTheory.kerG b Φ i μ _ N fun a ha => (h a ha).1.le
theorem whittaker_tilde {b α} {W : Fn 𝕜 n} (a : 0 ≤ α) (h : WhittakerWithSharpGauge b α W) : WhittakerWithSharpGauge (!b) α (contragredientWhittaker W) := ((whB 𝕜 n).2.2.2 b α W a h).1
theorem strip {p q μ μ'} (h : Good p μ) (h' : Good q μ') {s : ℂ} (s1 : 1 / 4 < s.re) (s2 : s.re < 1 - 1 / 4) :
    ∀ a < p, ∀ b < q, 0 < (s + μ a + μ' b).re ∧ (s + μ a + μ' b).re < 1 := fun a ha b hb => by
  have := abs_lt.1 (h a ha).1
  have := abs_lt.1 (h' b hb).1
  simp only [Complex.add_re]; constructor <;> linarith
theorem stA' : StA := EuclideanFourierIntegrals.stA iwasawaMeasureFormula_holds whB (gauge_integrable_of_iwasawaMeasureFormula iwasawaMeasureFormula_holds) godementTranslationProperty_holds ArchimedeanWhittakerTheory.dual
theorem stB' : EqualRankFromAdjacentRank := ArchimedeanWhittakerTheory.SchwartzFiniteDifferences₂.equalRank_functionalEquation_step iwasawaMeasureFormula_holds (gauge_integrable_of_iwasawaMeasureFormula iwasawaMeasureFormula_holds) ArchimedeanWhittakerTheory.dual
theorem godementJacquetForJacquetIntegrals_holds : GodementJacquetForJacquetIntegrals := asmJ iwasawaMeasureFormula_holds gk0 (fgs iwasawaMeasureFormula_holds)
theorem godementEqJacquetIntegral_holds : GodementEqJacquetIntegral := godementEqJacquetIntegral_of_iw_of_gk0 iwasawaMeasureFormula_holds gk0
theorem faS (Φ Φ' : Tw 𝕜) (i i' μ μ') {s : ℂ} (s1 : 1 / 4 < s.re) (s2 : s.re < 1 - 1 / 4) (n : ℕ) (h : Good (n + 1) μ) (h' : Good n μ') :
    AdjacentRankFunctionalEquation s (cS C i' n ^ n * cG C i μ i' μ' s (n + 1) n) (GodementTower C true Φ i μ (n + 1)) (GodementTower C false Φ' i' μ' n) :=
  ArchimedeanLocalAssembly.stepP C ArchimedeanWhittakerTheory.kerG godementTranslationProperty_holds stA' stB' godementJacquetForJacquetIntegrals_holds godementEqJacquetIntegral_holds Φ Φ' i i' μ μ' s (1 / 16) (1 / 16) (by norm_num) (by norm_num) (by linarith) (by linarith) n
    h.sh h'.sh (fun a ha => (h a ha).1.le) fun a ha => (h' a ha).1.le
theorem Good.pre {N μ} (h : Good (N + 1) μ) : Good N μ := fun a ha => ⟨(h a (by omega)).1, fun b hb => (h a (by omega)).2 b (by omega)⟩
theorem fbS (Φ Φ' : Tw 𝕜) (i i' μ μ') {s : ℂ} (s1 : 1 / 4 < s.re) (s2 : s.re < 1 - 1 / 4) (n : ℕ) (h : Good n μ) (h' : Good n μ') :
    EqualRankFunctionalEquation₂ s (cS C i' n ^ (n - 1) * cG C i μ i' μ' s n n) (GodementTower C true Φ i μ n) (GodementTower C false Φ' i' μ' n) := by
  cases n with
  | zero =>
    intro g Θ
    simp only [EqualRankRankinSelbergIntegral, cG, cS, Finset.range_zero, Finset.prod_empty, one_pow, one_mul]
    congr 1; funext h
    have e : ft true Θ (lr h) = Θ (lr h) := by
      have e0 : (fun x : Fin 0 → 𝕜 => Θ x * ps true (x ⬝ᵥ lr h)) = fun _ => Θ (lr h) := funext fun x => by
        rw [Subsingleton.elim x (lr h)]; simp [ps, dotProduct]
      have e1 : (volume : Measure (Fin 0 → 𝕜)) univ = 1 := by
        show Measure.pi (fun _ => volume) univ = 1
        rw [Measure.pi_univ]; simp
      rw [ft, e0, integral_const, Measure.real, e1]; simp
    simp [contragredientWhittaker, SymplecticTransfer.rt, GodementTower, e, ArchimedeanLocalAssembly.dt0, ArchimedeanLocalAssembly.ab_one]
  | succ n =>
    have F1 := ArchimedeanLocalAssembly.fg_GT C godementEqJacquetIntegral_holds godementJacquetForJacquetIntegrals_holds true Φ i μ (n + 1) (i' n) (μ' n + s) h.sh fun a ha => by
      have := strip h h' s1 s2 a ha n (by omega)
      rwa [show s + μ a + μ' n = μ a + (μ' n + s) by ring] at this
    have B := stB' 𝕜 C n (1 / 16) (1 / 16) (i' n) (μ' n) s _ _ _ _ (Φ' n) (h' n (by omega)).1.le (by norm_num) (by linarith) (by linarith)
      (whittaker_godementTower h) (whittaker_godementTower h'.pre) (faS Φ Φ' i i' μ μ' s1 s2 n h h'.pre) F1
    change EqualRankFunctionalEquation₂ s _ _ (God false (C.ch (i' n) (μ' n)) (GodementTower C false Φ' i' μ' n) (Φ' n))
    convert B using 1
    have hS : cS C i' (n + 1) = cS C i' n * C.ch (i' n) 0 (-1) := Finset.prod_range_succ _ _
    have hG : cG C i μ i' μ' s (n + 1) (n + 1) = cG C i μ i' μ' s (n + 1) n * ∏ a ∈ Finset.range (n + 1), C.gam (i a + i' n) (μ a + (μ' n + s)) := by
      rw [cG, cG, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun a _ => by rw [Finset.prod_range_succ, show s + μ a + μ' n = μ a + (μ' n + s) by ring]
    rw [hS, hG, Nat.add_sub_cancel, mul_pow]; ring
theorem pureTower_functionalEquation_succRank (hF : FamilyClosure) (Φ Φ' : Tw 𝕜) (i i' μ μ') (n : ℕ) : ∃ x E,
    IsEntireGluing x (fun s => AdjacentRankRankinSelbergIntegral s (GodementTower C true Φ i μ (n + 1)) (GodementTower C false Φ' i' μ' n) * L.aa (ms i μ (n + 1)) (ms i' μ' n) s)
      (fun s => AdjacentRankRankinSelbergIntegral (1 - s) (contragredientWhittaker (GodementTower C true Φ i μ (n + 1))) (contragredientWhittaker (GodementTower C false Φ' i' μ' n)) *
        (kap L (ms i μ (n + 1)) (ms i' μ' n) n * L.bb (ms i μ (n + 1)) (ms i' μ' n) s)) E := by
  obtain ⟨f1, d1⟩ := fam_gt (C := C) hF true Φ i (ln (n + 1) μ) (differentiable_ln _ μ) (n + 1)
  obtain ⟨f2, d2⟩ := fam_gt (C := C) hF false Φ' i' (ln n μ') (differentiable_ln _ μ') n
  have f3 := (hF 𝕜 C _ _ ℂ _ f1).2.2.1
  have f4 := (hF 𝕜 C _ _ ℂ _ f2).2.2.1
  obtain ⟨β1, b1, u1⟩ := Fam.ub f1
  obtain ⟨β2, b2, u2⟩ := Fam.ub f2
  obtain ⟨β3, b3, u3⟩ := Fam.ub f3
  obtain ⟨β4, b4, u4⟩ := Fam.ub f4
  have := line L (ν := νS 𝕜 n) ad_pos ad_meas (n + 1) n i μ i' μ' (kap L (ms i μ (n + 1)) (ms i' μ' n) n) (x := β1 + β2 + (β3 + β4))
    (by positivity) (fun τ => mA (Fam.c1 f1 τ) (Fam.c1 f2 τ)) (fun τ => mA (Fam.c1 f3 τ) (Fam.c1 f4 τ))
    (fun h => (d1 _).mul (d2 _)) (fun h => (d1 _).mul (d2 _)) (dom_mono (dominated_rankinSelbergSuccRank_integrand b1 b2 u1 u2) (by linarith))
    (dom_mono (dominated_rankinSelbergSuccRank_integrand b3 b4 u3 u4) (by linarith)) fun τ g g' => ⟨
      dom_mono (dominated_rankinSelbergSuccRank_integrand (by norm_num) (by norm_num) (UB_const_of_Wh (ε := 1 / 16) (whittaker_godementTower g) (by norm_num) _) (UB_const_of_Wh (ε := 1 / 16) (whittaker_godementTower g') (by norm_num) _))
        (by norm_num),
      dom_mono (dominated_rankinSelbergSuccRank_integrand (by norm_num) (by norm_num) (UB_const_of_Wh (ε := 1 / 16) (whittaker_tilde (by norm_num) (whittaker_godementTower g)) (by norm_num) _)
        (UB_const_of_Wh (ε := 1 / 16) (whittaker_tilde (by norm_num) (whittaker_godementTower g')) (by norm_num) _)) (by norm_num), fun s s1 s2 => by
      have e := faS (C := C) Φ Φ' i i' _ _ s1 s2 n g g' 1
      rw [SymplecticTransfer.rightTranslate_one₃] at e
      rw [← psiA_eq_mellin, ← psiA_eq_mellin, e, ← gam_id L i _ i' _ (n + 1) n n s (strip g g' s1 s2), towerConstant_eq_inv_prod_epsilon, towerConstant_eq_inv_prod_epsilon]
      ring⟩
  simpa only [← psiA_eq_mellin, line_zero₃] using this
theorem pureTower_functionalEquation_equalRank (hF : FamilyClosure) (Φ Φ' : Tw 𝕜) (i i' μ μ') (n : ℕ) (Θ Θ' : SchwartzMap (Fin n → 𝕜) ℂ) (hΘ : ft true Θ = Θ') : ∃ x E,
    IsEntireGluing x (fun s => EqualRankRankinSelbergIntegral s (GodementTower C true Φ i μ n) (GodementTower C false Φ' i' μ' n) Θ * L.aa (ms i μ n) (ms i' μ' n) s)
      (fun s => EqualRankRankinSelbergIntegral (1 - s) (contragredientWhittaker (GodementTower C true Φ i μ n)) (contragredientWhittaker (GodementTower C false Φ' i' μ' n)) Θ' *
        (kap L (ms i μ n) (ms i' μ' n) (n - 1) * L.bb (ms i μ n) (ms i' μ' n) s)) E := by
  obtain ⟨f1, d1⟩ := fam_gt (C := C) hF true Φ i (ln n μ) (differentiable_ln _ μ) n
  obtain ⟨f2, d2⟩ := fam_gt (C := C) hF false Φ' i' (ln n μ') (differentiable_ln _ μ') n
  have f3 := (hF 𝕜 C _ _ ℂ _ f1).2.2.1
  have f4 := (hF 𝕜 C _ _ ℂ _ f2).2.2.1
  obtain ⟨β1, b1, u1⟩ := Fam.ub f1
  obtain ⟨β2, b2, u2⟩ := Fam.ub f2
  obtain ⟨β3, b3, u3⟩ := Fam.ub f3
  obtain ⟨β4, b4, u4⟩ := Fam.ub f4
  have := line L (ν := νS 𝕜 n) ad_pos ad_meas n n i μ i' μ' (kap L (ms i μ n) (ms i' μ' n) (n - 1)) (x := β1 + β2 + (β3 + β4))
    (by positivity) (fun τ => mB Θ (Fam.c1 f1 τ) (Fam.c1 f2 τ)) (fun τ => mB Θ' (Fam.c1 f3 τ) (Fam.c1 f4 τ))
    (fun h => (((d1 _).mul (d2 _)).mul (differentiable_const _)).mul (differentiable_const _))
    (fun h => (((d1 _).mul (d2 _)).mul (differentiable_const _)).mul (differentiable_const _))
    (dom_mono (dominated_rankinSelbergEqualRank_integrand Θ b1 b2 u1 u2) (by linarith)) (dom_mono (dominated_rankinSelbergEqualRank_integrand Θ' b3 b4 u3 u4) (by linarith)) fun τ g g' => ⟨
      dom_mono (dominated_rankinSelbergEqualRank_integrand Θ (by norm_num) (by norm_num) (UB_const_of_Wh (ε := 1 / 16) (whittaker_godementTower g) (by norm_num) _)
        (UB_const_of_Wh (ε := 1 / 16) (whittaker_godementTower g') (by norm_num) _)) (by norm_num),
      dom_mono (dominated_rankinSelbergEqualRank_integrand Θ' (by norm_num) (by norm_num) (UB_const_of_Wh (ε := 1 / 16) (whittaker_tilde (by norm_num) (whittaker_godementTower g)) (by norm_num) _)
        (UB_const_of_Wh (ε := 1 / 16) (whittaker_tilde (by norm_num) (whittaker_godementTower g')) (by norm_num) _)) (by norm_num), fun s s1 s2 => by
      have e := fbS (C := C) Φ Φ' i i' _ _ s1 s2 n g g' 1 Θ
      rw [SymplecticTransfer.rightTranslate_one₃, hΘ] at e
      rw [← psiB_eq_mellin, ← psiB_eq_mellin, e, ← gam_id L i _ i' _ n n (n - 1) s (strip g g' s1 s2), towerConstant_eq_inv_prod_epsilon, towerConstant_eq_inv_prod_epsilon]
      ring⟩
  simpa only [← psiB_eq_mellin, line_zero₃] using this
end FontaineMazurTheory.Z.F
