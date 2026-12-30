import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.ClassFunctions.Restriction
set_option autoImplicit false
set_option linter.unusedSectionVars false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ClassFunctionL1Bound
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.BalanceStatements

section analysis
variable {H : Type} [TopologicalSpace H] [T2Space H] [CompactSpace H] [MeasurableSpace H] [OpensMeasurableSpace H]
  {μ : Measure H} [IsProbabilityMeasure μ] {I : Type} [Fintype I]

theorem l1_bound (f g : H → ℂ) (hf : Continuous f) (hg : Continuous g) (a b : ℝ) (ha : 0 < a)
    (hb : ∫ x, ‖g x‖ ∂μ ≤ b) (hd : ∫ x, ‖f x - g x‖ ^ 2 ∂μ ≤ a ^ 2) : ∫ x, ‖f x‖ ∂μ ≤ b + a := by
  have i2 : Integrable (fun x => ‖f x - g x‖ ^ 2) μ := integrable_of_continuous_compact_group ((hf.sub hg).norm.pow 2)
  have h : ∀ x, ‖f x‖ ≤ ‖g x‖ + (‖f x - g x‖ ^ 2 / (2 * a) + a / 2) := fun x => by
    have h1 := norm_le_norm_add_norm_sub' (f x) (g x)
    have h2 : ‖f x - g x‖ ≤ ‖f x - g x‖ ^ 2 / (2 * a) + a / 2 := by
      rw [div_add_div _ _ (by positivity) two_ne_zero, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (‖f x - g x‖ - a)]
    linarith
  refine (integral_mono (integrable_of_continuous_compact_group hf.norm) ((integrable_of_continuous_compact_group hg.norm).add ((i2.div_const _).add (integrable_const _))) h).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_of_continuous_compact_group hg.norm) ((i2.div_const _).fun_add (integrable_const _)),
    integral_add (i2.div_const _) (integrable_const _), integral_div, integral_const, probReal_univ, one_smul]
  have h3 : (∫ x, ‖f x - g x‖ ^ 2 ∂μ) / (2 * a) ≤ a / 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  linarith

theorem sum_bound (u : I → H → ℂ) (P P₀ : I → I → H → ℂ) (Sw : H → ℝ) (η d s : ℝ) (hs : 0 ≤ s)
    (hu : ∀ t, Continuous (u t)) (hP : ∀ t t', Continuous (P t t')) (hP₀ : ∀ t t', Continuous (P₀ t t'))
    (hSw : Continuous Sw) (h0 : ∀ x, ∑ t, ‖∑ t', P₀ t t' x * u t' x - u t x‖ ^ 2 ≤ η * Sw x)
    (hd : ∀ t t', ∫ x, ‖P t t' x - P₀ t t' x‖ ^ 2 ∂μ ≤ d)
    (hsup : ∀ t x, ‖u t x‖ ^ 2 ≤ s * ∫ y, ‖u t y‖ ^ 2 ∂μ) :
    ∫ x, ∑ t, ‖∑ t', P t t' x * u t' x - u t x‖ ^ 2 ∂μ ≤
      2 * η * (∫ x, Sw x ∂μ) + 2 * (Fintype.card I : ℝ) ^ 2 * d * s * ∫ x, ∑ t, ‖u t x‖ ^ 2 ∂μ := by
  set U := ∫ x, ∑ t, ‖u t x‖ ^ 2 ∂μ with hU
  have hU' : U = ∑ t, ∫ x, ‖u t x‖ ^ 2 ∂μ := integral_finsetSum _ fun t _ => integrable_of_continuous_compact_group ((hu t).norm.pow 2)
  have hU0 : 0 ≤ U := integral_nonneg fun x => Finset.sum_nonneg fun t _ => sq_nonneg _
  let Q : H → ℝ := fun x => ∑ t, ∑ t', ‖P t t' x - P₀ t t' x‖ ^ 2
  have hQc : Continuous Q := continuous_finsetSum _ fun t _ => continuous_finsetSum _ fun t' _ =>
    (((hP t t').sub (hP₀ t t')).norm.pow 2)
  have hpt : ∀ x, ∑ t, ‖∑ t', P t t' x * u t' x - u t x‖ ^ 2 ≤ 2 * η * Sw x + 2 * (s * U) * Q x := by
    intro x
    have hu2 : ∑ t', ‖u t' x‖ ^ 2 ≤ s * U := by
      rw [hU', Finset.mul_sum]; exact Finset.sum_le_sum fun t _ => hsup t x
    have hrow : ∀ t, ‖∑ t', P t t' x * u t' x - u t x‖ ^ 2 ≤ 2 * ‖∑ t', P₀ t t' x * u t' x - u t x‖ ^ 2 +
        2 * ((∑ t', ‖P t t' x - P₀ t t' x‖ ^ 2) * (s * U)) := by
      intro t
      have e : ∑ t', P t t' x * u t' x - u t x = (∑ t', P₀ t t' x * u t' x - u t x) +
          ∑ t', (P t t' x - P₀ t t' x) * u t' x := by
        simp only [sub_mul, Finset.sum_sub_distrib]; ring
      have h1 : ‖∑ t', (P t t' x - P₀ t t' x) * u t' x‖ ≤ ∑ t', ‖P t t' x - P₀ t t' x‖ * ‖u t' x‖ :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ => norm_mul _ _)
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun t' => ‖P t t' x - P₀ t t' x‖) (fun t' => ‖u t' x‖)
      have h3 : ‖∑ t', (P t t' x - P₀ t t' x) * u t' x‖ ^ 2 ≤ (∑ t', ‖P t t' x - P₀ t t' x‖ ^ 2) * (s * U) :=
        ((pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2).trans
          (mul_le_mul_of_nonneg_left hu2 (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      rw [e]
      have h4 := norm_add_le (∑ t', P₀ t t' x * u t' x - u t x) (∑ t', (P t t' x - P₀ t t' x) * u t' x)
      have h5 := pow_le_pow_left₀ (norm_nonneg _) h4 2
      have h6 := sq_nonneg (‖∑ t', P₀ t t' x * u t' x - u t x‖ - ‖∑ t', (P t t' x - P₀ t t' x) * u t' x‖)
      linarith
    refine (Finset.sum_le_sum fun t _ => hrow t).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul]
    linarith [h0 x, show (∑ t, ∑ t', ‖P t t' x - P₀ t t' x‖ ^ 2) * (s * U) = s * U * Q x by ring]
  have hLc : Continuous fun x => ∑ t, ‖∑ t', P t t' x * u t' x - u t x‖ ^ 2 :=
    continuous_finsetSum _ fun t _ =>
      ((continuous_finsetSum _ fun t' _ => (hP t t').mul (hu t')).sub (hu t)).norm.pow 2
  refine (integral_mono (integrable_of_continuous_compact_group hLc) (((integrable_of_continuous_compact_group hSw).const_mul _).add ((integrable_of_continuous_compact_group hQc).const_mul _)) hpt).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add ((integrable_of_continuous_compact_group hSw).const_mul _) ((integrable_of_continuous_compact_group hQc).const_mul _), integral_const_mul, integral_const_mul]
  have hQ : ∫ x, Q x ∂μ ≤ (Fintype.card I : ℝ) ^ 2 * d := by
    rw [integral_finsetSum (f := fun t x => ∑ t', ‖P t t' x - P₀ t t' x‖ ^ 2) _ fun t _ =>
      integrable_of_continuous_compact_group (continuous_finsetSum _ fun t' _ => (((hP t t').sub (hP₀ t t')).norm.pow 2))]
    refine (Finset.sum_le_sum fun t _ => ?_).trans_eq (b := ∑ _t : I, (Fintype.card I : ℝ) * d) ?_
    · rw [integral_finsetSum (f := fun t' x => ‖P t t' x - P₀ t t' x‖ ^ 2) _ fun t' _ =>
        integrable_of_continuous_compact_group (((hP t t').sub (hP₀ t t')).norm.pow 2)]
      exact (Finset.sum_le_sum fun t' _ => hd t t').trans_eq (by simp)
    · simp; ring
  have := mul_le_mul_of_nonneg_left hQ (mul_nonneg (zero_le_two (α := ℝ)) (mul_nonneg hs hU0))
  linarith

end analysis

variable {B : Base} (W : TowerWithFamilies B)

theorem norm_two_eq_sqrt_integral_sq (f : W.K → ℂ) : W.integralLpNorm 2 f = Real.sqrt (∫ g, ‖f g‖ ^ 2 ∂W.μK) := by
  simp only [TowerWithFamilies.integralLpNorm, Real.rpow_two, Real.sqrt_eq_rpow]

theorem vectorNorm_eq_sqrt_integral_pi {c : Consts} (hW : W.Ax c) (hPoint : ArtinGalois.MeanValueSeriesProperties.Point) (i : W.Fam) (Vs : Finset B.V)
    [∀ v, CompactSpace (grp W.n (B.split v))] {I : Type} [Fintype I] (v : I → W.Pt i → ℂ) (F : I → LocalGroupProduct W Vs → ℂ)
    (hF : ∀ t, Continuous (F t)) (h : ∀ t o g, v t (o, g) = F t (restrictToPlaces W Vs g)) :
    vn W i v = Real.sqrt (∫ x, ∑ t, ‖F t x‖ ^ 2 ∂(Measure.pi fun v : Vs => W.hμ v.1)) := by
  obtain ⟨o₀, -, -, hpt⟩ := hPoint B c W hW i
  unfold vn
  have hc : Continuous fun x => ∑ t, ‖F t x‖ ^ 2 := continuous_finsetSum _ fun t _ => (hF t).norm.pow 2
  rw [(hpt _).1 2, norm_two_eq_sqrt_integral_sq, ← integral_comp_restrict_eq_integral_pi W hW.a3.prob Vs hc]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  simp only [h, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact Real.sq_sqrt (Finset.sum_nonneg fun t _ => sq_nonneg _)

theorem arith {a b η Sw U r x y : ℝ} (hU : 0 ≤ U) (hy : 0 ≤ y) (hx : 0 ≤ x)
    (ha : a ≤ 2 * η * Sw + r * U) (h1 : 2 * η * Sw ≤ x ^ 2) (h2 : r ≤ y ^ 2) (hb : b = Real.sqrt U) :
    Real.sqrt a ≤ y * b + x := by
  subst hb
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  nlinarith [mul_nonneg (mul_nonneg hy (Real.sqrt_nonneg U)) hx, Real.sq_sqrt hU,
    mul_le_mul_of_nonneg_right h2 hU]

end ArtinGaloisProofs.ClassFunctionL1Bound

namespace ArtinGalois.MeanValueTheory
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.BalanceStatements ArtinGaloisProofs.ClassFunctionL1Bound

set_option maxHeartbeats 800000 in
theorem balanceEstimateReduction_holds : BalanceEstimateReduction := by
  intro hyp309 hC hCD hCore ε C' C'' hε hC'
  obtain ⟨⟨hMono, -, hPoly, -, -, -, hPoint⟩, -⟩ := hyp309
  set ς := ε / C' with hςdef
  have hς : 0 < ς := div_pos hε hC'
  refine ⟨max 1 (8 * (|C''| + C' + 2) / ς), ?_⟩
  intro e₃ he₃ B c W hW K₀ p hK₀ hp ε' hε'
  have he1 : 1 ≤ e₃ := (le_max_left _ _).trans he₃
  have he8 : |C''| + C' + 2 ≤ e₃ * ς / 8 := by
    have := (le_max_right _ _).trans he₃
    rw [div_le_iff₀ hς] at this
    linarith
  haveI hc : ∀ v, CompactSpace (grp W.n (B.split v)) := fun v => hC _ _
  haveI := hW.a3.prob
  haveI := hW.a3.inv
  have hq : ∀ v, 2 ≤ B.q v := hW.pl.1
  have hfin : ∀ Y : ℝ, {v : B.V | (B.q v : ℝ) ≤ Y}.Finite := fun Y =>
    (((hMono B.toPlaces hW.pl).2.1 Y).1.image pl).subset fun v hv =>
      ⟨⟨(v, false, 1), fun h => absurd h (by simp)⟩, by
        show ((B.q v ^ 1 : ℕ) : ℝ) ≤ Y
        rw [pow_one]; exact hv, rfl⟩
  let nq : ℕ → ℕ := fun x => {v : B.V | (B.q v : ℝ) ≤ x}.ncard
  obtain ⟨Kc, hKc⟩ := hCore (Fintype.card (Var W.n)) nq ς hς
  obtain ⟨Ks, hKs⟩ := hW.a3.sup
  obtain ⟨Kl, hKl⟩ := hW.a3.l31 p hp (ε' / e₃) (div_pos hε' (by linarith))
  set kc := Real.sqrt (max Kc 1) with hkc
  have hkc0 : 0 < kc := Real.sqrt_pos.2 (lt_of_lt_of_le one_pos (le_max_right _ _))
  set ks := max Ks 0
  set kl := max Kl 0
  have hks0 : 0 ≤ ks := le_max_right _ _
  have hkl0 : 0 ≤ kl := le_max_right _ _
  refine ⟨kl * (4 * K₀ ^ ς * K₀ + kc) + 1, max 2 (2 * K₀ ^ 2 * kc * ks), by positivity, ?_⟩
  intro i hT I _ Dn w hI1 hI2 hDn hw
  have hT2 : 2 ≤ W.T i := hW.T1 i
  have hT0 : 0 < W.T i := by linarith
  have hA : 2 * K₀ ^ 2 * kc * ks ≤ W.T i := (le_max_right _ _).trans hT
  have hcard : (0 : ℝ) < Fintype.card I := lt_of_lt_of_le (by positivity) hI1
  haveI : Nonempty I := Fintype.card_pos_iff.1 (by exact_mod_cast hcard)
  set Y := K₀ * W.T i ^ C' with hYdef
  set Y₃ := W.T i ^ e₃ with hY₃def
  have hY : 1 ≤ Y := one_le_mul_of_one_le_of_one_le hK₀ (Real.one_le_rpow (by linarith) hC'.le)
  have hY₃ : 1 ≤ Y₃ := Real.one_le_rpow (by linarith) (by linarith)
  let Vs : Finset B.V := ((hfin (max Y Y₃)).subset (fun v (h : v ∉ W.S ∧ (B.q v : ℝ) ≤ max Y Y₃) => h.2)).toFinset
  have hmem : ∀ v, v ∈ Vs ↔ (v ∉ W.S ∧ (B.q v : ℝ) ≤ max Y Y₃) := fun v => Set.Finite.mem_toFinset _
  have hG : Graded (qV Vs) (LocalDegreeFiltration W Vs) (Fintype.card (Var W.n)) nq := by
    refine deg_graded (qV Vs) (fun v : Vs => B.split v.1) W.n nq (fun v => hq v.1) fun x => ?_
    show _ ≤ {v : B.V | (B.q v : ℝ) ≤ x}.ncard
    rw [Set.ncard_eq_toFinset_card _ (hfin x),
      ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
    refine Finset.card_le_card fun v hv => ?_
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hv
    simpa [qV] using (Finset.mem_filter.1 hu).2
  obtain ⟨o₀, -, -, hpt⟩ := hPoint B c W hW i
  have hwG : ∀ j t, ∃ F ∈ BoundedLengthSpan (qV Vs) (LocalDegreeFiltration W Vs) Y, IsClass F ∧ ∀ o g, w j t (o, g) = F (restrictToPlaces W Vs g) := by
    intro j t
    obtain ⟨F, h1, h2, h3⟩ := toG W hG hq i (fun v hv hl => (hmem v).2 ⟨hv, hl.trans (le_max_left _ _)⟩)
      (((hpt (w j t)).2.1 Y).1 (hw j t))
    exact ⟨F, h1, h2, fun o g => by rw [(hW.pt i).1 o o₀]; exact congrFun h3 g⟩
  choose wG hwG1 hwG2 hwG3 using hwG
  set μ := Measure.pi fun v : Vs => W.hμ v.1 with hμ
  let 𝒲 : Submodule ℂ (I → LocalGroupProduct W Vs → ℂ) := Submodule.span ℂ (Set.range wG)
  haveI : Module.Finite ℂ 𝒲 := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have h𝒲 : ∀ x ∈ 𝒲, ∀ t, x t ∈ BoundedLengthSpan (qV Vs) (LocalDegreeFiltration W Vs) Y ∧ IsClass (x t) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; exact fun t => ⟨hwG1 j t, hwG2 j t⟩
    | zero => exact fun t => ⟨zero_mem _, fun _ _ => rfl⟩
    | add x y _ _ hx hy =>
      exact fun t => ⟨add_mem (hx t).1 (hy t).1, fun a g => by simp only [Pi.add_apply, (hx t).2 a g, (hy t).2 a g]⟩
    | smul z x _ hx =>
      exact fun t => ⟨Submodule.smul_mem _ z (hx t).1, fun a g => by simp only [Pi.smul_apply, (hx t).2 a g]⟩
  let Sw : Fin Dn → ℝ := fun j => ∫ x, ∑ t, ‖wG j t x‖ ^ 2 ∂μ
  have hSw : ∀ j, 0 ≤ Sw j := fun j => integral_nonneg fun x => Finset.sum_nonneg fun t _ => sq_nonneg _
  have hX : 0 < W.X i := pow_pos hT0 _
  set η := ((2 * W.X i ^ 2) * (1 + ∑ j, Sw j))⁻¹ with hηdef
  have hS1 : 0 < 1 + ∑ j, Sw j := by linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hSw j]
  have hη : 0 < η := by positivity
  obtain ⟨l, P, P₀, hl, hl1, hPP, hfix⟩ := hKc Vs (fun v => grp W.n (B.split v.1)) (fun v => W.hμ v.1)
    (qV Vs) (LocalDegreeFiltration W Vs) hG I 𝒲 Y Y₃ η hY hY₃ hη h𝒲
  have hPc : ∀ t t', Continuous (P t t') := fun t t' => continuous_of_mem_localLengthSpace hG (hPP t t').1
  have hP₀c : ∀ t t', Continuous (P₀ t t') := fun t t' => (hPP t t').2.2.2.1
  set a := kc * W.T i ^ (-(e₃ * ς / 8)) with hadef
  have ha : 0 < a := by positivity
  have hsq : ∀ t t', ∫ x, ‖P t t' x - P₀ t t' x‖ ^ 2 ∂μ ≤ a ^ 2 := fun t t' => by
    refine (hPP t t').2.2.2.2.2.trans ?_
    have e : a ^ 2 = max Kc 1 * Y₃ ^ (-ς / 4) := by
      rw [hadef, mul_pow, hkc, Real.sq_sqrt (le_trans zero_le_one (le_max_right _ _)), hY₃def,
        ← Real.rpow_mul hT0.le, ← Real.rpow_natCast (W.T i ^ _) 2, ← Real.rpow_mul hT0.le]
      congr 2; push_cast; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  refine ⟨l, fun t t' g => P t t' (restrictToPlaces W Vs g), hl, hl1, fun t t' => ⟨?_, ?_, ?_⟩, fun j => ?_⟩
  · exact comp_restrict_mem_compactLengthSpace W (fun v hv => ((hmem v).1 hv).1) (fun v => W.hμ v.1) hG hCD hW.pl hW.a3 hPoly i
      (hPP t t').1 (hPP t t').2.1
  · funext g; exact congrFun (hPP t t').2.2.1 (restrictToPlaces W Vs g)
  · have hmemK := comp_restrict_mem_compactLengthSpace W (fun v hv => ((hmem v).1 hv).1) (fun v => W.hμ v.1) hG hCD hW.pl hW.a3 hPoly i
      (hPP t t').1 (hPP t t').2.1
    refine (hKl i Y₃ hY₃ _ hmemK).trans ?_
    have e1 : W.integralLpNorm 1 (fun g => P t t' (restrictToPlaces W Vs g)) = ∫ x, ‖P t t' x‖ ∂μ := by
      simp only [TowerWithFamilies.integralLpNorm, Real.rpow_one, one_div_one]
      exact integral_comp_restrict_eq_integral_pi W hW.a3.prob Vs (hPc t t').norm
    have e2 : Y₃ ^ (ε' / e₃) = W.T i ^ ε' := by
      rw [hY₃def, ← Real.rpow_mul hT0.le, mul_div_cancel₀ _ (by linarith)]
    rw [e1, e2]
    have h1 := l1_bound _ _ (hPc t t') (hP₀c t t') a _ ha (hPP t t').2.2.2.2.1 (hsq t t')
    have h2 : 4 * (Module.finrank ℂ 𝒲 : ℝ) * Y ^ ς / Fintype.card I ≤
        4 * K₀ ^ ς * K₀ * (Dn * W.T i ^ (ε - 1)) := by
      have hr : (Module.finrank ℂ 𝒲 : ℝ) ≤ Dn := by
        exact_mod_cast (finrank_range_le_card wG).trans_eq (Fintype.card_fin Dn)
      have e3 : Y ^ ς = K₀ ^ ς * W.T i ^ ε := by
        rw [hYdef, Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul hT0.le, hςdef,
          mul_div_cancel₀ _ hC'.ne']
      rw [e3, Real.rpow_sub hT0, Real.rpow_one]
      calc 4 * (Module.finrank ℂ 𝒲 : ℝ) * (K₀ ^ ς * W.T i ^ ε) / Fintype.card I
          ≤ 4 * (Dn : ℝ) * (K₀ ^ ς * W.T i ^ ε) / (W.T i / K₀) := by gcongr
        _ = _ := by field_simp
    have h3 : a ≤ kc * (Dn * W.T i ^ (ε - 1)) := by
      refine mul_le_mul_of_nonneg_left ?_ hkc0.le
      calc W.T i ^ (-(e₃ * ς / 8)) ≤ W.T i ^ (ε - 1) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [abs_nonneg C''])
        _ ≤ _ := le_mul_of_one_le_left (by positivity) (by exact_mod_cast hDn)
    have hQ : 0 ≤ (Dn : ℝ) * W.T i ^ (ε - 1) := by positivity
    calc Kl * W.T i ^ ε' * ∫ x, ‖P t t' x‖ ∂μ
        ≤ kl * W.T i ^ ε' * ((4 * K₀ ^ ς * K₀ + kc) * (Dn * W.T i ^ (ε - 1))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by linarith)
            (integral_nonneg fun x => norm_nonneg _) (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg (Real.rpow_nonneg hT0.le ε') hQ]
  · let u : I → LocalGroupProduct W Vs → ℂ := fun t x => (l t : ℂ) * wG j t x
    have hu : ∀ t, Continuous (u t) := fun t => continuous_const.mul (continuous_of_mem_localLengthSpace hG (hwG1 j t))
    rw [vectorNorm_eq_sqrt_integral_pi W hW hPoint i Vs (fun t z => ∑ t', P t t' (restrictToPlaces W Vs z.2) * l t' * w j t' z - l t * w j t z)
        (fun t x => ∑ t', P t t' x * u t' x - u t x)
        (fun t => (continuous_finsetSum _ fun t' _ => (hPc t t').mul (hu t')).sub (hu t))
        (fun t o g => by simp only [hwG3, u, mul_assoc]),
      vectorNorm_eq_sqrt_integral_pi W hW hPoint i Vs (fun t z => (l t : ℂ) * w j t z) u hu (fun t o g => by simp only [hwG3, u])]
    have hmemu : ∀ t, (fun g => u t (restrictToPlaces W Vs g)) ∈ W.LenK i Y := fun t => by
      have h := ((hpt (w j t)).2.1 Y).1 (hw j t)
      simp only [hwG3] at h
      exact Submodule.smul_mem _ (l t : ℂ) h
    have hsup : ∀ t x, ‖u t x‖ ^ 2 ≤ (ks * Y) ^ 2 * ∫ y, ‖u t y‖ ^ 2 ∂μ := by
      intro t x
      let g : W.K := fun v => if h : v ∈ Vs then x ⟨v, h⟩ else 1
      have hg : restrictToPlaces W Vs g = x := funext fun v => dif_pos v.2
      have h := hKs i Y hY _ (hmemu t) g
      simp only [hg, norm_two_eq_sqrt_integral_sq] at h
      rw [integral_comp_restrict_eq_integral_pi W hW.a3.prob Vs (F := fun y => ‖u t y‖ ^ 2) ((hu t).norm.pow 2)] at h
      refine (pow_le_pow_left₀ (norm_nonneg _) (h.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left Ks 0) (by linarith)) (Real.sqrt_nonneg _))) 2).trans_eq ?_
      rw [mul_pow, Real.sq_sqrt (integral_nonneg fun y => sq_nonneg _)]
    have h0 : ∀ x, ∑ t, ‖∑ t', P₀ t t' x * u t' x - u t x‖ ^ 2 ≤ η * ∑ t, ‖wG j t x‖ ^ 2 := fun x => by
      simpa only [u, mul_assoc] using hfix (wG j) (Submodule.subset_span ⟨j, rfl⟩) x
    have hb := sum_bound u P P₀ _ η (a ^ 2) _ (sq_nonneg (ks * Y)) hu hPc hP₀c
      (continuous_finsetSum _ fun t _ => (continuous_of_mem_localLengthSpace hG (hwG1 j t)).norm.pow 2) h0 hsq hsup
    refine arith (integral_nonneg fun x => Finset.sum_nonneg fun t _ => sq_nonneg _)
      (r := 2 * (Fintype.card I : ℝ) ^ 2 * a ^ 2 * (ks * Y) ^ 2) (by positivity) (by positivity)
      hb ?_ ?_ rfl
    · rw [hηdef, one_div, inv_pow]
      have : Sw j ≤ 1 + ∑ j, Sw j := by
        linarith [Finset.single_le_sum (fun j _ => hSw j) (Finset.mem_univ j)]
      calc 2 * ((2 * W.X i ^ 2) * (1 + ∑ j, Sw j))⁻¹ * Sw j
          ≤ 2 * ((2 * W.X i ^ 2) * (1 + ∑ j, Sw j))⁻¹ * (1 + ∑ j, Sw j) := by gcongr
        _ = _ := by field_simp
    · have hm : 2 * ((Fintype.card I : ℝ) * a * (ks * Y)) ≤ W.T i ^ (-C'') := by
        calc 2 * ((Fintype.card I : ℝ) * a * (ks * Y))
            ≤ 2 * (K₀ * W.T i * a * (ks * Y)) := by gcongr
          _ = 2 * K₀ ^ 2 * kc * ks * (W.T i * W.T i ^ (-(e₃ * ς / 8)) * W.T i ^ C') := by
            rw [hadef, hYdef]; ring
          _ ≤ W.T i * (W.T i * W.T i ^ (-(e₃ * ς / 8)) * W.T i ^ C') := by gcongr
          _ = W.T i ^ (1 + (1 + -(e₃ * ς / 8) + C')) := by
            simp only [Real.rpow_add hT0, Real.rpow_one]
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [le_abs_self C''])
      refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hm 2)
      nlinarith [sq_nonneg ((Fintype.card I : ℝ) * a * (ks * Y))]

end ArtinGalois.MeanValueTheory
