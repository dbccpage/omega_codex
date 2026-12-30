import Gln.Functoriality.TensorProducts.LocalTheorem.TopCharacter
import Gln.Functoriality.TensorProducts.AnalyticContinuation.DualPoleOrder
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FontaineMazurTheory.Z.Q
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.GodementSections
open SymplecticTransfer (rt)
open UnitaryWhittaker.ArchimedeanZetaAssembly (IsEntireGluing)
variable {𝕜 : Type} [RCLike 𝕜] {n m : ℕ} {C : CF 𝕜} {Y : Type} [TopologicalSpace Y]
theorem psiB_comm (s : ℂ) (W w : Fn 𝕜 n) (Θ : (Fin n → 𝕜) → ℂ) : EqualRankRankinSelbergIntegral s W w Θ = EqualRankRankinSelbergIntegral s w W Θ := by
  simp only [EqualRankRankinSelbergIntegral, mul_comm (W _)]
theorem IsExponentialTypeFamily.cm {a : Y → ℂ → ℂ} (ha : IsExponentialTypeFamily a) (c : ℂ) : IsExponentialTypeFamily fun y s => c * a y s := (IsExponentialTypeFamily.const c).mul ha
section
variable (L : LF C) (hG : ContinuationParameterContinuity) (hT : TowerClosure₂) (hE : TowerFunctionalEquation) (hF : FamilyClosure) [LocallyCompactSpace Y] [FirstCountableTopology Y]
include L hG hT hE hF
theorem exists_continuation_family_adjacent_ranks {b M M'} {V : Y → Fn 𝕜 (n + 1)} {v : Y → Fn 𝕜 n} (hV : Fam b V) (hv : Fam (!b) v) (tV : ∀ y, Tow C b _ M (V y))
    (tv : ∀ y, Tow C (!b) _ M' (v y)) : ∃ E : Y → ℂ → ℂ, Continuous (Function.uncurry E) ∧ (∀ y, Differentiable ℂ (E y)) ∧
      ∀ S, IsCompact S → ∃ x : ℝ, ∀ y ∈ S, ∀ s : ℂ, x < s.re → E y s = AdjacentRankRankinSelbergIntegral s (V y) (v y) * L.aa M M' s := by
  obtain ⟨κ, x, -, H⟩ := (hE 𝕜 C L b n M M').1
  choose E hE' using fun y => H _ _ (tV y) (tv y)
  have := continuous_continuation_family hG (zfA hV hv) (zfA (hF 𝕜 C _ b Y V hV).2.2.1 (hF 𝕜 C _ (!b) Y v hv).2.2.1) (isExponentialTypeFamily_normalisingProducts L M M').1
    ((isExponentialTypeFamily_normalisingProducts L M M').2.cm κ) fun y => ⟨x, hE' y⟩
  exact ⟨E, this.1, fun y => (hE' y).1, this.2⟩
theorem exists_continuation_family_equal_ranks {b M M'} {V v : Y → Fn 𝕜 n} (hV : Fam b V) (hv : Fam (!b) v) (tV : ∀ y, Tow C b _ M (V y))
    (tv : ∀ y, Tow C (!b) _ M' (v y)) (Θ : SchwartzMap (Fin n → 𝕜) ℂ) : ∃ (a : ℂ → ℂ) (E : Y → ℂ → ℂ), Differentiable ℂ a ∧
      (∀ s₀, ∃ p : ℕ, analyticOrderAt a s₀ = p) ∧ Continuous (Function.uncurry E) ∧ (∀ y, Differentiable ℂ (E y)) ∧
      ∀ S, IsCompact S → ∃ x : ℝ, ∀ y ∈ S, ∀ s : ℂ, x < s.re → E y s = EqualRankRankinSelbergIntegral s (V y) (v y) Θ * a s := by
  have key : ∀ {M M'} {V v : Y → Fn 𝕜 n} (hV : Fam true V) (hv : Fam false v) (tV : ∀ y, Tow C true _ M (V y))
      (tv : ∀ y, Tow C false _ M' (v y)), ∃ (E : Y → ℂ → ℂ), Continuous (Function.uncurry E) ∧ (∀ y, Differentiable ℂ (E y)) ∧
      ∀ S, IsCompact S → ∃ x : ℝ, ∀ y ∈ S, ∀ s : ℂ, x < s.re → E y s = EqualRankRankinSelbergIntegral s (V y) (v y) Θ * L.aa M M' s := by
    intro M M' V v hV hv tV tv
    obtain ⟨κ, x, -, H⟩ := (hE 𝕜 C L true n M M').2
    choose E hE' using fun y => H _ _ Θ (tV y) (tv y)
    have z2 := zfB (hF 𝕜 C _ true Y V hV).2.2.1 (hF 𝕜 C _ false Y v hv).2.2.1 (SchwartzFourierTransform.ftS true Θ)
    rw [SchwartzFourierTransform.coe_schwartzFourierTransform] at z2
    have := continuous_continuation_family hG (zfB hV hv Θ) z2 (isExponentialTypeFamily_normalisingProducts L M M').1 ((isExponentialTypeFamily_normalisingProducts L M M').2.cm κ) fun y => ⟨x, hE' y⟩
    exact ⟨E, this.1, fun y => (hE' y).1, this.2⟩
  cases b
  · obtain ⟨E, e1, e2, e3⟩ := key hv hV tv tV
    exact ⟨_, E, differentiable_normalisingProduct L M' M, exists_analyticOrderAt_aa_eq_nat L M' M, e1, e2, by simpa only [psiB_comm _ (V _)] using e3⟩
  · obtain ⟨E, e1, e2, e3⟩ := key hV hv tV tv
    exact ⟨_, E, differentiable_normalisingProduct L M M', exists_analyticOrderAt_aa_eq_nat L M M', e1, e2, e3⟩
omit hG hE in
theorem family_and_tower_rightTranslate {b M} {W : Fn 𝕜 n} (h : Tow C b n M W) : Fam b (fun x : G 𝕜 n => rt x W) ∧ ∀ x, Tow C b n M (rt x W) := by
  obtain ⟨α, a0, w⟩ := exists_whittaker_of_tower L hT h
  exact ⟨(hF 𝕜 C n b (G 𝕜 n) _ (fam_const a0 w)).2.1 id continuous_id, (hT 𝕜 C L b n M W h).2.2.1⟩
end
theorem rightTranslate_one₁₅ (W : Fn 𝕜 n) : rt 1 W = W := funext fun g => by simp [rt]
section
variable (L : LF C) (h1 : EntireOrderProperties) (h2 : EntireFamilyProperties) (hG : ContinuationParameterContinuity) (hT : TowerClosure₂) (hE : TowerFunctionalEquation) (hF : FamilyClosure)
include L h1 h2 hG hT hE hF
theorem exists_pole_psiA_godement {b M M'} {W w : Fn 𝕜 n} {s₀ t} {Θ : SchwartzMap (Fin n → 𝕜) ℂ} (tW : Tow C b n M W) (tw : Tow C (!b) n M' w)
    (hP : Pol s₀ t (EqualRankRankinSelbergIntegral · W w Θ)) (p : PP C) : ∃ Φ : SchwartzMatrixSpace 𝕜 n (n + 1), HasFullRankSupport Φ ∧ Pol s₀ t (AdjacentRankRankinSelbergIntegral · (God b (C.ch p.1 p.2) W Φ) w) := by
  obtain ⟨α, a0, wW⟩ := exists_whittaker_of_tower L hT tW
  obtain ⟨α', a0', ww⟩ := exists_whittaker_of_tower L hT tw
  obtain ⟨f1, f2⟩ := family_and_tower_rightTranslate L hT hF tw
  obtain ⟨a, E, ad, ao, Ec, Ed, Ee⟩ := exists_continuation_family_equal_ranks L hG hT hE hF (fam_const a0 wW) f1 (fun _ => tW) f2 Θ
  obtain ⟨q, hq⟩ := ao s₀
  obtain ⟨l1, l2, l3⟩ := multiplier_differentiable_and_eq_one (C := C) (m := n) p.1 p.2 (((n : ℂ) - 1) / 2)
  obtain ⟨S, hS, cS, H⟩ := pol_avg h1 h2 (Z := fun y s => EqualRankRankinSelbergIntegral s W (rt y w) Θ) ad hq Ec Ed Ee l1 l2 l3 (by simpa only [rightTranslate_one₁₅] using hP)
  obtain ⟨O, hO, sO⟩ := exists_matrix_nhds_one_subset hS
  obtain ⟨φ, φr, φs, φ1⟩ := ex_bump (inter_mem hO half_lt_norm_det_mem_nhds)
  obtain ⟨Φ, Φs, Φy⟩ := exists_schwartz_eq_mul (!b) φ Θ
  refine ⟨Φ, ⟨1 / 2, by norm_num, fun X hX => (φs _ (Φs X hX)).2.le⟩, H (fun y => φ (EuclideanFourierIntegrals.mv y)) (φ.continuous.comp EuclideanFourierIntegrals.mv_c)
    (fun y => φr _) (fun y hy => sO y (φs _ hy).1) (by simp only [φ1]; exact one_ne_zero) _ (α + α' + |p.2.re|) 1 one_ne_zero fun s hs => ?_⟩
  have := neg_abs_le p.2.re
  have := abs_nonneg p.2.re
  rw [one_mul, EuclideanFourierIntegrals.zetaIntegral_godement_eq_double_integral iwasawaMeasureFormula_holds (gauge_integrable_of_iwasawaMeasureFormula iwasawaMeasureFormula_holds) (χs := C.ch p.1 (p.2 + s)) (r := (p.2 + s).re) a0 a0' wW ww ((EuclideanFourierIntegrals.fk 𝕜 n Φ).1 _) (C.ms _ _)
    (C.qc _ _).one (C.qc _ _).mul (fun x hx => character_add_exponent _ _ _ hx) (norm_character_eq_rpow _ _) (by linarith) (by simp only [Complex.add_re]; linarith)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [EqualRankRankinSelbergIntegral, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [EuclideanFourierIntegrals.DoubleZetaIntegrand, Φy, id, rt, character_add_exponent _ _ _ (EuclideanFourierIntegrals.glDet_ne_zero x), EuclideanFourierIntegrals.ab_add (EuclideanFourierIntegrals.glDet_ne_zero x)]
  ring
theorem exists_pole_psiB_godement {b M M'} {W : Fn 𝕜 n} {w : Fn 𝕜 (n + 1)} {s₀ t} (tW : Tow C b n M W) (tw : Tow C (!b) (n + 1) M' w)
    (hP : Pol s₀ t (AdjacentRankRankinSelbergIntegral · w W)) (p : PP C) : ∃ (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) (Θ : SchwartzMap (Fin (n + 1) → 𝕜) ℂ), HasFullRankSupport Φ ∧
      Pol s₀ t (EqualRankRankinSelbergIntegral · (God b (C.ch p.1 p.2) W Φ) w Θ) := by
  have : (μG 𝕜 (n + 1)).IsHaarMeasure := by unfold μG; infer_instance
  obtain ⟨α, a0, wW⟩ := exists_whittaker_of_tower L hT tW
  obtain ⟨α', a0', ww⟩ := exists_whittaker_of_tower L hT tw
  obtain ⟨f1, f2⟩ := family_and_tower_rightTranslate L hT hF tw
  have wW' : WhittakerWithSharpGauge (!(!b)) α W := by rwa [Bool.not_not]
  have tW' : Tow C (!(!b)) n M W := by rwa [Bool.not_not]
  obtain ⟨E, Ec, Ed, Ee⟩ := exists_continuation_family_adjacent_ranks L hG hT hE hF f1 (fam_const a0 wW') f2 fun _ => tW'
  obtain ⟨q, hq⟩ := exists_analyticOrderAt_aa_eq_nat L M' M s₀
  obtain ⟨l1, l2, l3⟩ := multiplier_differentiable_and_eq_one (C := C) (m := n + 1) p.1 p.2 ((n : ℂ) / 2)
  obtain ⟨S, hS, cS, H⟩ := pol_avg h1 h2 (Z := fun y s => AdjacentRankRankinSelbergIntegral s (rt y w) W) (differentiable_normalisingProduct L M' M) hq Ec Ed Ee l1 l2 l3
    (by simpa only [rightTranslate_one₁₅] using hP)
  obtain ⟨O, hO, sO⟩ := exists_matrix_nhds_one_subset hS
  set X₀ := EuclideanFourierIntegrals.mv (1 : G 𝕜 (n + 1)) with hX₀
  have sc : Continuous fun z : (Fin n → Fin (n + 1) → 𝕜) × (Fin (n + 1) → 𝕜) => (Fin.snoc z.1 z.2 : Fin (n + 1) → Fin (n + 1) → 𝕜) :=
    continuous_pi fun a => by
      refine Fin.lastCases ?_ (fun a => ?_) a
      · simpa using continuous_snd
      · simp only [Fin.snoc_castSucc]; exact (continuous_apply a).comp continuous_fst
  have sn : ∀ X : Fin (n + 1) → Fin (n + 1) → 𝕜, (Fin.snoc (fun r : Fin n => X r.castSucc) (X (Fin.last n)) : Fin (n + 1) → _) = X :=
    fun X => Fin.snoc_init_self X
  obtain ⟨O₁, h₁, O₂, h₂, sub⟩ := mem_nhds_prod_iff.1 (sc.continuousAt (x := (fun r => X₀ r.castSucc, X₀ (Fin.last n))) |>.preimage_mem_nhds
    (by simpa only [sn] using hO))
  have hd : (DropLastColumn 𝕜 n) ⁻¹' {X : Fin n → Fin n → 𝕜 | 1 / 2 < ‖(of X).det‖} ∈ 𝓝 fun r : Fin n => X₀ r.castSucc := by
    refine (DropLastColumn 𝕜 n).continuous.continuousAt.preimage_mem_nhds ?_
    have : DropLastColumn 𝕜 n (fun r : Fin n => X₀ r.castSucc) = EuclideanFourierIntegrals.mv (1 : G 𝕜 n) := by
      rw [alternatingSignChange_apply]; funext a c; simp [hX₀, EuclideanFourierIntegrals.mv, one_apply]
    rw [this]; exact half_lt_norm_det_mem_nhds
  obtain ⟨Φ, Φr, Φs, Φ1⟩ := ex_bump (inter_mem h₁ hd)
  obtain ⟨Θ, Θr, Θs, Θ1⟩ := ex_bump h₂
  obtain ⟨Ψ, hΨ⟩ := SchwartzFiniteDifferences₂.exists_schwartz_rowTensorProduct Φ Θ
  obtain ⟨c, c0, hc⟩ := CyclicBaseChange.I.ArchimedeanLocalIntegrals.psiB_godement_eq_mul_psiA (𝕜 := 𝕜) (n := n) iwasawaMeasureFormula_holds (gauge_integrable_of_iwasawaMeasureFormula iwasawaMeasureFormula_holds)
  have supp : ∀ y : G 𝕜 (n + 1), Ψ (EuclideanFourierIntegrals.mv y) ≠ 0 → y ∈ S := fun y hy => by
    rw [hΨ] at hy
    refine sO y ?_
    have := sub (mk_mem_prod (Φs _ (left_ne_zero_of_mul hy)).1 (Θs _ (right_ne_zero_of_mul hy)))
    simpa only [mem_preimage, sn] using this
  obtain ⟨x₁, fub⟩ := (dmA f1 (fam_const (Y := G 𝕜 (n + 1)) a0 wW)).fubini_mellinTransform_integral_comm (1 / 2) (μG 𝕜 (n + 1)) cS
  refine ⟨Φ, Θ, ⟨1 / 2, by norm_num, fun X hX => (Φs X hX).2.le⟩, H (fun y => Ψ (EuclideanFourierIntegrals.mv y)) (Ψ.continuous.comp EuclideanFourierIntegrals.mv_c)
    (fun y => ?_) supp ?_ _ (max x₁ (α + α' + |p.2.re|)) c c0 fun s hs => ?_⟩
  · obtain ⟨r, r0, e⟩ := Φr fun r => EuclideanFourierIntegrals.mv y r.castSucc
    obtain ⟨r', r0', e'⟩ := Θr (EuclideanFourierIntegrals.mv y (Fin.last n))
    exact ⟨r * r', mul_nonneg r0 r0', by simp only [hΨ, SchwartzFiniteDifferences₂.RowTensorProduct, e, e']; push_cast; rfl⟩
  · simp only [hΨ, SchwartzFiniteDifferences₂.RowTensorProduct, ← hX₀, Φ1, Θ1]; norm_num
  · have := neg_abs_le p.2.re
    have := abs_nonneg p.2.re
    have s1 := (le_max_left _ _).trans_lt hs
    have s2 := (le_max_right _ _).trans_lt hs
    have e := hc (b := !b) (s := s) (χ := C.ch p.1 p.2) (lam := fun x => C.ch p.1 p.2 x * ab x (s + n / 2)) (σ := (p.2 + s).re)
      (Φ := Φ) (Θ := Θ) a0' a0 ww wW' (by linarith) (by simp only [Complex.add_re]; linarith)
      ⟨(C.ms _ _).mul (EuclideanFourierIntegrals.measurable_absPow _), fun x hx => le_of_eq (by
        rw [norm_mul, norm_character_eq_rpow _ _ x hx, EuclideanFourierIntegrals.ab_nrm hx, ← Real.rpow_add (norm_pos_iff.2 hx)]; congr 1; simp; ring)⟩
      (C.qc _ _).mul (fun _ _ => rfl) Ψ hΨ
    rw [Bool.not_not] at e
    rw [psiB_comm, e]
    congr 1
    have k := fub s s1 (fun y => Ψ (EuclideanFourierIntegrals.mv y) * (C.ch p.1 p.2 (dt y) * ab (dt y) (s + n / 2)))
      ((Ψ.continuous.comp EuclideanFourierIntegrals.mv_c).mul (l1.comp (continuous_id.prodMk continuous_const))) fun y hy => supp y (left_ne_zero_of_mul hy)
    simp only [← psiA_eq_determinantMellinTransform, mul_assoc] at k
    simp only [mul_assoc]
    rw [← k, psiA_eq_determinantMellinTransform]
    congr 1; funext h
    simp only [SchwartzFiniteDifferences₂.TwistedMatrixConvolution, ← integral_mul_const, rt]
    refine integral_congr_ae (.of_forall fun y => ?_)
    ring
end
end FontaineMazurTheory.Z.Q
theorem FontaineMazurTheory.Z.peelImplication_holds : FontaineMazurTheory.Z.PeelImplication := fun h1 h2 hG hT hE hF 𝕜 _ C L b n m M M' W w s₀ t tW tw le g p => by
  cases g with
  | a W w h => omega
  | b W w Θ h =>
    obtain ⟨Φ, f, h'⟩ := FontaineMazurTheory.Z.Q.exists_pole_psiA_godement L h1 h2 hG hT hE hF tW tw h p
    exact ⟨Φ, f, .a _ _ h'⟩
  | a' W w h =>
    obtain ⟨Φ, Θ, f, h'⟩ := FontaineMazurTheory.Z.Q.exists_pole_psiB_godement L h1 h2 hG hT hE hF tW tw h p
    exact ⟨Φ, f, .b _ _ Θ h'⟩
