import Gln.Functoriality.TensorProducts.WhittakerFamilies.PureTowerFunctionalEquation
import Gln.Functoriality.TensorProducts.Statements.FunctionalEquationConstant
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
theorem bilinear_extension_span {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y] {S : Set X} {S' : Set Y} (p : X → Prop) (q : Y → Prop)
    (p0 : p 0) (pa : ∀ a b, p a → p b → p (a + b)) (ps : ∀ (c : ℂ) a, p a → p (c • a)) (pS : ∀ a ∈ S, p a)
    (q0 : q 0) (qa : ∀ a b, q a → q b → q (a + b)) (qs : ∀ (c : ℂ) a, q a → q (c • a)) (qS : ∀ a ∈ S', q a)
    (A B : X → Y → ℂ → ℂ) (x : ℝ)
    (A1 : ∀ a b y, p a → p b → q y → ∀ s : ℂ, x < s.re → A (a + b) y s = A a y s + A b y s)
    (A2 : ∀ a y z, p a → q y → q z → ∀ s : ℂ, x < s.re → A a (y + z) s = A a y s + A a z s)
    (A3 : ∀ (c : ℂ) a y s, A (c • a) y s = c * A a y s ∧ A a (c • y) s = c * A a y s)
    (B1 : ∀ a b y, p a → p b → q y → ∀ s : ℂ, s.re < -x → B (a + b) y s = B a y s + B b y s)
    (B2 : ∀ a y z, p a → q y → q z → ∀ s : ℂ, s.re < -x → B a (y + z) s = B a y s + B a z s)
    (B3 : ∀ (c : ℂ) a y s, B (c • a) y s = c * B a y s ∧ B a (c • y) s = c * B a y s)
    (h : ∀ a ∈ S, ∀ y ∈ S', ∃ E, IsEntireGluing x (A a y) (B a y) E) :
    ∀ a ∈ Submodule.span ℂ S, ∀ y ∈ Submodule.span ℂ S', ∃ E, IsEntireGluing x (A a y) (B a y) E := by
  have z : IsEntireGluing x (fun _ => 0) (fun _ => 0) fun _ => 0 := ⟨differentiable_const _, fun _ => ⟨fun _ => rfl, fun _ => rfl⟩, fun _ => ⟨0, by simp⟩⟩
  have h1 : ∀ y ∈ S', ∀ a ∈ Submodule.span ℂ S, p a ∧ ∃ E, IsEntireGluing x (A a y) (B a y) E := fun y hy a ha => by
    induction ha using Submodule.span_induction with
    | mem a ha => exact ⟨pS a ha, h a ha y hy⟩
    | zero => exact ⟨p0, _, EG_congr_halfPlanes z (fun s _ => by simpa using ((A3 0 0 y s).1).symm) fun s _ => by simpa using ((B3 0 0 y s).1).symm⟩
    | add a b _ _ ia ib =>
      obtain ⟨pa', E, e⟩ := ia
      obtain ⟨pb', E', e'⟩ := ib
      exact ⟨pa a b pa' pb', _, EG_congr_halfPlanes (EG_add_add e e') (fun s hs => (A1 a b y pa' pb' (qS y hy) s hs).symm)
        fun s hs => (B1 a b y pa' pb' (qS y hy) s hs).symm⟩
    | smul c a _ ia =>
      obtain ⟨pa', E, e⟩ := ia
      exact ⟨ps c a pa', _, EG_congr_halfPlanes (EG_const_mul c e) (fun s _ => (A3 c a y s).1.symm) fun s _ => (B3 c a y s).1.symm⟩
  have hp : ∀ a ∈ Submodule.span ℂ S, p a := fun a ha => by
    induction ha using Submodule.span_induction with
    | mem a ha => exact pS a ha
    | zero => exact p0
    | add a b _ _ ia ib => exact pa a b ia ib
    | smul c a _ ia => exact ps c a ia
  intro a ha y hy
  suffices q y ∧ ∃ E, IsEntireGluing x (A a y) (B a y) E from this.2
  induction hy using Submodule.span_induction with
  | mem y hy => exact ⟨qS y hy, (h1 y hy a ha).2⟩
  | zero => exact ⟨q0, _, EG_congr_halfPlanes z (fun s _ => by simpa using ((A3 0 a 0 s).2).symm) fun s _ => by simpa using ((B3 0 a 0 s).2).symm⟩
  | add y y' _ _ ia ib =>
    obtain ⟨pa', E, e⟩ := ia
    obtain ⟨pb', E', e'⟩ := ib
    exact ⟨qa y y' pa' pb', _, EG_congr_halfPlanes (EG_add_add e e') (fun s hs => (A2 a y y' (hp a ha) pa' pb' s hs).symm)
      fun s hs => (B2 a y y' (hp a ha) pa' pb' s hs).symm⟩
  | smul c y _ ia =>
    obtain ⟨pa', E, e⟩ := ia
    exact ⟨qs c y pa', _, EG_congr_halfPlanes (EG_const_mul c e) (fun s _ => (A3 c a y s).2.symm) fun s _ => (B3 c a y s).2.symm⟩
section
variable {b b' : Bool} {α α' : ℝ}
theorem dA (a0 : 0 ≤ α) (a0' : 0 ≤ α') {W : Fn 𝕜 (n + 1)} {w : Fn 𝕜 n} (hW : WhittakerWithSharpGauge b α W) (hw : WhittakerWithSharpGauge b' α' w) :
    IsUniformlyDominatedFamily (νS 𝕜 n) ad (fun _ h => W (em h) * w h) univ (α + α' + 1) :=
  dom_mono (dominated_rankinSelbergSuccRank_integrand (by linarith) (by linarith) (UB_const_of_Wh (ε := 1 / 2) hW (by norm_num) _) (UB_const_of_Wh (ε := 1 / 2) hw (by norm_num) _)) (by linarith)
theorem dB (a0 : 0 ≤ α) (a0' : 0 ≤ α') {W w : Fn 𝕜 n} (Θ : SchwartzMap (Fin n → 𝕜) ℂ) (hW : WhittakerWithSharpGauge b α W) (hw : WhittakerWithSharpGauge b' α' w) :
    IsUniformlyDominatedFamily (νS 𝕜 n) ad (fun _ h => W h * w h * Θ (lr h) * ab (dt h) (1 / 2)) univ (α + α' + 1) :=
  dom_mono (dominated_rankinSelbergEqualRank_integrand Θ (by linarith) (by linarith) (UB_const_of_Wh (ε := 1 / 2) hW (by norm_num) _) (UB_const_of_Wh (ε := 1 / 2) hw (by norm_num) _)) (by linarith)
theorem differentiableOn_rankinSelbergSuccRank (a0 : 0 ≤ α) (a0' : 0 ≤ α') {W : Fn 𝕜 (n + 1)} {w : Fn 𝕜 n} (hW : WhittakerWithSharpGauge b α W) (hw : WhittakerWithSharpGauge b' α' w) :
    DifferentiableOn ℂ (fun s => AdjacentRankRankinSelbergIntegral s W w) {s | α + α' + 1 < s.re} := by
  simp only [psiA_eq_mellin]
  exact mellin_differentiableOn_halfPlane ad_pos ad_meas (dA a0 a0' hW hw) (fun _ => mA hW.cont hw.cont) (mem_univ 0)
theorem differentiableOn_rankinSelbergEqualRank (a0 : 0 ≤ α) (a0' : 0 ≤ α') {W w : Fn 𝕜 n} (Θ : SchwartzMap (Fin n → 𝕜) ℂ) (hW : WhittakerWithSharpGauge b α W) (hw : WhittakerWithSharpGauge b' α' w) :
    DifferentiableOn ℂ (fun s => EqualRankRankinSelbergIntegral s W w Θ) {s | α + α' + 1 < s.re} := by
  simp only [psiB_eq_mellin]
  exact mellin_differentiableOn_halfPlane ad_pos ad_meas (dB a0 a0' Θ hW hw) (fun _ => mB Θ hW.cont hw.cont) (mem_univ 0)
theorem iA (a0 : 0 ≤ α) (a0' : 0 ≤ α') {W : Fn 𝕜 (n + 1)} {w : Fn 𝕜 n} (hW : WhittakerWithSharpGauge b α W) (hw : WhittakerWithSharpGauge b' α' w) {s : ℂ} (hs : α + α' + 1 < s.re) :
    Integrable (fun h => W (em h) * w h * ((ad h : ℝ) : ℂ) ^ (s - 1 / 2)) (νS 𝕜 n) :=
  integrable_mellinIntegrand ad_pos ad_meas (dA a0 a0' hW hw) (fun _ => mA hW.cont hw.cont) (mem_univ 0) hs
theorem iB (a0 : 0 ≤ α) (a0' : 0 ≤ α') {W w : Fn 𝕜 n} (Θ : SchwartzMap (Fin n → 𝕜) ℂ) (hW : WhittakerWithSharpGauge b α W) (hw : WhittakerWithSharpGauge b' α' w) {s : ℂ}
    (hs : α + α' + 1 < s.re) : Integrable (fun h => W h * w h * Θ (lr h) * ab (dt h) (1 / 2) * ((ad h : ℝ) : ℂ) ^ (s - 1 / 2)) (νS 𝕜 n) :=
  integrable_mellinIntegrand ad_pos ad_meas (dB a0 a0' Θ hW hw) (fun _ => mB Θ hW.cont hw.cont) (mem_univ 0) hs
theorem rankinSelbergSuccRank_add_left (a0 : 0 ≤ α) (a0' : 0 ≤ α') {W W' : Fn 𝕜 (n + 1)} {w : Fn 𝕜 n} (hW : WhittakerWithSharpGauge b α W) (hW' : WhittakerWithSharpGauge b α W') (hw : WhittakerWithSharpGauge b' α' w) {s : ℂ}
    (hs : α + α' + 1 < s.re) : AdjacentRankRankinSelbergIntegral s (W + W') w = AdjacentRankRankinSelbergIntegral s W w + AdjacentRankRankinSelbergIntegral s W' w := by
  simp only [psiA_eq_mellin, MellinIntegral₂]
  rw [← integral_add (iA a0 a0' hW hw hs) (iA a0 a0' hW' hw hs)]
  simp only [Pi.add_apply, add_mul]
theorem rankinSelbergSuccRank_add_right (a0 : 0 ≤ α) (a0' : 0 ≤ α') {W : Fn 𝕜 (n + 1)} {w w' : Fn 𝕜 n} (hW : WhittakerWithSharpGauge b α W) (hw : WhittakerWithSharpGauge b' α' w) (hw' : WhittakerWithSharpGauge b' α' w') {s : ℂ}
    (hs : α + α' + 1 < s.re) : AdjacentRankRankinSelbergIntegral s W (w + w') = AdjacentRankRankinSelbergIntegral s W w + AdjacentRankRankinSelbergIntegral s W w' := by
  simp only [psiA_eq_mellin, MellinIntegral₂]
  rw [← integral_add (iA a0 a0' hW hw hs) (iA a0 a0' hW hw' hs)]
  simp only [Pi.add_apply, add_mul, mul_add]
theorem rankinSelbergSuccRank_smul (c s : ℂ) (W : Fn 𝕜 (n + 1)) (w : Fn 𝕜 n) : AdjacentRankRankinSelbergIntegral s (c • W) w = c * AdjacentRankRankinSelbergIntegral s W w ∧ AdjacentRankRankinSelbergIntegral s W (c • w) = c * AdjacentRankRankinSelbergIntegral s W w := by
  simp only [AdjacentRankRankinSelbergIntegral, ← integral_const_mul, Pi.smul_apply, smul_eq_mul]
  constructor <;> congr 1 <;> funext h <;> ring
theorem rankinSelbergEqualRank_add_left (a0 : 0 ≤ α) (a0' : 0 ≤ α') {W W' w : Fn 𝕜 n} (Θ : SchwartzMap (Fin n → 𝕜) ℂ) (hW : WhittakerWithSharpGauge b α W) (hW' : WhittakerWithSharpGauge b α W')
    (hw : WhittakerWithSharpGauge b' α' w) {s : ℂ} (hs : α + α' + 1 < s.re) : EqualRankRankinSelbergIntegral s (W + W') w Θ = EqualRankRankinSelbergIntegral s W w Θ + EqualRankRankinSelbergIntegral s W' w Θ := by
  simp only [psiB_eq_mellin, MellinIntegral₂]
  rw [← integral_add (iB a0 a0' Θ hW hw hs) (iB a0 a0' Θ hW' hw hs)]
  simp only [Pi.add_apply, add_mul]
theorem rankinSelbergEqualRank_add_right (a0 : 0 ≤ α) (a0' : 0 ≤ α') {W w w' : Fn 𝕜 n} (Θ : SchwartzMap (Fin n → 𝕜) ℂ) (hW : WhittakerWithSharpGauge b α W) (hw : WhittakerWithSharpGauge b' α' w)
    (hw' : WhittakerWithSharpGauge b' α' w') {s : ℂ} (hs : α + α' + 1 < s.re) : EqualRankRankinSelbergIntegral s W (w + w') Θ = EqualRankRankinSelbergIntegral s W w Θ + EqualRankRankinSelbergIntegral s W w' Θ := by
  simp only [psiB_eq_mellin, MellinIntegral₂]
  rw [← integral_add (iB a0 a0' Θ hW hw hs) (iB a0 a0' Θ hW hw' hs)]
  simp only [Pi.add_apply, add_mul, mul_add]
theorem rankinSelbergEqualRank_smul (c s : ℂ) (W w : Fn 𝕜 n) (Θ) : EqualRankRankinSelbergIntegral s (c • W) w Θ = c * EqualRankRankinSelbergIntegral s W w Θ ∧ EqualRankRankinSelbergIntegral s W (c • w) Θ = c * EqualRankRankinSelbergIntegral s W w Θ := by
  simp only [EqualRankRankinSelbergIntegral, ← integral_const_mul, Pi.smul_apply, smul_eq_mul]
  constructor <;> congr 1 <;> funext h <;> ring
end
variable {C : CF 𝕜} (L : LF C)
theorem lProduct_differentiable (M M' : Multiset (PP C)) : Differentiable ℂ (L.aa M M') := by
  unfold LF.aa
  induction M using Multiset.induction_on with
  | empty => simp
  | cons p M ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    refine Differentiable.mul ?_ ih
    clear ih
    induction M' using Multiset.induction_on with
    | empty => simp
    | cons q M' ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons]
      exact ((L.ent _).comp (by fun_prop)).mul ih
theorem dualLProduct_differentiable (M M' : Multiset (PP C)) : Differentiable ℂ (L.bb M M') :=
  (lProduct_differentiable L _ _).comp (by fun_prop : Differentiable ℂ fun s : ℂ => 1 - s)
theorem refl_on {Z : ℂ → ℂ} {x : ℝ} (h : DifferentiableOn ℂ Z {s | x < s.re}) : DifferentiableOn ℂ (fun s => Z (1 - s)) {s | s.re < -x} :=
  h.comp (by fun_prop) fun s hs => by
    have : s.re < -x := hs
    show x < (1 - s).re
    simp only [Complex.sub_re, Complex.one_re]; linarith
theorem rf {x : ℝ} {s : ℂ} (hs : s.re < -x) : x < (1 - s).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
open TowerClosure₃
theorem feA (hF : FamilyClosure) (n : ℕ) (M M' : Multiset (PP C)) (W : Fn 𝕜 (n + 1)) (w : Fn 𝕜 n) (hW : Tow C true (n + 1) M W) (hw : Tow C false n M' w) :
    ∃ E, IsEntireGluing (characterExponentBound M + characterExponentBound M' + 1) (fun s => AdjacentRankRankinSelbergIntegral s W w * L.aa M M' s)
      (fun s => AdjacentRankRankinSelbergIntegral (1 - s) (contragredientWhittaker W) (contragredientWhittaker w) * (kap L M M' n * L.bb M M' s)) E := by
  have a0 := exponentBound_nonneg M
  have a0' := exponentBound_nonneg M'
  refine bilinear_extension_span (WhittakerWithSharpGauge true (characterExponentBound M)) (WhittakerWithSharpGauge false (characterExponentBound M')) whittaker_zero₂ (fun _ _ => whittaker_add₃) whittaker_smul₂ ?_ whittaker_zero₂ (fun _ _ => whittaker_add₃) whittaker_smul₂ ?_
    (fun W w s => AdjacentRankRankinSelbergIntegral s W w * L.aa M M' s) (fun W w s => AdjacentRankRankinSelbergIntegral (1 - s) (contragredientWhittaker W) (contragredientWhittaker w) * (kap L M M' n * L.bb M M' s)) _
    (fun a b y pa pb qy s hs => by rw [rankinSelbergSuccRank_add_left a0 a0' pa pb qy hs, add_mul])
    (fun a y z pa qy qz s hs => by rw [rankinSelbergSuccRank_add_right a0 a0' pa qy qz hs, add_mul])
    (fun c a y s => by rw [(rankinSelbergSuccRank_smul c s a y).1, (rankinSelbergSuccRank_smul c s a y).2, mul_assoc]; exact ⟨rfl, rfl⟩)
    (fun a b y pa pb qy s hs => by
      rw [show contragredientWhittaker (a + b) = contragredientWhittaker a + contragredientWhittaker b from rfl, rankinSelbergSuccRank_add_left a0 a0' (whittaker_tilde a0 pa) (whittaker_tilde a0 pb) (whittaker_tilde a0' qy) (rf hs), add_mul])
    (fun a y z pa qy qz s hs => by
      rw [show contragredientWhittaker (y + z) = contragredientWhittaker y + contragredientWhittaker z from rfl, rankinSelbergSuccRank_add_right a0 a0' (whittaker_tilde a0 pa) (whittaker_tilde a0' qy) (whittaker_tilde a0' qz) (rf hs), add_mul])
    (fun c a y s => by
      rw [show contragredientWhittaker (c • a) = c • contragredientWhittaker a from rfl, show contragredientWhittaker (c • y) = c • contragredientWhittaker y from rfl, (rankinSelbergSuccRank_smul c _ _ _).1, (rankinSelbergSuccRank_smul c _ _ _).2, mul_assoc]
      exact ⟨rfl, rfl⟩) ?_ W (tow_span hW) w (tow_span hw)
  · rintro _ ⟨Φ, i, μ, rfl, rfl⟩
    exact whittaker_of_tower (gt_tow Φ i μ _) _ a0 fun q => abs_re_le_exponentBound
  · rintro _ ⟨Φ, i, μ, rfl, rfl⟩
    exact whittaker_of_tower (gt_tow Φ i μ _) _ a0' fun q => abs_re_le_exponentBound
  · rintro _ ⟨Φ, i, μ, rfl, rfl⟩ _ ⟨Φ', i', μ', rfl, rfl⟩
    have w1 := whittaker_of_tower (gt_tow (C := C) (b := true) Φ i μ (n + 1)) _ a0 fun q => abs_re_le_exponentBound
    have w2 := whittaker_of_tower (gt_tow (C := C) (b := false) Φ' i' μ' n) _ a0' fun q => abs_re_le_exponentBound
    obtain ⟨x, E, h⟩ := pureTower_functionalEquation_succRank L hF Φ Φ' i i' μ μ' n
    exact ⟨E, EG_of_differentiableOn_halfPlanes h ((differentiableOn_rankinSelbergSuccRank a0 a0' w1 w2).mul (lProduct_differentiable L _ _).differentiableOn)
      ((refl_on (differentiableOn_rankinSelbergSuccRank a0 a0' (whittaker_tilde a0 w1) (whittaker_tilde a0' w2))).mul ((differentiable_const _).mul (dualLProduct_differentiable L _ _)).differentiableOn)⟩
theorem feB (hF : FamilyClosure) (n : ℕ) (M M' : Multiset (PP C)) (W w : Fn 𝕜 n) (Θ : SchwartzMap (Fin n → 𝕜) ℂ) (hW : Tow C true n M W)
    (hw : Tow C false n M' w) : ∃ E, IsEntireGluing (characterExponentBound M + characterExponentBound M' + 1) (fun s => EqualRankRankinSelbergIntegral s W w Θ * L.aa M M' s)
      (fun s => EqualRankRankinSelbergIntegral (1 - s) (contragredientWhittaker W) (contragredientWhittaker w) (ft true Θ) * (kap L M M' (n - 1) * L.bb M M' s)) E := by
  have a0 := exponentBound_nonneg M
  have a0' := exponentBound_nonneg M'
  rw [← SchwartzFourierTransform.coe_schwartzFourierTransform]
  set Θ' := SchwartzFourierTransform.ftS true Θ with hΘ
  refine bilinear_extension_span (WhittakerWithSharpGauge true (characterExponentBound M)) (WhittakerWithSharpGauge false (characterExponentBound M')) whittaker_zero₂ (fun _ _ => whittaker_add₃) whittaker_smul₂ ?_ whittaker_zero₂ (fun _ _ => whittaker_add₃) whittaker_smul₂ ?_
    (fun W w s => EqualRankRankinSelbergIntegral s W w Θ * L.aa M M' s) (fun W w s => EqualRankRankinSelbergIntegral (1 - s) (contragredientWhittaker W) (contragredientWhittaker w) Θ' * (kap L M M' (n - 1) * L.bb M M' s)) _
    (fun a b y pa pb qy s hs => by rw [rankinSelbergEqualRank_add_left a0 a0' Θ pa pb qy hs, add_mul])
    (fun a y z pa qy qz s hs => by rw [rankinSelbergEqualRank_add_right a0 a0' Θ pa qy qz hs, add_mul])
    (fun c a y s => by rw [(rankinSelbergEqualRank_smul c s a y _).1, (rankinSelbergEqualRank_smul c s a y _).2, mul_assoc]; exact ⟨rfl, rfl⟩)
    (fun a b y pa pb qy s hs => by
      rw [show contragredientWhittaker (a + b) = contragredientWhittaker a + contragredientWhittaker b from rfl, rankinSelbergEqualRank_add_left a0 a0' Θ' (whittaker_tilde a0 pa) (whittaker_tilde a0 pb) (whittaker_tilde a0' qy) (rf hs), add_mul])
    (fun a y z pa qy qz s hs => by
      rw [show contragredientWhittaker (y + z) = contragredientWhittaker y + contragredientWhittaker z from rfl, rankinSelbergEqualRank_add_right a0 a0' Θ' (whittaker_tilde a0 pa) (whittaker_tilde a0' qy) (whittaker_tilde a0' qz) (rf hs), add_mul])
    (fun c a y s => by
      rw [show contragredientWhittaker (c • a) = c • contragredientWhittaker a from rfl, show contragredientWhittaker (c • y) = c • contragredientWhittaker y from rfl, (rankinSelbergEqualRank_smul c _ _ _ _).1, (rankinSelbergEqualRank_smul c _ _ _ _).2, mul_assoc]
      exact ⟨rfl, rfl⟩) ?_ W (tow_span hW) w (tow_span hw)
  · rintro _ ⟨Φ, i, μ, rfl, rfl⟩
    exact whittaker_of_tower (gt_tow Φ i μ _) _ a0 fun q => abs_re_le_exponentBound
  · rintro _ ⟨Φ, i, μ, rfl, rfl⟩
    exact whittaker_of_tower (gt_tow Φ i μ _) _ a0' fun q => abs_re_le_exponentBound
  · rintro _ ⟨Φ, i, μ, rfl, rfl⟩ _ ⟨Φ', i', μ', rfl, rfl⟩
    have w1 := whittaker_of_tower (gt_tow (C := C) (b := true) Φ i μ n) _ a0 fun q => abs_re_le_exponentBound
    have w2 := whittaker_of_tower (gt_tow (C := C) (b := false) Φ' i' μ' n) _ a0' fun q => abs_re_le_exponentBound
    obtain ⟨x, E, h⟩ := pureTower_functionalEquation_equalRank L hF Φ Φ' i i' μ μ' n Θ Θ' (SchwartzFourierTransform.coe_schwartzFourierTransform true Θ).symm
    exact ⟨E, EG_of_differentiableOn_halfPlanes h ((differentiableOn_rankinSelbergEqualRank a0 a0' Θ w1 w2).mul (lProduct_differentiable L _ _).differentiableOn)
      ((refl_on (differentiableOn_rankinSelbergEqualRank a0 a0' Θ' (whittaker_tilde a0 w1) (whittaker_tilde a0' w2))).mul ((differentiable_const _).mul (dualLProduct_differentiable L _ _)).differentiableOn)⟩
theorem tilde_tilde₂ (W : Fn 𝕜 n) : contragredientWhittaker (contragredientWhittaker W) = W := funext fun g => congrArg W (GodementUnfolding.antidiagonal_transpose_involutive g)
theorem map_dual_map_dual (M : Multiset (PP C)) : (M.map L.du).map L.du = M := by
  rw [Multiset.map_map]
  exact (Multiset.map_congr rfl fun p _ => by simp [LF.du, L.ng_involutive]).trans (Multiset.map_id M)
end FontaineMazurTheory.Z.F
namespace FontaineMazurTheory.Z
open ArchimedeanWhittakerTheory.GodementSections UnitaryWhittaker.ArchimedeanZetaAssembly F TowerClosure₃
theorem functionalEquation₃ (hF : FamilyClosure) : TowerFunctionalEquation := fun 𝕜 _ C L b n M M' => by
  refine ⟨?_, kap L M M' (n - 1), _, kap_ne L _ _ _, fun W w Θ hW hw => feB L hF n M M' W w Θ hW hw⟩
  cases b with
  | true => exact ⟨kap L M M' n, _, kap_ne L _ _ _, fun W w hW hw => feA L hF n M M' W w hW hw⟩
  | false =>
    have k := kap_ne L (M.map L.du) (M'.map L.du) n
    refine ⟨_, characterExponentBound (M.map L.du) + characterExponentBound (M'.map L.du) + 1 + 1, inv_ne_zero k, fun W w hW hw => ?_⟩
    obtain ⟨E, h⟩ := feA L hF n _ _ _ _ (tower_involution L hW) (tower_involution L hw)
    refine ⟨_, EG_congr_halfPlanes (EG_const_mul (kap L (M.map L.du) (M'.map L.du) n)⁻¹ (EG_one_sub_swap h)) (fun s _ => ?_) fun s _ => ?_⟩
    · simp only [tilde_tilde₂, sub_sub_cancel, LF.bb, map_dual_map_dual]
      field_simp
    · simp only [LF.bb]
      ring
theorem towerFunctionalEquationUniform_of (hF : FamilyClosure) : TowerFunctionalEquationUniform := fun 𝕜 _ C L n I I' => ⟨kap L (I.map fun i => (i, 0)) (I'.map fun i => (i, 0)) n, fun M M' e e' W w hW hw => by
  have : kap L (I.map fun i => (i, 0)) (I'.map fun i => (i, 0)) n = kap L M M' n := by
    subst e e'
    simp only [kap, Multiset.map_map, Function.comp]
  rw [this]
  exact ⟨_, feA L hF n M M' W w hW hw⟩⟩
end FontaineMazurTheory.Z
