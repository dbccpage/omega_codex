import Gln.ArtinConjecture.GaloisFields.LFunctions.MeanValueStatements.HolomorphyStrip
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open MeasureTheory Complex Filter Polynomial
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Joint
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation ArtinGalois.BadPairingLineShift ArtinGalois.BlockClearingSplit

def ProdEvalExp {h : ℕ} (P : ℂ[X]) (A : Finset (Fin h)) (z : Fin h → ℂ) : ℂ := ∏ k ∈ A, P.eval (exp (z k))

lemma rg_subset_rg_univ {h : ℕ} {A : Finset (Fin h)} {a b : ℝ} (hab : a ≤ b) : StripLineRegion A a b ⊆ StripLineRegion Finset.univ a b := by
  intro z hz k
  have hk := hz k
  simp only [Finset.mem_univ, if_true]
  by_cases h' : k ∈ A
  · simpa [h'] using hk
  · simp only [h', if_false] at hk
    exact ⟨hk ▸ hab, hk.le⟩

lemma line_mem {h : ℕ} (A : Finset (Fin h)) {a b : ℝ} (hab : a ≤ b) {z : Fin h → ℂ} (hz : ∀ k, (z k).re = b) :
    z ∈ StripLineRegion A a b := by
  intro k
  by_cases h' : k ∈ A
  · simp only [h', if_true]; exact ⟨(hz k).symm ▸ hab, (hz k).le⟩
  · simp only [h', if_false]; exact hz k

lemma re_le {h : ℕ} {A : Finset (Fin h)} {a b : ℝ} (hab : a ≤ b) {z : Fin h → ℂ} (hz : z ∈ StripLineRegion A a b) (k : Fin h) :
    (z k).re ≤ b := by
  have hk := rg_subset_rg_univ hab hz k
  simp only [Finset.mem_univ, if_true] at hk
  exact hk.2

lemma continuous_PA {h : ℕ} (P : ℂ[X]) (A : Finset (Fin h)) : Continuous (ProdEvalExp P A) := by
  unfold ProdEvalExp
  exact continuous_finsetProd _ fun k _ => P.continuous.comp (continuous_exp.comp (continuous_apply k))

lemma differentiable_PA_update {h : ℕ} (P : ℂ[X]) (A : Finset (Fin h)) (z : Fin h → ℂ) (k : Fin h) :
    Differentiable ℂ (fun w => ProdEvalExp P A (Function.update z k w)) := by
  unfold ProdEvalExp
  refine Differentiable.fun_finsetProd fun j _ => ?_
  by_cases hj : j = k
  · subst hj
    simp only [Function.update_self]
    exact fun w => (P.differentiable (exp w)).comp w (differentiable_exp w)
  · simp only [Function.update_of_ne hj]
    exact differentiable_const _

lemma norm_PA_le_pow {h : ℕ} (P : ℂ[X]) (A : Finset (Fin h)) (b Q : ℝ) (hQ : 1 ≤ Q)
    (hP : ∀ w : ℂ, w.re ≤ b → ‖P.eval (exp w)‖ ≤ Q) (z : Fin h → ℂ) (hz : ∀ k, (z k).re ≤ b) :
    ‖ProdEvalExp P A z‖ ≤ Q ^ h := by
  unfold ProdEvalExp
  rw [norm_prod]
  calc ∏ k ∈ A, ‖P.eval (exp (z k))‖ ≤ ∏ _k ∈ A, Q :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => hP _ (hz k)
    _ = Q ^ A.card := Finset.prod_const Q
    _ ≤ Q ^ h := pow_le_pow_right₀ hQ (by simpa using A.card_le_univ)

lemma key4 (a b c d : ℂ) : ‖a - b - c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
  calc ‖a - b - c + d‖ ≤ ‖a - b - c‖ + ‖d‖ := norm_add_le _ _
    _ ≤ ‖a - b‖ + ‖c‖ + ‖d‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by gcongr; exact norm_sub_le _ _

lemma one_le_prod {h : ℕ} (z : Fin h → ℂ) {C : ℝ} (hC : 0 ≤ C) : 1 ≤ ∏ k, (1 + ‖z k‖) ^ C := by
  calc (1 : ℝ) = ∏ _k : Fin h, (1 : ℝ) := by simp
    _ ≤ ∏ k, (1 + ‖z k‖) ^ C := Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
        fun k _ => Real.one_le_rpow (by linarith [norm_nonneg (z k)]) hC

lemma prod_pow_eq {h : ℕ} (z : Fin h → ℂ) (C : ℝ) (n : ℕ) :
    (∏ k, (1 + ‖z k‖) ^ C) ^ n = ∏ k, (1 + ‖z k‖) ^ ((n : ℝ) * C) := by
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [mul_comm, Real.rpow_mul_natCast (by linarith [norm_nonneg (z k)])]

lemma moves_of {h : ℕ} {a b Q Cm : ℝ} (hab : a ≤ b) (hQ : 1 ≤ Q) (hCm : 0 ≤ Cm) (p p' : ℂ[X])
    (F : (Fin h → ℂ) → (Fin h → ℂ) → ℂ) (Hφ Hfl H2 H1 H1' H0 : (Fin h → ℂ) → (Fin h → ℂ) → ℂ)
    (X X' : (Fin h → ℂ) → ℂ)
    (gφ : Good a b Q Cm Hφ) (gfl : Good a b Q Cm Hfl) (g2 : Good a b Q Cm H2) (g1 : Good a b Q Cm H1)
    (g1' : Good a b Q Cm H1') (g0 : Good a b Q Cm H0) (cX : PolesClearedBy a b Q Cm p X) (cX' : PolesClearedBy a b Q Cm p' X')
    (hF : ∀ z z' : Fin h → ℂ, (∀ k, (z k).re = b) → (∀ k, (z' k).re = b) →
      F z z' = Hφ z z' * (Hfl z z' * H2 z z' * (X z * X' z') - H1 z z' * X z - H1' z z' * X' z' + H0 z z')) :
    Moves a b (4 * Q ^ (2 * h + 5)) (((2 * h + 5 : ℕ) : ℝ) * Cm) p p' F := by
  choose Xh hXh using cX.2
  choose Xh' hXh' using cX'.2
  refine ⟨fun A A' z z' => Hφ z z' * (Hfl z z' * H2 z z' * (Xh A z * Xh' A' z') - H1 z z' * Xh A z * ProdEvalExp p' A' z' -
      H1' z z' * ProdEvalExp p A z * Xh' A' z' + H0 z z' * ProdEvalExp p A z * ProdEvalExp p' A' z'), fun A A' => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · have hS : StripLineRegion A a b ×ˢ StripLineRegion A' a b ⊆ StripLineRegion Finset.univ a b ×ˢ StripLineRegion Finset.univ a b :=
      Set.prod_mono (rg_subset_rg_univ hab) (rg_subset_rg_univ hab)
    have c1 := gφ.1.mono hS
    have cfl := gfl.1.mono hS
    have c2 := g2.1.mono hS
    have c3 := g1.1.mono hS
    have c4 := g1'.1.mono hS
    have c0 := g0.1.mono hS
    have cx : ContinuousOn (fun q : (Fin h → ℂ) × (Fin h → ℂ) => Xh A q.1) (StripLineRegion A a b ×ˢ StripLineRegion A' a b) :=
      (hXh A).1.comp continuousOn_fst (fun q hq => hq.1)
    have cx' : ContinuousOn (fun q : (Fin h → ℂ) × (Fin h → ℂ) => Xh' A' q.2) (StripLineRegion A a b ×ˢ StripLineRegion A' a b) :=
      (hXh' A').1.comp continuousOn_snd (fun q hq => hq.2)
    have cp : ContinuousOn (fun q : (Fin h → ℂ) × (Fin h → ℂ) => ProdEvalExp p A q.1) (StripLineRegion A a b ×ˢ StripLineRegion A' a b) :=
      ((continuous_PA p A).comp continuous_fst).continuousOn
    have cp' : ContinuousOn (fun q : (Fin h → ℂ) × (Fin h → ℂ) => ProdEvalExp p' A' q.2) (StripLineRegion A a b ×ˢ StripLineRegion A' a b) :=
      ((continuous_PA p' A').comp continuous_snd).continuousOn
    exact c1.mul ((((cfl.mul c2).mul (cx.mul cx')).sub ((c3.mul cx).mul cp')).sub ((c4.mul cp).mul cx') |>.add
      ((c0.mul cp).mul cp'))
  · intro z hz z' hz'
    have hzu := rg_subset_rg_univ hab hz
    have hzu' := rg_subset_rg_univ hab hz'
    have hZ : 1 ≤ ∏ k, (1 + ‖z k‖) ^ Cm := one_le_prod z hCm
    have hZ' : 1 ≤ ∏ k, (1 + ‖z' k‖) ^ Cm := one_le_prod z' hCm
    set Z := ∏ k, (1 + ‖z k‖) ^ Cm with hZd
    set Z' := ∏ k, (1 + ‖z' k‖) ^ Cm with hZd'
    have hQZ : Q ≤ Q * Z * Z' := by
      have h1 : (1 : ℝ) ≤ Z * Z' := by nlinarith
      calc Q = Q * 1 := (mul_one Q).symm
        _ ≤ Q * (Z * Z') := mul_le_mul_of_nonneg_left h1 (by linarith)
        _ = Q * Z * Z' := (mul_assoc _ _ _).symm
    have hW : 1 ≤ Q * Z * Z' := hQ.trans hQZ
    set Wd := Q * Z * Z' with hWd
    have bφ : ‖Hφ z z'‖ ≤ Wd := (gφ.2 z hzu z' hzu').1
    have bfl : ‖Hfl z z'‖ ≤ Wd := (gfl.2 z hzu z' hzu').1
    have b2 : ‖H2 z z'‖ ≤ Wd := (g2.2 z hzu z' hzu').1
    have b1 : ‖H1 z z'‖ ≤ Wd := (g1.2 z hzu z' hzu').1
    have b1' : ‖H1' z z'‖ ≤ Wd := (g1'.2 z hzu z' hzu').1
    have b0 : ‖H0 z z'‖ ≤ Wd := (g0.2 z hzu z' hzu').1
    have bx : ‖Xh A z‖ ≤ Wd := ((hXh A).2.1 z hz).trans (by nlinarith)
    have bx' : ‖Xh' A' z'‖ ≤ Wd := ((hXh' A').2.1 z' hz').trans (by nlinarith)
    have bp : ‖ProdEvalExp p A z‖ ≤ Wd ^ h :=
      (norm_PA_le_pow p A b Q hQ cX.1 z (re_le hab hz)).trans (pow_le_pow_left₀ (by linarith) hQZ h)
    have bp' : ‖ProdEvalExp p' A' z'‖ ≤ Wd ^ h :=
      (norm_PA_le_pow p' A' b Q hQ cX'.1 z' (re_le hab hz')).trans (pow_le_pow_left₀ (by linarith) hQZ h)
    have e1 : Wd * (Wd * Wd * (Wd * Wd)) ≤ Wd ^ (2 * h + 5) := by
      rw [show Wd * (Wd * Wd * (Wd * Wd)) = Wd ^ 5 by ring]; exact pow_le_pow_right₀ hW (by omega)
    have e2 : Wd * (Wd * Wd * Wd ^ h) ≤ Wd ^ (2 * h + 5) := by
      rw [show Wd * (Wd * Wd * Wd ^ h) = Wd ^ (h + 3) by ring]; exact pow_le_pow_right₀ hW (by omega)
    have e3 : Wd * (Wd * Wd ^ h * Wd) ≤ Wd ^ (2 * h + 5) := by
      rw [show Wd * (Wd * Wd ^ h * Wd) = Wd ^ (h + 3) by ring]; exact pow_le_pow_right₀ hW (by omega)
    have e4 : Wd * (Wd * Wd ^ h * Wd ^ h) ≤ Wd ^ (2 * h + 5) := by
      rw [show Wd * (Wd * Wd ^ h * Wd ^ h) = Wd ^ (2 * h + 2) by ring]; exact pow_le_pow_right₀ hW (by omega)
    rw [← prod_pow_eq z Cm (2 * h + 5), ← prod_pow_eq z' Cm (2 * h + 5), ← hZd, ← hZd']
    calc _ ≤ ‖Hφ z z'‖ * (‖Hfl z z'‖ * ‖H2 z z'‖ * (‖Xh A z‖ * ‖Xh' A' z'‖) + ‖H1 z z'‖ * ‖Xh A z‖ * ‖ProdEvalExp p' A' z'‖ +
          ‖H1' z z'‖ * ‖ProdEvalExp p A z‖ * ‖Xh' A' z'‖ + ‖H0 z z'‖ * ‖ProdEvalExp p A z‖ * ‖ProdEvalExp p' A' z'‖) := by
          rw [norm_mul]
          gcongr
          refine (key4 _ _ _ _).trans (le_of_eq ?_)
          simp only [norm_mul]
      _ ≤ Wd * (Wd * Wd * (Wd * Wd) + Wd * Wd * Wd ^ h + Wd * Wd ^ h * Wd + Wd * Wd ^ h * Wd ^ h) := by gcongr
      _ ≤ 4 * Wd ^ (2 * h + 5) := by
          have := mul_add Wd (Wd * Wd * (Wd * Wd) + Wd * Wd * Wd ^ h + Wd * Wd ^ h * Wd) (Wd * Wd ^ h * Wd ^ h)
          have := mul_add Wd (Wd * Wd * (Wd * Wd) + Wd * Wd * Wd ^ h) (Wd * Wd ^ h * Wd)
          have := mul_add Wd (Wd * Wd * (Wd * Wd)) (Wd * Wd * Wd ^ h)
          nlinarith
      _ = 4 * Q ^ (2 * h + 5) * Z ^ (2 * h + 5) * Z' ^ (2 * h + 5) := by rw [hWd, mul_pow, mul_pow]; ring
  · intro z hz z' hz'
    have hzu := rg_subset_rg_univ hab hz
    have hzu' := rg_subset_rg_univ hab hz'
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · have d1 := ((gφ.2 z hzu z' hzu').2 k).1
      have dfl := ((gfl.2 z hzu z' hzu').2 k).1
      have d2 := ((g2.2 z hzu z' hzu').2 k).1
      have d3 := ((g1.2 z hzu z' hzu').2 k).1
      have d4 := ((g1'.2 z hzu z' hzu').2 k).1
      have d0 := ((g0.2 z hzu z' hzu').2 k).1
      have dx := (hXh A).2.2.1 z hz k hk
      have dp := (differentiable_PA_update p A z k).differentiableOn (s := strip a b)
      exact d1.mul ((((dfl.mul d2).mul (dx.mul (differentiableOn_const _))).sub
        ((d3.mul dx).mul (differentiableOn_const _))).sub ((d4.mul dp).mul (differentiableOn_const _)) |>.add
        ((d0.mul dp).mul (differentiableOn_const _)))
    · have d1 := ((gφ.2 z hzu z' hzu').2 k).2
      have dfl := ((gfl.2 z hzu z' hzu').2 k).2
      have d2 := ((g2.2 z hzu z' hzu').2 k).2
      have d3 := ((g1.2 z hzu z' hzu').2 k).2
      have d4 := ((g1'.2 z hzu z' hzu').2 k).2
      have d0 := ((g0.2 z hzu z' hzu').2 k).2
      have dx := (hXh' A').2.2.1 z' hz' k hk
      have dp := (differentiable_PA_update p' A' z' k).differentiableOn (s := strip a b)
      exact d1.mul ((((dfl.mul d2).mul ((differentiableOn_const _).mul dx)).sub
        ((d3.mul (differentiableOn_const _)).mul dp)).sub ((d4.mul (differentiableOn_const _)).mul dx) |>.add
        ((d0.mul (differentiableOn_const _)).mul dp))
  · intro z z' hz hz'
    have e1 := (hXh A).2.2.2 z hz
    have e2 := (hXh' ∅).2.2.2 z' hz'
    simp only [Finset.prod_empty, mul_one] at e2
    dsimp only
    rw [hF z z' hz hz', e1, e2]
    simp only [ProdEvalExp, Finset.prod_empty]
    ring
  · intro z _ z' hz'
    have e1 := (hXh' A').2.2.2 z' hz'
    have e2 := (hXh' ∅).2.2.2 z' hz'
    simp only [Finset.prod_empty, mul_one] at e2
    dsimp only
    rw [e1, e2]
    simp only [ProdEvalExp, Finset.prod_empty]
    ring

lemma prod_mono_exp {h : ℕ} (z : Fin h → ℂ) {C C' : ℝ} (hCC : C ≤ C') :
    ∏ k, (1 + ‖z k‖) ^ C ≤ ∏ k, (1 + ‖z k‖) ^ C' :=
  Finset.prod_le_prod₀ (fun k _ => Real.rpow_nonneg (by positivity) _)
    fun k _ => Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg (z k)]) hCC

lemma prod_nn {h : ℕ} (z : Fin h → ℂ) (C : ℝ) : 0 ≤ ∏ k, (1 + ‖z k‖) ^ C :=
  Finset.prod_nonneg fun k _ => Real.rpow_nonneg (by positivity) _

lemma good_mono {h : ℕ} {a b Bd Bd' C C' : ℝ} {H : (Fin h → ℂ) → (Fin h → ℂ) → ℂ} (g : Good a b Bd C H)
    (hBd : 0 ≤ Bd) (hle : Bd ≤ Bd') (hCC : C ≤ C') : Good a b Bd' C' H := by
  refine ⟨g.1, fun z hz z' hz' => ⟨(g.2 z hz z' hz').1.trans ?_, (g.2 z hz z' hz').2⟩⟩
  exact mul_le_mul (mul_le_mul hle (prod_mono_exp z hCC) (prod_nn z C) (hBd.trans hle)) (prod_mono_exp z' hCC)
    (prod_nn z' C) (mul_nonneg (hBd.trans hle) (prod_nn z C'))

lemma clears_mono {h : ℕ} {a b Bd Bd' C C' : ℝ} {P : ℂ[X]} {X : (Fin h → ℂ) → ℂ} (g : PolesClearedBy a b Bd C P X)
    (hBd : 0 ≤ Bd) (hle : Bd ≤ Bd') (hCC : C ≤ C') : PolesClearedBy a b Bd' C' P X := by
  refine ⟨fun w hw => (g.1 w hw).trans hle, fun A => ?_⟩
  obtain ⟨Xh, h1, h2, h3, h4⟩ := g.2 A
  exact ⟨Xh, h1, fun z hz => (h2 z hz).trans (mul_le_mul hle (prod_mono_exp z hCC) (prod_nn z C) (hBd.trans hle)),
    h3, h4⟩

lemma kb {K m T V U C Cm : ℝ} (hK : 0 < K) (hKm : K ≤ m) (hT : 1 ≤ T) (hV : 0 ≤ V) (hVU : V ≤ U) (hU : 1 ≤ U)
    (hC : 0 ≤ C) (hCm : C ≤ Cm) : K * T ^ C * V ^ C ≤ m * T ^ Cm * U ^ Cm := by
  have h1 : T ^ C ≤ T ^ Cm := Real.rpow_le_rpow_of_exponent_le hT hCm
  have h2 : V ^ C ≤ U ^ Cm := (Real.rpow_le_rpow hV hVU hC).trans (Real.rpow_le_rpow_of_exponent_le hU hCm)
  have h3 : 0 ≤ T ^ C := Real.rpow_nonneg (by linarith) _
  have h4 : 0 ≤ V ^ C := Real.rpow_nonneg hV _
  exact mul_le_mul (mul_le_mul hKm h1 h3 (hK.le.trans hKm)) h2 h4
    (mul_nonneg (hK.le.trans hKm) (Real.rpow_nonneg (by linarith) _))

lemma kb0 {K T U C : ℝ} (hK : 0 < K) (hT : 1 ≤ T) (hU : 0 ≤ U) : 0 ≤ K * T ^ C * U ^ C :=
  mul_nonneg (mul_nonneg hK.le (Real.rpow_nonneg (by linarith) _)) (Real.rpow_nonneg hU _)

end ArtinGaloisProofs.A6Joint
