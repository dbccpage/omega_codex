import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.KernelFactorisation

set_option linter.deprecated false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsBruhat hat power)
open Grand.Jacquet (RealMat realMat cellTest Fits)
open RamanujanBound.Change.Constant (Levi Rad levi radical blocks)
open scoped Classical ENNReal ComplexConjugate ContDiff Pointwise InnerProductSpace
namespace GeneralLinearForms.Arcs.ZetaIntegralContinuation
variable {E : Type} [Field E] [NumberField E] {r r' n : ℕ}

def Tame {X : Type} (F : ℂ → X → ℂ) : Prop := (∀ x, Differentiable ℂ (F · x)) ∧ ∀ A : ℝ, ∃ C : ℝ, ∀ s : ℂ, |s.re| ≤ A → ∀ x, ‖F s x‖ ≤ C

theorem Tame.add {X : Type} {F G : ℂ → X → ℂ} (hF : Tame F) (hG : Tame G) : Tame fun s x => F s x + G s x := by
  refine ⟨fun x => (hF.1 x).add (hG.1 x), fun A => ?_⟩
  obtain ⟨C, hC⟩ := hF.2 A
  obtain ⟨D, hD⟩ := hG.2 A
  exact ⟨C + D, fun s hs x => (norm_add_le _ _).trans (add_le_add (hC s hs x) (hD s hs x))⟩

theorem Tame.mul {X : Type} {F G : ℂ → X → ℂ} (hF : Tame F) (hG : Tame G) : Tame fun s x => F s x * G s x := by
  refine ⟨fun x => (hF.1 x).mul (hG.1 x), fun A => ?_⟩
  obtain ⟨C, hC⟩ := hF.2 A
  obtain ⟨D, hD⟩ := hG.2 A
  exact ⟨C * D, fun s hs x => (norm_mul _ _).trans_le (mul_le_mul (hC s hs x) (hD s hs x) (norm_nonneg _) ((norm_nonneg _).trans (hC s hs x)))⟩

theorem tame_const {X : Type} (c : ℂ) : Tame fun _ (_ : X) => c := ⟨fun _ => differentiable_const _, fun _ => ⟨‖c‖, fun _ _ _ => le_rfl⟩⟩

theorem tame_sum {X ι : Type} (S : Finset ι) {F : ι → ℂ → X → ℂ} (h : ∀ i, Tame (F i)) : Tame fun s x => ∑ i ∈ S, F i s x := by
  induction S using Finset.induction_on with
  | empty => simpa using tame_const 0
  | insert i S hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem tame_exp {X : Type} (t : ℝ) : Tame fun s (_ : X) => Complex.exp (s * t) := by
  refine ⟨fun _ => by fun_prop, fun A => ⟨Real.exp (A * |t|), fun s hs _ => ?_⟩⟩
  rw [Complex.norm_exp, Real.exp_le_exp, Complex.re_mul_ofReal]
  exact (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right hs (abs_nonneg _)))

theorem placeNormNegPow_eq_exp (v : Place E) (s : ℂ) : placeNormNegPow v s = Complex.exp (s * (-Real.log (pnorm v) : ℝ)) := by
  have h : (pnorm v : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans (one_lt_pnorm v)).ne'
  rw [placeNormNegPow, Complex.cpow_def_of_ne_zero h, ← Complex.natCast_log]
  congr 1; push_cast; ring

theorem tame_zpow {X : Type} (v : Place E) (c : ℂ) (e : ℤ) : Tame fun s (_ : X) => (c * placeNormNegPow v s) ^ e := by
  have : ∀ s, (c * placeNormNegPow v s) ^ e = c ^ e * Complex.exp (s * (e * -Real.log (pnorm v) : ℝ)) := fun s => by
    rw [mul_zpow, placeNormNegPow_eq_exp, ← Complex.exp_int_mul]
    congr 2; push_cast; ring
  simp only [this]
  exact (tame_const _).mul (tame_exp _)

theorem tame_integral {X Z : Type} [MeasurableSpace Z] {μ : Measure Z} {K : ℂ → X → Z → ℂ}
    (hm : ∀ s x, AEStronglyMeasurable (K s x) μ) (hd : ∀ x z, Differentiable ℂ (K · x z))
    (hb : ∀ A : ℝ, ∃ b, Integrable b μ ∧ ∀ᵐ z ∂μ, ∀ s : ℂ, |s.re| ≤ A → ∀ x, ‖K s x z‖ ≤ b z) : Tame fun s x => ∫ z, K s x z ∂μ := by
  refine ⟨fun x => Grand.Jacquet.differentiable_integral (K := fun z s => K s x z) fun s => ⟨fun w => hm w x, hd x, 1, one_pos, ?_⟩, fun A => ?_⟩
  · obtain ⟨b, hb, h⟩ := hb (|s.re| + 1)
    refine ⟨b, hb, h.mono fun z hz w hw => hz w ?_ x⟩
    have h1 : |(w - s).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (by simpa [dist_eq_norm] using (Metric.mem_ball.1 hw).le)
    have h2 := abs_add_le s.re (w - s).re
    simp only [Complex.sub_re, add_sub_cancel] at h1 h2
    linarith
  · obtain ⟨b, hb, h⟩ := hb A
    exact ⟨∫ z, b z ∂μ, fun s hs x => norm_integral_le_of_norm_le hb (h.mono fun z hz => hz s hs x)⟩

variable {α : Place E → Fin r → ℂ} {T : Finset (Place E)}

def IsFormInClass (α : Place E → Fin r → ℂ) (T : Finset (Place E)) (f : GA r E → ℂ) : Prop := InClass α f ∧ IsForm T α f

theorem IsFormInClass.continuous {f : GA r E → ℂ} (h : IsFormInClass α T f) : Continuous f := h.2.1.1

theorem cl_sum (hc : St_class E) {ι : Type} (S : Finset ι) (c : ι → ℂ) {F : ι → GA r E → ℂ} (h : ∀ i, IsFormInClass α T (F i)) :
    IsFormInClass α T fun g => ∑ i ∈ S, c i * F i g := by
  induction S using Finset.induction_on with
  | empty => exact hc.zero r α T
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact ⟨(hc.lin r α (c i) (F i) _).1 (h i).1 ih.1, (hc.lin r α (c i) (F i) _).2 T (h i).2 ih.2⟩

theorem isFormInClass_localZetaOperator (hc : St_class E) {v : Place E} {β g} (hl : IsLocal v α β g) {Ψ : Mv r v → ℂ} (hΨ : IsStep Ψ) (hv : v ∈ T) (X : ℂ)
    {f : GA r E → ℂ} (hf : IsFormInClass α T f) : IsFormInClass α T (yl β Ψ X f) := by
  obtain ⟨Y, hY, h⟩ := hl.kernel Ψ hΨ
  have : yl β Ψ X f = fun g => ∑ e ∈ Y.support, X ^ e * intAt fun x => Y e x * f (g * matrixAt v x) := funext fun g => h f X g hf.1
  rw [this]
  exact cl_sum hc _ _ fun e => ⟨(hc.loc r α v _ f (hY e) hf.1).1, (hc.loc r α v _ f (hY e) hf.1).2 T hv hf.2⟩

theorem tame_localZetaOperator (hh : St_haar E) {v : Place E} {β g} (hl : IsLocal v α β g) {Ψ : Mv r v → ℂ} (hΨ : IsStep Ψ) (c : ℂ)
    {F : ℂ → GA r E → ℂ} (hF : ∀ s, IsFormInClass α T (F s)) (ht : Tame F) : Tame fun s => yl β Ψ (c * placeNormNegPow v s) (F s) := by
  obtain ⟨Y, hY, h⟩ := hl.kernel Ψ hΨ
  have : (fun s => yl β Ψ (c * placeNormNegPow v s) (F s)) = fun s g => ∑ e ∈ Y.support, (c * placeNormNegPow v s) ^ e * ∫ x, Y e x * F s (g * matrixAt v x) ∂muAt r v := by
    funext s g
    rw [h _ _ g (hF s).1]
    simp only [Finsupp.sum, hh.int]
  rw [this]
  have := (hh.haar r v).1
  refine tame_sum _ fun e => (tame_zpow v c e).mul (tame_integral (fun s x => ?_) (fun x z => (ht.1 _).const_mul _) fun A => ?_)
  · exact ((hY e).1.continuous.mul ((hF s).continuous.comp (continuous_const.mul continuous_matrixAt))).aestronglyMeasurable
  · obtain ⟨C, hC⟩ := ht.2 A
    refine ⟨fun z => ‖Y e z‖ * C, ((hY e).1.continuous.integrable_of_hasCompactSupport (hY e).2).norm.mul_const C, .of_forall fun z s hs x => ?_⟩
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC s hs _) (norm_nonneg _)

theorem tame_zInf {φ : RealMat r r E → ℂ} (hφ : Bump φ) {F : ℂ → GA r E → ℂ} (hF : ∀ s, Continuous (F s)) (ht : Tame F) :
    Tame fun s => zInf φ s (F s) := by
  obtain ⟨Ω, hΩ, hs⟩ := exists_compact hφ
  have hc : Continuous fun x : GA r E => φ (realMat x.1) := hφ.1.continuous.comp (continuous_realMat.comp Units.continuous_val)
  refine tame_integral (fun s x => ?_) (fun x z => ?_) fun A => ?_
  · exact ((hc.mul (Grand.Edge.continuous_power _)).mul
      ((hF s).comp (continuous_const.mul (Spectrum.continuous_archGL.comp continuous_compArch)))).aestronglyMeasurable
  · exact (((Grand.Jacquet.differentiable_power z).comp (differentiable_id.add_const _)).const_mul _).mul (ht.1 _)
  · obtain ⟨C, hC⟩ := ht.2 A
    have hb : Continuous fun x : GA r E => ‖φ (realMat x.1)‖ * Real.exp ((A + |(((r : ℂ) - 1) / 2).re|) * |detPos x|) * C :=
      (hc.norm.mul (Real.continuous_exp.comp (continuous_const.mul continuous_detPos.abs))).mul continuous_const
    refine ⟨_, IntegrableOn.of_forall_diff_eq_zero (hb.continuousOn.integrableOn_compact hΩ) isOpen_unitsOff.measurableSet fun x hx => ?_,
      .of_forall fun z s hs x => ?_⟩
    · have : φ (realMat x.1) = 0 := image_eq_zero_of_notMem_tsupport fun h => hx.2 (hs x hx.1 h)
      simp [this]
    · rw [norm_mul, norm_mul, Grand.Edge.norm_power]
      refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)) (hC s hs _) (norm_nonneg _) (by positivity)
      refine (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)))
      rw [abs_neg, Complex.add_re]
      exact (abs_add_le _ _).trans (by linarith)

section
variable (β : Place E → Multiset ℂ) (a : ℕ → Place E → ℂ) (φ : RealMat r r E → ℂ) (ξ : ℕ → Mat r r E)
def fold (c : Place E → ℂ) (ξ : Mat r r E) (s : ℂ) (l : List (Place E)) (f : GA r E → ℂ) : GA r E → ℂ :=
  l.foldr (fun v => yl (β v) (truncatedLocalMatrixCharacter v ξ) (c v * placeNormNegPow v s)) f
def partialZetaOperator (T : Finset (Place E)) (i : ℕ) (s : ℂ) (f : GA r E → ℂ) : GA r E → ℂ := zInf (archMatrixCharacterTwist φ (ξ i)) s (fold β (a i) (ξ i) s T.toList f)
def iteratedOperator (T : Finset (Place E)) (s : ℂ) : ℕ → (GA r E → ℂ) → GA r E → ℂ
  | 0, f => f
  | i + 1, f => iteratedOperator T s i (partialZetaOperator β a φ ξ T i s f)
end

variable {β : Place E → Multiset ℂ} {g : Place E → ℂ → ℂ} {a : ℕ → Place E → ℂ} {φ : RealMat r r E → ℂ} {ξ : ℕ → Mat r r E}

theorem cl_fold (hc : St_class E) (hl : ∀ v, IsLocal v α (β v) (g v)) (c : Place E → ℂ) (ξ : Mat r r E) (s : ℂ) {f : GA r E → ℂ} (hf : IsFormInClass α T f) :
    ∀ l : List (Place E), (∀ v ∈ l, v ∈ T) → IsFormInClass α T (fold β c ξ s l f)
  | [], _ => hf
  | v :: l, h => isFormInClass_localZetaOperator hc (hl v) (step_truncatedLocalMatrixCharacter v ξ) (h v (by simp)) _ (cl_fold hc hl c ξ s hf l fun w hw => h w (by simp [hw]))

theorem tame_fold (hh : St_haar E) (hc : St_class E) (hl : ∀ v, IsLocal v α (β v) (g v)) (c : Place E → ℂ) (ξ : Mat r r E)
    {F : ℂ → GA r E → ℂ} (hF : ∀ s, IsFormInClass α T (F s)) (ht : Tame F) :
    ∀ l : List (Place E), (∀ v ∈ l, v ∈ T) → Tame fun s => fold β c ξ s l (F s)
  | [], _ => ht
  | v :: l, h => tame_localZetaOperator hh (hl v) (step_truncatedLocalMatrixCharacter v ξ) (c v) (fun s => cl_fold hc hl c ξ s (hF s) l fun w hw => h w (by simp [hw]))
      (tame_fold hh hc hl c ξ hF ht l fun w hw => h w (by simp [hw]))

theorem isFormInClass_partialZetaOperator (hc : St_class E) (hl : ∀ v, IsLocal v α (β v) (g v)) (hφ : Bump φ) (i : ℕ) (s : ℂ) {f : GA r E → ℂ} (hf : IsFormInClass α T f) :
    IsFormInClass α T (partialZetaOperator β a φ ξ T i s f) := by
  have h := cl_fold hc hl (a i) (ξ i) s hf T.toList (by simp)
  exact ⟨(hc.inf r α _ s _ (bump_archMatrixCharacter hφ _) h.1).1, (hc.inf r α _ s _ (bump_archMatrixCharacter hφ _) h.1).2 T h.2⟩

theorem tame_iteratedOperator (hh : St_haar E) (hc : St_class E) (hl : ∀ v, IsLocal v α (β v) (g v)) (hφ : Bump φ) (i : ℕ) :
    ∀ F : ℂ → GA r E → ℂ, (∀ s, IsFormInClass α T (F s)) → Tame F → Tame fun s => iteratedOperator β a φ ξ T s i (F s) := by
  induction i with
  | zero => exact fun F _ h => h
  | succ i ih =>
    exact fun F hF ht => ih _ (fun s => isFormInClass_partialZetaOperator hc hl hφ i s (hF s)) (tame_zInf (bump_archMatrixCharacter hφ _)
      (fun s => (cl_fold hc hl (a i) (ξ i) s (hF s) T.toList (by simp)).continuous) (tame_fold hh hc hl _ _ hF ht _ (by simp)))

theorem ops_smul (w c : ℂ) (i : ℕ) : ∀ f, ops a φ w ξ i (c • f) = c • ops a φ w ξ i f := by
  induction i with
  | zero => exact fun f => rfl
  | succ i ih =>
    intro f
    have : act (ker (a i) φ w (ξ i)) (c • f) = c • act (ker (a i) φ w (ξ i)) f := by
      funext x
      simp only [act, Pi.smul_apply, smul_eq_mul]
      rw [← integral_const_mul]
      congr 1; funext y; ring
    simp only [ops, this, ih]

end GeneralLinearForms.Arcs.ZetaIntegralContinuation
