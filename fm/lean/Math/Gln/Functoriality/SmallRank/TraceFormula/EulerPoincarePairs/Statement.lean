import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.AdelicGeneralLinearGroup
section
open scoped ComplexConjugate Classical
open MeasureTheory Filter Matrix Complex
open SimpleTraceFormula (cv adj TwistedOrbitalIntegral₂ ElementCentralizer)
noncomputable section
namespace QuaternionJacquetLanglands
abbrev RealGL2 : Type := GL (Fin 2) ℝ
scoped instance (priority := high) mGR : MeasurableSpace RealGL2 := borel _
def pp (g : RealGL2) : ℂ := ((g.val 0 0 + g.val 1 1 : ℝ) + (g.val 0 1 - g.val 1 0 : ℝ) * I) / 2
def qq (g : RealGL2) : ℂ := ((g.val 0 0 - g.val 1 1 : ℝ) + (g.val 0 1 + g.val 1 0 : ℝ) * I) / 2
def ls (g : RealGL2) : ℝ := Real.log g.val.det
def uu (g : RealGL2) : ℝ := ‖qq g‖ ^ 2 / g.val.det
def rot (θ : ℝ) : RealGL2 := GeneralLinearGroup.mkOfDetNeZero !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ] (by
  rw [det_fin_two_of]; nlinarith [Real.sin_sq_add_cos_sq θ])
def nx (x : ℝ) : RealGL2 := GeneralLinearGroup.mkOfDetNeZero !![1, x; 0, 1] (by simp [det_fin_two_of])
def dg (s r : ℝ) : RealGL2 := GeneralLinearGroup.mkOfDetNeZero !![Real.exp (s / 2 + r), 0; 0, Real.exp (s / 2 - r)] (by
  simp [det_fin_two_of])
def eta : RealGL2 := GeneralLinearGroup.mkOfDetNeZero !![1, 0; 0, -1] (by simp [det_fin_two_of])
def IsContinuousCompactSupport₈ {X : Type} [TopologicalSpace X] (f : X → ℂ) : Prop := Continuous f ∧ HasCompactSupport f
def Wt {H : Type} [Group H] (j : RealGL2 →* H) (m : ℤ) (ψ : H → ℂ) : Prop :=
  ∀ g θ, ψ (g * j (rot θ)) = cexp (m * θ * I) * ψ g
structure HasWeightType₂ (m k : ℤ) (f : RealGL2 → ℂ) : Prop where
  cc : IsContinuousCompactSupport₈ f
  neg : ∀ g : RealGL2, g.val.det < 0 → f g = 0
  wt : ∀ a b g, f (rot a * g * rot b) = cexp (-((m * a + k * b) * I)) * f g
def kw (b : Bool) : ℤ := if b then 2 else 0
def tl (G : ℝ × ℝ → ℂ) (s u : ℝ) : ℂ := ∫ t in Set.Ioi u, G (s, t)
def fG (G : ℝ × ℝ → ℂ) (b : Bool) (g : RealGL2) : ℂ := if 0 < g.val.det then
  (if b then (G (ls g, uu g) + tl G (ls g) (uu g) / (1 + uu g)) * (conj (pp g) ^ 2 / (‖pp g‖ ^ 2 : ℝ))
    else G (ls g, uu g)) else 0
def IsPair (f : Bool → RealGL2 → ℂ) : Prop := ∃ G, IsContinuousCompactSupport₈ G ∧ ∀ b, f b = fG G b
def SmP (f : Bool → RealGL2 → ℂ) : Prop := ∃ G, ContDiff ℝ (⊤ : ℕ∞) G ∧ HasCompactSupport G ∧ ∀ b, f b = fG G b
def AbelTransform₂ (f : RealGL2 → ℂ) (s r : ℝ) : ℂ := Real.exp r * ∫ x : ℝ, f (dg s r * nx x)
def mass (f : RealGL2 → ℂ) (s : ℝ) : ℂ := ∫ r : ℝ, Real.cosh r * AbelTransform₂ f s r
def Pol (μ : Measure RealGL2) (κ : ℝ) : Prop := ∀ F : ℝ × ℝ → ℂ, IsContinuousCompactSupport₈ F →
  ∫ g, (if 0 < g.val.det then F (ls g, uu g) else 0) ∂μ = κ * ∫ s : ℝ, ∫ u in Set.Ioi (0 : ℝ), F (s, u)
def dS {H : Type} [Group H] (j : RealGL2 →* H) (ε : ℂ) (ψ : H → ℂ) (g : H) : ℂ :=
  (AutomorphicRepresentationsGL.lieDerivativeAlong j !![1, 0; 0, -1] ψ g + ε * I * AutomorphicRepresentationsGL.lieDerivativeAlong j !![0, 1; 1, 0] ψ g) / 2
def leftLieDerivative (X : Matrix (Fin 2) (Fin 2) ℝ) (f : RealGL2 → ℂ) (g : RealGL2) : ℂ := deriv (fun t : ℝ => f (AutomorphicRepresentationsGL.matrixExpGL X (-t) * g)) 0
def dL (ε : ℂ) (f : RealGL2 → ℂ) (g : RealGL2) : ℂ := (leftLieDerivative !![1, 0; 0, -1] f g + ε * I * leftLieDerivative !![0, 1; 1, 0] f g) / 2
def Dif {H : Type} [Group H] (j : RealGL2 →* H) (ψ : H → ℂ) : Prop :=
  ∀ X g, DifferentiableAt ℝ (fun t : ℝ => ψ (g * j (AutomorphicRepresentationsGL.matrixExpGL X t))) 0
def ForAllHaarMeasures (P : Measure RealGL2 → Prop) : Prop := ∀ μ : Measure RealGL2, μ.IsHaarMeasure → P μ
def RealGL2BasicProperties : Prop := SimpleTraceFormula.LG RealGL2 ∧ (∀ μ : Measure RealGL2, μ.IsHaarMeasure → SimpleTraceFormula.IsTwoSidedHaarMeasure μ) ∧
  (∀ g : RealGL2, ∃ (e : Bool) (x s r θ : ℝ), g = (if e then eta else 1) * nx x * dg s r * rot θ) ∧
  (∀ G, IsContinuousCompactSupport₈ G → ∀ b, HasWeightType₂ (kw b) (kw b) (fG G b)) ∧ (∀ f, SmP f → IsPair f ∧ ∀ b, AutomorphicRepresentationsGL.SmoothG (f b)) ∧
  (∀ f, IsPair f → IsPair fun b => adj (f b)) ∧ (∀ f, SmP f → SmP fun b => adj (f b)) ∧
  (∀ f s₀, IsPair f → IsPair fun b g => f b (dg s₀ 0 * g)) ∧
  (∀ f m k, HasWeightType₂ m k f → HasWeightType₂ k m (adj f) ∧ IsContinuousCompactSupport₈ fun x : ℝ × ℝ => AbelTransform₂ f x.1 x.2) ∧
  ∀ μ : Measure RealGL2, μ.IsHaarMeasure → ∀ f f' m k l, HasWeightType₂ m k f → HasWeightType₂ k l f' → HasWeightType₂ m l (cv μ f f')
def PolarIntegration : Prop := ForAllHaarMeasures fun μ => ∃ κ, 0 < κ ∧ Pol μ κ
def IwasawaIntegration : Prop := ForAllHaarMeasures fun μ => ∃ c : ℝ, 0 < c ∧ ∀ (k : ℤ) (f ψ : RealGL2 → ℂ), Even k → HasWeightType₂ k k f → Continuous ψ →
  (∀ x g, ψ (nx x * g) = ψ g) → Wt (MonoidHom.id _) k ψ →
  ∫ g, f g * ψ g ∂μ = c * ∫ s : ℝ, ∫ r : ℝ, AbelTransform₂ f s r * Real.exp (-r) * ψ (dg s r)
def AbelTransformEquality : Prop := ∀ G, IsContinuousCompactSupport₈ G → (∀ s r, AbelTransform₂ (fG G true) s r = AbelTransform₂ (fG G false) s r) ∧
  (∀ s r, AbelTransform₂ (fG G false) s (-r) = AbelTransform₂ (fG G false) s r) ∧ ∀ s, mass (fG G false) s = 2 * Real.pi * tl G s 0
def AbelInjectivity : Prop := (∀ b f f', HasWeightType₂ (kw b) (kw b) f → HasWeightType₂ (kw b) (kw b) f' → AbelTransform₂ f = AbelTransform₂ f' → f = f') ∧
  ∀ f : Bool → RealGL2 → ℂ, (∀ b, HasWeightType₂ (kw b) (kw b) (f b)) → AbelTransform₂ (f true) = AbelTransform₂ (f false) → IsPair f
def AbelSurjectivity : Prop := ∀ (β g : ℝ → ℝ) (δ : ℝ), ContDiff ℝ (⊤ : ℕ∞) β → HasCompactSupport β → ContDiff ℝ (⊤ : ℕ∞) g →
  HasCompactSupport g → (∀ r, g (-r) = g r) → 0 < δ → (∀ r, |r| < δ → g r = 0) →
  ∃ f, SmP f ∧ ∀ b s r, AbelTransform₂ (f b) s r = β s * g r
def AbelMultiplicativity : Prop := ForAllHaarMeasures fun μ => ∀ κ, Pol μ κ → ∀ b f f', HasWeightType₂ (kw b) (kw b) f → HasWeightType₂ (kw b) (kw b) f' →
  cv μ f f' = cv μ f' f ∧ (∀ s r, AbelTransform₂ (cv μ f f') s r =
    κ / (2 * Real.pi) * ∫ s' : ℝ, ∫ r' : ℝ, AbelTransform₂ f s' r' * AbelTransform₂ f' (s - s') (r - r')) ∧
  ∫ s, mass (cv μ f f') s = κ / (2 * Real.pi) * (∫ s, mass f s) * ∫ s, mass f' s
def PairConvolutionClosed : Prop := ForAllHaarMeasures fun μ => ∀ f f', IsPair f → IsPair f' → IsPair fun b => cv μ (f b) (f' b)
def EllipticOrbitalIntegrals₂ : Prop := ForAllHaarMeasures fun μ => ∀ κ, Pol μ κ → ∀ (γ : RealGL2) (ν : Measure (ElementCentralizer γ)) (c : NNReal), Irreducible γ.val.charpoly →
  ν.IsHaarMeasure → ν.map (fun t => ls t.1) = c • (volume : Measure ℝ) → ∀ f, IsPair f →
  c * TwistedOrbitalIntegral₂ (ElementCentralizer γ).subtype ν μ id γ (f true - f false) = -(κ / (2 * Real.pi)) * mass (f false) (ls γ)
def HyperbolicOrbitalIntegrals : Prop := ForAllHaarMeasures fun μ => ∀ (γ : RealGL2) (ν : Measure (ElementCentralizer γ)), γ.val.charpoly.Separable → ¬ Irreducible γ.val.charpoly →
  ν.IsHaarMeasure → ∀ f, IsPair f → TwistedOrbitalIntegral₂ (ElementCentralizer γ).subtype ν μ id γ (f true - f false) = 0
def WeightTwoKilledByLowering : Prop := ∀ Φ : RealGL2 → ℂ, AutomorphicRepresentationsGL.SmoothG Φ → Wt (MonoidHom.id _) 2 Φ → (∀ s g, Φ (dg s 0 * g) = Φ g) →
  (∀ g : RealGL2, 0 < g.val.det → dS (MonoidHom.id _) (-1) Φ g = 0) →
  (∀ μ κ, μ.IsHaarMeasure → Pol μ κ → ∀ f, IsPair f →
    ∫ g, f true g * Φ g ∂μ = κ / (2 * Real.pi) * (∫ s, mass (f false) s) * Φ 1) ∧
  ∀ m : ℤ, (∀ θ g, Φ (rot θ * g) = cexp (m * θ * I) * Φ g) →
    (m = 2 → Φ 1 = 0 → ∀ g : RealGL2, 0 < g.val.det → Φ g = 0) ∧ (m = -2 → ∀ g : RealGL2, 0 < g.val.det → Φ g = 0)
def ChainRelation : Prop := ∀ f, SmP f → HasWeightType₂ 2 0 (dL 1 (f false)) ∧ dL 1 (f false) = -dS (MonoidHom.id _) 1 (f true) ∧
  adj (dL 1 (f false)) = -dL (-1) (adj (f true)) ∧ ∀ g, dL (-1) (f false) g = dL 1 (f false) (eta * g * eta)
def ChainRelationConvolution : Prop := ForAllHaarMeasures fun μ => ∀ ε t, SmP ε → SmP t →
  cv μ (t true) (dL 1 (ε false)) = cv μ (dL 1 (ε false)) (t false) ∧
  cv μ (adj (dL 1 (ε false))) (dL 1 (ε false)) = cv μ (adj (dL (-1) (ε false))) (dL (-1) (ε false))
def ConvolutionDerivative : Prop := ForAllHaarMeasures fun μ => ∀ f ψ : RealGL2 → ℂ, AutomorphicRepresentationsGL.SmoothG f → HasCompactSupport f → Continuous ψ →
  AutomorphicRepresentationsGL.SmoothG (fun x => ∫ g, f g * ψ (x * g) ∂μ) ∧ ∀ X x, IsContinuousCompactSupport₈ (leftLieDerivative X f) ∧ AutomorphicRepresentationsGL.SmoothG (leftLieDerivative X f) ∧
    AutomorphicRepresentationsGL.lieDerivativeAlong (MonoidHom.id _) X (fun x => ∫ g, f g * ψ (x * g) ∂μ) x = ∫ g, leftLieDerivative X f g * ψ (x * g) ∂μ
def UnipotentInvariance : Prop := ∀ Φ : RealGL2 → ℂ, AutomorphicRepresentationsGL.SmoothG Φ → Wt (MonoidHom.id _) 0 Φ → dS (MonoidHom.id _) 1 Φ = 0 →
  dS (MonoidHom.id _) (-1) Φ = 0 → ∀ g h : RealGL2, h.val.det = 1 → Φ (g * h) = Φ g
end QuaternionJacquetLanglands
end
end
section
open scoped ComplexConjugate Classical
open MeasureTheory Filter Matrix Complex
noncomputable section
namespace QuaternionJacquetLanglands.A1
theorem det_eq (g : RealGL2) : g.val.det = g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 := det_fin_two _
theorem det_ne (g : RealGL2) : g.val.det ≠ 0 := by
  have := (Matrix.isUnits_det_units g); exact this.ne_zero
theorem mul_ent (g h : RealGL2) (i j : Fin 2) : (g * h).val i j = g.val i 0 * h.val 0 j + g.val i 1 * h.val 1 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]
theorem det_mul' (g h : RealGL2) : (g * h).val.det = g.val.det * h.val.det := by
  simp [Matrix.det_mul]
theorem det_inv' (g : RealGL2) : (g⁻¹).val.det = (g.val.det)⁻¹ := by
  have h := det_mul' g g⁻¹
  rw [mul_inv_cancel] at h
  have h1 : (1 : RealGL2).val.det = 1 := by simp
  rw [h1] at h
  exact eq_inv_of_mul_eq_one_right h.symm
theorem rot_val (t : ℝ) : (rot t).val = !![Real.cos t, Real.sin t; -Real.sin t, Real.cos t] := rfl
theorem val_upperUnipotent (x : ℝ) : (nx x).val = !![1, x; 0, 1] := rfl
theorem val_diagonalExp (s r : ℝ) : (dg s r).val = !![Real.exp (s / 2 + r), 0; 0, Real.exp (s / 2 - r)] := rfl
theorem eta_val : eta.val = !![1, 0; 0, -1] := rfl
theorem rot_zero : rot 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rot_val]
theorem rot_add (a b : ℝ) : rot (a + b) = rot a * rot b := by
  ext i j; rw [mul_ent]
  fin_cases i <;> fin_cases j <;> simp [rot_val, Real.cos_add, Real.sin_add] <;> ring
theorem rot_neg (a : ℝ) : rot (-a) = (rot a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← rot_add, neg_add_cancel, rot_zero])
theorem det_rot (t : ℝ) : (rot t).val.det = 1 := by
  rw [rot_val, det_fin_two_of]; nlinarith [Real.sin_sq_add_cos_sq t]
theorem det_upperUnipotent (x : ℝ) : (nx x).val.det = 1 := by rw [val_upperUnipotent, det_fin_two_of]; ring
theorem det_diagonalExp (s r : ℝ) : (dg s r).val.det = Real.exp s := by
  rw [val_diagonalExp, det_fin_two_of, mul_zero, sub_zero, ← Real.exp_add]; congr 1; ring
theorem det_eta : eta.val.det = -1 := by rw [eta_val, det_fin_two_of]; ring
theorem inv_00 (g : RealGL2) : (g⁻¹).val 0 0 = g.val 1 1 / g.val.det := by
  rw [Matrix.coe_units_inv, Matrix.inv_def, adjugate_fin_two]; simp [Ring.inverse_eq_inv']; field_simp
theorem inv_01 (g : RealGL2) : (g⁻¹).val 0 1 = -g.val 0 1 / g.val.det := by
  rw [Matrix.coe_units_inv, Matrix.inv_def, adjugate_fin_two]; simp [Ring.inverse_eq_inv']; field_simp
theorem inv_10 (g : RealGL2) : (g⁻¹).val 1 0 = -g.val 1 0 / g.val.det := by
  rw [Matrix.coe_units_inv, Matrix.inv_def, adjugate_fin_two]; simp [Ring.inverse_eq_inv']; field_simp
theorem inv_11 (g : RealGL2) : (g⁻¹).val 1 1 = g.val 0 0 / g.val.det := by
  rw [Matrix.coe_units_inv, Matrix.inv_def, adjugate_fin_two]; simp [Ring.inverse_eq_inv']; field_simp
theorem re_linearPart (g : RealGL2) : (pp g).re = (g.val 0 0 + g.val 1 1) / 2 := by simp [pp]
theorem im_linearPart (g : RealGL2) : (pp g).im = (g.val 0 1 - g.val 1 0) / 2 := by simp [pp]
theorem re_antilinearPart (g : RealGL2) : (qq g).re = (g.val 0 0 - g.val 1 1) / 2 := by simp [qq]
theorem im_antilinearPart (g : RealGL2) : (qq g).im = (g.val 0 1 + g.val 1 0) / 2 := by simp [qq]
theorem nsq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring
theorem det_eq_norm_linearPart_sq_sub (g : RealGL2) : g.val.det = ‖pp g‖ ^ 2 - ‖qq g‖ ^ 2 := by
  rw [nsq, nsq, re_linearPart, im_linearPart, re_antilinearPart, im_antilinearPart, det_eq]; ring
theorem radialCoord_nonneg {g : RealGL2} (h : 0 < g.val.det) : 0 ≤ uu g := div_nonneg (by positivity) h.le
theorem norm_linearPart_sq_eq {g : RealGL2} (h : 0 < g.val.det) : ‖pp g‖ ^ 2 = (1 + uu g) * g.val.det := by
  rw [uu, add_mul, one_mul, div_mul_cancel₀ _ h.ne', det_eq_norm_linearPart_sq_sub]; ring
theorem norm_linearPart_sq_pos {g : RealGL2} (h : 0 < g.val.det) : 0 < ‖pp g‖ ^ 2 := by
  rw [norm_linearPart_sq_eq h]; have := radialCoord_nonneg h; positivity
theorem linearPart_ne_zero {g : RealGL2} (h : 0 < g.val.det) : pp g ≠ 0 := by
  intro e; have := norm_linearPart_sq_pos h; rw [e] at this; simp at this
theorem cexp_I (t : ℝ) : cexp (t * I) = (Real.cos t : ℂ) + (Real.sin t : ℂ) * I := by
  rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
theorem pp_mul_rot_eq_cexp_mul (g : RealGL2) (t : ℝ) : pp (g * rot t) = cexp (t * I) * pp g := by
  apply Complex.ext
  · rw [re_linearPart, cexp_I, Complex.mul_re, re_linearPart, im_linearPart, mul_ent, mul_ent]
    simp [rot_val, Complex.cos_ofReal_re, Complex.sin_ofReal_re]; ring
  · rw [im_linearPart, cexp_I, Complex.mul_im, re_linearPart, im_linearPart, mul_ent, mul_ent]
    simp [rot_val, Complex.cos_ofReal_re, Complex.sin_ofReal_re]; ring
theorem pp_rot_mul_eq_cexp_mul (g : RealGL2) (t : ℝ) : pp (rot t * g) = cexp (t * I) * pp g := by
  apply Complex.ext
  · rw [re_linearPart, cexp_I, Complex.mul_re, re_linearPart, im_linearPart, mul_ent, mul_ent]
    simp [rot_val, Complex.cos_ofReal_re, Complex.sin_ofReal_re]; ring
  · rw [im_linearPart, cexp_I, Complex.mul_im, re_linearPart, im_linearPart, mul_ent, mul_ent]
    simp [rot_val, Complex.cos_ofReal_re, Complex.sin_ofReal_re]; ring
theorem qq_mul_rot_eq_cexp_mul (g : RealGL2) (t : ℝ) : qq (g * rot t) = cexp (t * I) * qq g := by
  apply Complex.ext
  · rw [re_antilinearPart, cexp_I, Complex.mul_re, re_antilinearPart, im_antilinearPart, mul_ent, mul_ent]
    simp [rot_val, Complex.cos_ofReal_re, Complex.sin_ofReal_re]; ring
  · rw [im_antilinearPart, cexp_I, Complex.mul_im, re_antilinearPart, im_antilinearPart, mul_ent, mul_ent]
    simp [rot_val, Complex.cos_ofReal_re, Complex.sin_ofReal_re]; ring
theorem qq_rot_mul_eq_cexp_neg_mul (g : RealGL2) (t : ℝ) : qq (rot t * g) = cexp (-(t * I)) * qq g := by
  have : cexp (-(t * I)) = (Real.cos t : ℂ) - (Real.sin t : ℂ) * I := by
    rw [show -(t * I) = ((-t : ℝ) : ℂ) * I by push_cast; ring, cexp_I, Real.cos_neg, Real.sin_neg]; push_cast; ring
  rw [this]
  apply Complex.ext
  · rw [re_antilinearPart, Complex.mul_re, re_antilinearPart, im_antilinearPart, mul_ent, mul_ent]
    simp [rot_val, Complex.cos_ofReal_re, Complex.sin_ofReal_re]; ring
  · rw [im_antilinearPart, Complex.mul_im, re_antilinearPart, im_antilinearPart, mul_ent, mul_ent]
    simp [rot_val, Complex.cos_ofReal_re, Complex.sin_ofReal_re]; ring
theorem norm_cexp_mul_I (t : ℝ) : ‖cexp (t * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I t
theorem nexp' (t : ℝ) : ‖cexp (-(t * I))‖ = 1 := by
  rw [show -(t * I) = ((-t : ℝ) : ℂ) * I by push_cast; ring]; exact norm_cexp_mul_I _
theorem det_rot_mul_mul_rot (a b : ℝ) (g : RealGL2) : (rot a * g * rot b).val.det = g.val.det := by
  rw [det_mul', det_mul', det_rot, det_rot]; ring
theorem ls_rot_mul_rot (a b : ℝ) (g : RealGL2) : ls (rot a * g * rot b) = ls g := by rw [ls, ls, det_rot_mul_mul_rot]
theorem uu_rot_mul_rot (a b : ℝ) (g : RealGL2) : uu (rot a * g * rot b) = uu g := by
  rw [uu, uu, det_rot_mul_mul_rot, qq_mul_rot_eq_cexp_mul, qq_rot_mul_eq_cexp_neg_mul, norm_mul, norm_mul, norm_cexp_mul_I, nexp', one_mul, one_mul]
theorem pp_rot_mul_rot (a b : ℝ) (g : RealGL2) : pp (rot a * g * rot b) = cexp (a * I) * cexp (b * I) * pp g := by
  rw [pp_mul_rot_eq_cexp_mul, pp_rot_mul_eq_cexp_mul]; ring
theorem norm_pp_rot_mul_rot (a b : ℝ) (g : RealGL2) : ‖pp (rot a * g * rot b)‖ = ‖pp g‖ := by
  rw [pp_rot_mul_rot, norm_mul, norm_mul, norm_cexp_mul_I, norm_cexp_mul_I, one_mul, one_mul]
theorem linearPart_inv (g : RealGL2) : pp g⁻¹ = conj (pp g) / (g.val.det : ℂ) := by
  have hd : (g.val.det : ℂ) ≠ 0 := by exact_mod_cast det_ne g
  have hd' := det_ne g
  rw [eq_div_iff hd]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, mul_zero, sub_zero, re_linearPart, im_linearPart,
      inv_00, inv_01, inv_10, inv_11]
    field_simp; ring
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_im, mul_zero, add_zero, re_linearPart, im_linearPart,
      inv_00, inv_01, inv_10, inv_11]
    field_simp; ring
theorem antilinear_coeff_inv (g : RealGL2) : qq g⁻¹ = -qq g / (g.val.det : ℂ) := by
  have hd : (g.val.det : ℂ) ≠ 0 := by exact_mod_cast det_ne g
  have hd' := det_ne g
  rw [eq_div_iff hd]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, mul_zero, sub_zero, re_antilinearPart, im_antilinearPart,
      inv_00, inv_01, inv_10, inv_11]
    field_simp; ring
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_im, mul_zero, add_zero, re_antilinearPart, im_antilinearPart,
      inv_00, inv_01, inv_10, inv_11]
    field_simp; ring
theorem radialCoord_inv (g : RealGL2) : uu g⁻¹ = uu g := by
  have hd' := det_ne g
  rw [uu, uu, antilinear_coeff_inv, det_inv', norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]
  field_simp
theorem ls_inv_of_det_pos {g : RealGL2} (h : 0 < g.val.det) : ls g⁻¹ = -ls g := by
  rw [ls, ls, det_inv', Real.log_inv]
theorem dg0_val (s : ℝ) : (dg s 0).val = !![Real.exp (s / 2), 0; 0, Real.exp (s / 2)] := by
  rw [val_diagonalExp]; simp
theorem dg0_mul_ent (s : ℝ) (g : RealGL2) (i j : Fin 2) : (dg s 0 * g).val i j = Real.exp (s / 2) * g.val i j := by
  rw [mul_ent, dg0_val]; fin_cases i <;> simp
theorem pp_dg_mul (s : ℝ) (g : RealGL2) : pp (dg s 0 * g) = (Real.exp (s / 2) : ℝ) * pp g := by
  apply Complex.ext
  · rw [re_linearPart, Complex.re_ofReal_mul, re_linearPart, dg0_mul_ent, dg0_mul_ent]; ring
  · rw [im_linearPart, Complex.im_ofReal_mul, im_linearPart, dg0_mul_ent, dg0_mul_ent]; ring
theorem qq_dg_mul (s : ℝ) (g : RealGL2) : qq (dg s 0 * g) = (Real.exp (s / 2) : ℝ) * qq g := by
  apply Complex.ext
  · rw [re_antilinearPart, Complex.re_ofReal_mul, re_antilinearPart, dg0_mul_ent, dg0_mul_ent]; ring
  · rw [im_antilinearPart, Complex.im_ofReal_mul, im_antilinearPart, dg0_mul_ent, dg0_mul_ent]; ring
theorem det_scalarExp_mul (s : ℝ) (g : RealGL2) : (dg s 0 * g).val.det = Real.exp s * g.val.det := by rw [det_mul', det_diagonalExp]
theorem logDet_scalarExp_mul {g : RealGL2} (s : ℝ) (h : 0 < g.val.det) : ls (dg s 0 * g) = s + ls g := by
  rw [ls, ls, det_scalarExp_mul, Real.log_mul (Real.exp_pos s).ne' h.ne', Real.log_exp]
theorem radialCoord_scalarExp_mul (s : ℝ) (g : RealGL2) : uu (dg s 0 * g) = uu g := by
  have hd' := det_ne g
  have e : Real.exp (s / 2) ^ 2 = Real.exp s := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [uu, uu, qq_dg_mul, det_scalarExp_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, e,
    mul_div_mul_left _ _ (Real.exp_pos s).ne']
end QuaternionJacquetLanglands.A1
end
end
section
open scoped ComplexConjugate Classical Topology
open MeasureTheory Filter Matrix Complex Topology
noncomputable section
namespace QuaternionJacquetLanglands.A1
abbrev M2 : Type := Matrix (Fin 2) (Fin 2) ℝ
theorem ind : IsInducing (fun g : RealGL2 => g.val) := by
  let f : RealGL2 → {M : M2 // M.det ≠ 0} := fun g => ⟨g.val, det_ne g⟩
  let e : {M : M2 // M.det ≠ 0} → M2 × M2ᵐᵒᵖ := fun M => (M.1, MulOpposite.op (M.1)⁻¹)
  have cf : Continuous f := Continuous.subtype_mk Units.continuous_val _
  have cd : Continuous fun M : {M : M2 // M.det ≠ 0} => (M.1.det)⁻¹ :=
    (Continuous.matrix_det continuous_subtype_val).inv₀ fun M => M.2
  have ce : Continuous e := by
    refine continuous_subtype_val.prodMk (MulOpposite.continuous_op.comp ?_)
    have : (fun M : {M : M2 // M.det ≠ 0} => (M.1)⁻¹) = fun M => (M.1.det)⁻¹ • M.1.adjugate := by
      funext M; rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [this]
    exact cd.smul (Continuous.matrix_adjugate continuous_subtype_val)
  have h : IsInducing (e ∘ f) := by
    have : e ∘ f = Units.embedProduct M2 := by
      funext g; simp [e, f, Units.embedProduct, Matrix.coe_units_inv]
    rw [this]; exact Units.isEmbedding_embedProduct.isInducing
  have h2 := IsInducing.of_comp cf ce h
  exact IsInducing.subtypeVal.comp h2
theorem rng : Set.range (fun g : RealGL2 => g.val) = {M : M2 | M.det ≠ 0} := by
  ext M; constructor
  · rintro ⟨g, rfl⟩; exact det_ne g
  · intro h; exact ⟨GeneralLinearGroup.mkOfDetNeZero M h, rfl⟩
theorem oe : IsOpenEmbedding (fun g : RealGL2 => g.val) :=
  ⟨⟨ind, Units.val_injective⟩, by
    rw [rng]; exact isOpen_ne.preimage (Continuous.matrix_det continuous_id)⟩
instance lg : SimpleTraceFormula.LG RealGL2 :=
  { toBorelSpace := ⟨rfl⟩, toLocallyCompactSpace := oe.locallyCompactSpace
    toSecondCountableTopology := ind.secondCountableTopology }
theorem continuous_realGL2_entry (i j : Fin 2) : Continuous fun g : RealGL2 => g.val i j :=
  Continuous.matrix_elem (Units.continuous_val (M := M2)) i j
theorem continuous_realGL2_det : Continuous fun g : RealGL2 => g.val.det :=
  Continuous.matrix_det Units.continuous_val
theorem cpp : Continuous pp := by
  unfold pp
  have h := continuous_realGL2_entry
  fun_prop
theorem continuous_antilinear_coeff : Continuous qq := by
  unfold qq
  have h := continuous_realGL2_entry
  fun_prop
def PositiveDeterminantSet : Set RealGL2 := {g | 0 < g.val.det}
theorem isClopen_Pz : IsClopen PositiveDeterminantSet := by
  refine ⟨?_, isOpen_lt continuous_const continuous_realGL2_det⟩
  have : PositiveDeterminantSet = {g | 0 ≤ g.val.det} := by
    ext g; exact ⟨fun h => (show 0 < g.val.det from h).le, fun h => lt_of_le_of_ne h (det_ne g).symm⟩
  rw [this]; exact isClosed_le continuous_const continuous_realGL2_det
theorem cls : ContinuousOn ls PositiveDeterminantSet :=
  Real.continuousOn_log.comp continuous_realGL2_det.continuousOn fun g h => (ne_of_gt h)
theorem continuousOn_radial_coord_positive_det : ContinuousOn uu PositiveDeterminantSet := by
  unfold uu
  exact ((continuous_antilinear_coeff.norm.pow 2).continuousOn).div continuous_realGL2_det.continuousOn fun g h => (ne_of_gt h)
theorem cont_ext {X : Type} [TopologicalSpace X] [Zero X] {F : RealGL2 → X} (h : ContinuousOn F PositiveDeterminantSet) :
    Continuous fun g : RealGL2 => if 0 < g.val.det then F g else 0 := by
  refine continuous_if ?_ ?_ continuousOn_const
  · intro a ha
    have : frontier {x : RealGL2 | 0 < x.val.det} = ∅ := isClopen_Pz.frontier_eq
    rw [this] at ha; exact ha.elim
  · have : closure {x : RealGL2 | 0 < x.val.det} = PositiveDeterminantSet := IsClosed.closure_eq isClopen_Pz.1
    rw [this]; exact h
theorem cmp_pre {K : Set M2} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) (hd : ∀ M ∈ K, δ ≤ M.det) :
    IsCompact ((fun g : RealGL2 => g.val) ⁻¹' K) := by
  rw [ind.isCompact_iff]
  have : (fun g : RealGL2 => g.val) '' ((fun g : RealGL2 => g.val) ⁻¹' K) = K := by
    rw [Set.image_preimage_eq_iff, rng]
    intro M hM; exact (lt_of_lt_of_le hδ (hd M hM)).ne'
  rw [this]; exact hK
theorem cmp_box (C δ : ℝ) : IsCompact {M : M2 | (∀ i j, |M i j| ≤ C) ∧ δ ≤ M.det} := by
  have h1 : IsCompact {M : M2 | ∀ i j, |M i j| ≤ C} := by
    have : {M : M2 | ∀ i j, |M i j| ≤ C} =
        Set.pi Set.univ fun _ : Fin 2 => Set.pi Set.univ fun _ : Fin 2 => Set.Icc (-C) C := by
      ext M; exact ⟨fun h i _ j _ => abs_le.1 (h i j), fun h i j => abs_le.2 (h i trivial j trivial)⟩
    rw [this]
    exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have h2 : IsClosed {M : M2 | δ ≤ M.det} := isClosed_le continuous_const (Continuous.matrix_det continuous_id)
  exact h1.inter_right h2
theorem cmp_ent (C : ℝ) {δ : ℝ} (hδ : 0 < δ) : IsCompact {g : RealGL2 | (∀ i j, |g.val i j| ≤ C) ∧ δ ≤ g.val.det} :=
  cmp_pre (cmp_box C δ) hδ fun _ h => h.2
theorem ent_le (g : RealGL2) (i j : Fin 2) : |g.val i j| ≤ 2 * (‖pp g‖ + ‖qq g‖) := by
  have a := Complex.abs_re_le_norm (pp g)
  have b := Complex.abs_im_le_norm (pp g)
  have c := Complex.abs_re_le_norm (qq g)
  have d := Complex.abs_im_le_norm (qq g)
  rw [re_linearPart] at a; rw [im_linearPart] at b; rw [re_antilinearPart] at c; rw [im_antilinearPart] at d
  rw [abs_le] at a b c d ⊢
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2, d.1, d.2]
theorem cmp (R : ℝ) : ∃ K : Set RealGL2, IsCompact K ∧ ∀ g : RealGL2, 0 < g.val.det → |ls g| ≤ R → uu g ≤ R → g ∈ K := by
  refine ⟨_, cmp_ent (2 * (Real.sqrt ((1 + R) * Real.exp R) + Real.sqrt (R * Real.exp R))) (Real.exp_pos (-R)), ?_⟩
  intro g hg h1 h2
  have hl : g.val.det = Real.exp (ls g) := (Real.exp_log hg).symm
  have hu := radialCoord_nonneg hg
  have hs := abs_le.1 h1
  have hde : g.val.det ≤ Real.exp R := by rw [hl]; exact Real.exp_le_exp.2 hs.2
  refine ⟨fun i j => (ent_le g i j).trans ?_, ?_⟩
  · have a : ‖pp g‖ ≤ Real.sqrt ((1 + R) * Real.exp R) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [norm_linearPart_sq_eq hg]; exact mul_le_mul (by linarith) hde hg.le (by linarith)
    have b : ‖qq g‖ ≤ Real.sqrt (R * Real.exp R) := by
      refine Real.le_sqrt_of_sq_le ?_
      have : ‖qq g‖ ^ 2 = uu g * g.val.det := by rw [uu, div_mul_cancel₀ _ hg.ne']
      rw [this]; exact mul_le_mul h2 hde hg.le (by linarith)
    linarith
  · rw [hl]; exact Real.exp_le_exp.2 hs.1
end QuaternionJacquetLanglands.A1
end
end
section
open scoped ComplexConjugate Classical Topology
open MeasureTheory Filter Matrix Complex Topology
noncomputable section
namespace QuaternionJacquetLanglands.A1
def RealComplexSmul : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℝ
def hv : ℝ → ℝ := (Set.Iio (0 : ℝ)).indicator 1
theorem locallyIntegrable_hv : LocallyIntegrable hv volume := (locallyIntegrable_const (1 : ℝ)).indicator measurableSet_Iio
theorem tl_eq_convolution (G : ℝ × ℝ → ℂ) (s u : ℝ) : tl G s u = convolution hv (fun t => G (s, t)) RealComplexSmul volume u := by
  rw [tl, ← integral_indicator measurableSet_Ioi, convolution, ← integral_sub_left_eq_self _ volume u]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  by_cases h : t < 0
  · have h1 : u - t ∈ Set.Ioi u := by simp; linarith
    have h2 : t ∈ Set.Iio (0 : ℝ) := h
    simp [Set.indicator_of_mem h1, hv, Set.indicator_of_mem h2, RealComplexSmul]
  · have h1 : u - t ∉ Set.Ioi u := by simp; linarith
    have h2 : t ∉ Set.Iio (0 : ℝ) := h
    simp [Set.indicator_of_notMem h1, hv, Set.indicator_of_notMem h2, RealComplexSmul]
theorem bd {G : ℝ × ℝ → ℂ} (hG : HasCompactSupport G) :
    ∃ R, 0 ≤ R ∧ ∀ s u, (R < |s| ∨ R < |u|) → G (s, u) = 0 := by
  obtain ⟨R, hR⟩ := (IsCompact.isBounded hG).subset_closedBall (0 : ℝ × ℝ)
  refine ⟨max R 0, le_max_right _ _, fun s u h => ?_⟩
  by_contra h0
  have h1 := hR (subset_tsupport _ h0)
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at h1
  have h2 := max_le_iff.1 h1
  have := le_max_left R 0
  rcases h with h | h <;> linarith [h2.1, h2.2]
theorem tl_eq_zero_of_lt_abs_fst {G : ℝ × ℝ → ℂ} {R s : ℝ} (h : ∀ s u, (R < |s| ∨ R < |u|) → G (s, u) = 0) (hs : R < |s|) (u : ℝ) :
    tl G s u = 0 := by
  rw [tl]; simp [h s _ (Or.inl hs)]
theorem tl_eq_zero_of_le_snd {G : ℝ × ℝ → ℂ} {R s u : ℝ} (h : ∀ s u, (R < |s| ∨ R < |u|) → G (s, u) = 0) (hu : R ≤ u) :
    tl G s u = 0 := by
  rw [tl]
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => h s t (Or.inr ?_)
  exact lt_of_lt_of_le (lt_of_le_of_lt hu ht) (le_abs_self t)
theorem supp_k {G : ℝ × ℝ → ℂ} {R : ℝ} (h : ∀ s u, (R < |s| ∨ R < |u|) → G (s, u) = 0) (s u : ℝ)
    (hu : u ∉ Set.Icc (-R) R) : G (s, u) = 0 := by
  refine h s u (Or.inr ?_)
  by_contra h0
  exact hu (abs_le.1 (not_lt.1 h0))
theorem continuous_tailIntegral {G : ℝ × ℝ → ℂ} (hG : IsContinuousCompactSupport₈ G) : Continuous fun q : ℝ × ℝ => tl G q.1 q.2 := by
  obtain ⟨R, -, h⟩ := bd hG.2
  have := continuousOn_convolution_right_with_param (f := hv) (μ := volume) (s := Set.univ) RealComplexSmul
    (g := fun s t => G (s, t)) (isCompact_Icc (a := -R) (b := R))
    (fun p x _ hx => supp_k h p x hx) locallyIntegrable_hv (by
      have : Function.HasUncurry.uncurry (fun (s t : ℝ) => G (s, t)) = G := by
        funext q; rfl
      rw [this]; exact hG.1.continuousOn)
  simp only [Set.univ_prod_univ, continuousOn_univ] at this
  simpa only [tl_eq_convolution] using this
theorem contDiff_tl {G : ℝ × ℝ → ℂ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hc : HasCompactSupport G) :
    ContDiff ℝ (⊤ : ℕ∞) fun q : ℝ × ℝ => tl G q.1 q.2 := by
  obtain ⟨R, -, h⟩ := bd hc
  have := contDiffOn_convolution_right_with_param (𝕜 := ℝ) (f := hv) (μ := volume) (s := Set.univ) (n := ⊤) RealComplexSmul
    (g := fun s t => G (s, t)) isOpen_univ (isCompact_Icc (a := -R) (b := R))
    (fun p x _ hx => supp_k h p x hx) locallyIntegrable_hv (by
      have : Function.HasUncurry.uncurry (fun (s t : ℝ) => G (s, t)) = G := by
        funext q; rfl
      rw [this]; exact hG.contDiffOn)
  simp only [Set.univ_prod_univ, contDiffOn_univ] at this
  simpa only [tl_eq_convolution] using this
theorem profilePair_apply_of_det_pos {G : ℝ × ℝ → ℂ} {g : RealGL2} (h : 0 < g.val.det) (b : Bool) : fG G b g =
    if b then (G (ls g, uu g) + tl G (ls g) (uu g) / (1 + uu g)) * (conj (pp g) ^ 2 / (‖pp g‖ ^ 2 : ℝ))
      else G (ls g, uu g) := by
  rw [fG, if_pos h]
theorem profilePair_eq_zero_of_not_det_pos {G : ℝ × ℝ → ℂ} {g : RealGL2} (h : ¬ 0 < g.val.det) (b : Bool) : fG G b g = 0 := by
  rw [fG, if_neg h]
theorem continuous_profilePair {G : ℝ × ℝ → ℂ} (hG : IsContinuousCompactSupport₈ G) (b : Bool) : Continuous (fG G b) := by
  have hp : ContinuousOn (fun g : RealGL2 => (ls g, uu g)) PositiveDeterminantSet := cls.prodMk continuousOn_radial_coord_positive_det
  refine cont_ext (F := fun g => if b then (G (ls g, uu g) + tl G (ls g) (uu g) / (1 + uu g)) *
    (conj (pp g) ^ 2 / (‖pp g‖ ^ 2 : ℝ)) else G (ls g, uu g)) ?_
  cases b
  · exact (hG.1.comp_continuousOn hp).congr fun g _ => by simp
  · simp only [if_true]
    have h1 : ContinuousOn (fun g : RealGL2 => G (ls g, uu g)) PositiveDeterminantSet := hG.1.comp_continuousOn hp
    have h2 : ContinuousOn (fun g : RealGL2 => tl G (ls g) (uu g)) PositiveDeterminantSet := (continuous_tailIntegral hG).comp_continuousOn hp
    have h3 : ContinuousOn (fun g : RealGL2 => (1 : ℂ) + (uu g : ℂ)) PositiveDeterminantSet :=
      continuousOn_const.add (Complex.continuous_ofReal.comp_continuousOn continuousOn_radial_coord_positive_det)
    have h4 : ContinuousOn (fun g : RealGL2 => conj (pp g) ^ 2) PositiveDeterminantSet :=
      ((Complex.continuous_conj.comp cpp).pow 2).continuousOn
    have h5 : ContinuousOn (fun g : RealGL2 => ((‖pp g‖ ^ 2 : ℝ) : ℂ)) PositiveDeterminantSet :=
      (Complex.continuous_ofReal.comp (cpp.norm.pow 2)).continuousOn
    have n3 : ∀ g ∈ PositiveDeterminantSet, (1 : ℂ) + (uu g : ℂ) ≠ 0 := fun g h => by
      have := radialCoord_nonneg (g := g) h
      exact_mod_cast (by positivity : 1 + uu g ≠ 0)
    have n5 : ∀ g ∈ PositiveDeterminantSet, ((‖pp g‖ ^ 2 : ℝ) : ℂ) ≠ 0 := fun g h => by
      exact_mod_cast (norm_linearPart_sq_pos (g := g) h).ne'
    have := (h1.add (h2.div h3 n3)).mul (h4.div h5 n5)
    exact this.congr fun g _ => by simp
theorem hasCompactSupport_profilePair {G : ℝ × ℝ → ℂ} (hG : IsContinuousCompactSupport₈ G) (b : Bool) : HasCompactSupport (fG G b) := by
  obtain ⟨R, -, h⟩ := bd hG.2
  obtain ⟨K, hK, hg⟩ := cmp R
  refine HasCompactSupport.intro hK fun g hgK => ?_
  by_cases hd : 0 < g.val.det
  · have hu := radialCoord_nonneg hd
    have : R < |ls g| ∨ R < uu g := by
      by_contra h0
      push Not at h0
      exact hgK (hg g hd h0.1 h0.2)
    have e1 : G (ls g, uu g) = 0 := h _ _ (by
      rcases this with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (lt_of_lt_of_le h1 (le_abs_self _)))
    have e2 : tl G (ls g) (uu g) = 0 := by
      rcases this with h1 | h1
      · exact tl_eq_zero_of_lt_abs_fst h h1 _
      · exact tl_eq_zero_of_le_snd h h1.le
    rw [profilePair_apply_of_det_pos hd, e1, e2]; simp
  · exact profilePair_eq_zero_of_not_det_pos hd b
theorem conj_e (t : ℝ) : conj (cexp (t * I)) = cexp (-(t * I)) := by
  rw [← Complex.exp_conj]; simp
theorem conj_cexp_mul_cexp_mul_sq (a b : ℝ) (p : ℂ) : conj (cexp (a * I) * cexp (b * I) * p) ^ 2 =
    cexp (-(((2 : ℤ) * a + (2 : ℤ) * b) * I)) * conj p ^ 2 := by
  rw [map_mul, map_mul, conj_e, conj_e, mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
    ← Complex.exp_add]
  congr 2; push_cast; ring
theorem typ_fG {G : ℝ × ℝ → ℂ} (hG : IsContinuousCompactSupport₈ G) (b : Bool) : HasWeightType₂ (kw b) (kw b) (fG G b) := by
  refine ⟨⟨continuous_profilePair hG b, hasCompactSupport_profilePair hG b⟩, fun g hg => profilePair_eq_zero_of_not_det_pos (not_lt.2 hg.le) b, fun x y g => ?_⟩
  by_cases hd : 0 < g.val.det
  · have hd' : 0 < (rot x * g * rot y).val.det := by rw [det_rot_mul_mul_rot]; exact hd
    rw [profilePair_apply_of_det_pos hd, profilePair_apply_of_det_pos hd', ls_rot_mul_rot, uu_rot_mul_rot, norm_pp_rot_mul_rot]
    cases b
    · simp [kw]
    · simp only [if_true, kw]
      rw [pp_rot_mul_rot, conj_cexp_mul_cexp_mul_sq]; ring
  · have hd' : ¬ 0 < (rot x * g * rot y).val.det := by rw [det_rot_mul_mul_rot]; exact hd
    rw [profilePair_eq_zero_of_not_det_pos hd, profilePair_eq_zero_of_not_det_pos hd']; simp
end QuaternionJacquetLanglands.A1
end
end
section
open scoped ComplexConjugate Classical Topology ContDiff
open MeasureTheory Filter Matrix Complex Topology
noncomputable section
namespace QuaternionJacquetLanglands.A1
abbrev X2 : Type := Fin 2 → Fin 2 → ℝ
def entriesDeterminant (x : X2) : ℝ := (Matrix.of x).det
def pM (x : X2) : ℂ := ((x 0 0 + x 1 1 : ℝ) + (x 0 1 - x 1 0 : ℝ) * I) / 2
def entriesAntilinearCoeff (x : X2) : ℂ := ((x 0 0 - x 1 1 : ℝ) + (x 0 1 + x 1 0 : ℝ) * I) / 2
def lM (x : X2) : ℝ := Real.log (entriesDeterminant x)
def uM (x : X2) : ℝ := ‖entriesAntilinearCoeff x‖ ^ 2 / entriesDeterminant x
def PairFunctionOfEntries (G : ℝ × ℝ → ℂ) (b : Bool) (x : X2) : ℂ :=
  if b then (G (lM x, uM x) + tl G (lM x) (uM x) / (1 + uM x)) * (conj (pM x) ^ 2 / (‖pM x‖ ^ 2 : ℝ))
    else G (lM x, uM x)
def ent (g : RealGL2) : X2 := fun a b => g.val a b
def Up : Set X2 := {x | 0 < entriesDeterminant x}
abbrev nI : WithTop ℕ∞ := ((⊤ : ℕ∞) : WithTop ℕ∞)
theorem ce (i j : Fin 2) : ContDiff ℝ nI fun x : X2 => x i j := contDiff_apply_apply ℝ ℝ i j
theorem contDiff_dM : ContDiff ℝ nI entriesDeterminant := by
  have : entriesDeterminant = fun x => x 0 0 * x 1 1 - x 0 1 * x 1 0 := by
    funext x; exact det_fin_two _
  rw [this]
  exact ((ce 0 0).mul (ce 1 1)).sub ((ce 0 1).mul (ce 1 0))
theorem cR {f : X2 → ℝ} (h : ContDiff ℝ nI f) : ContDiff ℝ nI fun x => (f x : ℂ) :=
  Complex.ofRealCLM.contDiff.comp h
theorem contDiff_pM : ContDiff ℝ nI pM := by
  unfold pM
  exact ((cR ((ce 0 0).add (ce 1 1))).add ((cR ((ce 0 1).sub (ce 1 0))).mul contDiff_const)).div_const 2
theorem contDiff_matrixAntilinearPart : ContDiff ℝ nI entriesAntilinearCoeff := by
  unfold entriesAntilinearCoeff
  exact ((cR ((ce 0 0).sub (ce 1 1))).add ((cR ((ce 0 1).add (ce 1 0))).mul contDiff_const)).div_const 2
theorem Up_open : IsOpen Up := isOpen_lt continuous_const contDiff_dM.continuous
theorem contDiffOn_matrixLogDet : ContDiffOn ℝ nI lM Up := contDiff_dM.contDiffOn.log fun x h => (ne_of_gt h)
theorem contDiffOn_uM : ContDiffOn ℝ nI uM Up :=
  ((contDiff_matrixAntilinearPart.norm_sq ℝ).contDiffOn).div contDiff_dM.contDiffOn fun x h => (ne_of_gt h)
theorem ext_s {H : X2 → ℂ} (hH : ContDiffOn ℝ nI H Up) :
    ContDiffOn ℝ nI (fun x => if 0 < entriesDeterminant x then H x else 0) {x : X2 | (Matrix.of x).det ≠ 0} := by
  intro x hx
  refine ContDiffAt.contDiffWithinAt ?_
  rcases lt_or_gt_of_ne (show entriesDeterminant x ≠ 0 from hx) with h | h
  · have : ∀ᶠ y in 𝓝 x, entriesDeterminant y < 0 := (isOpen_lt contDiff_dM.continuous continuous_const).mem_nhds h
    refine contDiffAt_const (c := (0 : ℂ)).congr_of_eventuallyEq (this.mono fun y hy => ?_)
    simp [not_lt.2 hy.le]
  · have h1 : Up ∈ 𝓝 x := Up_open.mem_nhds h
    refine (hH.contDiffAt h1).congr_of_eventuallyEq (Filter.mem_of_superset h1 fun y hy => ?_)
    simp [show 0 < entriesDeterminant y from hy]
theorem uM_nonneg {x : X2} (h : x ∈ Up) : 0 ≤ uM x := div_nonneg (by positivity) (le_of_lt h)
theorem npM {x : X2} : ‖pM x‖ ^ 2 - ‖entriesAntilinearCoeff x‖ ^ 2 = entriesDeterminant x := by
  have : entriesDeterminant x = x 0 0 * x 1 1 - x 0 1 * x 1 0 := det_fin_two _
  rw [this, nsq, nsq]
  simp [pM, entriesAntilinearCoeff]; ring
theorem norm_matrixLinearPart_sq_pos {x : X2} (h : x ∈ Up) : 0 < ‖pM x‖ ^ 2 := by
  have := npM (x := x)
  have h2 : 0 < entriesDeterminant x := h
  have h3 : 0 ≤ ‖entriesAntilinearCoeff x‖ ^ 2 := by positivity
  linarith
theorem cdiv {a b : X2 → ℂ} (h1 : ContDiffOn ℝ nI a Up) (h2 : ContDiffOn ℝ nI b Up) (hn : ∀ x ∈ Up, b x ≠ 0) :
    ContDiffOn ℝ nI (fun x => a x / b x) Up := by
  exact (h1.mul (h2.inv hn)).congr fun x _ => div_eq_mul_inv _ _
theorem contDiffOn_HM {G : ℝ × ℝ → ℂ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hc : HasCompactSupport G) (b : Bool) :
    ContDiffOn ℝ nI (PairFunctionOfEntries G b) Up := by
  have hp : ContDiffOn ℝ nI (fun x => (lM x, uM x)) Up := contDiffOn_matrixLogDet.prodMk contDiffOn_uM
  have h1 : ContDiffOn ℝ nI (fun x => G (lM x, uM x)) Up := hG.comp_contDiffOn hp
  cases b
  · exact h1.congr fun x _ => by simp [PairFunctionOfEntries]
  · have h2 : ContDiffOn ℝ nI (fun x => tl G (lM x) (uM x)) Up := (contDiff_tl hG hc).comp_contDiffOn hp
    have h3 : ContDiffOn ℝ nI (fun x => (1 : ℂ) + (uM x : ℂ)) Up :=
      contDiffOn_const.add (Complex.ofRealCLM.contDiff.comp_contDiffOn contDiffOn_uM)
    have h4 : ContDiffOn ℝ nI (fun x => conj (pM x) ^ 2) Up :=
      ((Complex.conjCLE.contDiff.comp contDiff_pM).pow 2).contDiffOn
    have h5 : ContDiffOn ℝ nI (fun x => ((‖pM x‖ ^ 2 : ℝ) : ℂ)) Up :=
      (cR (contDiff_pM.norm_sq ℝ)).contDiffOn
    have n3 : ∀ x ∈ Up, (1 : ℂ) + (uM x : ℂ) ≠ 0 := fun x h => by
      have := uM_nonneg h
      exact_mod_cast (by positivity : 1 + uM x ≠ 0)
    have n5 : ∀ x ∈ Up, ((‖pM x‖ ^ 2 : ℝ) : ℂ) ≠ 0 := fun x h => by
      exact_mod_cast (norm_matrixLinearPart_sq_pos h).ne'
    exact ((h1.add (cdiv h2 h3 n3)).mul (cdiv h4 h5 n5)).congr fun x _ => by simp [PairFunctionOfEntries]
theorem smooth_profilePair {G : ℝ × ℝ → ℂ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hc : HasCompactSupport G) (b : Bool) :
    AutomorphicRepresentationsGL.SmoothG (fG G b) :=
  ⟨fun x => if 0 < entriesDeterminant x then PairFunctionOfEntries G b x else 0, ext_s (contDiffOn_HM hG hc b), fun _ => rfl⟩
end QuaternionJacquetLanglands.A1
end
end
section
open scoped ComplexConjugate Classical Topology
open MeasureTheory Filter Matrix Complex Topology
open SimpleTraceFormula (adj)
noncomputable section
namespace QuaternionJacquetLanglands.A1
def ConjReflectFirstVariable (G : ℝ × ℝ → ℂ) : ℝ × ℝ → ℂ := fun x => conj (G (-x.1, x.2))
def ShiftFirstVariable (s₀ : ℝ) (G : ℝ × ℝ → ℂ) : ℝ × ℝ → ℂ := fun x => G (s₀ + x.1, x.2)
def sa : ℝ × ℝ ≃ₜ ℝ × ℝ := (Homeomorph.neg ℝ).prodCongr (Homeomorph.refl ℝ)
def ss (s₀ : ℝ) : ℝ × ℝ ≃ₜ ℝ × ℝ := (Homeomorph.addLeft s₀).prodCongr (Homeomorph.refl ℝ)
theorem hasCompactSupport_Ga {G : ℝ × ℝ → ℂ} (h : HasCompactSupport G) : HasCompactSupport (ConjReflectFirstVariable G) :=
  (h.comp_homeomorph sa).comp_left (g := fun z : ℂ => conj z) (map_zero _)
theorem cc_Ga {G : ℝ × ℝ → ℂ} (h : IsContinuousCompactSupport₈ G) : IsContinuousCompactSupport₈ (ConjReflectFirstVariable G) :=
  ⟨Complex.continuous_conj.comp (h.1.comp sa.continuous), hasCompactSupport_Ga h.2⟩
theorem contDiff_Ga {G : ℝ × ℝ → ℂ} (h : ContDiff ℝ (⊤ : ℕ∞) G) : ContDiff ℝ (⊤ : ℕ∞) (ConjReflectFirstVariable G) :=
  Complex.conjCLE.contDiff.comp (h.comp (contDiff_fst.neg.prodMk contDiff_snd))
theorem cc_Gs {G : ℝ × ℝ → ℂ} (s₀ : ℝ) (h : IsContinuousCompactSupport₈ G) : IsContinuousCompactSupport₈ (ShiftFirstVariable s₀ G) :=
  ⟨h.1.comp (ss s₀).continuous, h.2.comp_homeomorph (ss s₀)⟩
theorem tl_Ga_eq_conj (G : ℝ × ℝ → ℂ) (s u : ℝ) : tl (ConjReflectFirstVariable G) s u = conj (tl G (-s) u) := integral_conj
theorem det_inv_pos {g : RealGL2} (h : 0 < g.val.det) : 0 < (g⁻¹).val.det := by
  rw [det_inv']; exact inv_pos.2 h
theorem not_det_inv_pos {g : RealGL2} (h : ¬ 0 < g.val.det) : ¬ 0 < (g⁻¹).val.det := by
  rw [det_inv']; exact fun h2 => h (inv_pos.1 h2)
theorem key_inv {g : RealGL2} (hd : 0 < g.val.det) : conj (conj (pp g⁻¹) ^ 2 / ((‖pp g⁻¹‖ ^ 2 : ℝ) : ℂ)) =
    conj (pp g) ^ 2 / ((‖pp g‖ ^ 2 : ℝ) : ℂ) := by
  have h0 : (g.val.det : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have h1 : ((‖pp g‖ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (norm_pos_iff.2 (linearPart_ne_zero hd)).ne'
  rw [linearPart_inv, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
  simp only [map_div₀, map_pow, Complex.conj_conj, Complex.conj_ofReal]
  push_cast
  field_simp
theorem adj_profilePair (G : ℝ × ℝ → ℂ) (b : Bool) : adj (fG G b) = fG (ConjReflectFirstVariable G) b := by
  funext g
  by_cases hd : 0 < g.val.det
  · rw [adj, profilePair_apply_of_det_pos (det_inv_pos hd), profilePair_apply_of_det_pos hd, radialCoord_inv, ls_inv_of_det_pos hd]
    cases b
    · simp [ConjReflectFirstVariable]
    · simp only [if_true]
      rw [tl_Ga_eq_conj, map_mul, key_inv hd, map_add, map_div₀, map_add, map_one, Complex.conj_ofReal]
      rfl
  · rw [adj, profilePair_eq_zero_of_not_det_pos (not_det_inv_pos hd), profilePair_eq_zero_of_not_det_pos hd]; simp
theorem key_diagonal_mul_invariance (s : ℝ) (g : RealGL2) : conj (pp (dg s 0 * g)) ^ 2 / ((‖pp (dg s 0 * g)‖ ^ 2 : ℝ) : ℂ) =
    conj (pp g) ^ 2 / ((‖pp g‖ ^ 2 : ℝ) : ℂ) := by
  rw [pp_dg_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  simp only [map_mul, Complex.conj_ofReal]
  push_cast
  rw [mul_pow, mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 (Complex.exp_ne_zero _))]
theorem profilePair_scalarExp_mul (G : ℝ × ℝ → ℂ) (s₀ : ℝ) (b : Bool) (g : RealGL2) : fG G b (dg s₀ 0 * g) = fG (ShiftFirstVariable s₀ G) b g := by
  by_cases hd : 0 < g.val.det
  · have hd' : 0 < (dg s₀ 0 * g).val.det := by rw [det_scalarExp_mul]; exact mul_pos (Real.exp_pos _) hd
    rw [profilePair_apply_of_det_pos hd', profilePair_apply_of_det_pos hd, radialCoord_scalarExp_mul, logDet_scalarExp_mul s₀ hd]
    cases b
    · simp [ShiftFirstVariable]
    · simp only [if_true]
      rw [key_diagonal_mul_invariance]; rfl
  · have hd' : ¬ 0 < (dg s₀ 0 * g).val.det := by
      rw [det_scalarExp_mul]; exact fun h => hd ((mul_pos_iff_of_pos_left (Real.exp_pos _)).1 h)
    rw [profilePair_eq_zero_of_not_det_pos hd', profilePair_eq_zero_of_not_det_pos hd]
theorem pair_adj {f : Bool → RealGL2 → ℂ} (h : IsPair f) : IsPair fun b => adj (f b) := by
  obtain ⟨G, hG, e⟩ := h
  exact ⟨ConjReflectFirstVariable G, cc_Ga hG, fun b => by show adj (f b) = _; rw [e, adj_profilePair]⟩
theorem smoothPair_adj {f : Bool → RealGL2 → ℂ} (h : SmP f) : SmP fun b => adj (f b) := by
  obtain ⟨G, hG, hc, e⟩ := h
  exact ⟨ConjReflectFirstVariable G, contDiff_Ga hG, hasCompactSupport_Ga hc, fun b => by show adj (f b) = _; rw [e, adj_profilePair]⟩
theorem pair_sh {f : Bool → RealGL2 → ℂ} (s₀ : ℝ) (h : IsPair f) : IsPair fun b g => f b (dg s₀ 0 * g) := by
  obtain ⟨G, hG, e⟩ := h
  exact ⟨ShiftFirstVariable s₀ G, cc_Gs s₀ hG, fun b => by
    funext g; show f b (dg s₀ 0 * g) = _; rw [e, profilePair_scalarExp_mul]⟩
theorem isPair_and_smooth_of_smoothPair {f : Bool → RealGL2 → ℂ} (h : SmP f) : IsPair f ∧ ∀ b, AutomorphicRepresentationsGL.SmoothG (f b) := by
  obtain ⟨G, hG, hc, e⟩ := h
  exact ⟨⟨G, ⟨hG.continuous, hc⟩, e⟩, fun b => by rw [e]; exact smooth_profilePair hG hc b⟩
end QuaternionJacquetLanglands.A1
end
end
section
open scoped ComplexConjugate Classical Topology
open MeasureTheory Filter Matrix Complex Topology
open SimpleTraceFormula (adj)
noncomputable section
namespace QuaternionJacquetLanglands.A1
theorem hasWeightType_adj {m k : ℤ} {f : RealGL2 → ℂ} (h : HasWeightType₂ m k f) : HasWeightType₂ k m (adj f) := by
  refine ⟨⟨Complex.continuous_conj.comp (h.cc.1.comp continuous_inv), ?_⟩, fun g hg => ?_, fun a b g => ?_⟩
  · exact (h.cc.2.comp_homeomorph (Homeomorph.inv RealGL2)).comp_left (g := fun z : ℂ => conj z) (map_zero _)
  · have : (g⁻¹).val.det < 0 := by rw [det_inv']; exact inv_lt_zero.2 hg
    simp [adj, h.neg _ this]
  · have e : (rot a * g * rot b)⁻¹ = rot (-b) * g⁻¹ * rot (-a) := by
      rw [rot_neg, rot_neg]; group
    simp only [adj]
    rw [e, h.wt, map_mul, ← Complex.exp_conj]
    congr 2
    simp [Complex.conj_ofReal]
    ring
theorem continuous_unipotent_param : Continuous nx := by
  refine ind.continuous_iff.2 (continuous_matrix fun i j => ?_)
  simp only [Function.comp, val_upperUnipotent]
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop
theorem continuous_diagonal_param : Continuous fun q : ℝ × ℝ => dg q.1 q.2 := by
  refine ind.continuous_iff.2 (continuous_matrix fun i j => ?_)
  simp only [Function.comp, val_diagonalExp]
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop
theorem dn_ent (s r x : ℝ) : (dg s r * nx x).val =
    !![Real.exp (s / 2 + r), Real.exp (s / 2 + r) * x; 0, Real.exp (s / 2 - r)] := by
  ext i j; rw [mul_ent]; fin_cases i <;> fin_cases j <;> simp [val_upperUnipotent, val_diagonalExp]
theorem det_dn (s r x : ℝ) : (dg s r * nx x).val.det = Real.exp s := by rw [det_mul', det_diagonalExp, det_upperUnipotent, mul_one]
theorem exists_bound_iwasawa_of_isCompact {K : Set RealGL2} (hK : IsCompact K) : ∃ L X : ℝ, ∀ s r x : ℝ, dg s r * nx x ∈ K →
    |s| ≤ L ∧ |r| ≤ L ∧ |x| ≤ X := by
  have bdd : ∀ φ : RealGL2 → ℝ, Continuous φ → ∃ C, ∀ g ∈ K, |φ g| ≤ C := fun φ hφ => by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hφ.continuousOn
    exact ⟨C, hC⟩
  obtain ⟨C1, h1⟩ := bdd _ (continuous_realGL2_entry 0 0)
  obtain ⟨C2, h2⟩ := bdd _ (continuous_realGL2_entry 1 1)
  obtain ⟨C3, h3⟩ := bdd _ (continuous_realGL2_entry 0 1)
  obtain ⟨C4, h4⟩ := bdd (fun g => (g⁻¹).val 0 0) ((continuous_realGL2_entry 0 0).comp continuous_inv)
  obtain ⟨C5, h5⟩ := bdd (fun g => (g⁻¹).val 1 1) ((continuous_realGL2_entry 1 1).comp continuous_inv)
  set C := max 1 (max (max C1 C2) (max (max C3 C4) C5)) with hC
  have c0 : 1 ≤ C := le_max_left _ _
  have c1 : C1 ≤ C := by simp [hC]
  have c2 : C2 ≤ C := by simp [hC]
  have c3 : C3 ≤ C := by simp [hC]
  have c4 : C4 ≤ C := by simp [hC]
  have c5 : C5 ≤ C := by simp [hC]
  have cp : 0 < C := by linarith
  have lg0 : 0 ≤ Real.log C := Real.log_nonneg c0
  refine ⟨2 * Real.log C, C * C, fun s r x hk => ?_⟩
  have e00 : (dg s r * nx x).val 0 0 = Real.exp (s / 2 + r) := by rw [dn_ent]; simp
  have e11 : (dg s r * nx x).val 1 1 = Real.exp (s / 2 - r) := by rw [dn_ent]; simp
  have e01 : (dg s r * nx x).val 0 1 = Real.exp (s / 2 + r) * x := by rw [dn_ent]; simp
  have i00 : ((dg s r * nx x)⁻¹).val 0 0 = Real.exp (-(s / 2 + r)) := by
    rw [inv_00, e11, det_dn, ← Real.exp_sub]; congr 1; ring
  have i11 : ((dg s r * nx x)⁻¹).val 1 1 = Real.exp (-(s / 2 - r)) := by
    rw [inv_11, e00, det_dn, ← Real.exp_sub]; congr 1; ring
  have a1 := (h1 _ hk).trans c1
  have a2 := (h2 _ hk).trans c2
  have a3 := (h3 _ hk).trans c3
  have a4 := (h4 _ hk).trans c4
  have a5 := (h5 _ hk).trans c5
  simp only [i00, i11, e00, e11, e01] at a1 a2 a3 a4 a5
  rw [abs_of_pos (Real.exp_pos _)] at a1 a2 a4 a5
  have b1 := (Real.le_log_iff_exp_le cp).2 a1
  have b2 := (Real.le_log_iff_exp_le cp).2 a2
  have b4 := (Real.le_log_iff_exp_le cp).2 a4
  have b5 := (Real.le_log_iff_exp_le cp).2 a5
  refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
  rw [abs_mul, abs_of_pos (Real.exp_pos _)] at a3
  have e : |x| = Real.exp (-(s / 2 + r)) * (Real.exp (s / 2 + r) * |x|) := by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  rw [e]
  exact mul_le_mul a4 a3 (by positivity) cp.le
theorem ab_cc {f : RealGL2 → ℂ} (hf : IsContinuousCompactSupport₈ f) : IsContinuousCompactSupport₈ fun x : ℝ × ℝ => AbelTransform₂ f x.1 x.2 := by
  obtain ⟨L, X, hB⟩ := exists_bound_iwasawa_of_isCompact hf.2
  have zero : ∀ s r x : ℝ, (L < |s| ∨ L < |r| ∨ X < |x|) → f (dg s r * nx x) = 0 := fun s r x h => by
    by_contra h0
    have := hB s r x (subset_tsupport _ h0)
    rcases h with h | h | h
    · linarith [this.1]
    · linarith [this.2.1]
    · linarith [this.2.2]
  have e : ∀ s r : ℝ, ∫ x : ℝ, f (dg s r * nx x) = ∫ x in Set.Icc (-X) X, f (dg s r * nx x) := fun s r => by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => zero s r x (Or.inr (Or.inr ?_))).symm
    by_contra h0
    exact hx (abs_le.1 (not_lt.1 h0))
  constructor
  · have c : Continuous (Function.uncurry fun (q : ℝ × ℝ) (x : ℝ) => f (dg q.1 q.2 * nx x)) :=
      hf.1.comp ((continuous_diagonal_param.comp continuous_fst).mul (continuous_unipotent_param.comp continuous_snd))
    have := continuous_parametric_integral_of_continuous (μ := (volume : Measure ℝ)) c (isCompact_Icc (a := -X) (b := X))
    have h2 : Continuous fun q : ℝ × ℝ => (Real.exp q.2 : ℂ) :=
      Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_snd)
    refine (h2.mul this).congr fun q => ?_
    simp only [AbelTransform₂, e]
    push_cast
    rfl
  · refine HasCompactSupport.intro ((isCompact_Icc (a := -L) (b := L)).prod (isCompact_Icc (a := -L) (b := L)))
      fun q hq => ?_
    have : L < |q.1| ∨ L < |q.2| := by
      by_contra h0
      push Not at h0
      exact hq ⟨abs_le.1 h0.1, abs_le.1 h0.2⟩
    have : ∀ x, f (dg q.1 q.2 * nx x) = 0 := fun x => zero _ _ _ (by
      rcases this with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h))
    simp [AbelTransform₂, this]
end QuaternionJacquetLanglands.A1
end
end
section
open scoped ComplexConjugate Classical
open MeasureTheory Filter Matrix Complex
noncomputable section
namespace QuaternionJacquetLanglands.IwasawaHaarMeasure₂
instance bGR : BorelSpace RealGL2 := ⟨rfl⟩
theorem rot_val (θ : ℝ) : (rot θ).val = !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ] := rfl
theorem diagonalExp_val_eq (s r : ℝ) : (dg s r).val = !![Real.exp (s / 2 + r), 0; 0, Real.exp (s / 2 - r)] := rfl
theorem upperUnipotent_val_eq (x : ℝ) : (nx x).val = !![1, x; 0, 1] := rfl
def bp (t : ℝ × ℝ × ℝ) : RealGL2 := dg t.1 t.2.1 * nx t.2.2
theorem bp_val_eq_upperTriangular (s r x : ℝ) : (bp (s, r, x)).val =
    !![Real.exp (s / 2 + r), Real.exp (s / 2 + r) * x; 0, Real.exp (s / 2 - r)] := by
  simp only [bp, Units.val_mul, diagonalExp_val_eq, upperUnipotent_val_eq]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
theorem borelParam_mul (s₀ r₀ x₀ s r x : ℝ) :
    bp (s₀, r₀, x₀) * bp (s, r, x) = bp (s₀ + s, r₀ + r, Real.exp (-2 * r) * x₀ + x) := by
  apply Units.ext
  rw [Units.val_mul, bp_val_eq_upperTriangular, bp_val_eq_upperTriangular, bp_val_eq_upperTriangular]
  have h1 : Real.exp ((s₀ + s) / 2 + (r₀ + r)) = Real.exp (s₀ / 2 + r₀) * Real.exp (s / 2 + r) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp ((s₀ + s) / 2 - (r₀ + r)) = Real.exp (s₀ / 2 - r₀) * Real.exp (s / 2 - r) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : Real.exp (s / 2 - r) = Real.exp (s / 2 + r) * Real.exp (-2 * r) := by
    rw [← Real.exp_add]; ring_nf
  rw [h1, h2]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [h3]; ring
theorem borelParam_zero : bp (0, 0, 0) = 1 := by
  apply Units.ext
  rw [bp_val_eq_upperTriangular]
  ext i j; fin_cases i <;> fin_cases j <;> simp
theorem bp_inv_eq_bp_neg (s r x : ℝ) : (bp (s, r, x))⁻¹ = bp (-s, -r, -(Real.exp (2 * r) * x)) := by
  refine inv_eq_of_mul_eq_one_left ?_
  rw [borelParam_mul, ← borelParam_zero]
  have : Real.exp (-2 * r) * -(Real.exp (2 * r) * x) + x = 0 := by
    rw [mul_neg, ← mul_assoc, ← Real.exp_add]; simp
  rw [this]; simp
def PositiveBorelSubgroup : Subgroup RealGL2 where
  carrier := Set.range bp
  one_mem' := ⟨_, borelParam_zero⟩
  mul_mem' := by
    rintro _ _ ⟨⟨s₀, r₀, x₀⟩, rfl⟩ ⟨⟨s, r, x⟩, rfl⟩
    exact ⟨_, (borelParam_mul _ _ _ _ _ _).symm⟩
  inv_mem' := by
    rintro _ ⟨⟨s, r, x⟩, rfl⟩
    exact ⟨_, (bp_inv_eq_bp_neg _ _ _).symm⟩
theorem mem_positiveBorel_iff {g : RealGL2} : g ∈ PositiveBorelSubgroup ↔ g.val 1 0 = 0 ∧ 0 < g.val 0 0 ∧ 0 < g.val 1 1 := by
  constructor
  · rintro ⟨⟨s, r, x⟩, rfl⟩
    rw [bp_val_eq_upperTriangular]; simp [Real.exp_pos]
  · rintro ⟨h, a, d⟩
    refine ⟨(Real.log (g.val 0 0) + Real.log (g.val 1 1), (Real.log (g.val 0 0) - Real.log (g.val 1 1)) / 2,
      g.val 0 1 / g.val 0 0), ?_⟩
    apply Units.ext
    rw [bp_val_eq_upperTriangular]
    have e1 : (Real.log (g.val 0 0) + Real.log (g.val 1 1)) / 2 + (Real.log (g.val 0 0) - Real.log (g.val 1 1)) / 2
      = Real.log (g.val 0 0) := by ring
    have e2 : (Real.log (g.val 0 0) + Real.log (g.val 1 1)) / 2 - (Real.log (g.val 0 0) - Real.log (g.val 1 1)) / 2
      = Real.log (g.val 1 1) := by ring
    rw [e1, e2, Real.exp_log a, Real.exp_log d]
    ext i j; fin_cases i <;> fin_cases j <;> simp [h, a.ne']
    field_simp
theorem isClosed_Bp : IsClosed (PositiveBorelSubgroup : Set RealGL2) := by
  have : (PositiveBorelSubgroup : Set RealGL2) = {g : RealGL2 | g.val 1 0 = 0} ∩ ({g : RealGL2 | 0 ≤ g.val 0 0} ∩ {g : RealGL2 | 0 ≤ g.val 1 1}) := by
    ext g
    simp only [SetLike.mem_coe, mem_positiveBorel_iff, Set.mem_inter_iff, Set.mem_setOf_eq]
    refine ⟨fun ⟨a, b, c⟩ => ⟨a, b.le, c.le⟩, fun ⟨a, b, c⟩ => ?_⟩
    have := g.det_ne_zero
    rw [det_fin_two, a] at this
    have h0 : g.val 0 0 ≠ 0 := fun h => this (by simp [h])
    have h1 : g.val 1 1 ≠ 0 := fun h => this (by simp [h])
    exact ⟨a, lt_of_le_of_ne b h0.symm, lt_of_le_of_ne c h1.symm⟩
  rw [this]
  exact (isClosed_eq (by fun_prop) continuous_const).inter
    ((isClosed_le continuous_const (by fun_prop)).inter (isClosed_le continuous_const (by fun_prop)))
def pc (g : RealGL2) : ℝ × ℝ × ℝ :=
  (Real.log g.val.det, Real.log g.val.det / 2 - Real.log (g.val 1 0 ^ 2 + g.val 1 1 ^ 2) / 2,
    (g.val 0 0 * g.val 1 0 + g.val 0 1 * g.val 1 1) / g.val.det)
theorem pc_bp_eq_self (s r x : ℝ) : pc (bp (s, r, x)) = (s, r, x) := by
  have d : (bp (s, r, x)).val.det = Real.exp s := by
    rw [bp_val_eq_upperTriangular, det_fin_two_of, ← Real.exp_add]; simp
  have q : (bp (s, r, x)).val 1 0 ^ 2 + (bp (s, r, x)).val 1 1 ^ 2 = Real.exp (s - 2 * r) := by
    rw [bp_val_eq_upperTriangular]; simp; rw [← Real.exp_nat_mul]; ring_nf
  simp only [pc, d, q, Real.log_exp]
  rw [bp_val_eq_upperTriangular]
  have h : Real.exp s = Real.exp (s / 2 + r) * Real.exp (s / 2 - r) := by rw [← Real.exp_add]; ring_nf
  simp only [Prod.mk.injEq, true_and]
  refine ⟨by ring, ?_⟩
  rw [h]
  simp
  field_simp
theorem rot_add (a b : ℝ) : rot a * rot b = rot (a + b) := by
  apply Units.ext
  rw [Units.val_mul, rot_val, rot_val, rot_val, Real.cos_add, Real.sin_add]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
theorem rot_zero : rot 0 = 1 := by
  apply Units.ext
  rw [rot_val]
  ext i j; fin_cases i <;> fin_cases j <;> simp
theorem rot_det (θ : ℝ) : (rot θ).val.det = 1 := by
  rw [rot_val, det_fin_two_of]; nlinarith [Real.sin_sq_add_cos_sq θ]
theorem mul_rot_apply_col_zero (g : RealGL2) (θ : ℝ) (i) :
    (g * rot θ).val i 0 = g.val i 0 * Real.cos θ - g.val i 1 * Real.sin θ := by
  rw [Units.val_mul, rot_val]; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
theorem mul_rot_apply_col_one (g : RealGL2) (θ : ℝ) (i) :
    (g * rot θ).val i 1 = g.val i 0 * Real.sin θ + g.val i 1 * Real.cos θ := by
  rw [Units.val_mul, rot_val]; simp [Matrix.mul_apply, Fin.sum_univ_two]
theorem pc_mul_rot (g : RealGL2) (θ : ℝ) : pc (g * rot θ) = pc g := by
  have d : (g * rot θ).val.det = g.val.det := by rw [Units.val_mul, det_mul, rot_det, mul_one]
  have q := Real.sin_sq_add_cos_sq θ
  simp only [pc, d, mul_rot_apply_col_zero, mul_rot_apply_col_one]
  have h1 : (g.val 1 0 * Real.cos θ - g.val 1 1 * Real.sin θ) ^ 2 + (g.val 1 0 * Real.sin θ + g.val 1 1 * Real.cos θ) ^ 2
      = g.val 1 0 ^ 2 + g.val 1 1 ^ 2 := by linear_combination (g.val 1 0 ^ 2 + g.val 1 1 ^ 2) * q
  have h2 : (g.val 0 0 * Real.cos θ - g.val 0 1 * Real.sin θ) * (g.val 1 0 * Real.cos θ - g.val 1 1 * Real.sin θ) +
      (g.val 0 0 * Real.sin θ + g.val 0 1 * Real.cos θ) * (g.val 1 0 * Real.sin θ + g.val 1 1 * Real.cos θ)
      = g.val 0 0 * g.val 1 0 + g.val 0 1 * g.val 1 1 := by
    linear_combination (g.val 0 0 * g.val 1 0 + g.val 0 1 * g.val 1 1) * q
  rw [h1, h2]
def K1 : Subgroup RealGL2 where
  carrier := Set.range rot
  one_mem' := ⟨0, rot_zero⟩
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨_, (rot_add a b).symm⟩
  inv_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨-a, inv_eq_of_mul_eq_one_left (by rw [rot_add]; simp [rot_zero]) |>.symm⟩
theorem rot_cont : Continuous rot := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · show Continuous fun θ => !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ]
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  · have : (fun θ => ((rot θ)⁻¹ : RealGL2).val) = fun θ => !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] := by
      funext θ
      have : (rot θ)⁻¹ = rot (-θ) := inv_eq_of_mul_eq_one_left (by rw [rot_add]; simp [rot_zero])
      rw [this, rot_val]; simp
    show Continuous fun θ => ((rot θ)⁻¹ : RealGL2).val
    rw [this]
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
theorem rot_two_pi (n : ℤ) (θ : ℝ) : rot (θ + n * (2 * Real.pi)) = rot θ := by
  apply Units.ext
  rw [rot_val, rot_val, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
theorem K1_compact : IsCompact (K1 : Set RealGL2) := by
  have : (K1 : Set RealGL2) = rot '' Set.Icc 0 (2 * Real.pi) := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨θ, rfl⟩
      have := toIcoMod_mem_Ico Real.two_pi_pos 0 θ
      refine ⟨toIcoMod Real.two_pi_pos 0 θ, ⟨this.1, by simpa using this.2.le⟩, ?_⟩
      have h := self_sub_toIcoDiv_zsmul Real.two_pi_pos 0 θ
      rw [← h, sub_eq_add_neg, ← neg_smul, zsmul_eq_mul]
      exact_mod_cast rot_two_pi _ θ
    · rintro _ ⟨θ, -, rfl⟩
      exact ⟨θ, rfl⟩
  rw [this]
  exact isCompact_Icc.image rot_cont
theorem iwasawa_decomposition_of_det_pos₂ {g : RealGL2} (h : 0 < g.val.det) : ∃ b ∈ PositiveBorelSubgroup, ∃ k ∈ K1, g = b * k := by
  set c := g.val 1 0 with hc
  set d := g.val 1 1 with hd
  have dt : g.val.det = g.val 0 0 * d - g.val 0 1 * c := by rw [det_fin_two]
  let z : ℂ := ⟨d, -c⟩
  have z0 : z ≠ 0 := fun e => by
    have e1 : d = 0 := congrArg Complex.re e
    have e2 : -c = 0 := congrArg Complex.im e
    have e3 : c = 0 := by linarith
    rw [dt, e1, e3] at h; simp at h
  have n0 : 0 < ‖z‖ := norm_pos_iff.2 z0
  have nq : ‖z‖ ^ 2 = c ^ 2 + d ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [z]; ring
  have hcos : Real.cos (arg z) = d / ‖z‖ := Complex.cos_arg z0
  have hsin : Real.sin (arg z) = -c / ‖z‖ := Complex.sin_arg z
  refine ⟨g * rot (-arg z), mem_positiveBorel_iff.2 ?_, rot (arg z), ⟨_, rfl⟩, ?_⟩
  · rw [mul_rot_apply_col_zero, mul_rot_apply_col_zero, mul_rot_apply_col_one, Real.cos_neg, Real.sin_neg, hcos, hsin, ← hc, ← hd]
    refine ⟨by field_simp; ring, ?_, ?_⟩
    · have : g.val 0 0 * (d / ‖z‖) - g.val 0 1 * -(-c / ‖z‖) = g.val.det / ‖z‖ := by rw [dt]; field_simp
      rw [this]; positivity
    · have : c * -(-c / ‖z‖) + d * (d / ‖z‖) = ‖z‖ := by
        field_simp; rw [nq]
      rw [this]; exact n0
  · rw [mul_assoc, rot_add]; simp [rot_zero]
end QuaternionJacquetLanglands.IwasawaHaarMeasure₂
end
end
section
open scoped ComplexConjugate Classical
open MeasureTheory Filter Matrix Complex
noncomputable section
namespace QuaternionJacquetLanglands.AbelTransformCalculus

lemma val_dn (s r x : ℝ) : (dg s r * nx x).val =
    !![Real.exp (s / 2 + r), Real.exp (s / 2 + r) * x; 0, Real.exp (s / 2 - r)] := by
  simp only [dg, nx, Units.val_mul, GeneralLinearGroup.val_mkOfDetNeZero]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma det_dn (s r x : ℝ) : (dg s r * nx x).val.det = Real.exp s := by
  rw [val_dn, det_fin_two_of, ← Real.exp_add, mul_zero, sub_zero]
  congr 1
  ring

lemma logDet_diagonalExp_mul_unipotent (s r x : ℝ) : ls (dg s r * nx x) = s := by
  rw [ls, det_dn, Real.log_exp]

lemma e1 (s r : ℝ) : Real.exp (s / 2 + r) = Real.exp (s / 2) * Real.exp r := Real.exp_add _ _
lemma e2 (s r : ℝ) : Real.exp (s / 2 - r) = Real.exp (s / 2) * Real.exp (-r) := by
  rw [sub_eq_add_neg, Real.exp_add]

lemma pp_dg_mul_nx (s r x : ℝ) : pp (dg s r * nx x) =
    (Real.exp (s / 2) : ℂ) * (Real.cosh r + (Real.exp r * x / 2 : ℝ) * I) := by
  have h0 : (dg s r * nx x).val 0 0 = Real.exp (s / 2 + r) := by rw [val_dn]; simp
  have h1 : (dg s r * nx x).val 1 1 = Real.exp (s / 2 - r) := by rw [val_dn]; simp
  have h2 : (dg s r * nx x).val 0 1 = Real.exp (s / 2 + r) * x := by rw [val_dn]; simp
  have h3 : (dg s r * nx x).val 1 0 = 0 := by rw [val_dn]; simp
  rw [pp, h0, h1, h2, h3, e1, e2, Real.cosh_eq]
  push_cast
  ring

lemma qq_dg_mul_nx (s r x : ℝ) : qq (dg s r * nx x) =
    (Real.exp (s / 2) : ℂ) * (Real.sinh r + (Real.exp r * x / 2 : ℝ) * I) := by
  have h0 : (dg s r * nx x).val 0 0 = Real.exp (s / 2 + r) := by rw [val_dn]; simp
  have h1 : (dg s r * nx x).val 1 1 = Real.exp (s / 2 - r) := by rw [val_dn]; simp
  have h2 : (dg s r * nx x).val 0 1 = Real.exp (s / 2 + r) * x := by rw [val_dn]; simp
  have h3 : (dg s r * nx x).val 1 0 = 0 := by rw [val_dn]; simp
  rw [qq, h0, h1, h2, h3, e1, e2, Real.sinh_eq]
  push_cast
  ring

lemma nsq (a b c : ℝ) : ‖(a : ℂ) * (b + c * I)‖ ^ 2 = a ^ 2 * (b ^ 2 + c ^ 2) := by
  rw [Complex.sq_norm, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_add_mul_I]
  ring

lemma exp_half_sq (s : ℝ) : Real.exp (s / 2) ^ 2 = Real.exp s := by
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma radialCoord_diagonalExp_mul_unipotent (s r x : ℝ) : uu (dg s r * nx x) = Real.sinh r ^ 2 + (Real.exp r * x / 2) ^ 2 := by
  rw [uu, qq_dg_mul_nx, det_dn, nsq, exp_half_sq]
  field_simp

lemma profilePair_false_diagonalExp_mul_unipotent (G : ℝ × ℝ → ℂ) (s r x : ℝ) : fG G false (dg s r * nx x) =
    G (s, Real.sinh r ^ 2 + (Real.exp r * x / 2) ^ 2) := by
  rw [fG, if_pos (by rw [det_dn]; exact Real.exp_pos s), logDet_diagonalExp_mul_unipotent, radialCoord_diagonalExp_mul_unipotent]
  simp

lemma profilePair_true_diagonalExp_mul_unipotent (G : ℝ × ℝ → ℂ) (s r x : ℝ) : fG G true (dg s r * nx x) =
    (G (s, Real.sinh r ^ 2 + (Real.exp r * x / 2) ^ 2) + tl G s (Real.sinh r ^ 2 + (Real.exp r * x / 2) ^ 2) /
      (1 + (Real.sinh r ^ 2 + (Real.exp r * x / 2) ^ 2 : ℝ))) *
      (((Real.cosh r : ℂ) - (Real.exp r * x / 2 : ℝ) * I) ^ 2 /
        ((Real.cosh r ^ 2 + (Real.exp r * x / 2) ^ 2 : ℝ) : ℂ)) := by
  have hc : conj (pp (dg s r * nx x)) =
      (Real.exp (s / 2) : ℂ) * ((Real.cosh r : ℂ) - (Real.exp r * x / 2 : ℝ) * I) := by
    rw [pp_dg_mul_nx, map_mul, map_add, map_mul, conj_ofReal, conj_ofReal, conj_ofReal, conj_I]
    ring
  have hE : (Real.exp (s / 2) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  have hD : ((Real.cosh r ^ 2 + (Real.exp r * x / 2) ^ 2 : ℝ) : ℂ) ≠ 0 := by
    have : 0 < Real.cosh r ^ 2 + (Real.exp r * x / 2) ^ 2 := by
      have := Real.cosh_pos r
      positivity
    exact_mod_cast this.ne'
  rw [fG, if_pos (by rw [det_dn]; exact Real.exp_pos s), logDet_diagonalExp_mul_unipotent, radialCoord_diagonalExp_mul_unipotent, if_pos rfl, hc, pp_dg_mul_nx, nsq]
  congr 1
  push_cast at hD ⊢
  field_simp

lemma Ab_of (f : RealGL2 → ℂ) (P : ℝ → ℂ) (s r : ℝ) (h : ∀ x, f (dg s r * nx x) = P (Real.exp r * x / 2)) :
    AbelTransform₂ f s r = 2 * ∫ t, P t := by
  have h1 : ∫ x : ℝ, f (dg s r * nx x) = ∫ x : ℝ, P ((Real.exp r / 2) * x) := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [h]
    congr 1
    ring
  rw [AbelTransform₂, h1, Measure.integral_comp_mul_left]
  have : |(Real.exp r / 2)⁻¹| = 2 * Real.exp (-r) := by
    rw [abs_of_pos (by positivity), Real.exp_neg]
    field_simp
  rw [this, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
  have h2 : Real.exp r * (2 * Real.exp (-r)) = 2 := by
    rw [Real.exp_neg]
    field_simp
  rw [h2]
  simp

lemma Ab_false (G : ℝ × ℝ → ℂ) (s r : ℝ) :
    AbelTransform₂ (fG G false) s r = 2 * ∫ t : ℝ, G (s, Real.sinh r ^ 2 + t ^ 2) :=
  Ab_of _ (fun t => G (s, Real.sinh r ^ 2 + t ^ 2)) s r fun x => profilePair_false_diagonalExp_mul_unipotent G s r x

lemma Ab_true (G : ℝ × ℝ → ℂ) (s r : ℝ) :
    AbelTransform₂ (fG G true) s r = 2 * ∫ t : ℝ, (G (s, Real.sinh r ^ 2 + t ^ 2) + tl G s (Real.sinh r ^ 2 + t ^ 2) /
      (1 + (Real.sinh r ^ 2 + t ^ 2 : ℝ))) *
      (((Real.cosh r : ℂ) - (t : ℝ) * I) ^ 2 / ((Real.cosh r ^ 2 + t ^ 2 : ℝ) : ℂ)) :=
  Ab_of _ (fun t => (G (s, Real.sinh r ^ 2 + t ^ 2) + tl G s (Real.sinh r ^ 2 + t ^ 2) /
      (1 + (Real.sinh r ^ 2 + t ^ 2 : ℝ))) *
      (((Real.cosh r : ℂ) - (t : ℝ) * I) ^ 2 / ((Real.cosh r ^ 2 + t ^ 2 : ℝ) : ℂ))) s r fun x => profilePair_true_diagonalExp_mul_unipotent G s r x

end QuaternionJacquetLanglands.AbelTransformCalculus
end
end
section
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace QuaternionJacquetLanglands.AbelTransformCalculus

lemma bound {k : ℝ → ℂ} (hs : HasCompactSupport k) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, C < x → k x = 0 := by
  obtain ⟨C, hC⟩ := hs.isCompact.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max C 0, le_max_right _ _, fun x hx => ?_⟩
  by_contra h
  have h1 := hC (subset_tsupport _ h)
  simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h1
  have h2 := le_abs_self x
  have h3 := le_max_left C 0
  linarith

lemma sq_bd {C x : ℝ} (hC : 0 ≤ C) (h : x ^ 2 ≤ C) : x ∈ Icc (-(C + 1)) (C + 1) := by
  constructor <;> nlinarith

lemma cs1 {k : ℝ → ℂ} {C v : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, C < x → k x = 0) (hv : 0 ≤ v) :
    HasCompactSupport (fun t : ℝ => k (v + t ^ 2)) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(C + 1)) (b := C + 1)) ?_
  intro t ht
  refine sq_bd hC0 ?_
  by_contra h
  exact ht (hC _ (by nlinarith))

lemma int1 {k : ℝ → ℂ} (hk : Continuous k) (hs : HasCompactSupport k) {v : ℝ} (hv : 0 ≤ v) :
    Integrable (fun t : ℝ => k (v + t ^ 2)) := by
  obtain ⟨C, hC0, hC⟩ := bound hs
  exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (cs1 hC0 hC hv)

lemma int2 {k : ℝ → ℂ} (hk : Continuous k) (hs : HasCompactSupport k) {v : ℝ} (hv : 0 ≤ v) :
    Integrable (fun p : ℝ × ℝ => k (v + p.1 ^ 2 + p.2 ^ 2)) := by
  obtain ⟨C, hC0, hC⟩ := bound hs
  refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
  refine HasCompactSupport.of_support_subset_isCompact
    ((isCompact_Icc (a := -(C + 1)) (b := C + 1)).prod (isCompact_Icc (a := -(C + 1)) (b := C + 1))) ?_
  intro p hp
  have h0 : v + p.1 ^ 2 + p.2 ^ 2 ≤ C := by
    by_contra h
    exact hp (hC _ (by linarith))
  exact ⟨sq_bd hC0 (by nlinarith [sq_nonneg p.2]), sq_bd hC0 (by nlinarith [sq_nonneg p.1])⟩

lemma tail_deriv {k : ℝ → ℂ} (hk : Continuous k) (hs : HasCompactSupport k) (x : ℝ) :
    HasDerivAt (fun x => ∫ y in Ioi x, k y) (-k x) x := by
  have hi : Integrable k := hk.integrable_of_hasCompactSupport hs
  have h1 : (fun x => ∫ y in Ioi x, k y) = fun x => (∫ y in x..0, k y) + ∫ y in Ioi (0 : ℝ), k y := by
    funext x
    exact (intervalIntegral.integral_interval_add_Ioi hi.integrableOn hi.integrableOn).symm
  rw [h1]
  exact (intervalIntegral.integral_hasDerivAt_left (hk.intervalIntegrable _ _)
    hk.stronglyMeasurable.stronglyMeasurableAtFilter hk.continuousAt).add_const _

lemma tail_zero {k : ℝ → ℂ} {C x : ℝ} (hC : ∀ x, C < x → k x = 0) (hx : C ≤ x) : ∫ y in Ioi x, k y = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun y hy => hC y (lt_of_le_of_lt hx hy)

lemma polar (k : ℝ → ℂ) (v : ℝ) :
    ∫ p : ℝ × ℝ, k (v + p.1 ^ 2 + p.2 ^ 2) =
      (∫ ρ in Ioi (0 : ℝ), (ρ : ℂ) * k (v + ρ ^ 2)) * (2 * Real.pi : ℝ) := by
  rw [← integral_comp_polarCoord_symm (fun p : ℝ × ℝ => k (v + p.1 ^ 2 + p.2 ^ 2))]
  have h1 : ∫ p in polarCoord.target, p.1 • k (v + (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) =
      ∫ p in polarCoord.target, ((p.1 : ℂ) * k (v + p.1 ^ 2)) * (1 : ℂ) := by
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    have : v + (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = v + p.1 ^ 2 := by
      have := Real.sin_sq_add_cos_sq p.2
      nlinarith
    simp [polarCoord_symm_apply, this]
  rw [h1, polarCoord_target, Measure.volume_eq_prod,
    setIntegral_prod_mul (fun ρ : ℝ => (ρ : ℂ) * k (v + ρ ^ 2)) (fun _ : ℝ => (1 : ℂ))]
  congr 1
  simp only [integral_const, measureReal_restrict_apply_univ, Real.volume_real_Ioo]
  rw [max_eq_left (by linarith [Real.pi_pos]), Complex.real_smul]
  push_cast
  ring

lemma radial {k : ℝ → ℂ} (hk : Continuous k) (hs : HasCompactSupport k) {v : ℝ} (hv : 0 ≤ v) :
    ∫ ρ in Ioi (0 : ℝ), (-(2 * (ρ : ℂ) * k (v + ρ ^ 2))) = -∫ y in Ioi v, k y := by
  obtain ⟨C, hC0, hC⟩ := bound hs
  have hQ : ∀ ρ : ℝ, HasDerivAt (fun ρ : ℝ => ∫ y in Ioi (v + ρ ^ 2), k y) (-(2 * (ρ : ℂ) * k (v + ρ ^ 2))) ρ := by
    intro ρ
    have h1 : HasDerivAt (fun ρ : ℝ => v + ρ ^ 2) (2 * ρ) ρ := by
      simpa using ((hasDerivAt_id ρ).pow 2).const_add v
    refine ((tail_deriv hk hs (v + ρ ^ 2)).scomp ρ h1).congr_deriv ?_
    rw [Complex.real_smul]
    push_cast
    ring
  have hlim : Tendsto (fun ρ : ℝ => ∫ y in Ioi (v + ρ ^ 2), k y) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (C + 1)] with ρ h1
    exact (tail_zero hC (by nlinarith)).symm
  have hint : IntegrableOn (fun ρ : ℝ => -(2 * (ρ : ℂ) * k (v + ρ ^ 2))) (Ioi 0) := by
    refine Integrable.integrableOn (Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_)
    refine HasCompactSupport.of_support_subset_isCompact (cs1 hC0 hC hv).isCompact fun t ht => ?_
    refine subset_tsupport _ fun h0 => ht ?_
    have h0' : k (v + t ^ 2) = 0 := h0
    simp [h0']
  have := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun x _ => hQ x) hint hlim
  rw [this]
  simp

lemma polar_full {k : ℝ → ℂ} (hk : Continuous k) (hs : HasCompactSupport k) {v : ℝ} (hv : 0 ≤ v) :
    ∫ τ : ℝ, ∫ t : ℝ, k (v + τ ^ 2 + t ^ 2) = (Real.pi : ℂ) * ∫ y in Ioi v, k y := by
  have h1 := integral_prod _ (int2 hk hs hv)
  simp only at h1
  rw [← h1, ← Measure.volume_eq_prod, polar]
  have h2 := radial hk hs hv
  have h3 : ∫ ρ in Ioi (0 : ℝ), (ρ : ℂ) * k (v + ρ ^ 2) = (1 / 2) * ∫ y in Ioi v, k y := by
    have : ∀ ρ : ℝ, (ρ : ℂ) * k (v + ρ ^ 2) = (-(1 / 2) : ℂ) * (-(2 * (ρ : ℂ) * k (v + ρ ^ 2))) := by
      intro ρ
      ring
    simp_rw [this]
    rw [integral_const_mul, h2]
    ring
  rw [h3]
  push_cast
  ring

lemma sinh_subst (H : ℝ → ℂ) : ∫ r : ℝ, (Real.cosh r : ℂ) * H (Real.sinh r) = ∫ τ, H τ := by
  have := integral_image_eq_integral_abs_deriv_smul (s := univ) (f := Real.sinh) (f' := Real.cosh)
    MeasurableSet.univ (fun x _ => (Real.hasDerivAt_sinh x).hasDerivWithinAt) Real.sinh_injective.injOn H
  rw [image_univ, Real.sinh_surjective.range_eq] at this
  simp only [Measure.restrict_univ] at this
  rw [this]
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  simp only [abs_of_pos (Real.cosh_pos r), Complex.real_smul]

end QuaternionJacquetLanglands.AbelTransformCalculus
end
end
section
open MeasureTheory Filter Set Complex
open scoped Topology
noncomputable section
namespace QuaternionJacquetLanglands.AbelTransformCalculus

lemma slice_cont {G : ℝ × ℝ → ℂ} (hG : IsContinuousCompactSupport₈ G) (s : ℝ) : Continuous fun u => G (s, u) :=
  hG.1.comp (by fun_prop)

lemma slice_cs {G : ℝ × ℝ → ℂ} (hG : IsContinuousCompactSupport₈ G) (s : ℝ) : HasCompactSupport fun u => G (s, u) := by
  refine HasCompactSupport.of_support_subset_isCompact (hG.2.isCompact.image continuous_snd) fun u hu => ?_
  exact ⟨(s, u), subset_tsupport _ hu, rfl⟩

lemma key (g T D t c : ℂ) (hD0 : D ≠ 0) (hD : D = c ^ 2 + t ^ 2) :
    ((1 * T + (t + c * I) * (-(2 * t) * g)) * D - (t + c * I) * T * (2 * t)) / D ^ 2 =
      (g + T / D) * ((c - t * I) ^ 2 / D) - g := by
  have h1 : (c - t * I) ^ 2 = D - 2 * t * (t + c * I) := by
    linear_combination t ^ 2 * I_sq - hD
  rw [h1]
  field_simp
  ring

lemma exact_deriv {k : ℝ → ℂ} (hk : Continuous k) (hs : HasCompactSupport k) (r t : ℝ) :
    HasDerivAt (fun t : ℝ => ((t : ℂ) + Real.cosh r * I) * (∫ y in Ioi (Real.sinh r ^ 2 + t ^ 2), k y) /
        ((1 + (Real.sinh r ^ 2 + t ^ 2) : ℝ) : ℂ))
      ((k (Real.sinh r ^ 2 + t ^ 2) + (∫ y in Ioi (Real.sinh r ^ 2 + t ^ 2), k y) /
        ((1 + (Real.sinh r ^ 2 + t ^ 2) : ℝ) : ℂ)) *
        (((Real.cosh r : ℂ) - (t : ℝ) * I) ^ 2 / ((Real.cosh r ^ 2 + t ^ 2 : ℝ) : ℂ)) -
        k (Real.sinh r ^ 2 + t ^ 2)) t := by
  have hc : ((Real.cosh r ^ 2 + t ^ 2 : ℝ) : ℂ) = ((1 + (Real.sinh r ^ 2 + t ^ 2) : ℝ) : ℂ) := by
    rw [Real.cosh_sq]
    push_cast
    ring
  have hD0 : ((1 + (Real.sinh r ^ 2 + t ^ 2) : ℝ) : ℂ) ≠ 0 := by
    have : 0 < 1 + (Real.sinh r ^ 2 + t ^ 2) := by positivity
    exact_mod_cast this.ne'
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) + Real.cosh r * I) 1 t :=
    (hasDerivAt_id t).ofReal_comp.add_const _
  have hv : HasDerivAt (fun t : ℝ => Real.sinh r ^ 2 + t ^ 2) (2 * t) t := by
    simpa using ((hasDerivAt_id t).pow 2).const_add (Real.sinh r ^ 2)
  have h2 : HasDerivAt (fun t : ℝ => ∫ y in Ioi (Real.sinh r ^ 2 + t ^ 2), k y)
      (-(2 * (t : ℂ)) * k (Real.sinh r ^ 2 + t ^ 2)) t := by
    refine ((tail_deriv hk hs (Real.sinh r ^ 2 + t ^ 2)).scomp t hv).congr_deriv ?_
    rw [Complex.real_smul]
    push_cast
    ring
  have h3 : HasDerivAt (fun t : ℝ => ((1 + (Real.sinh r ^ 2 + t ^ 2) : ℝ) : ℂ)) (2 * (t : ℂ)) t := by
    refine (hv.const_add 1).ofReal_comp.congr_deriv ?_
    push_cast
    ring
  refine ((h1.mul h2).div h3 hD0).congr_deriv ?_
  rw [hc]
  refine key _ _ _ _ _ hD0 ?_
  rw [← hc]
  push_cast
  ring

lemma ab_int {k : ℝ → ℂ} (hk : Continuous k) (hs : HasCompactSupport k) (r : ℝ) :
    ∫ t : ℝ, (k (Real.sinh r ^ 2 + t ^ 2) + (∫ y in Ioi (Real.sinh r ^ 2 + t ^ 2), k y) /
        ((1 + (Real.sinh r ^ 2 + t ^ 2) : ℝ) : ℂ)) *
        (((Real.cosh r : ℂ) - (t : ℝ) * I) ^ 2 / ((Real.cosh r ^ 2 + t ^ 2 : ℝ) : ℂ)) =
      ∫ t : ℝ, k (Real.sinh r ^ 2 + t ^ 2) := by
  obtain ⟨C, hC0, hC⟩ := bound hs
  have hv : 0 ≤ Real.sinh r ^ 2 := sq_nonneg _
  have hfalse := int1 hk hs hv
  have hTc : Continuous fun u : ℝ => ∫ y in Ioi u, k y :=
    continuous_iff_continuousAt.2 fun u => (tail_deriv hk hs u).continuousAt
  have hpos : ∀ t : ℝ, ((Real.cosh r ^ 2 + t ^ 2 : ℝ) : ℂ) ≠ 0 := fun t => by
    have : 0 < Real.cosh r ^ 2 + t ^ 2 := by
      have := Real.cosh_pos r
      positivity
    exact_mod_cast this.ne'
  have hpos2 : ∀ t : ℝ, ((1 + (Real.sinh r ^ 2 + t ^ 2) : ℝ) : ℂ) ≠ 0 := fun t => by
    have : 0 < 1 + (Real.sinh r ^ 2 + t ^ 2) := by positivity
    exact_mod_cast this.ne'
  have norms_le_uniformBound : ∀ t : ℝ, C + 1 ≤ |t| → C < Real.sinh r ^ 2 + t ^ 2 := fun t ht => by
    have : |t| ^ 2 = t ^ 2 := sq_abs t
    nlinarith
  have hT0 : ∀ t : ℝ, C + 1 ≤ |t| → ∫ y in Ioi (Real.sinh r ^ 2 + t ^ 2), k y = 0 :=
    fun t ht => tail_zero hC (norms_le_uniformBound t ht).le
  have hint : Integrable fun t : ℝ => (k (Real.sinh r ^ 2 + t ^ 2) +
      (∫ y in Ioi (Real.sinh r ^ 2 + t ^ 2), k y) / ((1 + (Real.sinh r ^ 2 + t ^ 2) : ℝ) : ℂ)) *
      (((Real.cosh r : ℂ) - (t : ℝ) * I) ^ 2 / ((Real.cosh r ^ 2 + t ^ 2 : ℝ) : ℂ)) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · refine Continuous.mul (Continuous.add (hk.comp (by fun_prop))
        (Continuous.div (hTc.comp (by fun_prop)) (by fun_prop) hpos2))
        (Continuous.div (by fun_prop) (by fun_prop) hpos)
    · refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(C + 1)) (b := C + 1)) fun t ht => ?_
      by_contra h
      have h1 : C + 1 ≤ |t| := by
        by_contra h2
        exact h (abs_le.1 (not_le.1 h2).le)
      apply ht
      simp [hT0 t h1, hC _ (norms_le_uniformBound t h1)]
  have h0 : ∀ F : Filter ℝ, (∀ᶠ t in F, C + 1 ≤ |t|) → Tendsto (fun t : ℝ => ((t : ℂ) + Real.cosh r * I) *
      (∫ y in Ioi (Real.sinh r ^ 2 + t ^ 2), k y) / ((1 + (Real.sinh r ^ 2 + t ^ 2) : ℝ) : ℂ)) F (𝓝 0) := by
    intro F hF
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hF] with t ht
    simp [hT0 t ht]
  have hbot : ∀ᶠ t : ℝ in atBot, C + 1 ≤ |t| := by
    filter_upwards [eventually_le_atBot (-(C + 1))] with t ht
    exact le_trans (by linarith) (neg_le_abs t)
  have htop : ∀ᶠ t : ℝ in atTop, C + 1 ≤ |t| := by
    filter_upwards [eventually_ge_atTop (C + 1)] with t ht
    exact le_trans ht (le_abs_self t)
  have := integral_of_hasDerivAt_of_tendsto (exact_deriv hk hs r) (hint.sub hfalse) (h0 _ hbot) (h0 _ htop)
  rw [sub_self] at this
  have h2 := integral_sub hint hfalse
  rw [h2] at this
  exact sub_eq_zero.1 this

theorem abelTransformEquality_aux : AbelTransformEquality := by
  intro G hG
  refine ⟨fun s r => ?_, fun s r => ?_, fun s => ?_⟩
  · rw [Ab_true, Ab_false, ← ab_int (slice_cont hG s) (slice_cs hG s) r]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [tl, Complex.ofReal_add, Complex.ofReal_one]
  · rw [Ab_false, Ab_false, Real.sinh_neg, neg_sq]
  · have h1 := sinh_subst fun τ => 2 * ∫ t : ℝ, G (s, τ ^ 2 + t ^ 2)
    have h2 := polar_full (slice_cont hG s) (slice_cs hG s) (le_refl 0)
    simp only [zero_add] at h2
    simp only [mass, Ab_false]
    rw [h1, integral_const_mul, h2, tl]
    ring

end QuaternionJacquetLanglands.AbelTransformCalculus
end
end
section
open MeasureTheory Filter Set Complex
open scoped Topology
noncomputable section
namespace QuaternionJacquetLanglands.AbelTransformCalculus

def SinhSquareProfile (g : ℝ → ℝ) (v : ℝ) : ℂ := (g (Real.arsinh (√v)) : ℝ)

def AbelOperator (P : ℝ → ℂ) (u : ℝ) : ℂ := ∫ t : ℝ, P (u + t ^ 2)

lemma Q_low {g : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (h0 : ∀ r, |r| < δ → g r = 0) {v : ℝ}
    (hv : v < Real.sinh δ ^ 2) : SinhSquareProfile g v = 0 := by
  have h1 : √v < Real.sinh δ := (Real.sqrt_lt' (Real.sinh_pos_iff.2 hδ)).2 hv
  have h2 := Real.arsinh_lt_arsinh.2 h1
  rw [Real.arsinh_sinh] at h2
  have h3 : 0 ≤ Real.arsinh (√v) := Real.arsinh_nonneg_iff.2 (Real.sqrt_nonneg _)
  simp [SinhSquareProfile, h0 _ (abs_lt.2 ⟨by linarith, h2⟩)]

lemma Q_smooth {g : ℝ → ℝ} {δ : ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hδ : 0 < δ) (h0 : ∀ r, |r| < δ → g r = 0) :
    ContDiff ℝ (⊤ : ℕ∞) (SinhSquareProfile g) := by
  rw [contDiff_iff_contDiffAt]
  intro v
  rcases lt_or_ge 0 v with hv | hv
  · have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun v : ℝ => √v) v := Real.contDiffAt_sqrt hv.ne'
    have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun v : ℝ => g (Real.arsinh (√v))) v :=
      hg.contDiffAt.comp v (Real.contDiff_arsinh.contDiffAt.comp v h1)
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp v h2
  · have h1 : v < Real.sinh δ ^ 2 := lt_of_le_of_lt hv (pow_pos (Real.sinh_pos_iff.2 hδ) 2)
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h1] with w hw
    exact Q_low hδ h0 hw

lemma Q_cs {g : ℝ → ℝ} {δ : ℝ} (hs : HasCompactSupport g) (hδ : 0 < δ) (h0 : ∀ r, |r| < δ → g r = 0) :
    HasCompactSupport (SinhSquareProfile g) := by
  obtain ⟨R, hR0, hR⟩ := bound (k := fun r => (g r : ℂ)) (hs.comp_left (g := Complex.ofReal) (by simp))
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := 0) (b := Real.sinh R ^ 2)) fun v hv => ?_
  constructor
  · by_contra h
    exact hv (Q_low hδ h0 (lt_of_lt_of_le (not_le.1 h) (sq_nonneg _)))
  · by_contra h
    have h1 : Real.sinh R < √v := (Real.lt_sqrt (Real.sinh_nonneg_iff.2 hR0)).2 (not_le.1 h)
    have h2 := Real.arsinh_lt_arsinh.2 h1
    rw [Real.arsinh_sinh] at h2
    exact hv (hR _ h2)

lemma Q_sinh {g : ℝ → ℝ} (hev : ∀ r, g (-r) = g r) (r : ℝ) : SinhSquareProfile g (Real.sinh r ^ 2) = g r := by
  rw [SinhSquareProfile, Real.sqrt_sq_eq_abs]
  rcases le_total 0 r with h | h
  · rw [abs_of_nonneg (Real.sinh_nonneg_iff.2 h), Real.arsinh_sinh]
  · rw [abs_of_nonpos (Real.sinh_nonpos_iff.2 h), ← Real.sinh_neg, Real.arsinh_sinh, hev]

lemma int1' {k : ℝ → ℂ} (hk : Continuous k) (hs : HasCompactSupport k) (v : ℝ) :
    Integrable (fun t : ℝ => k (v + t ^ 2)) := by
  obtain ⟨C, hC0, hC⟩ := bound hs
  refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -(C + |v| + 1)) (b := C + |v| + 1)) fun t ht => ?_
  refine sq_bd (by positivity) ?_
  by_contra h
  exact ht (hC _ (by linarith [neg_abs_le v, not_le.1 h]))

lemma hasDerivAt_Av {P : ℝ → ℂ} (hd : Differentiable ℝ P) (hs : HasCompactSupport P) (hc' : Continuous (deriv P))
    (hs' : HasCompactSupport (deriv P)) (u0 : ℝ) : HasDerivAt (AbelOperator P) (AbelOperator (deriv P) u0) u0 := by
  obtain ⟨C, hC0, hC⟩ := bound hs'
  obtain ⟨M, hM⟩ := hc'.bounded_above_of_compact_support hs'
  have hL : 0 ≤ C + |u0| + 1 := by positivity
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (F := fun u t : ℝ => P (u + t ^ 2))
    (F' := fun u t : ℝ => deriv P (u + t ^ 2)) (x₀ := u0) (s := Metric.ball u0 1)
    (bound := (Icc (-(C + |u0| + 1 + 1)) (C + |u0| + 1 + 1)).indicator fun _ => M)
    (Metric.ball_mem_nhds _ one_pos)
    (Eventually.of_forall fun u => (int1' hd.continuous hs u).aestronglyMeasurable)
    (int1' hd.continuous hs u0) (int1' hc' hs' u0).aestronglyMeasurable
    (ae_of_all _ fun t u hu => ?_) ((continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc)
    (ae_of_all _ fun t u _ => (hd (u + t ^ 2)).hasDerivAt.comp_add_const u (t ^ 2))
  · exact this.2
  · by_cases ht : t ∈ Icc (-(C + |u0| + 1 + 1)) (C + |u0| + 1 + 1)
    · rw [indicator_of_mem ht]
      exact hM _
    · rw [indicator_of_notMem ht]
      have h1 : ¬ t ^ 2 ≤ C + |u0| + 1 := mt (sq_bd hL) ht
      have h2 : |u - u0| < 1 := by simpa [Real.dist_eq] using hu
      have h3 := (abs_lt.1 h2).1
      have h4 := neg_abs_le u0
      rw [hC _ (by linarith [not_le.1 h1])]
      simp

lemma contDiff_Av (n : ℕ) : ∀ P : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) P → HasCompactSupport P → ContDiff ℝ n (AbelOperator P) := by
  have hb : ∀ P : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) P → HasCompactSupport P →
      ContDiff ℝ (⊤ : ℕ∞) (deriv P) ∧ HasCompactSupport (deriv P) ∧ ∀ u, HasDerivAt (AbelOperator P) (AbelOperator (deriv P) u) u := by
    intro P hP hs
    have h1 := contDiff_infty_iff_deriv.1 hP
    exact ⟨h1.2, hs.deriv, hasDerivAt_Av h1.1 hs h1.2.continuous hs.deriv⟩
  induction n with
  | zero =>
    intro P hP hs
    have := (hb P hP hs).2.2
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun u => (this u).continuousAt)
  | succ n ih =>
    intro P hP hs
    obtain ⟨h1, h2, h3⟩ := hb P hP hs
    have e : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by norm_cast
    rw [e, contDiff_succ_iff_deriv]
    refine ⟨fun u => (h3 u).differentiableAt, by simp, ?_⟩
    have : deriv (AbelOperator P) = AbelOperator (deriv P) := funext fun u => (h3 u).deriv
    rw [this]
    exact ih _ h1 h2

lemma abel_inv {Q : ℝ → ℂ} (hQ : ContDiff ℝ (⊤ : ℕ∞) Q) (hs : HasCompactSupport Q) {v : ℝ} (hv : 0 ≤ v) :
    ∫ t : ℝ, AbelOperator (deriv Q) (v + t ^ 2) = -(Real.pi * Q v) := by
  have h1 := contDiff_infty_iff_deriv.1 hQ
  have h2 := polar_full h1.2.continuous hs.deriv hv
  obtain ⟨C, hC0, hC⟩ := bound hs
  have h3 : Tendsto Q atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop C] with x hx
    exact (hC x hx).symm
  have h4 := integral_Ioi_of_hasDerivAt_of_tendsto' (a := v) (fun x _ => (h1.1 x).hasDerivAt)
    (h1.2.continuous.integrable_of_hasCompactSupport hs.deriv).integrableOn h3
  simp only [AbelOperator]
  rw [h2, h4]
  ring

end QuaternionJacquetLanglands.AbelTransformCalculus
end
end
section
open MeasureTheory Filter Set Complex
open scoped Topology
noncomputable section
namespace QuaternionJacquetLanglands.AbelTransformCalculus

def AbelInversionProductFunction (β g : ℝ → ℝ) (p : ℝ × ℝ) : ℂ :=
  (β p.1 : ℂ) * (-(1 / (Real.pi : ℂ)) * AbelOperator (deriv (SinhSquareProfile g)) p.2) * (Real.smoothTransition (p.2 + 1) : ℂ) / 2

lemma contDiff_Gf {β g : ℝ → ℝ} {δ : ℝ} (hβ : ContDiff ℝ (⊤ : ℕ∞) β) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hs : HasCompactSupport g) (hδ : 0 < δ) (h0 : ∀ r, |r| < δ → g r = 0) : ContDiff ℝ (⊤ : ℕ∞) (AbelInversionProductFunction β g) := by
  have hQ := Q_smooth hg hδ h0
  have hd := (contDiff_infty_iff_deriv.1 hQ).2
  have h1 : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × ℝ => (β p.1 : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (hβ.comp contDiff_fst)
  have hA : ContDiff ℝ (⊤ : ℕ∞) (AbelOperator (deriv (SinhSquareProfile g))) :=
    contDiff_infty.2 fun n => contDiff_Av n _ hd (Q_cs hs hδ h0).deriv
  have h2 : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × ℝ => -(1 / (Real.pi : ℂ)) * AbelOperator (deriv (SinhSquareProfile g)) p.2 :=
    contDiff_const.mul (hA.comp contDiff_snd)
  have h3 : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × ℝ => (Real.smoothTransition (p.2 + 1) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp (contDiff_snd.add contDiff_const))
  exact ((h1.mul h2).mul h3).div_const 2

lemma hasCompactSupport_Gf {β g : ℝ → ℝ} {δ : ℝ} (hβ : HasCompactSupport β)
    (hs : HasCompactSupport g) (hδ : 0 < δ) (h0 : ∀ r, |r| < δ → g r = 0) : HasCompactSupport (AbelInversionProductFunction β g) := by
  obtain ⟨C, hC0, hC⟩ := bound (Q_cs hs hδ h0).deriv
  refine HasCompactSupport.of_support_subset_isCompact
    (hβ.isCompact.prod (isCompact_Icc (a := -1) (b := C))) fun p hp => ?_
  refine ⟨subset_tsupport _ fun h => hp ?_, ?_, ?_⟩
  · simp [AbelInversionProductFunction, show β p.1 = 0 from h]
  · by_contra h
    apply hp
    have : Real.smoothTransition (p.2 + 1) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith [not_le.1 h])
    simp [AbelInversionProductFunction, this]
  · by_contra h
    apply hp
    have : AbelOperator (deriv (SinhSquareProfile g)) p.2 = 0 := by
      have h1 : ∀ t : ℝ, deriv (SinhSquareProfile g) (p.2 + t ^ 2) = 0 := fun t =>
        hC _ (by nlinarith [not_le.1 h, sq_nonneg t])
      simp [AbelOperator, h1]
    simp [AbelInversionProductFunction, this]

theorem abelSurjectivity_aux : AbelSurjectivity := by
  intro β g δ hβ hβs hg hgs hev hδ h0
  have hsm := contDiff_Gf hβ hg hgs hδ h0
  have hcs := hasCompactSupport_Gf hβs hgs hδ h0
  have hfalse : ∀ s r, AbelTransform₂ (fG (AbelInversionProductFunction β g) false) s r = β s * g r := by
    intro s r
    have h1 : ∀ t : ℝ, AbelInversionProductFunction β g (s, Real.sinh r ^ 2 + t ^ 2) =
        ((β s : ℂ) * (-(1 / (Real.pi : ℂ))) / 2) * AbelOperator (deriv (SinhSquareProfile g)) (Real.sinh r ^ 2 + t ^ 2) := by
      intro t
      have : Real.smoothTransition (Real.sinh r ^ 2 + t ^ 2 + 1) = 1 :=
        Real.smoothTransition.one_of_one_le (by nlinarith [sq_nonneg (Real.sinh r), sq_nonneg t])
      simp only [AbelInversionProductFunction, this]
      push_cast
      ring
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [Ab_false]
    simp_rw [h1]
    rw [integral_const_mul, abel_inv (Q_smooth hg hδ h0) (Q_cs hgs hδ h0) (sq_nonneg _), Q_sinh hev]
    field_simp
  refine ⟨fG (AbelInversionProductFunction β g), ⟨AbelInversionProductFunction β g, hsm, hcs, fun _ => rfl⟩, fun b s r => ?_⟩
  cases b
  · exact hfalse s r
  · rw [(abelTransformEquality_aux _ ⟨hsm.continuous, hcs⟩).1, hfalse]

end QuaternionJacquetLanglands.AbelTransformCalculus

namespace QuaternionJacquetLanglands

theorem abelTransformEquality_holds : AbelTransformEquality := AbelTransformCalculus.abelTransformEquality_aux
theorem abelSurjectivity_holds : AbelSurjectivity := AbelTransformCalculus.abelSurjectivity_aux

end QuaternionJacquetLanglands
end
end
section
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace QuaternionJacquetLanglands
namespace AbelTransformInjectivity

lemma bound {k : ℝ → ℂ} (hs : HasCompactSupport k) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, C < x → k x = 0 := by
  obtain ⟨C, hC⟩ := hs.isCompact.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max C 0, le_max_right _ _, fun x hx => ?_⟩
  by_contra h
  have h1 := hC (subset_tsupport _ h)
  simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h1
  have h2 := le_abs_self x
  have h3 := le_max_left C 0
  linarith

lemma sq_bd {C x : ℝ} (hC : 0 ≤ C) (h : x ^ 2 ≤ C) : x ∈ Icc (-(C + 1)) (C + 1) := by
  constructor <;> nlinarith

lemma int1 {k : ℝ → ℂ} (hk : Continuous k) (hs : HasCompactSupport k) {v : ℝ} (hv : 0 ≤ v) :
    Integrable (fun t : ℝ => k (v + t ^ 2)) := by
  obtain ⟨C, hC0, hC⟩ := bound hs
  refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(C + 1)) (b := C + 1)) ?_
  intro t ht
  refine sq_bd hC0 ?_
  by_contra h
  exact ht (hC _ (by nlinarith))

lemma int2 {k : ℝ → ℂ} (hk : Continuous k) (hs : HasCompactSupport k) {v : ℝ} (hv : 0 ≤ v) :
    Integrable (fun p : ℝ × ℝ => k (v + p.1 ^ 2 + p.2 ^ 2)) := by
  obtain ⟨C, hC0, hC⟩ := bound hs
  refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
  refine HasCompactSupport.of_support_subset_isCompact
    ((isCompact_Icc (a := -(C + 1)) (b := C + 1)).prod (isCompact_Icc (a := -(C + 1)) (b := C + 1))) ?_
  intro p hp
  have h0 : v + p.1 ^ 2 + p.2 ^ 2 ≤ C := by
    by_contra h
    exact hp (hC _ (by linarith))
  exact ⟨sq_bd hC0 (by nlinarith [sq_nonneg p.2]), sq_bd hC0 (by nlinarith [sq_nonneg p.1])⟩

lemma polar {k : ℝ → ℂ} (v : ℝ) :
    ∫ p : ℝ × ℝ, k (v + p.1 ^ 2 + p.2 ^ 2) =
      (∫ ρ in Ioi (0 : ℝ), (ρ : ℂ) * k (v + ρ ^ 2)) * (2 * Real.pi : ℝ) := by
  rw [← integral_comp_polarCoord_symm (fun p : ℝ × ℝ => k (v + p.1 ^ 2 + p.2 ^ 2))]
  have h1 : ∫ p in polarCoord.target, p.1 • k (v + (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) =
      ∫ p in polarCoord.target, ((p.1 : ℂ) * k (v + p.1 ^ 2)) * (1 : ℂ) := by
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    have : v + (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = v + p.1 ^ 2 := by
      have := Real.sin_sq_add_cos_sq p.2
      nlinarith
    simp [polarCoord_symm_apply, this]
  rw [h1, polarCoord_target, Measure.volume_eq_prod,
    setIntegral_prod_mul (fun ρ : ℝ => (ρ : ℂ) * k (v + ρ ^ 2)) (fun _ : ℝ => (1 : ℂ))]
  congr 1
  simp only [integral_const, measureReal_restrict_apply_univ, Real.volume_real_Ioo]
  rw [max_eq_left (by linarith [Real.pi_pos]), Complex.real_smul]
  push_cast
  ring

lemma radial {k : ℝ → ℂ} (hk : Continuous k) {C : ℝ} (hC : ∀ x, C < x → k x = 0) {v : ℝ} (hv : 0 ≤ v) :
    ∫ ρ in Ioi (0 : ℝ), (-(2 * (ρ : ℂ) * k (v + ρ ^ 2))) = -∫ y in v..C, k y := by
  set P : ℝ → ℂ := fun x => ∫ y in x..C, k y with hP
  have hPd : ∀ x, HasDerivAt P (-k x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_left (hk.intervalIntegrable _ _)
      hk.stronglyMeasurable.stronglyMeasurableAtFilter hk.continuousAt
  have hQ : ∀ ρ : ℝ, HasDerivAt (fun ρ : ℝ => P (v + ρ ^ 2)) (-(2 * (ρ : ℂ) * k (v + ρ ^ 2))) ρ := by
    intro ρ
    have h1 : HasDerivAt (fun ρ : ℝ => v + ρ ^ 2) (2 * ρ) ρ := by
      simpa using ((hasDerivAt_id ρ).pow 2).const_add v
    have := (hPd (v + ρ ^ 2)).scomp ρ h1
    have h2 : -(2 * (ρ : ℂ) * k (v + ρ ^ 2)) = (2 * ρ) • -k (v + ρ ^ 2) := by
      rw [Complex.real_smul]
      push_cast
      ring
    rw [h2]
    exact this
  have hzero : ∀ x, C ≤ x → P x = 0 := by
    intro x hx
    show (∫ y in x..C, k y) = 0
    rw [intervalIntegral.integral_symm, neg_eq_zero]
    refine intervalIntegral.integral_zero_ae (ae_of_all _ fun y hy => ?_)
    rw [uIoc_of_le hx] at hy
    exact hC y hy.1
  have hlim : Tendsto (fun ρ : ℝ => P (v + ρ ^ 2)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (|C| + 1), eventually_ge_atTop (0 : ℝ)] with ρ h1 h2
    refine (hzero _ ?_).symm
    nlinarith [le_abs_self C, abs_nonneg C]
  have hint : IntegrableOn (fun ρ : ℝ => -(2 * (ρ : ℂ) * k (v + ρ ^ 2))) (Ioi 0) := by
    refine Integrable.integrableOn (Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_)
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(|C| + 1)) (b := |C| + 1)) ?_
    intro t ht
    refine sq_bd (abs_nonneg C) ?_
    by_contra h
    refine ht ?_
    have : k (v + t ^ 2) = 0 := hC _ (by nlinarith [le_abs_self C])
    simp [this]
  have := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun x _ => hQ x) hint hlim
  rw [this]
  simp [hP]

theorem abel_inj {k : ℝ → ℂ} (hk : Continuous k) (hs : HasCompactSupport k)
    (h0 : ∀ v, 0 ≤ v → ∫ t : ℝ, k (v + t ^ 2) = 0) : ∀ v, 0 ≤ v → k v = 0 := by
  obtain ⟨C, hC0, hC⟩ := bound hs
  have hP : ∀ v, 0 ≤ v → ∫ y in v..C, k y = 0 := by
    intro v hv
    have h1 : ∫ p : ℝ × ℝ, k (v + p.1 ^ 2 + p.2 ^ 2) = 0 := by
      rw [Measure.volume_eq_prod, integral_prod _ (by simpa [Measure.volume_eq_prod] using int2 hk hs hv)]
      have : ∀ t : ℝ, ∫ w : ℝ, k (v + t ^ 2 + w ^ 2) = 0 := fun t => h0 _ (by positivity)
      simp [this]
    rw [polar] at h1
    have h2 : ∫ ρ in Ioi (0 : ℝ), (ρ : ℂ) * k (v + ρ ^ 2) = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact h
      · exfalso
        have := Real.pi_pos
        norm_cast at h
        linarith
    have h3 := radial hk hC hv
    simp only [mul_assoc] at h3
    rw [integral_neg, integral_const_mul, h2] at h3
    simpa using h3.symm
  have hpos : ∀ v, 0 < v → k v = 0 := by
    intro v hv
    have hd : HasDerivAt (fun x => ∫ y in x..C, k y) (-k v) v :=
      intervalIntegral.integral_hasDerivAt_left (hk.intervalIntegrable _ _)
        hk.stronglyMeasurable.stronglyMeasurableAtFilter hk.continuousAt
    have hz : (fun x => ∫ y in x..C, k y) =ᶠ[𝓝 v] fun _ => (0 : ℂ) := by
      filter_upwards [Ioi_mem_nhds hv] with x hx using hP x (le_of_lt hx)
    have := hd.unique ((hasDerivAt_const v (0 : ℂ)).congr_of_eventuallyEq hz)
    simpa using this
  intro v hv
  have hcl : IsClosed {x | k x = 0} := isClosed_eq hk continuous_const
  have hsub : Ioi (0 : ℝ) ⊆ {x | k x = 0} := fun x hx => hpos x hx
  have := hcl.closure_subset_iff.2 hsub
  rw [closure_Ioi] at this
  exact this hv

def chi (u : ℝ) : ℝ := max 0 (min 1 (1 + u))

lemma chi_cont : Continuous chi := by unfold chi; fun_prop

lemma chi_one {u : ℝ} (h : 0 ≤ u) : chi u = 1 := by
  unfold chi
  rw [min_eq_left (by linarith)]
  simp

lemma chi_zero {u : ℝ} (h : u ≤ -1) : chi u = 0 := by
  unfold chi
  rw [min_eq_right (by linarith)]
  exact max_eq_left (by linarith)

def Van (K : ℝ × ℝ → ℂ) (C : ℝ) : Prop := ∀ s t, C < t ∨ C < |s| → K (s, t) = 0

lemma cut_cc {K : ℝ × ℝ → ℂ} {C : ℝ} (hK : Continuous K) (hv : Van K C) :
    IsContinuousCompactSupport₈ (fun x : ℝ × ℝ => (chi x.2 : ℂ) * K x) := by
  have hc := chi_cont
  refine ⟨by fun_prop, HasCompactSupport.of_support_subset_isCompact
    ((isCompact_Icc (a := -C) (b := C)).prod (isCompact_Icc (a := -1) (b := C))) ?_⟩
  rintro ⟨s, t⟩ h
  have h1 : ¬ (C < t ∨ C < |s|) := fun h' => h (by simp [hv s t h'])
  push Not at h1
  have h2 : -1 < t := by
    by_contra h'
    exact h (by simp [chi_zero (not_lt.1 h')])
  exact ⟨abs_le.1 h1.2, h2.le, h1.1⟩

theorem solve {K : ℝ × ℝ → ℂ} {C : ℝ} (hK : Continuous K) (hC : 0 ≤ C) (hv : Van K C) :
    ∃ G, IsContinuousCompactSupport₈ G ∧ ∀ s u, 0 ≤ u → G (s, u) + tl G s u / (1 + u) = K (s, u) := by
  have hden : ∀ t : ℝ, ((1 + max t 0 : ℝ) : ℂ) ≠ 0 := fun t => by
    have : 0 < 1 + max t 0 := by positivity
    exact_mod_cast this.ne'
  set H : ℝ × ℝ → ℂ := fun x => K x / ((1 + max x.2 0 : ℝ) : ℂ) with hH
  have hHc : Continuous H := hK.div (by fun_prop) fun x => hden x.2
  have hHv : Van H C := fun s t h => by simp [hH, hv s t h]
  set m : ℝ → ℝ → ℂ := fun s u => ∫ t in C..u, H (s, t) with hm
  have hmc : Continuous fun x : ℝ × ℝ => m x.1 (max x.2 0) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (x : ℝ × ℝ) t => H (x.1, t)) (hHc.comp (by fun_prop : Continuous fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.2))) (by fun_prop)
  have hmz : ∀ s u, C ≤ u → m s u = 0 := by
    intro s u hu
    refine intervalIntegral.integral_zero_ae (ae_of_all _ fun y hy => ?_)
    rw [uIoc_of_le hu] at hy
    exact hHv s y (Or.inl hy.1)
  have hmv : Van (fun x => m x.1 (max x.2 0) + K x) C := by
    intro s t h
    have h1 : m s (max t 0) = 0 := by
      rcases h with h | h
      · exact hmz _ _ (le_trans h.le (le_max_left _ _))
      · simp only [hm]
        simp [hHv s _ (Or.inr h)]
    simp [h1, hv s t h]
  set G : ℝ × ℝ → ℂ := fun x => (chi x.2 : ℂ) * (m x.1 (max x.2 0) + K x) with hG
  have hGcc : IsContinuousCompactSupport₈ G := cut_cc (hmc.add hK) hmv
  have hGpos : ∀ s t, 0 ≤ t → G (s, t) = m s t + (1 + t) * H (s, t) := by
    intro s t ht
    have h1 : ((1 + t : ℝ) : ℂ) ≠ 0 := by
      have : 0 < 1 + t := by positivity
      exact_mod_cast this.ne'
    simp only [hG, hH, chi_one ht, max_eq_left ht]
    push_cast at h1 ⊢
    field_simp
  refine ⟨G, hGcc, fun s u hu => ?_⟩
  have hd : ∀ t, 0 < t → HasDerivAt (fun t : ℝ => ((1 + t : ℝ) : ℂ) * m s t) (G (s, t)) t := by
    intro t ht
    have h1 : HasDerivAt (m s) (H (s, t)) t :=
      intervalIntegral.integral_hasDerivAt_right ((by fun_prop : Continuous fun t => H (s, t)).intervalIntegrable _ _)
        (by fun_prop : Continuous fun t => H (s, t)).stronglyMeasurable.stronglyMeasurableAtFilter
        (by fun_prop : Continuous fun t => H (s, t)).continuousAt
    have h2 : HasDerivAt (fun t : ℝ => ((1 + t : ℝ) : ℂ)) 1 t := by
      simpa using ((hasDerivAt_id t).const_add 1).ofReal_comp
    have h3 := h2.mul h1
    have h4 : G (s, t) = 1 * m s t + ((1 + t : ℝ) : ℂ) * H (s, t) := by
      rw [hGpos s t ht.le]
      push_cast
      ring
    rw [h4]
    exact h3
  have hint : IntegrableOn (fun t => G (s, t)) (Ioi u) := by
    refine Integrable.integrableOn (Continuous.integrable_of_hasCompactSupport (by have := hGcc.1; fun_prop) ?_)
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1) (b := C)) ?_
    intro t ht
    constructor
    · by_contra h
      exact ht (by simp [hG, chi_zero (not_le.1 h).le])
    · by_contra h
      exact ht (by simp [hG, hmv s t (Or.inl (not_le.1 h))])
  have hlim : Tendsto (fun t : ℝ => ((1 + t : ℝ) : ℂ) * m s t) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop C] with t ht
    simp [hmz s t ht]
  have hcw : ContinuousWithinAt (fun t : ℝ => ((1 + t : ℝ) : ℂ) * m s t) (Ici u) u := by
    have hmcs : Continuous (m s) :=
      intervalIntegral.continuous_primitive (fun _ _ => (by fun_prop : Continuous fun t => H (s, t)).intervalIntegrable _ _) C
    exact (by fun_prop : Continuous fun t : ℝ => ((1 + t : ℝ) : ℂ) * m s t).continuousWithinAt
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto hcw
    (fun x hx => hd x (lt_of_le_of_lt hu hx)) hint hlim
  have h1 : ((1 + u : ℝ) : ℂ) ≠ 0 := by
    have : 0 < 1 + u := by positivity
    exact_mod_cast this.ne'
  have htl : tl G s u = -(((1 + u : ℝ) : ℂ) * m s u) := by
    unfold tl
    rw [hI]
    simp
  rw [htl, hGpos s u hu]
  simp only [hH, max_eq_left hu]
  push_cast at h1 ⊢
  field_simp
  ring

end AbelTransformInjectivity
end QuaternionJacquetLanglands
end
end
section
open scoped ComplexConjugate
open MeasureTheory Filter Matrix Complex Set
noncomputable section
namespace QuaternionJacquetLanglands
namespace AbelTransformInjectivity

lemma rot_val (θ : ℝ) : (rot θ).val = !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ] := rfl
lemma upperUnipotent_val_eq_matrix (x : ℝ) : (nx x).val = !![1, x; 0, 1] := rfl
lemma diagonalExp_val_eq_matrix (s r : ℝ) : (dg s r).val = !![Real.exp (s / 2 + r), 0; 0, Real.exp (s / 2 - r)] := rfl

lemma dn_val (s r x : ℝ) : (dg s r * nx x).val =
    !![Real.exp (s / 2 + r), Real.exp (s / 2 + r) * x; 0, Real.exp (s / 2 - r)] := by
  rw [Units.val_mul, diagonalExp_val_eq_matrix, upperUnipotent_val_eq_matrix, Matrix.mul_fin_two]
  simp

lemma det_realGL2_eq_entries (g : RealGL2) : g.val.det = g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 := Matrix.det_fin_two _

lemma linearPart_re_eq (g : RealGL2) : (pp g).re = (g.val 0 0 + g.val 1 1) / 2 := by simp [pp]
lemma linearPart_im_eq (g : RealGL2) : (pp g).im = (g.val 0 1 - g.val 1 0) / 2 := by simp [pp]
lemma antilinearPart_re_eq (g : RealGL2) : (qq g).re = (g.val 0 0 - g.val 1 1) / 2 := by simp [qq]
lemma antilinearPart_im_eq (g : RealGL2) : (qq g).im = (g.val 0 1 + g.val 1 0) / 2 := by simp [qq]

lemma nsq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

lemma det_eq_norm_sq_sub_norm_sq (g : RealGL2) : g.val.det = ‖pp g‖ ^ 2 - ‖qq g‖ ^ 2 := by
  rw [nsq, nsq, linearPart_re_eq, linearPart_im_eq, antilinearPart_re_eq, antilinearPart_im_eq, det_realGL2_eq_entries]; ring

lemma det_dn (s r x : ℝ) : (dg s r * nx x).val.det = Real.exp s := by
  rw [dn_val, Matrix.det_fin_two_of, mul_zero, sub_zero, ← Real.exp_add]
  congr 1; ring

lemma logDet_diagonalExp_mul_unipotent_eq (s r x : ℝ) : ls (dg s r * nx x) = s := by
  rw [ls, det_dn, Real.log_exp]

lemma radialCoord_diagonalExp_mul_unipotent_eq (s r x : ℝ) : uu (dg s r * nx x) = Real.sinh r ^ 2 + (Real.exp r / 2 * x) ^ 2 := by
  rw [uu, det_dn, nsq, antilinearPart_re_eq, antilinearPart_im_eq, dn_val]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have h1 : Real.exp (s / 2 + r) = Real.exp (s / 2) * Real.exp r := Real.exp_add _ _
  have h2 : Real.exp (s / 2 - r) = Real.exp (s / 2) * (Real.exp r)⁻¹ := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg]
  have h3 : Real.exp s = Real.exp (s / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h4 : Real.sinh r = (Real.exp r - (Real.exp r)⁻¹) / 2 := by
    rw [Real.sinh_eq, Real.exp_neg]
  rw [h1, h2, h3, h4]
  have h5 := Real.exp_ne_zero (s / 2)
  have h6 := Real.exp_ne_zero r
  field_simp
  ring

lemma dg_mul_nx_zero (s r : ℝ) : dg s r * nx 0 = dg s r := by
  apply Units.ext
  rw [dn_val, diagonalExp_val_eq_matrix]
  simp

lemma logDet_diagonalExp (s r : ℝ) : ls (dg s r) = s := by rw [← dg_mul_nx_zero, logDet_diagonalExp_mul_unipotent_eq]
lemma radialCoord_diagonalExp (s r : ℝ) : uu (dg s r) = Real.sinh r ^ 2 := by rw [← dg_mul_nx_zero, radialCoord_diagonalExp_mul_unipotent_eq]; simp

theorem exists_cartan_decomposition_of_det_pos (g : RealGL2) (h : 0 < g.val.det) : ∃ a b : ℝ,
    g = rot a * dg (ls g) (Real.arsinh √(uu g)) * rot b ∧
      pp g = (‖pp g‖ : ℂ) * cexp (((a + b : ℝ) : ℂ) * I) := by
  set A := ‖pp g‖ with hA
  set B := ‖qq g‖ with hB
  have hA0 : 0 ≤ A := norm_nonneg _
  have hB0 : 0 ≤ B := norm_nonneg _
  have hdet : g.val.det = A ^ 2 - B ^ 2 := det_eq_norm_sq_sub_norm_sq g
  set s := ls g with hs
  set D := Real.exp (s / 2) with hD
  have hDpos : 0 < D := Real.exp_pos _
  have hD2 : D ^ 2 = g.val.det := by
    rw [hD, ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (s / 2) = s by push_cast; ring, hs, ls, Real.exp_log h]
  set w := √(uu g) with hw
  have huu : 0 ≤ uu g := by
    rw [uu]; positivity
  have hw2 : w ^ 2 = B ^ 2 / g.val.det := by
    rw [hw, Real.sq_sqrt huu, uu]
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  set r := Real.arsinh w with hr
  have hsinh : Real.sinh r = w := Real.sinh_arsinh w
  have hDw : D * w = B := by
    have : (D * w) ^ 2 = B ^ 2 := by
      rw [mul_pow, hw2, hD2]; field_simp
    exact (sq_eq_sq₀ (by positivity) hB0).1 this
  have hcosh : D * Real.cosh r = A := by
    have h1 : (D * Real.cosh r) ^ 2 = A ^ 2 := by
      rw [mul_pow, Real.cosh_sq, hsinh, hw2, hD2]
      field_simp
      linarith
    exact (sq_eq_sq₀ (by have := Real.cosh_pos r; positivity) hA0).1 h1
  have hE1 : Real.exp (s / 2 + r) = A + B := by
    rw [Real.exp_add, ← hD, ← Real.cosh_add_sinh r, hsinh, mul_add, hcosh, hDw]
  have hE2 : Real.exp (s / 2 - r) = A - B := by
    rw [sub_eq_add_neg, Real.exp_add, ← hD, ← Real.cosh_sub_sinh r, hsinh, mul_sub, hcosh, hDw]
  obtain ⟨a, b, hab, hba⟩ : ∃ a b : ℝ, a + b = arg (pp g) ∧ b - a = arg (qq g) :=
    ⟨(arg (pp g) - arg (qq g)) / 2, (arg (pp g) + arg (qq g)) / 2, by ring, by ring⟩
  have c1 : (g.val 0 0 + g.val 1 1) / 2 = A * (Real.cos a * Real.cos b - Real.sin a * Real.sin b) := by
    rw [← linearPart_re_eq, ← Real.cos_add, hab, hA, Complex.norm_mul_cos_arg]
  have c2 : (g.val 0 1 - g.val 1 0) / 2 = A * (Real.sin a * Real.cos b + Real.cos a * Real.sin b) := by
    rw [← linearPart_im_eq, ← Real.sin_add, hab, hA, Complex.norm_mul_sin_arg]
  have c3 : (g.val 0 0 - g.val 1 1) / 2 = B * (Real.cos a * Real.cos b + Real.sin a * Real.sin b) := by
    have : Real.cos a * Real.cos b + Real.sin a * Real.sin b = Real.cos (b - a) := by
      rw [Real.cos_sub]; ring
    rw [← antilinearPart_re_eq, this, hba, hB, Complex.norm_mul_cos_arg]
  have c4 : (g.val 0 1 + g.val 1 0) / 2 = B * (Real.sin b * Real.cos a - Real.cos b * Real.sin a) := by
    rw [← antilinearPart_im_eq, ← Real.sin_sub, hba, hB, Complex.norm_mul_sin_arg]
  refine ⟨a, b, ?_, ?_⟩
  · apply Units.ext
    rw [Units.val_mul, Units.val_mul, rot_val, diagonalExp_val_eq_matrix, rot_val, hE1, hE2, Matrix.mul_fin_two, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    · linear_combination c1 + c3
    · linear_combination c2 + c4
    · linear_combination c4 - c2
    · linear_combination c1 - c3
  · rw [show ((a + b : ℝ) : ℂ) = (arg (pp g) : ℂ) by rw [hab], hA, Complex.norm_mul_exp_arg_mul_I]

end AbelTransformInjectivity
end QuaternionJacquetLanglands
end
end
