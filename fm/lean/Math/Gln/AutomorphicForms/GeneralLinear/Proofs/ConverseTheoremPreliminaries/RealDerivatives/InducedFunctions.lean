import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.RealDerivatives.DerivativeFormula

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.SmoothWordDerivatives
open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {n : ℕ}

theorem curve (x g : GL (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ => vl (x * ex X t * g)) (uv (x.val * X * g.val)) 0 :=
  (mulL x.val g.val).hasFDerivAt.comp_hasDerivAt 0 (ex_deriv X)

theorem curve1 (x : GL (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ => vl (x * ex X t)) (uv (x.val * X)) 0 := by
  simpa using curve x 1 X

theorem Rep.dEq {f : GL (Fin n) ℝ → ℂ} {Φ : V n → ℂ} (H : Rep f Φ) (a b : Fin n) (x : GL (Fin n) ℝ) :
    elementaryLieDerivative (MonoidHom.id _) a b f x = fderiv ℝ Φ (vl x) (uv (x.val * single a b 1)) := by
  rw [elemDeriv_eq_deriv]
  have := (H.chain (curve1 x (single a b 1))).deriv
  rw [this, ex_zero, mul_one]

theorem dec (v : V n) : v = ∑ c, ∑ d, v c d • uv (single c d 1) := by
  ext a b
  simp [Finset.sum_apply, Matrix.single_apply, uv, ite_and]

theorem Rep.expand {f : GL (Fin n) ℝ → ℂ} {Φ : V n → ℂ} (H : Rep f Φ) (x : GL (Fin n) ℝ) (Y : Matrix (Fin n) (Fin n) ℝ) :
    fderiv ℝ Φ (vl x) (uv Y) = ∑ c, ∑ d, (((x.inv * Y) c d : ℝ) : ℂ) * elementaryLieDerivative (MonoidHom.id _) c d f x := by
  have e : uv Y = mulL x.val 1 (uv (x.inv * Y)) := by
    rw [mulL_apply]
    show uv Y = uv (x.val * (x.inv * Y) * 1)
    rw [mul_one, ← mul_assoc, x.val_inv, one_mul]
  rw [e]
  conv_lhs => rw [dec (uv (x.inv * Y))]
  simp only [map_sum, map_smul, Complex.real_smul]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [H.dEq, mulL_apply]
  show _ * fderiv ℝ Φ (vl x) (uv (x.val * single c d 1 * 1)) = _
  rw [mul_one]

theorem continuous_matrixVal : Continuous fun h : GL (Fin n) ℝ => vl h := by
  have : Continuous fun h : GL (Fin n) ℝ => (h.val : Matrix (Fin n) (Fin n) ℝ) := Units.continuous_val
  exact this

theorem Rep.cont {f : GL (Fin n) ℝ → ℂ} {Φ : V n → ℂ} (H : Rep f Φ) : Continuous f := by
  have : f = fun h => Φ (vl h) := funext H.eq
  rw [this]
  exact H.sm.continuousOn.comp_continuous continuous_matrixVal mem_U

theorem smooth_of_local_rep {f : GL (Fin n) ℝ → ℂ} (h : ∀ g, ∃ Φ, Rep (fun h => f (g * h)) Φ) : IsSmoothOnRealGroup f := by
  intro g
  obtain ⟨Φ, H⟩ := h g
  exact ⟨Φ, H.sm, H.eq⟩

theorem smooth_comp_mul_right {f : GL (Fin n) ℝ → ℂ} (hf : IsSmoothOnRealGroup f) (g : GL (Fin n) ℝ) : IsSmoothOnRealGroup fun x : GL (Fin n) ℝ => f (x * g) := by
  refine smooth_of_local_rep fun g0 => ?_
  obtain ⟨Φ, H⟩ := rep_of hf g0
  refine ⟨Φ ∘ mulL 1 g.val, H.sm.comp (mulL 1 g.val).contDiff.contDiffOn ?_, fun h => ?_⟩
  · intro x hx
    show (Matrix.of (uv (1 * Matrix.of x * g.val))).det ≠ 0
    have : Matrix.of (uv (1 * Matrix.of x * g.val)) = Matrix.of x * g.val := by rw [one_mul]; rfl
    rw [this, Matrix.det_mul]
    exact mul_ne_zero hx (mem_U g)
  · have := H.eq (h * g)
    simp only [← mul_assoc] at this
    rw [this]
    show Φ (uv (h.val * g.val)) = Φ (uv (1 * h.val * g.val))
    rw [one_mul]

theorem Rep.lin {f f' : GL (Fin n) ℝ → ℂ} {Φ Φ' : V n → ℂ} (H : Rep f Φ) (H' : Rep f' Φ') (c : ℂ) : Rep (c • f + f') (c • Φ + Φ') :=
  ⟨(H.sm.const_smul c).add H'.sm, fun h => by simp [H.eq, H'.eq]⟩

theorem smooth_smul_add {f f' : GL (Fin n) ℝ → ℂ} (hf : IsSmoothOnRealGroup f) (hf' : IsSmoothOnRealGroup f') (c : ℂ) : IsSmoothOnRealGroup (c • f + f') := by
  refine smooth_of_local_rep fun g0 => ?_
  obtain ⟨Φ, H⟩ := rep_of hf g0
  obtain ⟨Φ', H'⟩ := rep_of hf' g0
  exact ⟨_, H.lin H' c⟩

theorem dE_smul_add {f f' : GL (Fin n) ℝ → ℂ} (hf : IsSmoothOnRealGroup f) (hf' : IsSmoothOnRealGroup f') (c : ℂ) (a b : Fin n) :
    elementaryLieDerivative (MonoidHom.id _) a b (c • f + f') = c • elementaryLieDerivative (MonoidHom.id _) a b f + elementaryLieDerivative (MonoidHom.id _) a b f' := by
  obtain ⟨Φ, H⟩ := rep_one hf
  obtain ⟨Φ', H'⟩ := rep_one hf'
  ext x
  have h1 := H.chain (curve1 x (single a b 1))
  have h2 := H'.chain (curve1 x (single a b 1))
  simp only [Pi.add_apply, Pi.smul_apply, elemDeriv_eq_deriv]
  rw [h1.deriv, h2.deriv]
  exact ((h1.const_smul c).add h2).deriv

theorem dE_comp_mul_left (f : GL (Fin n) ℝ → ℂ) (a b : Fin n) (g h : GL (Fin n) ℝ) :
    elementaryLieDerivative (MonoidHom.id _) a b f (g * h) = elementaryLieDerivative (MonoidHom.id _) a b (fun h => f (g * h)) h := by
  simp only [elemDeriv_eq_deriv, mul_assoc]

theorem smooth_elemDeriv {f : GL (Fin n) ℝ → ℂ} (hf : IsSmoothOnRealGroup f) (a b : Fin n) : IsSmoothOnRealGroup (elementaryLieDerivative (MonoidHom.id _) a b f) := by
  refine smooth_of_local_rep fun g0 => ?_
  obtain ⟨Φ, H⟩ := rep_of hf g0
  refine ⟨fun y => fderiv ℝ Φ y (mulL 1 (single a b 1) y), ?_, fun h => ?_⟩
  · exact (H.sm.fderiv_of_isOpen U_open (m := ∞) (by simp)).clm_apply (mulL 1 (single a b 1)).contDiff.contDiffOn
  · rw [dE_comp_mul_left, H.dEq, mulL_apply]
    show _ = fderiv ℝ Φ (vl h) (uv (1 * h.val * single a b 1))
    rw [one_mul]

theorem induced_elemDeriv {f : GL (Fin n) ℝ → ℂ} {χ : ℕ → ℝˣ → ℂ} (hf : Ind χ f) (a b : Fin n) : Ind χ (elementaryLieDerivative (MonoidHom.id _) a b f) := by
  intro y t g hy
  simp only [elemDeriv_eq_deriv]
  rw [← deriv_const_mul_field]
  congr 1
  ext u
  rw [mul_assoc, hf y t _ hy]

end GeneralLinearForms.Proofs₂.SmoothWordDerivatives
