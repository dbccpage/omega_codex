import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.InducedSystems

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ComplexCapelliOperatorSum
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {n : ℕ}

abbrev V (n : ℕ) := Fin n → Fin n → ℂ
def U (n : ℕ) : Set (V n) := {x | (Matrix.of x).det ≠ 0}

abbrev uv (X : Matrix (Fin n) (Fin n) ℂ) : V n := fun a b => X a b
abbrev vl (h : GL (Fin n) ℂ) : V n := uv h.val

theorem U_open : IsOpen (U n) := by
  have : Continuous fun x : V n => (Matrix.of x).det := Continuous.matrix_det continuous_id
  exact isOpen_ne_fun this continuous_const

theorem mem_U (h : GL (Fin n) ℂ) : vl h ∈ U n := by
  have := (Matrix.isUnit_iff_isUnit_det h.val).1 h.isUnit
  exact this.ne_zero

theorem exp_entry (X : Matrix (Fin n) (Fin n) ℂ) (a b : Fin n) :
    HasDerivAt (fun t : ℝ => (NormedSpace.exp ((t : ℂ) • X)) a b) (X a b) 0 := by
  let _ : NormedRing (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedAlgebra
  have h := hasDerivAt_exp_smul_const (𝕂 := ℂ) X 0
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at h
  let L : Matrix (Fin n) (Fin n) ℂ →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ a b)
  have h2 : HasDerivAt (fun u : ℂ => (NormedSpace.exp (u • X)) a b) (X a b) ((0 : ℝ) : ℂ) := by
    rw [Complex.ofReal_zero]
    exact L.hasFDerivAt.comp_hasDerivAt 0 h
  exact h2.comp_ofReal

def ex (X : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) : GL (Fin n) ℂ := (Matrix.isUnit_exp ((t : ℂ) • X)).unit

theorem ex_zero (X : Matrix (Fin n) (Fin n) ℂ) : ex X 0 = 1 := by
  apply Units.ext; simp [ex]

theorem ex_deriv (X : Matrix (Fin n) (Fin n) ℂ) : HasDerivAt (fun t : ℝ => vl (ex X t)) (uv X) 0 := by
  exact hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 fun b => exp_entry X a b

def mulL (A B : Matrix (Fin n) (Fin n) ℂ) : V n →L[ℝ] V n := LinearMap.toContinuousLinearMap
  { toFun := fun x => uv (A * Matrix.of x * B)
    map_add' := fun x y => by
      show A * (Matrix.of x + Matrix.of y) * B = A * Matrix.of x * B + A * Matrix.of y * B
      rw [mul_add, add_mul]
    map_smul' := fun c x => by
      show A * (c • Matrix.of x) * B = c • (A * Matrix.of x * B)
      rw [Matrix.mul_smul, Matrix.smul_mul] }

theorem mulL_apply (A B : Matrix (Fin n) (Fin n) ℂ) (x : V n) : mulL A B x = uv (A * Matrix.of x * B) := rfl

theorem curve1 (x : GL (Fin n) ℂ) (X : Matrix (Fin n) (Fin n) ℂ) :
    HasDerivAt (fun t : ℝ => vl (x * ex X t)) (uv (x.val * X)) 0 := by
  have : HasDerivAt (fun t : ℝ => vl (x * ex X t * 1)) (uv (x.val * X * (1 : GL (Fin n) ℂ).val)) 0 :=
    (mulL x.val (1 : GL (Fin n) ℂ).val).hasFDerivAt.comp_hasDerivAt 0 (ex_deriv X)
  simpa using this

variable {H : Type} [Group H] (j : GL (Fin n) ℂ →* H)

structure Rep (f : H → ℂ) (g : H) (Φ : V n → ℂ) : Prop where
  sm : ContDiffOn ℝ ∞ Φ (U n)
  eq : ∀ h, f (g * j h) = Φ (vl h)

variable {j}

theorem rep_of {f : H → ℂ} (hf : SmoothAt j f) (g : H) : ∃ Φ, Rep j f g Φ := by
  obtain ⟨Φ, h1, h2⟩ := hf g
  exact ⟨Φ, h1, h2⟩

theorem smoothAt_of_forall_exists_rep {f : H → ℂ} (h : ∀ g, ∃ Φ, Rep j f g Φ) : SmoothAt j f := by
  intro g
  obtain ⟨Φ, K⟩ := h g
  exact ⟨Φ, K.sm, K.eq⟩

theorem Rep.diff {f : H → ℂ} {g : H} {Φ : V n → ℂ} (K : Rep j f g Φ) (h : GL (Fin n) ℂ) : DifferentiableAt ℝ Φ (vl h) :=
  (K.sm.differentiableOn (by simp)).differentiableAt (U_open.mem_nhds (mem_U h))

theorem Rep.curve {f : H → ℂ} {g : H} {Φ : V n → ℂ} (K : Rep j f g Φ) (h : GL (Fin n) ℂ) (X : Matrix (Fin n) (Fin n) ℂ) :
    HasDerivAt (fun t : ℝ => f (g * j h * j (ex X t))) (fderiv ℝ Φ (vl h) (uv (h.val * X))) 0 := by
  have e : (fun t : ℝ => f (g * j h * j (ex X t))) = fun t : ℝ => Φ (vl (h * ex X t)) := by
    funext t; rw [mul_assoc, ← map_mul, K.eq]
  rw [e]
  have h0 : DifferentiableAt ℝ Φ (vl (h * ex X 0)) := K.diff _
  have := h0.hasFDerivAt.comp_hasDerivAt 0 (curve1 h X)
  rw [ex_zero, mul_one] at this
  exact this

theorem Rep.lie {f : H → ℂ} {g : H} {Φ : V n → ℂ} (K : Rep j f g Φ) (h : GL (Fin n) ℂ) (X : Matrix (Fin n) (Fin n) ℂ) :
    lie j X f (g * j h) = fderiv ℝ Φ (vl h) (uv (h.val * X)) := (K.curve h X).deriv

theorem lie_has {f : H → ℂ} (hf : SmoothAt j f) (g : H) (X : Matrix (Fin n) (Fin n) ℂ) :
    HasDerivAt (fun t : ℝ => f (g * j (ex X t))) (lie j X f g) 0 := by
  obtain ⟨Φ, K⟩ := rep_of hf g
  have := K.curve 1 X
  simp only [map_one, mul_one] at this
  exact this.differentiableAt.hasDerivAt

theorem smoothAt_lie {f : H → ℂ} (hf : SmoothAt j f) (X : Matrix (Fin n) (Fin n) ℂ) : SmoothAt j (lie j X f) := by
  refine smoothAt_of_forall_exists_rep fun g0 => ?_
  obtain ⟨Φ, K⟩ := rep_of hf g0
  refine ⟨fun y => fderiv ℝ Φ y (mulL 1 X y), ?_, fun h => ?_⟩
  · exact (K.sm.fderiv_of_isOpen U_open (m := ∞) (by simp)).clm_apply (mulL 1 X).contDiff.contDiffOn
  · rw [K.lie, mulL_apply]
    show _ = fderiv ℝ Φ (vl h) (uv (1 * h.val * X))
    rw [one_mul]

theorem smoothAt_linearCombination {f f' : H → ℂ} (hf : SmoothAt j f) (hf' : SmoothAt j f') (c c' : ℂ) :
    SmoothAt j (fun g => c * f g + c' * f' g) := by
  refine smoothAt_of_forall_exists_rep fun g0 => ?_
  obtain ⟨Φ, K⟩ := rep_of hf g0
  obtain ⟨Φ', K'⟩ := rep_of hf' g0
  exact ⟨fun y => c * Φ y + c' * Φ' y, (contDiffOn_const.mul K.sm).add (contDiffOn_const.mul K'.sm),
    fun h => by rw [K.eq, K'.eq]⟩

theorem smoothAt_mul₂ {f f' : H → ℂ} (hf : SmoothAt j f) (hf' : SmoothAt j f') : SmoothAt j (fun g => f g * f' g) := by
  refine smoothAt_of_forall_exists_rep fun g0 => ?_
  obtain ⟨Φ, K⟩ := rep_of hf g0
  obtain ⟨Φ', K'⟩ := rep_of hf' g0
  exact ⟨fun y => Φ y * Φ' y, K.sm.mul K'.sm, fun h => by rw [K.eq, K'.eq]⟩

theorem elementaryDeriv_eq_lie_sub_I_mul_lie (a b : Fin n) (f : H → ℂ) (g : H) :
    elementaryLieDerivative j a b f g = (lie j (single a b 1) f g - I * lie j (single a b I) f g) / 2 := by
  rw [elementaryLieDerivative, Complex.finrank_real_complex]; rfl

theorem smoothAt_elementaryDeriv {f : H → ℂ} (hf : SmoothAt j f) (a b : Fin n) : SmoothAt j (elementaryLieDerivative j a b f) := by
  have := smoothAt_linearCombination (smoothAt_lie hf (single a b 1)) (smoothAt_lie hf (single a b I)) (1 / 2) (-I / 2)
  convert this using 2 with g
  rw [elementaryDeriv_eq_lie_sub_I_mul_lie]; ring

end GeneralLinearForms.GodementJacquet.ComplexCapelliOperatorSum
