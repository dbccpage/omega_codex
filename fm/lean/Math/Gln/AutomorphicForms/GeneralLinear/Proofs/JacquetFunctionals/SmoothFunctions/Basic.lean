import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.IwasawaFlatSections

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SmoothFunctionsOnGL
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

local notation "ω'" => ((⊤ : ℕ∞) : WithTop ℕ∞)

abbrev V (𝕜 : Type) (n : ℕ) := Fin n → Fin n → 𝕜
def U (𝕜 : Type) [RCLike 𝕜] (n : ℕ) : Set (V 𝕜 n) := {x | (Matrix.of x).det ≠ 0}
abbrev uv (X : Matrix (Fin n) (Fin n) 𝕜) : V 𝕜 n := fun a b => X a b
abbrev vl (h : GL (Fin n) 𝕜) : V 𝕜 n := uv h.val

theorem U_open : IsOpen (U 𝕜 n) := by
  have : Continuous fun x : V 𝕜 n => (Matrix.of x).det := Continuous.matrix_det continuous_id
  exact isOpen_ne_fun this continuous_const

theorem mem_U (h : GL (Fin n) 𝕜) : vl h ∈ U 𝕜 n := by
  have := (Matrix.isUnit_iff_isUnit_det h.val).1 h.isUnit
  exact this.ne_zero

theorem exp_entry (X : Matrix (Fin n) (Fin n) 𝕜) (a b : Fin n) :
    HasDerivAt (fun t : ℝ => (NormedSpace.exp (((t : 𝕜)) • X)) a b) (X a b) 0 := by
  let _ : NormedRing (Matrix (Fin n) (Fin n) 𝕜) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) 𝕜) := Matrix.linftyOpNormedAlgebra
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at h
  let Lm : Matrix (Fin n) (Fin n) 𝕜 →L[ℝ] 𝕜 := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ 𝕜 a b)
  have h2 := Lm.hasFDerivAt.comp_hasDerivAt 0 h
  have e : (fun t : ℝ => (NormedSpace.exp (((t : 𝕜)) • X)) a b) = (⇑Lm ∘ fun u : ℝ => NormedSpace.exp (u • X)) := by
    funext t
    rw [← RCLike.real_smul_eq_coe_smul (K := 𝕜) t X]
    rfl
  rw [e]; exact h2

def oneParameterExp (X : Matrix (Fin n) (Fin n) 𝕜) (t : ℝ) : GL (Fin n) 𝕜 := (Matrix.isUnit_exp ((t : 𝕜) • X)).unit

theorem oneParameterCurve_zero (X : Matrix (Fin n) (Fin n) 𝕜) : oneParameterExp X 0 = 1 := by
  apply Units.ext; simp [oneParameterExp]

theorem hasDerivAt_vl_exq_zero (X : Matrix (Fin n) (Fin n) 𝕜) : HasDerivAt (fun t : ℝ => vl (oneParameterExp X t)) (uv X) 0 :=
  hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 fun b => exp_entry X a b

def mulL (A B : Matrix (Fin n) (Fin n) 𝕜) : V 𝕜 n →L[ℝ] V 𝕜 n := LinearMap.toContinuousLinearMap
  { toFun := fun x => uv (A * Matrix.of x * B)
    map_add' := fun x y => by
      show A * (Matrix.of x + Matrix.of y) * B = A * Matrix.of x * B + A * Matrix.of y * B
      rw [mul_add, add_mul]
    map_smul' := fun c x => by
      show A * (c • Matrix.of x) * B = c • (A * Matrix.of x * B)
      rw [Matrix.mul_smul, Matrix.smul_mul] }

theorem mulL_apply (A B : Matrix (Fin n) (Fin n) 𝕜) (x : V 𝕜 n) : mulL A B x = uv (A * Matrix.of x * B) := rfl

structure Rep (f : GL (Fin n) 𝕜 → ℂ) (Φ : V 𝕜 n → ℂ) : Prop where
  sm : ContDiffOn ℝ ω' Φ (U 𝕜 n)
  eq : ∀ h, f h = Φ (vl h)

theorem Rep.diff {f : GL (Fin n) 𝕜 → ℂ} {Φ : V 𝕜 n → ℂ} (H : Rep f Φ) (h : GL (Fin n) 𝕜) : DifferentiableAt ℝ Φ (vl h) :=
  (H.sm.differentiableOn (by simp)).differentiableAt (U_open.mem_nhds (mem_U h))

theorem Rep.chain {f : GL (Fin n) 𝕜 → ℂ} {Φ : V 𝕜 n → ℂ} (H : Rep f Φ) {z : ℝ → GL (Fin n) 𝕜} {Y : V 𝕜 n} {s : ℝ}
    (hz : HasDerivAt (fun u => vl (z u)) Y s) : HasDerivAt (fun u => f (z u)) (fderiv ℝ Φ (vl (z s)) Y) s := by
  simp only [H.eq]
  exact (H.diff (z s)).hasFDerivAt.comp_hasDerivAt s hz

theorem rep_of {f : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) (g : GL (Fin n) 𝕜) : ∃ Φ, Rep (fun h => f (g * h)) Φ := by
  obtain ⟨Φ, h1, h2⟩ := hf g
  exact ⟨Φ, h1, h2⟩

theorem rep_one {f : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) : ∃ Φ, Rep f Φ := by
  obtain ⟨Φ, h⟩ := rep_of hf 1
  simp only [one_mul] at h
  exact ⟨Φ, h⟩

theorem lieDeriv_eq_deriv (X : Matrix (Fin n) (Fin n) 𝕜) (f : GL (Fin n) 𝕜 → ℂ) (g : GL (Fin n) 𝕜) : li X f g = deriv (fun t : ℝ => f (g * oneParameterExp X t)) 0 := rfl

theorem curve (x g : GL (Fin n) 𝕜) (X : Matrix (Fin n) (Fin n) 𝕜) :
    HasDerivAt (fun t : ℝ => vl (x * oneParameterExp X t * g)) (uv (x.val * X * g.val)) 0 :=
  (mulL x.val g.val).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_vl_exq_zero X)

theorem curve1 (x : GL (Fin n) 𝕜) (X : Matrix (Fin n) (Fin n) 𝕜) :
    HasDerivAt (fun t : ℝ => vl (x * oneParameterExp X t)) (uv (x.val * X)) 0 := by
  simpa using curve x 1 X

theorem Rep.lieDeriv_eq_fderiv_of_rep {f : GL (Fin n) 𝕜 → ℂ} {Φ : V 𝕜 n → ℂ} (H : Rep f Φ) (X : Matrix (Fin n) (Fin n) 𝕜) (x : GL (Fin n) 𝕜) :
    li X f x = fderiv ℝ Φ (vl x) (uv (x.val * X)) := by
  rw [lieDeriv_eq_deriv]
  have := (H.chain (curve1 x X)).deriv
  rw [this, oneParameterCurve_zero, mul_one]

theorem continuous_matrixCoordinates : Continuous fun h : GL (Fin n) 𝕜 => vl h := by
  have : Continuous fun h : GL (Fin n) 𝕜 => (h.val : Matrix (Fin n) (Fin n) 𝕜) := Units.continuous_val
  exact this

theorem Rep.cont {f : GL (Fin n) 𝕜 → ℂ} {Φ : V 𝕜 n → ℂ} (H : Rep f Φ) : Continuous f := by
  have : f = fun h => Φ (vl h) := funext H.eq
  rw [this]
  exact H.sm.continuousOn.comp_continuous continuous_matrixCoordinates mem_U

theorem smooth_of_forall_exists_representative {f : GL (Fin n) 𝕜 → ℂ} (h : ∀ g, ∃ Φ, Rep (fun h => f (g * h)) Φ) : Sm f := by
  intro g
  obtain ⟨Φ, H⟩ := h g
  exact ⟨Φ, H.sm, H.eq⟩

theorem smooth_translate_right {f : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) (g : GL (Fin n) 𝕜) : Sm fun x : GL (Fin n) 𝕜 => f (x * g) := by
  refine smooth_of_forall_exists_representative fun g0 => ?_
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

theorem smooth_translate_left {f : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) (g : GL (Fin n) 𝕜) : Sm fun x : GL (Fin n) 𝕜 => f (g * x) := by
  intro g0
  obtain ⟨Φ, h1, h2⟩ := hf (g * g0)
  exact ⟨Φ, h1, fun h => by have := h2 h; rw [mul_assoc] at this; exact this⟩

theorem Rep.lin {f f' : GL (Fin n) 𝕜 → ℂ} {Φ Φ' : V 𝕜 n → ℂ} (H : Rep f Φ) (H' : Rep f' Φ') (c : ℂ) : Rep (c • f + f') (c • Φ + Φ') :=
  ⟨(H.sm.const_smul c).add H'.sm, fun h => by simp [H.eq, H'.eq]⟩

theorem Rep.mul {f f' : GL (Fin n) 𝕜 → ℂ} {Φ Φ' : V 𝕜 n → ℂ} (H : Rep f Φ) (H' : Rep f' Φ') : Rep (f * f') (Φ * Φ') :=
  ⟨H.sm.mul H'.sm, fun h => by simp [H.eq, H'.eq]⟩

theorem smooth_smul_add₃ {f f' : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) (hf' : Sm f') (c : ℂ) : Sm (c • f + f') := by
  refine smooth_of_forall_exists_representative fun g0 => ?_
  obtain ⟨Φ, H⟩ := rep_of hf g0
  obtain ⟨Φ', H'⟩ := rep_of hf' g0
  exact ⟨_, H.lin H' c⟩

theorem smooth_mul_of_smooth {f f' : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) (hf' : Sm f') : Sm (f * f') := by
  refine smooth_of_forall_exists_representative fun g0 => ?_
  obtain ⟨Φ, H⟩ := rep_of hf g0
  obtain ⟨Φ', H'⟩ := rep_of hf' g0
  exact ⟨_, H.mul H'⟩

theorem lieDeriv_mul_eq_lieDeriv_translate_left (f : GL (Fin n) 𝕜 → ℂ) (X : Matrix (Fin n) (Fin n) 𝕜) (g h : GL (Fin n) 𝕜) :
    li X f (g * h) = li X (fun h => f (g * h)) h := by
  simp only [lieDeriv_eq_deriv, mul_assoc]

theorem Sm_li_of_Sm {f : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) (X : Matrix (Fin n) (Fin n) 𝕜) : Sm (li X f) := by
  refine smooth_of_forall_exists_representative fun g0 => ?_
  obtain ⟨Φ, H⟩ := rep_of hf g0
  refine ⟨fun y => fderiv ℝ Φ y (mulL 1 X y), ?_, fun h => ?_⟩
  · exact (H.sm.fderiv_of_isOpen U_open (m := ω') (by simp)).clm_apply (mulL 1 X).contDiff.contDiffOn
  · rw [lieDeriv_mul_eq_lieDeriv_translate_left, H.lieDeriv_eq_fderiv_of_rep, mulL_apply]
    show _ = fderiv ℝ Φ (vl h) (uv (1 * h.val * X))
    rw [one_mul]

theorem main : St_k1 := by
  intro 𝕜 _ n f f' hf hf'
  obtain ⟨Φ, H⟩ := rep_one hf
  exact ⟨H.cont, fun g => ⟨smooth_translate_right hf g, smooth_translate_left hf g⟩, smooth_smul_add₃ hf hf', smooth_mul_of_smooth hf hf', Sm_li_of_Sm hf⟩

end GeneralLinearForms.Proofs₂.SmoothFunctionsOnGL
