import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.IwasawaFlatSections

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.SmoothFunctionsOfMatrixEntries
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ConverseTheoremPreliminaries

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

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
    HasDerivAt (fun t : ℝ => (NormedSpace.exp ((t : 𝕜) • X)) a b) (X a b) 0 := by
  let _ : NormedRing (Matrix (Fin n) (Fin n) 𝕜) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) 𝕜) := Matrix.linftyOpNormedAlgebra
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at h
  let L : Matrix (Fin n) (Fin n) 𝕜 →L[ℝ] 𝕜 := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ 𝕜 a b)
  have h2 := L.hasFDerivAt.comp_hasDerivAt 0 h
  have h3 : ∀ t : ℝ, (t : 𝕜) • X = t • X := fun t => by
    ext i j; simp [RCLike.real_smul_eq_coe_mul]
  simp only [h3]
  exact h2

def ex (X : Matrix (Fin n) (Fin n) 𝕜) (t : ℝ) : GL (Fin n) 𝕜 := (Matrix.isUnit_exp ((t : 𝕜) • X)).unit

theorem ex_zero (X : Matrix (Fin n) (Fin n) 𝕜) : ex X 0 = 1 := by
  apply Units.ext; simp [ex]

theorem ex_deriv (X : Matrix (Fin n) (Fin n) 𝕜) : HasDerivAt (fun t : ℝ => vl (ex X t)) (uv X) 0 := by
  exact hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 fun b => exp_entry X a b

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
  sm : ContDiffOn ℝ ∞ Φ (U 𝕜 n)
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

theorem curve (x g : GL (Fin n) 𝕜) (X : Matrix (Fin n) (Fin n) 𝕜) :
    HasDerivAt (fun t : ℝ => vl (x * ex X t * g)) (uv (x.val * X * g.val)) 0 :=
  (mulL x.val g.val).hasFDerivAt.comp_hasDerivAt 0 (ex_deriv X)

theorem curve1 (x : GL (Fin n) 𝕜) (X : Matrix (Fin n) (Fin n) 𝕜) :
    HasDerivAt (fun t : ℝ => vl (x * ex X t)) (uv (x.val * X)) 0 := by
  simpa using curve x 1 X

theorem Rep.lieDerivative_eq_fderiv_of_rep {f : GL (Fin n) 𝕜 → ℂ} {Φ : V 𝕜 n → ℂ} (H : Rep f Φ) (X : Matrix (Fin n) (Fin n) 𝕜) (x : GL (Fin n) 𝕜) :
    li X f x = fderiv ℝ Φ (vl x) (uv (x.val * X)) := by
  have := (H.chain (curve1 x X)).deriv
  rw [ex_zero, mul_one] at this
  exact this

theorem smooth_of_forall_exists_rep_translate {f : GL (Fin n) 𝕜 → ℂ} (h : ∀ g, ∃ Φ, Rep (fun h => f (g * h)) Φ) : Sm f := by
  intro g
  obtain ⟨Φ, H⟩ := h g
  exact ⟨Φ, H.sm, H.eq⟩

theorem smooth_of_rep {f : GL (Fin n) 𝕜 → ℂ} {Φ : V 𝕜 n → ℂ} (H : Rep f Φ) : Sm f := by
  refine smooth_of_forall_exists_rep_translate fun g => ⟨Φ ∘ mulL g.val 1, H.sm.comp (mulL g.val 1).contDiff.contDiffOn ?_, fun h => ?_⟩
  · intro x hx
    show (Matrix.of (uv (g.val * Matrix.of x * 1))).det ≠ 0
    have : Matrix.of (uv (g.val * Matrix.of x * 1)) = g.val * Matrix.of x := by rw [mul_one]; rfl
    rw [this, Matrix.det_mul]
    exact mul_ne_zero (mem_U g) hx
  · rw [H.eq (g * h)]
    show Φ (uv (g.val * h.val)) = Φ (uv (g.val * h.val * 1))
    rw [mul_one]

end GeneralLinearForms.Proofs₂.SmoothFunctionsOfMatrixEntries
