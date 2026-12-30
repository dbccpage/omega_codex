import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.WhittakerGauges

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.SmoothWordDerivatives
open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {n : ℕ}

abbrev V (n : ℕ) := Fin n → Fin n → ℝ
def U (n : ℕ) : Set (V n) := {x | (Matrix.of x).det ≠ 0}

abbrev uv (X : Matrix (Fin n) (Fin n) ℝ) : V n := fun a b => X a b
abbrev vl (h : GL (Fin n) ℝ) : V n := uv h.val

theorem U_open : IsOpen (U n) := by
  have : Continuous fun x : V n => (Matrix.of x).det := Continuous.matrix_det continuous_id
  exact isOpen_ne_fun this continuous_const

theorem mem_U (h : GL (Fin n) ℝ) : vl h ∈ U n := by
  have := (Matrix.isUnit_iff_isUnit_det h.val).1 h.isUnit
  exact this.ne_zero

theorem exp_entry (X : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n) :
    HasDerivAt (fun t : ℝ => (NormedSpace.exp (t • X)) a b) (X a b) 0 := by
  let _ : NormedRing (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedAlgebra
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at h
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ a b)
  exact L.hasFDerivAt.comp_hasDerivAt 0 h

def ex (X : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : GL (Fin n) ℝ := (Matrix.isUnit_exp (t • X)).unit

theorem ex_zero (X : Matrix (Fin n) (Fin n) ℝ) : ex X 0 = 1 := by
  apply Units.ext; simp [ex]

theorem ex_deriv (X : Matrix (Fin n) (Fin n) ℝ) : HasDerivAt (fun t : ℝ => vl (ex X t)) (uv X) 0 := by
  exact hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 fun b => exp_entry X a b

def mulL (A B : Matrix (Fin n) (Fin n) ℝ) : V n →L[ℝ] V n := LinearMap.toContinuousLinearMap
  { toFun := fun x => uv (A * Matrix.of x * B)
    map_add' := fun x y => by
      show A * (Matrix.of x + Matrix.of y) * B = A * Matrix.of x * B + A * Matrix.of y * B
      rw [mul_add, add_mul]
    map_smul' := fun c x => by
      show A * (c • Matrix.of x) * B = c • (A * Matrix.of x * B)
      rw [Matrix.mul_smul, Matrix.smul_mul] }

theorem mulL_apply (A B : Matrix (Fin n) (Fin n) ℝ) (x : V n) : mulL A B x = uv (A * Matrix.of x * B) := rfl

structure Rep (f : GL (Fin n) ℝ → ℂ) (Φ : V n → ℂ) : Prop where
  sm : ContDiffOn ℝ ∞ Φ (U n)
  eq : ∀ h, f h = Φ (vl h)

theorem Rep.diff {f : GL (Fin n) ℝ → ℂ} {Φ : V n → ℂ} (H : Rep f Φ) (h : GL (Fin n) ℝ) : DifferentiableAt ℝ Φ (vl h) :=
  (H.sm.differentiableOn (by simp)).differentiableAt (U_open.mem_nhds (mem_U h))

theorem Rep.chain {f : GL (Fin n) ℝ → ℂ} {Φ : V n → ℂ} (H : Rep f Φ) {z : ℝ → GL (Fin n) ℝ} {Y : V n} {s : ℝ}
    (hz : HasDerivAt (fun u => vl (z u)) Y s) : HasDerivAt (fun u => f (z u)) (fderiv ℝ Φ (vl (z s)) Y) s := by
  simp only [H.eq]
  exact (H.diff (z s)).hasFDerivAt.comp_hasDerivAt s hz

theorem rep_of {f : GL (Fin n) ℝ → ℂ} (hf : IsSmoothOnRealGroup f) (g : GL (Fin n) ℝ) : ∃ Φ, Rep (fun h => f (g * h)) Φ := by
  obtain ⟨Φ, h1, h2⟩ := hf g
  exact ⟨Φ, h1, h2⟩

theorem rep_one {f : GL (Fin n) ℝ → ℂ} (hf : IsSmoothOnRealGroup f) : ∃ Φ, Rep f Φ := by
  obtain ⟨Φ, h⟩ := rep_of hf 1
  simp only [one_mul] at h
  exact ⟨Φ, h⟩

theorem elemDeriv_eq_deriv (a b : Fin n) (f : GL (Fin n) ℝ → ℂ) (g : GL (Fin n) ℝ) :
    elementaryLieDerivative (MonoidHom.id _) a b f g = deriv (fun t : ℝ => f (g * ex (single a b 1) t)) 0 := by
  have : lie (MonoidHom.id (GL (Fin n) ℝ)) (single a b (RCLike.I : ℝ)) f g = 0 := by
    simp [lie]
  rw [elementaryLieDerivative, this]
  simp [lie, ex]

end GeneralLinearForms.Proofs₂.SmoothWordDerivatives
