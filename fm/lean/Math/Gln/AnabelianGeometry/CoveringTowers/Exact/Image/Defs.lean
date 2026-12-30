import Mathlib

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Image

variable {ι R H : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Group H]

variable (ι R) in
def traceless : Submodule R (Matrix ι ι R) := LinearMap.ker (Matrix.traceLinearMap ι R R)

omit [DecidableEq ι] in
@[simp]
theorem mem_traceless {x : Matrix ι ι R} : x ∈ traceless ι R ↔ x.trace = 0 := .rfl

theorem trace_conj (σ : H →* Matrix ι ι R) (e : H) (x : Matrix ι ι R) :
    (σ e * x * σ e⁻¹).trace = x.trace := by
  rw [Matrix.trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, one_mul]

def adjoint (σ : H →* Matrix ι ι R) : H →* Module.End R (traceless ι R) where
  toFun e := (LinearMap.mulLeftRight R (σ e, σ e⁻¹)).restrict fun x hx => (trace_conj σ e x).trans hx
  map_one' := LinearMap.ext fun x => Subtype.ext (show σ 1 * x.1 * σ 1⁻¹ = x.1 by simp)
  map_mul' a b := LinearMap.ext fun x => Subtype.ext
    (show σ (a * b) * x.1 * σ (a * b)⁻¹ = σ a * (σ b * x.1 * σ b⁻¹) * σ a⁻¹ by simp [mul_assoc])

@[simp]
theorem coe_adjoint (σ : H →* Matrix ι ι R) (e : H) (x : traceless ι R) :
    (adjoint σ e x : Matrix ι ι R) = σ e * x * σ e⁻¹ := rfl

def baseChange (L : Type) [CommRing L] [Algebra R L] (σ : H →* Matrix ι ι R) : H →* Matrix ι ι L :=
  (algebraMap R L).mapMatrix.toMonoidHom.comp σ

theorem baseChange_apply (L : Type) [CommRing L] [Algebra R L] (σ : H →* Matrix ι ι R) (e : H) :
    baseChange L σ e = (σ e).map (algebraMap R L) := rfl

end MainClauses.AnabelianReciprocity.Tower.Exact.Image
