import Gln.GaussianModel.FiniteCovers.IsolatedValues.Hypotheses

noncomputable section
namespace FiniteCoverTheory.Isolation
open GaussianFoundations Matrix
open scoped ComplexConjugate

structure Coef (Z : Flow) where
  (D a : ℕ)
  M : Z →* Matrix (Fin D) (Fin D) ℝ
  continuous : Continuous M
  M_real (t) : M (Z.real t) = Real.exp (a * t / 2) • 1
  (v ev : Fin D → ℝ)
  ev_ne : ev ≠ 0
  pt : Fin D → Z
  pos_pt (i) : Z.pos (pt i) = 0
  basis (i) : M (pt i) *ᵥ v = Pi.single i 1
  central : ∃ H : OpenSubgroup Z, ∀ h ∈ H, ∀ z, ev ⬝ᵥ M (h * z * h⁻¹) *ᵥ v = ev ⬝ᵥ M z *ᵥ v

namespace Coef
variable {Z : Flow} (F : Coef Z)

def f (z : Z) : ℝ := F.ev ⬝ᵥ F.M z *ᵥ F.v

def form (z : Z) : Fin F.D → ℝ := F.ev ᵥ* F.M z⁻¹

def dir (z : Z) : Fin F.D → ℝ := F.M z *ᵥ F.v

theorem form_dir (z θ : Z) : F.form z ⬝ᵥ F.dir (z * θ) = F.f θ := by
  rw [form, dir, f, ← dotProduct_mulVec, mulVec_mulVec, ← map_mul, inv_mul_cancel_left]

def IsPolynomial (ι : ℂˣ →ₜ* Z) : Prop := ∃ A : ℕ → Matrix (Fin F.D) (Fin F.D) ℂ,
  ∀ u i j, (F.M (ι u) i j : ℂ) = ∑ h ∈ Finset.range (F.a + 1), u.1 ^ h * conj u.1 ^ (F.a - h) * A h i j

end Coef

abbrev Box (D n : ℕ) := Fin D → ZMod (4 ^ n)

variable {D n : ℕ}

def Box.vec (x : Box D n) (i : Fin D) : ℝ := (x i).val / 2 ^ n

def Box.move (x : Box D n) (y : Fin D → ℝ) : Box D n := fun i => x i + round (2 ^ n * y i)

def ReadingData.var (k : ReadingData) (c : Fin D → ℝ) (x : Box D n) : k.ι → ZMod k.B := k.read (c ⬝ᵥ x.vec)

def Push.var (u : Push) (v : Fin D → ℝ) (x : Box D n × u.κ) : Box D n := x.1.move (u.u x.2 • v)

structure Sized (n : ℕ) (c : Fin D → ℝ) : Prop where
  le (i) : |c i| ≤ 2 ^ (n / 8 : ℝ)
  ge : ∃ i, 2 ^ (-(n / 8 : ℝ)) ≤ |c i|

end FiniteCoverTheory.Isolation
