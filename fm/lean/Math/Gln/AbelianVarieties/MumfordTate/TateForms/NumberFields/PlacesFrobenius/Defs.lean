import Gln.AbelianVarieties.MumfordTate.TateForms.Statements.PuncturedPlane.Statement

open Matrix Polynomial

noncomputable section
namespace MumfordTateTateForms.T
open MumfordTateTateForms.Q
variable {K : IntermediateField ℚ ℂ} {n : ℕ} (Δ : Cusped K n)

def Over (q : ℕ) (v : AbsoluteValue ℂ ℝ) : Prop := q.Prime ∧ v q = (q : ℝ)⁻¹
def Frob (q : ℕ) (v : AbsoluteValue ℂ ℝ) (σ : ℂ ≃+* ℂ) : Prop := ∀ a, IsIntegral ℤ a → v (σ a - a ^ q) < 1
def MatrixCongruentModPow (v : AbsoluteValue ℂ ℝ) (q j : ℕ) {m m' : Type} (A B : Matrix m m' (PowerSeries ℂ)) : Prop :=
  ∀ a b i, v (PowerSeries.coeff i (A a b - B a b)) ≤ (q : ℝ)⁻¹ ^ j
def zw : PowerSeries ℂ := .mk fun i => if i = 0 then 0 else -Δ.x.1
def powerSeriesTransform (f : PowerSeries ℂ) : PowerSeries ℂ := f.subst (zw Δ)
def Ph (q : ℕ) (σ : ℂ ≃+* ℂ) (f : PowerSeries ℂ) : PowerSeries ℂ :=
  .mk fun i => if q ∣ i then σ (PowerSeries.coeff (i / q) f) else 0
def G : ℂ[X] := (X - 1) * ∏ s ∈ Δ.S, (X - C (s / (s - Δ.x.1)))

structure Dag (v : AbsoluteValue ℂ ℝ) (q c e m : ℕ) where
  A : ℕ → Matrix (Fin m) (Fin m) ℂ[X]
  mem : ∀ j a b i, (A j a b).coeff i ∈ K ∧ v ((A j a b).coeff i) ≤ 1
  deg : ∀ j a b, (A j a b).natDegree ≤ (c * j + e) * (Δ.S.card + 1)
  step : ∀ j, MatrixCongruentModPow v q j ((A (j + 1)).map (↑)) ((G Δ ^ c • A j).map (↑))
namespace Dag
variable {Δ} {v : AbsoluteValue ℂ ℝ} {q c e m : ℕ} (F F' : Dag Δ v q c e m)
def ser (j : ℕ) : Matrix (Fin m) (Fin m) (PowerSeries ℂ) := (F.A j).map (↑)
def top (j : ℕ) : Matrix (Fin m) (Fin m) ℂ := (F.A j).map fun p => p.coeff ((c * j + e) * (Δ.S.card + 1))
def Inv (k : ℕ) : Prop :=
  ∀ j, MatrixCongruentModPow v q j (F.ser j * F'.ser j) ((q ^ k * (G Δ : PowerSeries ℂ) ^ (2 * (c * j + e))) • 1)
end Dag

structure Phi (v : AbsoluteValue ℂ ℝ) (q C : ℕ) where
  φ : Dag Δ v q (C * q) 0 n
  φ' : Dag Δ v q (C * q) 0 n
  inv : φ.Inv φ' C
  fix : ∀ σ, Frob q v σ → ∀ j, MatrixCongruentModPow v q j (.of fun a (_ : Unit) => (φ.ser j *ᵥ fun b => Ph q σ (powerSeriesTransform Δ (Δ.f b))) a)
    (.of fun a _ => (G Δ ^ (C * q * j) : ℂ[X]) * powerSeriesTransform Δ (Δ.f a))
def Crys (p : ∀ {v q C}, Phi Δ v q C → Prop) : Prop := ∃ C, ∀ q v, C < q → Over q v → ∃ φ : Phi Δ v q C, p φ

structure Fil (K : IntermediateField ℚ ℂ) (n : ℕ) where
  β : Matrix (Fin n) (Fin n) ℂ
  mem : ∀ a b, β a b ∈ K
  unit : IsUnit β
  h : Fin n → ℕ
variable {Δ} in
def Fil.Div (F : Fil K n) {v q C} (φ : Phi Δ v q C) : Prop := ∀ σ, Frob q v σ → ∀ j, ∑ b, F.h b < j →
  (∀ a b, v ((φ.φ.top j * F.β.map σ) a b) ≤ (q : ℝ)⁻¹ ^ F.h b) ∧ v (φ.φ.top j).det = (q : ℝ)⁻¹ ^ ∑ b, F.h b

def ser (k : ℕ) : PowerSeries ℂ := .mk fun j => j ^ k * ((j.centralBinom : ℂ) ^ 4 / 256 ^ j)
def val (k : ℕ) (x : ℂ) : ℂ := ∑' j, PowerSeries.coeff j (ser k) * x ^ j

end MumfordTateTateForms.T
